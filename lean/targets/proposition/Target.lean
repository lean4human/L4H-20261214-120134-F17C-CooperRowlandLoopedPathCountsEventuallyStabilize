import Mathlib

abbrev CooperRowlandGroup := FreeGroup (Fin 2)
abbrev CooperRowlandLetter := Fin 2 × Bool
abbrev CooperRowlandWord := List CooperRowlandLetter

-- The two generators are 0 and 1. The sign true denotes a positive letter.
def cooperRowlandEval (w : CooperRowlandWord) : CooperRowlandGroup :=
  (w.map fun l => if l.2 then FreeGroup.of l.1 else (FreeGroup.of l.1)⁻¹).prod

def cooperRowlandOrbit (x : CooperRowlandGroup) : Set CooperRowlandGroup :=
  {y | ∃ φ : CooperRowlandGroup ≃* CooperRowlandGroup, φ x = y}

def cooperRowlandMinimal (w : CooperRowlandWord) : Prop :=
  ∀ v : CooperRowlandWord,
    cooperRowlandEval v ∈ cooperRowlandOrbit (cooperRowlandEval w) →
      w.length ≤ v.length

-- Apply a signed basis permutation followed by an inner automorphism.
def cooperRowlandSameVertex (w : CooperRowlandWord) (x : CooperRowlandGroup) : Prop :=
  ∃ (perm : Equiv.Perm (Fin 2)) (flip : Fin 2 → Bool) (g : CooperRowlandGroup),
    x = g * cooperRowlandEval (w.map fun l =>
      (perm l.1, if flip l.1 then Bool.not l.2 else l.2)) * g⁻¹

-- The move specifies the changed generator and the sign of the other generator.
-- On positive generators it fixes x and sends y to y * x or y * x⁻¹.
def cooperRowlandPrincipalImage (move : CooperRowlandLetter)
    (w : CooperRowlandWord) : CooperRowlandGroup :=
  let other : Fin 2 := if move.1 = 0 then 1 else 0
  let multiplier := if move.2 then FreeGroup.of other else (FreeGroup.of other)⁻¹
  (w.map fun l =>
    let image := if l.1 = move.1 then FreeGroup.of l.1 * multiplier else FreeGroup.of l.1
    if l.2 then image else image⁻¹).prod

-- Consecutive vertices have one edge in each direction. Only the last vertex has a loop.
def cooperRowlandLoopedPathMultiplicity (m : ℕ) (i j : Fin m) : ℕ :=
  if i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i = j ∧ i.val + 1 = m) then 1 else 0

def cooperRowlandHasLoopedPath (W : Set CooperRowlandGroup) (n m : ℕ) : Prop :=
  0 < m ∧ ∃ reps : Fin m → CooperRowlandWord,
    (∀ i, (reps i).length = n ∧ cooperRowlandEval (reps i) ∈ W) ∧
    (∀ i j, cooperRowlandSameVertex (reps i) (cooperRowlandEval (reps j)) → i = j) ∧
    (∀ w : CooperRowlandWord, w.length = n → cooperRowlandEval w ∈ W →
      ∃ i, cooperRowlandSameVertex (reps i) (cooperRowlandEval w)) ∧
    (∀ i j,
      Nat.card {move : CooperRowlandLetter //
        cooperRowlandSameVertex (reps j) (cooperRowlandPrincipalImage move (reps i))} =
        cooperRowlandLoopedPathMultiplicity m i j)

-- In the target n is odd, so these orbits cannot be root classes by Theorem 1.7.
def cooperRowlandLoopedPathClasses (n m : ℕ) : Set (Set CooperRowlandGroup) :=
  {W | (∃ w : CooperRowlandWord,
    W = cooperRowlandOrbit (cooperRowlandEval w) ∧ w.length = n ∧ cooperRowlandMinimal w) ∧
    cooperRowlandHasLoopedPath W n m}

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, Odd k → 1 ≤ k →
    ∃ threshold count : ℕ, ∀ n : ℕ, Odd n → max threshold (k + 2) ≤ n →
      Nonempty (↥(cooperRowlandLoopedPathClasses n ((n - k) / 2)) ≃ Fin count)
