/-
The signed gradings of the generators of slice bimodules, by their states.
-/
import Canon.BorderedKnot.Minimum
import Canon.Lemmas.BorderedKnot.StateSum.Corners
import Canon.Lemmas.BorderedKnot.StateSum.Turning
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Signed gradings of generators

A generator of Maslov grading `M` and Alexander grading `A` counts as `(-1) ^ M * t ^ A`, with
`t ^ A` in the group algebra of the rationals.  The sums of these over the generators with given
states multiply under box tensor products, and for the pieces they are the local weights of the
transfer at `u = t ^ (1 / 2)`.

## Main results

* `BorderedKnot.stateWeight_box`: the sums of a box tensor product.
* `BorderedKnot.pairWeight_positiveCrossing`, `BorderedKnot.pairWeight_negativeCrossing`,
  `BorderedKnot.pairWeight_maximum`, `BorderedKnot.pairWeight_minimum`: the pieces.
-/

namespace BorderedKnot

open Finset AddMonoidAlgebra StateSum

/-- The square root of the variable in the group algebra of the rationals. -/
noncomputable def halfUnit : (AddMonoidAlgebra ℤ ℚ)ˣ where
  val := single (1 / 2) 1
  inv := single (-(1 / 2)) 1
  val_inv := by rw [single_mul_single, add_neg_cancel, one_mul]; rfl
  inv_val := by rw [single_mul_single, neg_add_cancel, one_mul]; rfl

/-- The powers of the square root of the variable. -/
theorem halfUnit_zpow (z : ℤ) :
    ((halfUnit ^ z : (AddMonoidAlgebra ℤ ℚ)ˣ) : AddMonoidAlgebra ℤ ℚ) = single ((z : ℚ) / 2) 1 := by
  induction z with
  | zero => simp [one_def]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, halfUnit, single_mul_single, one_mul]
    push_cast
    ring_nf
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change _ * single (-(1 / 2)) 1 = _
    rw [single_mul_single, one_mul]
    push_cast
    ring_nf

/-- The signed monomial of two gradings. -/
noncomputable def signedMonomial (M : ℤ) (A : ℚ) : AddMonoidAlgebra ℤ ℚ :=
  single A (M.negOnePow : ℤ)

/-- Signed monomials multiply when gradings add. -/
theorem signedMonomial_add (M M' : ℤ) (A A' : ℚ) :
    signedMonomial (M + M') (A + A') = signedMonomial M A * signedMonomial M' A' := by
  simp [signedMonomial, single_mul_single, Int.negOnePow_add]

/-- The signed monomial without gradings is one. -/
theorem signedMonomial_zero : signedMonomial 0 0 = 1 := by
  simp [signedMonomial, one_def]

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}

/-- The sum of the signed monomials of the generators with the outgoing state `x`. -/
noncomputable def stateWeight (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (x : Finset ℕ) :
    AddMonoidAlgebra ℤ ℚ :=
  ∑ g, if (X.left g).1 = x then signedMonomial (X.maslov g) (X.alexander g) else 0

/-- The sum of the signed monomials of the generators with the incoming state `y` and the
outgoing state `x`. -/
noncomputable def pairWeight (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (y x : Finset ℕ) :
    AddMonoidAlgebra ℤ ℚ :=
  ∑ g, if (X.left g).1 = x ∧ (X.right g).1 = y then signedMonomial (X.maslov g) (X.alexander g)
    else 0

/-- No generator has a state of the wrong size. -/
theorem stateWeight_eq_zero (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) {x : Finset ℕ}
    (hx : x.card ≠ k₂) : stateWeight X x = 0 :=
  sum_eq_zero fun g _ => if_neg fun h : (X.left g).1 = x => hx (h ▸ (X.left g).card)

/-- **The sums of a box tensor product.** -/
theorem stateWeight_box (X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂)
    (Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (x : Finset ℕ) :
    stateWeight (X.box Y) x =
      ∑ y ∈ (range (m₂ + 1)).powerset, pairWeight X y x * stateWeight Y y := by
  classical
  have hL : stateWeight (X.box Y) x = ∑ p : X.Gen × Y.Gen,
      if X.right p.1 = Y.left p.2 then (if (X.left p.1).1 = x then
        signedMonomial (X.maslov p.1) (X.alexander p.1) *
          signedMonomial (Y.maslov p.2) (Y.alexander p.2) else 0) else 0 := by
    rw [← sum_filter, sum_subtype (univ.filter fun p : X.Gen × Y.Gen => X.right p.1 = Y.left p.2)
      (p := fun p : X.Gen × Y.Gen => X.right p.1 = Y.left p.2) (fun p => by simp)]
    refine sum_congr rfl fun p _ => ?_
    change (if (X.left p.1.1).1 = x then signedMonomial (X.maslov p.1.1 + Y.maslov p.1.2)
      (X.alexander p.1.1 + Y.alexander p.1.2) else 0) = _
    rw [signedMonomial_add]
  rw [hL, Fintype.sum_prod_type]
  simp only [pairWeight, stateWeight, sum_mul, mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have hmem : (X.right a).1 ∈ (range (m₂ + 1)).powerset :=
    mem_powerset.2 (mem_powersetCard.1 (X.right a).2).1
  rw [sum_eq_single (X.right a).1]
  · by_cases h : X.right a = Y.left b
    · rw [if_pos h, h]
      simp
    · rw [if_neg h, if_neg (show (Y.left b).1 ≠ (X.right a).1 from fun e => h (Subtype.ext e.symm))]
      simp
  · intro y _ hy
    rw [if_neg fun h => hy h.2.symm, zero_mul]
  · exact fun h => absurd hmem h

/-- The generators of a crossing over a pair of states are its corners. -/
theorem sum_crossingState {m k i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m) {y : Finset ℕ}
    (hy : y ∈ (range (m + 1)).powersetCard k) (x : Finset ℕ) (f : Corner → AddMonoidAlgebra ℤ ℚ) :
    (∑ g : CrossingState m k i,
      if g.lower.1 = x ∧ g.upper.1 = y then f g.corner else 0) =
      ∑ q : Corner, open Classical in if q.Fits i y ∧ q.lowerState i y = x then f q else 0 := by
  classical
  have hL : (∑ g : CrossingState m k i,
      if g.lower.1 = x ∧ g.upper.1 = y then f g.corner else 0) =
      ∑ p : Corner × IdemState m k, if (1 ≤ i ∧ i + 1 ≤ m) ∧ p.1.Fits i p.2.1 then
        (if p.1.lowerState i p.2.1 = x ∧ p.2.1 = y then f p.1 else 0) else 0 := by
    refine Eq.symm ?_
    rw [← sum_filter, sum_subtype (univ.filter fun p : Corner × IdemState m k =>
        (1 ≤ i ∧ i + 1 ≤ m) ∧ p.1.Fits i p.2.1)
      (p := fun p : Corner × IdemState m k => (1 ≤ i ∧ i + 1 ≤ m) ∧ p.1.Fits i p.2.1)
      (fun p => by simp)]
    exact sum_congr rfl fun g _ => rfl
  rw [hL, Fintype.sum_prod_type]
  refine sum_congr rfl fun q _ => ?_
  dsimp only
  rw [sum_eq_single (⟨y, hy⟩ : IdemState m k)]
  · simp [hi, him, ← ite_and]
  · intro b _ hb
    rw [if_neg fun h : q.lowerState i b.1 = x ∧ b.1 = y => hb (Subtype.ext h.2), ite_self]
  · exact fun h => absurd (mem_univ _) h

/-- The weight of a corner at `u = t ^ (1 / 2)` is its signed monomial. -/
theorem cornerWeight_halfUnit (S : Finset ℕ) (i : ℕ) (cp : Bool) (q : Corner) :
    (cornerWeight halfUnit (decide (i ∈ S)) (decide (i + 1 ∈ S)) cp q : AddMonoidAlgebra ℤ ℚ) =
      signedMonomial ((if cp then 1 else -1) * q.maslov (S.image (Equiv.swap i (i + 1))) i)
        ((if cp then 1 else -1) * q.alexander (S.image (Equiv.swap i (i + 1))) i) := by
  obtain ⟨z, hz, h⟩ := exists_cornerWeight halfUnit S i cp q
  rw [h, halfUnit_zpow, signedMonomial, intCast_def, single_mul_single, zero_add, mul_one, hz,
    mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℚ) ≠ 0)]
  rfl

/-- **The generators of a positive crossing are its local states.** -/
theorem pairWeight_positiveCrossing {m k i : ℕ} (S : Finset ℕ) (hi : 1 ≤ i) (him : i + 1 ≤ m)
    {y : Finset ℕ} (hy : y ∈ (range (m + 1)).powersetCard k) (x : Finset ℕ) :
    pairWeight (positiveCrossing m k S i) y x =
      crossingStep halfUnit i (decide (i ∈ S)) (decide (i + 1 ∈ S)) true y x := by
  classical
  rw [← sum_corner_eq_crossingStep halfUnit hi]
  refine Eq.trans ?_ ((sum_crossingState hi him hy x fun q =>
    signedMonomial (q.maslov (S.image (Equiv.swap i (i + 1))) i)
      (q.alexander (S.image (Equiv.swap i (i + 1))) i)).trans (sum_congr rfl fun q _ => ?_))
  · rfl
  · rw [cornerWeight_halfUnit]
    simp

/-- **The generators of a negative crossing are its local states.** -/
theorem pairWeight_negativeCrossing {m k i : ℕ} (S : Finset ℕ) (hi : 1 ≤ i) (him : i + 1 ≤ m)
    {y : Finset ℕ} (hy : y ∈ (range (m + 1)).powersetCard k) (x : Finset ℕ) :
    pairWeight (negativeCrossing m k S i) y x =
      crossingStep halfUnit i (decide (i ∈ S)) (decide (i + 1 ∈ S)) false y x := by
  classical
  rw [← sum_corner_eq_crossingStep halfUnit hi]
  refine Eq.trans ?_ ((sum_crossingState hi him hy x fun q =>
    signedMonomial (-q.maslov (S.image (Equiv.swap i (i + 1))) i)
      (-q.alexander (S.image (Equiv.swap i (i + 1))) i)).trans (sum_congr rfl fun q _ => ?_))
  · rfl
  · rw [cornerWeight_halfUnit]
    simp

/-- **The generators of a maximum are its local states.** -/
theorem pairWeight_maximum {m k p : ℕ} (S : Finset ℕ) (leftUp : Bool) (hp : p ≤ m)
    {y : Finset ℕ} (hy : y ∈ (range (m + 1)).powersetCard k) {x : Finset ℕ}
    (hx : x ⊆ range (m + 2 + 1)) :
    pairWeight (maximum m k S (p + 1) leftUp) y x = maxStep p y x := by
  classical
  rw [maxStep_eq hp]
  by_cases h : IsAllowedBelowMax m (p + 1) x ∧ (x.erase (p + 1)).image (mergeInterval (p + 1)) = y
  · rw [if_pos h]
    have hcard : x.card = k + 1 := by
      have h₁ := h.1
      rw [IsAllowedBelowMax] at h₁
      have hinj := mergeInterval_injOn (c := p + 1) (y := x.erase (p + 1)) (by omega)
        (fun e => h₁.2.2 ⟨mem_of_mem_erase e.1, mem_of_mem_erase e.2⟩) (notMem_erase _ _)
      have h₂ := card_image_of_injOn hinj
      rw [h.2, (mem_powersetCard.1 hy).2, card_erase_of_mem h₁.2.1] at h₂
      have := card_pos.2 ⟨_, h₁.2.1⟩
      omega
    refine (sum_eq_single_of_mem (⟨⟨x, mem_powersetCard.2 ⟨hx, hcard⟩⟩, h.1⟩ :
      {y : IdemState (m + 2) (k + 1) // IsAllowedBelowMax m (p + 1) y.1}) (mem_univ _) ?_).trans ?_
    · intro g _ hg
      exact if_neg fun e => hg (Subtype.ext (Subtype.ext e.1))
    · rw [if_pos ⟨rfl, h.2⟩]
      exact signedMonomial_zero
  · rw [if_neg h]
    exact sum_eq_zero fun g _ => if_neg fun e : g.1.1 = x ∧ _ = y =>
      h ⟨e.1 ▸ g.2, e.1 ▸ e.2⟩

/-- A minimum is built on its preferred states. -/
theorem exists_minimum_eq_minimumOf (m k : ℕ) (S₂ : Finset ℕ) (c : ℕ) (S : Finset ℕ) :
    ∃ f, reducedMinimumOver m k S₂ c S = minimumOf m k S S₂ c f :=
  ⟨_, rfl⟩

/-- **The generators of a minimum are its local states.** -/
theorem pairWeight_minimum {m k p : ℕ} (S₂ S : Finset ℕ) (hp : p + 2 ≤ m) {y : Finset ℕ}
    (hy : y ∈ (range (m + 1)).powersetCard k) (x : Finset ℕ) :
    pairWeight (reducedMinimumOver m k S₂ (p + 1) S) y x = minStep p y x := by
  classical
  obtain ⟨f, hf⟩ := exists_minimum_eq_minimumOf m k S₂ (p + 1) S
  rw [hf, minStep_eq hp]
  by_cases h : IsPreferred m (p + 1) y ∧
      (y.erase (if p + 1 + 1 ∈ y then p + 1 + 1 else p + 1 - 1)).image
        (mergeInterval (p + 1)) = x
  · rw [if_pos h]
    refine (sum_eq_single_of_mem (⟨⟨y, hy⟩, h.1⟩ :
      {z : IdemState m k // IsPreferred m (p + 1) z.1}) (mem_univ _) ?_).trans ?_
    · intro g _ hg
      exact if_neg fun e => hg (Subtype.ext (Subtype.ext e.2))
    · rw [if_pos ⟨h.2, rfl⟩]
      exact signedMonomial_zero
  · rw [if_neg h]
    exact sum_eq_zero fun g _ => if_neg fun e : _ = x ∧ g.1.1 = y =>
      h ⟨e.2 ▸ g.2, e.2 ▸ e.1⟩

end BorderedKnot
