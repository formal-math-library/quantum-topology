import Canon.Lemmas.Topology.TwoPointFibres
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting the points of the fibres of some maps

The maps that serve as examples of covering maps with two points in every fibre, and of maps
that fail to be such, with the number of points of their fibres.

## Main results

* `natCard_preimage_fst_singleton`: the fibres of the projection of `B × F` onto `B` have as many
  points as `F`.
* `Homeomorph.isCoveringMap_coe`, `natCard_preimage_singleton_of_bijective`: a homeomorphism is a
  covering map with one point in every fibre.
* `natCard_preimage_sq_sq`, `Complex.natCard_preimage_sq`, `Real.preimage_sq_neg_one`: the fibres
  of the squaring map of the non-zero elements of a field.
* `Complex.surjective_sq`, `Complex.not_isCoveringMap_sq`: the squaring map of the complex plane is
  onto and is not a covering map.
* `Circle.natCard_preimage_exp`: the fibres of `Circle.exp` are infinite.
* `not_isOpenMap_fst_bot`: for the discrete topology on `ℝ × Bool`, the first projection is not an
  open map.
* `IsCoveringMap.exists_homeomorph_of_ncard_preimage_eq_two`: on a covering map with two points in
  every fibre, the map that exchanges the two points of every fibre is a homeomorphism.
-/

open Set Topology

/-- The fibres of the first projection of `B × F` have as many points as `F`. -/
theorem natCard_preimage_fst_singleton (B F : Type*) (b : B) :
    Nat.card ((Prod.fst : B × F → B) ⁻¹' {b}) = Nat.card F :=
  Nat.card_congr
    { toFun := fun x => x.1.2
      invFun := fun f => ⟨(b, f), rfl⟩
      left_inv := fun ⟨⟨b', f⟩, h⟩ => by
        obtain rfl : b' = b := h
        rfl
      right_inv := fun _ => rfl }

section Homeomorph

variable {E B : Type*}

/-- A homeomorphism is a covering map. -/
theorem Homeomorph.isCoveringMap_coe [TopologicalSpace E] [TopologicalSpace B] (e : E ≃ₜ B) :
    IsCoveringMap e :=
  isCoveringMap_id.comp_homeomorph e

/-- The fibres of a bijection have one point. -/
theorem natCard_preimage_singleton_of_bijective {p : E → B} (hp : Function.Bijective p) (b : B) :
    Nat.card (p ⁻¹' {b}) = 1 := by
  obtain ⟨x, rfl⟩ := hp.2 b
  have : p ⁻¹' {p x} = {x} := by
    ext y
    exact ⟨fun h => hp.1 h, fun h => congrArg p h⟩
  rw [this, Nat.card_coe_set_eq, ncard_singleton]

end Homeomorph

section Squaring

variable {K : Type*} [Field K]

/-- Over a field in which `2 ≠ 0`, the square of a non-zero element has exactly two square
roots. -/
theorem natCard_preimage_sq_sq (h2 : (2 : K) ≠ 0) (x : {x : K // x ≠ 0}) :
    Nat.card ((fun z : {z : K // z ≠ 0} => (⟨z ^ 2, pow_ne_zero 2 z.2⟩ : {z : K // z ≠ 0})) ⁻¹'
      {⟨(x : K) ^ 2, pow_ne_zero 2 x.2⟩}) = 2 := by
  have hx : (⟨-x, neg_ne_zero.2 x.2⟩ : {z : K // z ≠ 0}) ≠ x := by
    intro h
    have h' : -(x : K) = x := congrArg Subtype.val h
    have : (2 : K) * x = 0 := by linear_combination -h'
    rcases mul_eq_zero.1 this with h | h
    exacts [h2 h, x.2 h]
  have : (fun z : {z : K // z ≠ 0} => (⟨z ^ 2, pow_ne_zero 2 z.2⟩ : {z : K // z ≠ 0})) ⁻¹'
      {⟨(x : K) ^ 2, pow_ne_zero 2 x.2⟩} = {⟨-x, neg_ne_zero.2 x.2⟩, x} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq, mem_insert_iff]
    rw [sq_eq_sq_iff_eq_or_eq_neg, or_comm]
    constructor
    · rintro (h | h)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · rintro (h | h)
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
  rw [this, Nat.card_coe_set_eq, ncard_pair hx]

/-- Every non-zero complex number has exactly two square roots. -/
theorem Complex.natCard_preimage_sq (w : {z : ℂ // z ≠ 0}) :
    Nat.card ((fun z : {z : ℂ // z ≠ 0} => (⟨z ^ 2, pow_ne_zero 2 z.2⟩ : {z : ℂ // z ≠ 0})) ⁻¹'
      {w}) = 2 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (w : ℂ) two_pos
  have hs0 : s ≠ 0 := fun h => w.2 (by rw [← hs, h, zero_pow two_ne_zero])
  have hw : w = ⟨((⟨s, hs0⟩ : {z : ℂ // z ≠ 0}) : ℂ) ^ 2, pow_ne_zero 2 hs0⟩ := Subtype.ext hs.symm
  rw [hw]
  exact natCard_preimage_sq_sq two_ne_zero ⟨s, hs0⟩

/-- No non-zero real number has square `-1`. -/
theorem Real.preimage_sq_neg_one :
    (fun z : {z : ℝ // z ≠ 0} => (⟨z ^ 2, pow_ne_zero 2 z.2⟩ : {z : ℝ // z ≠ 0})) ⁻¹'
      {⟨-1, by norm_num⟩} = ∅ := by
  ext z
  simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq, mem_empty_iff_false, iff_false]
  intro h
  nlinarith [sq_nonneg (z : ℝ)]

/-- The squaring map of the complex plane is onto. -/
theorem Complex.surjective_sq : Function.Surjective (fun z : ℂ => z ^ 2) := fun w =>
  IsAlgClosed.exists_pow_nat_eq w two_pos

/-- The squaring map of the complex plane is not a covering map: it is not injective near `0`. -/
theorem Complex.not_isCoveringMap_sq : ¬IsCoveringMap (fun z : ℂ => z ^ 2) := by
  intro h
  obtain ⟨e, he, hfe⟩ := h.isLocalHomeomorph 0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_source 0 he
  have hmem : ∀ s : ℝ, |s| < ε → (s : ℂ) ∈ e.source := fun s hs =>
    hball (by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs])
  have h1 := hmem (ε / 2) (by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε)
  have h2 := hmem (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε)
  have heq : e ((ε / 2 : ℝ) : ℂ) = e ((-(ε / 2) : ℝ) : ℂ) := by
    rw [← hfe]
    simp
  have h3 : (ε / 2 : ℝ) = -(ε / 2) := Complex.ofReal_injective (e.injOn h1 h2 heq)
  linarith

end Squaring

/-- The fibres of `Circle.exp` are infinite, so their `Nat.card` is zero. -/
theorem Circle.natCard_preimage_exp (z : Circle) : Nat.card (Circle.exp ⁻¹' {z}) = 0 := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have hinf : (Circle.exp ⁻¹' {Circle.exp t}).Infinite := by
    refine infinite_of_injective_forall_mem (f := fun n : ℤ => t + n * (2 * Real.pi)) ?_ ?_
    · intro m n h
      have h' : (m : ℝ) * (2 * Real.pi) = n * (2 * Real.pi) := add_left_cancel h
      exact_mod_cast mul_right_cancel₀ (by positivity) h'
    · intro n
      exact Circle.exp_eq_exp.2 ⟨n, rfl⟩
  have := infinite_coe_iff.2 hinf
  exact Nat.card_eq_zero_of_infinite

/-- For the discrete topology on `ℝ × Bool`, the first projection to the real line is not an open
map: the image of a point is not open. -/
theorem not_isOpenMap_fst_bot :
    ¬@IsOpenMap (ℝ × Bool) ℝ ⊥ _ (Prod.fst : ℝ × Bool → ℝ) := by
  intro h
  have h0 : IsOpen[⊥] ({((0 : ℝ), false)} : Set (ℝ × Bool)) :=
    @isOpen_discrete _ ⊥ (@DiscreteTopology.mk _ ⊥ rfl) _
  have h1 := h _ h0
  rw [image_singleton] at h1
  exact not_isOpen_singleton (0 : ℝ) h1

/-- On a covering map with two points in every fibre, the map that exchanges the two points of
every fibre is a homeomorphism of the total space over the base, without fixed points and of
order two. -/
theorem IsCoveringMap.exists_homeomorph_of_ncard_preimage_eq_two {E B : Type*}
    [TopologicalSpace E] [TopologicalSpace B] {p : E → B} (hp : IsCoveringMap p)
    (h2 : ∀ b, (p ⁻¹' {b}).ncard = 2) :
    ∃ τ : E ≃ₜ E, (∀ x, p (τ x) = p x) ∧ (∀ x, τ x ≠ x) ∧ ∀ x, τ (τ x) = x := by
  choose τ hτ using fun x => (Set.existsUnique_ne_of_ncard_preimage_eq_two h2 x).exists
  have hinv : ∀ x, τ (τ x) = x := fun x =>
    Set.eq_of_ne_of_ncard_preimage_eq_two h2 (hτ (τ x)).1 (hτ (τ x)).2 (hτ x).1.symm
      (hτ x).2.symm
  have hc : Continuous τ :=
    hp.continuous_of_ne_of_comp_eq h2 (fun y => (hτ y).1) fun y => (hτ y).2
  exact ⟨⟨⟨τ, τ, hinv, hinv⟩, hc, hc⟩, fun x => (hτ x).2, fun x => (hτ x).1, hinv⟩
