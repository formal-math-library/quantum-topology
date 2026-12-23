import Canon.Khovanov.ArcAlgebra.CircleTheory
import Canon.Khovanov.GradedFrobeniusAlgebra
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Tests for the algebra of a circle over the integers and its tensor powers

The four maps of `A` on the basis, the degrees of the basis and of the maps, the comparison with
the algebra over a field, and the graded groups of no circle, one circle, two circles and a
disjoint union.
-/

namespace FurtherTheory.CircleTheory.CircleTheorySanity

open scoped TensorProduct DualNumber

/-- The product, the counit and the comultiplication of `A` on `1` and `X`. -/
theorem structure_maps :
    ((ε : ℤ[ε]) * ε : gradedAlgebra.1.carrier) = 0 ∧
      gradedAlgebra.1.coalgebra.counit (1 : ℤ[ε]) = 0 ∧
      gradedAlgebra.1.coalgebra.counit (ε : ℤ[ε]) = 1 ∧
      gradedAlgebra.1.coalgebra.comul (1 : ℤ[ε]) =
        ((1 : ℤ[ε]) ⊗ₜ[ℤ] (ε : ℤ[ε]) + (ε : ℤ[ε]) ⊗ₜ[ℤ] (1 : ℤ[ε])) ∧
      gradedAlgebra.1.coalgebra.comul (ε : ℤ[ε]) = (ε : ℤ[ε]) ⊗ₜ[ℤ] (ε : ℤ[ε]) := by
  refine ⟨DualNumber.eps_mul_eps, ?_, ?_, ?_, ?_⟩
  · change KhovanovB.counit ℤ 1 = 0
    simp [KhovanovB.counit]
  · change KhovanovB.counit ℤ ε = 1
    simp [KhovanovB.counit]
  · change KhovanovB.comul ℤ 1 = _
    simp [KhovanovB.comul]
  · change KhovanovB.comul ℤ ε = _
    simp [KhovanovB.comul]

/-- The degree of a dual number in coordinates. -/
theorem mem_grade_iff (d : ℤ) (z : ℤ[ε]) :
    z ∈ gradedAlgebra.2.1 d ↔ (z.fst ≠ 0 → d = -1) ∧ (z.snd ≠ 0 → d = 1) := by
  refine (mem_span_vec_iff generatorDegree d z).trans ?_
  rw [Bool.forall_bool]
  change (z.fst ≠ 0 → generatorDegree false = d) ∧ (z.snd ≠ 0 → generatorDegree true = d) ↔ _
  simp [generatorDegree, eq_comm]

/-- `1` has degree `-1` and `X` degree `1`. -/
theorem degrees_of_basis :
    (1 : ℤ[ε]) ∈ gradedAlgebra.2.1 (-1) ∧ (ε : ℤ[ε]) ∈ gradedAlgebra.2.1 1 ∧
      (1 : ℤ[ε]) ∉ gradedAlgebra.2.1 1 ∧ (ε : ℤ[ε]) ∉ gradedAlgebra.2.1 (-1) := by
  simp [mem_grade_iff]

/-- Every other part is zero. -/
theorem grade_eq_bot {d : ℤ} (h : d ≠ 1) (h' : d ≠ -1) (z : ℤ[ε])
    (hz : z ∈ gradedAlgebra.2.1 d) : z = 0 := by
  obtain ⟨h₁, h₂⟩ := (mem_grade_iff d z).1 hz
  ext
  · simpa using not_not.1 (mt h₁ h')
  · simpa using not_not.1 (mt h₂ h)

/-- The product has degree `1` and the counit is zero outside degree `1`. -/
theorem degrees_of_maps :
    (∀ i j : ℤ, ∀ x y : ℤ[ε], x ∈ gradedAlgebra.2.1 i → y ∈ gradedAlgebra.2.1 j →
        x * y ∈ gradedAlgebra.2.1 (i + j + 1)) ∧
      ∀ (i : ℤ) (x : ℤ[ε]), x ∈ gradedAlgebra.2.1 i → i ≠ 1 → KhovanovB.counit ℤ x = 0 := by
  refine ⟨fun i j x y hx hy => ?_, fun i x hx hi => ?_⟩
  · rw [mem_grade_iff] at hx hy ⊢
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [TrivSqZeroExt.fst_mul] at h
      have := hx.1 (left_ne_zero_of_mul h)
      have := hy.1 (right_ne_zero_of_mul h)
      omega
    · rw [DualNumber.snd_mul] at h
      by_cases h₁ : x.fst * y.snd = 0
      · rw [h₁, zero_add] at h
        have := hx.2 (left_ne_zero_of_mul h)
        have := hy.1 (right_ne_zero_of_mul h)
        omega
      · have := hx.1 (left_ne_zero_of_mul h₁)
        have := hy.2 (right_ne_zero_of_mul h₁)
        omega
  · exact not_not.1 (mt ((mem_grade_iff i x).1 hx).2 hi)

/-- The comultiplication has degree `1`: it sends degree `i` to sums of tensors of homogeneous
elements whose degrees add up to `i + 1`. -/
theorem degree_of_comul (i : ℤ) (x : ℤ[ε]) (hx : x ∈ gradedAlgebra.2.1 i) :
    KhovanovB.comul ℤ x ∈ Submodule.span ℤ {t | ∃ (p q : ℤ) (a b : ℤ[ε]),
      a ∈ gradedAlgebra.2.1 p ∧ b ∈ gradedAlgebra.2.1 q ∧ p + q = i + 1 ∧ a ⊗ₜ[ℤ] b = t} := by
  obtain ⟨h₁, hX, -, -⟩ := degrees_of_basis
  refine Submodule.span_le (p := (Submodule.span ℤ _).comap (KhovanovB.comul ℤ)).2 ?_ hx
  rintro _ ⟨b, hb, rfl⟩
  cases b
  · change KhovanovB.comul ℤ 1 ∈ Submodule.span ℤ _
    rw [show i = -1 from hb.symm, show KhovanovB.comul ℤ 1 = _ from structure_maps.2.2.2.1]
    exact Submodule.add_mem _
      (Submodule.subset_span ⟨-1, 1, 1, ε, h₁, hX, by norm_num, rfl⟩)
      (Submodule.subset_span ⟨1, -1, ε, 1, hX, h₁, by norm_num, rfl⟩)
  · change KhovanovB.comul ℤ ε ∈ Submodule.span ℤ _
    rw [show i = 1 from hb.symm, show KhovanovB.comul ℤ ε = _ from structure_maps.2.2.2.2]
    exact Submodule.subset_span ⟨1, 1, ε, ε, hX, hX, by norm_num, rfl⟩

/-- Over a field the image of `A` is the graded algebra of link homology with the degrees negated:
a dual number over `ℤ` has degree `d` exactly when its image over `ℚ` has degree `-d` there. -/
theorem mem_grade_iff_gradedFrobeniusAlgebra (d : ℤ) (z : ℤ[ε]) :
    z ∈ gradedAlgebra.2.1 d ↔
      ((z.fst : ℚ) • (1 : ℚ[ε]) + (z.snd : ℚ) • (ε : ℚ[ε])) ∈
        (KhovanovB.gradedFrobeniusAlgebra ℚ).2.1 (-d) := by
  rw [mem_grade_iff]
  change _ ↔ _ ∈ KhovanovB.degreePiece ℚ 1 (-1) (-d)
  unfold KhovanovB.degreePiece
  split_ifs with h h'
  · obtain rfl : d = -1 := by omega
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨-, h₂⟩
      exact ⟨z.fst, by simp [not_not.1 (mt h₂ (by decide))]⟩
    · rintro ⟨a, ha⟩
      have := congrArg TrivSqZeroExt.snd ha
      simp at this
      exact ⟨fun _ => rfl, fun h => absurd (by exact_mod_cast this.symm) h⟩
  · obtain rfl : d = 1 := by omega
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨h₁, -⟩
      exact ⟨z.snd, by simp [not_not.1 (mt h₁ (by decide))]⟩
    · rintro ⟨a, ha⟩
      have := congrArg TrivSqZeroExt.fst ha
      simp at this
      exact ⟨fun h => absurd (by exact_mod_cast this.symm) h, fun _ => rfl⟩
  · rw [Submodule.mem_bot]
    constructor
    · rintro ⟨h₁, h₂⟩
      simp [not_not.1 (mt h₁ (show d ≠ -1 by omega)), not_not.1 (mt h₂ (show d ≠ 1 by omega))]
    · intro e
      have e₁ := congrArg TrivSqZeroExt.fst e
      have e₂ := congrArg TrivSqZeroExt.snd e
      simp at e₁ e₂
      exact ⟨fun hn => absurd (by exact_mod_cast e₁) hn,
        fun hn => absurd (by exact_mod_cast e₂) hn⟩

/-- No circle gives `ℤ`, all in degree zero. -/
theorem space_empty :
    Nonempty ((space Empty).carrier ≃ₗ[ℤ] ℤ) ∧ ∀ x, x ∈ (space Empty).part 0 :=
  ⟨⟨PiTensorProduct.isEmptyEquiv Empty⟩, fun x =>
    (mem_span_homogeneous_iff generatorDegree 0 x).2 fun ℓ _ => by simp⟩

/-- One circle gives `A` with its grading. -/
theorem space_unit :
    ∃ e : (space Unit).carrier ≃+ ℤ[ε], ∀ d x, x ∈ (space Unit).part d ↔
      e x ∈ gradedAlgebra.2.1 d := by
  let f : (⨂[ℤ] _ : Unit, ℤ[ε]) ≃ₗ[ℤ] ℤ[ε] := PiTensorProduct.subsingletonEquiv ()
  refine ⟨f.toAddEquiv, fun d (x : ⨂[ℤ] _ : Unit, ℤ[ε]) => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · change f x ∈ algebraPart d
    refine Submodule.span_le (p := (algebraPart d).comap f.toLinearMap).2 ?_ hx
    rintro _ ⟨p, z, hz, hp, rfl⟩
    rw [finsum_unique] at hp
    subst hp
    have h := hz ()
    change f (PiTensorProduct.tprod ℤ z) ∈ algebraPart _
    rw [show f (PiTensorProduct.tprod ℤ z) = z () from
      PiTensorProduct.subsingletonEquiv_apply_tprod _ _]
    exact h
  · change x ∈ powerPart Unit d
    refine Submodule.subset_span ⟨fun _ => d, fun _ => f x, fun _ => hx, finsum_unique _, ?_⟩
    refine f.injective ?_
    exact PiTensorProduct.subsingletonEquiv_apply_tprod _ _

/-- A tensor of homogeneous vectors has the sum of their degrees. -/
theorem tprod_mem_part {C : Type} [Finite C] (p : C → ℤ) (z : C → ℤ[ε])
    (hz : ∀ i, z i ∈ gradedAlgebra.2.1 (p i)) :
    PiTensorProduct.tprod ℤ z ∈ (space C).part (∑ᶠ i, p i) :=
  show _ ∈ powerPart C _ from Submodule.subset_span ⟨p, z, hz, rfl, rfl⟩

/-- On two circles `1 ⊗ 1`, `1 ⊗ X` and `X ⊗ X` have the degrees `-2`, `0` and `2`, and `1 ⊗ 1`
does not have degree `0`. -/
theorem space_two :
    let t : Bool → Bool → (⨂[ℤ] _ : Bool, ℤ[ε]) := fun a b =>
      PiTensorProduct.tprod ℤ fun i => LabelTensor.vec (if i then a else b)
    t false false ∈ (space Bool).part (-2) ∧ t false true ∈ (space Bool).part 0 ∧
      t true true ∈ (space Bool).part 2 ∧ t false false ∉ (space Bool).part 0 := by
  intro t
  have h1 : LabelTensor.vec false ∈ gradedAlgebra.2.1 (-1) := degrees_of_basis.1
  have hX : LabelTensor.vec true ∈ gradedAlgebra.2.1 1 := degrees_of_basis.2.1
  refine ⟨?_, ?_, ?_, fun h => ?_⟩
  · change _ ∈ powerPart Bool _
    exact Submodule.subset_span ⟨fun _ => -1, _, fun i => by cases i <;> exact h1,
      by simp [finsum_eq_sum_of_fintype], rfl⟩
  · change _ ∈ powerPart Bool _
    exact Submodule.subset_span ⟨fun i => if i then -1 else 1, _,
      fun i => by cases i; exacts [hX, h1], by simp [finsum_eq_sum_of_fintype], rfl⟩
  · change _ ∈ powerPart Bool _
    exact Submodule.subset_span ⟨fun _ => 1, _, fun i => by cases i <;> exact hX,
      by simp [finsum_eq_sum_of_fintype], rfl⟩
  · have := (mem_span_homogeneous_iff generatorDegree 0 (t false false)).1 h (fun _ => false)
      (by
        simp only [t, ite_self]
        change LabelTensor.evalAt (fun _ : Bool => false) (LabelTensor.pure fun _ => false) ≠ 0
        simp [LabelTensor.evalAt_pure])
    simp [generatorDegree] at this

/-- A disjoint union of collections adds the degrees. -/
theorem space_sum {C C' : Type} [Finite C] [Finite C'] {d d' : ℤ} {x : ⨂[ℤ] _ : C, ℤ[ε]}
    {y : ⨂[ℤ] _ : C', ℤ[ε]} (hx : x ∈ (space C).part d) (hy : y ∈ (space C').part d') :
    PiTensorProduct.tmulEquiv ℤ ℤ[ε] (x ⊗ₜ[ℤ] y) ∈ (space (C ⊕ C')).part (d + d') := by
  have key : ∀ (p : C → ℤ) (z : C → ℤ[ε]), (∀ i, z i ∈ gradedAlgebra.2.1 (p i)) →
      ∀ y' : ⨂[ℤ] _ : C', ℤ[ε], y' ∈ powerPart C' d' → PiTensorProduct.tmulEquiv ℤ ℤ[ε]
        (PiTensorProduct.tprod ℤ z ⊗ₜ[ℤ] y') ∈ powerPart (C ⊕ C') ((∑ᶠ i, p i) + d') := by
    intro p z hz y' hy'
    refine Submodule.span_le (p := (powerPart (C ⊕ C') ((∑ᶠ i, p i) + d')).comap
      ((PiTensorProduct.tmulEquiv ℤ ℤ[ε]).toLinearMap.comp
        (TensorProduct.mk ℤ _ _ (PiTensorProduct.tprod ℤ z)))).2 ?_ hy'
    rintro _ ⟨q, w, hw, hq, rfl⟩
    change PiTensorProduct.tmulEquiv ℤ ℤ[ε]
      (PiTensorProduct.tprod ℤ z ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ w) ∈
        powerPart (C ⊕ C') ((∑ᶠ i, p i) + d')
    refine Submodule.subset_span ⟨Sum.elim p q, Sum.elim z w, fun i => ?_, ?_,
      (PiTensorProduct.tmulEquiv_apply ℤ ℤ[ε] z w).symm⟩
    · cases i with
      | inl i => exact hz i
      | inr i => exact hw i
    · have := Fintype.ofFinite C
      have := Fintype.ofFinite C'
      simp [finsum_eq_sum_of_fintype, ← hq, Fintype.sum_sum_type]
  refine Submodule.span_le (p := (powerPart (C ⊕ C') (d + d')).comap
    ((PiTensorProduct.tmulEquiv ℤ ℤ[ε]).toLinearMap.comp
      ((TensorProduct.mk ℤ _ _).flip y))).2 ?_ hx
  rintro _ ⟨p, z, hz, hp, rfl⟩
  rw [← hp]
  exact key p z hz y hy

/-- The group of `k` circles is free of rank `2 ^ k`. -/
theorem finrank_space (C : Type) [Fintype C] :
    Module.finrank ℤ (space C).carrier = 2 ^ Fintype.card C := by
  classical
  refine (LinearEquiv.finrank_eq (labelEquiv C)).trans ?_
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_bool]

/-- The degrees of `k` circles lie between `-k` and `k` and differ from `k` by even numbers. -/
theorem eq_zero_of_part {C : Type} [Fintype C] {d : ℤ} (hd : ∀ i : ℕ, i ≤ Fintype.card C →
      d ≠ (Fintype.card C : ℤ) - 2 * i) (x : ⨂[ℤ] _ : C, ℤ[ε]) (hx : x ∈ (space C).part d) :
    x = 0 := by
  classical
  refine (labelEquiv C).injective (funext fun ℓ => ?_)
  rw [map_zero]
  by_contra h
  refine hd (Finset.univ.filter fun i => ℓ i = false).card (Finset.card_le_univ _)
    (((mem_span_homogeneous_iff generatorDegree d x).1 hx ℓ h).symm.trans ?_)
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Fintype.card_eq_sum_ones, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by cases ℓ i <;> simp [generatorDegree]

end FurtherTheory.CircleTheory.CircleTheorySanity
