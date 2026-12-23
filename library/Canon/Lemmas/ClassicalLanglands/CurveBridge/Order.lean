/-
Orders of rational functions and rational sections at the closed points of a curve.
-/
import Canon.ClassicalLanglands.Curve.RationalSection
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Canon.Lemmas.ClassicalLanglands.CurveField.Place
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.KrullDimension.PID

/-!
# Orders at closed points

On a smooth projective connected curve over an algebraically closed field the order of vanishing
at a closed point is the order at its place, closed points have residue degree one, and the degree
of a rational section is a sum over the places.

## Main results

* `ClassicalLanglands.CurveBridge.ord_toPlace`, `ClassicalLanglands.CurveBridge.residueDegree_eq_one`,
  `ClassicalLanglands.CurveBridge.sectionDegree_eq_finsum_place`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Order AlgebraicSet IsDedekindDomain WithZero

noncomputable section

namespace CurveField

variable {K : Type*} [Field K]

/-- Two surjective valuations to the integers with the same ring are equal. -/
theorem valuation_eq_of_le_one_iff {v w : Valuation K (WithZero (Multiplicative ℤ))}
    (hv : ∃ π, v π = exp (-1)) (hw : ∃ π, w π = exp (-1))
    (h : ∀ z, v z ≤ 1 ↔ w z ≤ 1) : v = w := by
  obtain ⟨π, hπ⟩ := hv
  obtain ⟨π', hπ'⟩ := hw
  have h1 : ∀ z, z ≠ 0 → (v z = 1 ↔ w z = 1) := fun z hz ↦ by
    have := h z
    have hinv := h z⁻¹
    rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hz)),
      inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hz))] at hinv
    constructor <;> intro e <;> refine le_antisymm ?_ ?_
    exacts [this.1 e.le, hinv.1 e.ge, this.2 e.le, hinv.2 e.ge]
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  have hlog : ∀ z, z ≠ 0 → log (w z) = -log (w π) * log (v z) := fun z hz ↦ by
    have hz' : z * π ^ log (v z) ≠ 0 := mul_ne_zero hz (zpow_ne_zero _ hπ0)
    have e : v (z * π ^ log (v z)) = 1 := by
      rw [map_mul, map_zpow₀, hπ, ← exp_zsmul]
      nth_rw 1 [← exp_log ((Valuation.ne_zero_iff v).2 hz)]
      rw [← exp_add, ← exp_zero]
      simp
    have := congrArg log ((h1 _ hz').1 e)
    rw [map_mul, map_zpow₀, log_mul ((Valuation.ne_zero_iff w).2 hz)
      (zpow_ne_zero _ ((Valuation.ne_zero_iff w).2 hπ0)), log_zpow, log_one, smul_eq_mul] at this
    linarith [mul_comm (log (v z)) (log (w π))]
  have hπ'0 : π' ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ'
    exact exp_ne_zero hπ'.symm
  have ha : log (w π) = -1 := by
    have := hlog π' hπ'0
    rw [hπ', log_exp] at this
    have hle : log (w π) ≤ 0 := by
      rw [← log_one]
      refine (log_le_log ((Valuation.ne_zero_iff w).2 hπ0) one_ne_zero).2 ((h π).1 ?_)
      rw [hπ, ← exp_zero]
      exact exp_le_exp.2 (by omega)
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (a := -log (w π)) (-log (v π'))
      (by linarith)) with h2 | h2 <;> omega
  ext z
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  rw [← exp_log ((Valuation.ne_zero_iff v).2 hz), ← exp_log ((Valuation.ne_zero_iff w).2 hz),
    hlog z hz, ha]
  simp

end CurveField

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [AlgebraicGeometry.IsIntegral X] [IsSmoothProjectiveCurve f]

include f in
/-- A closed point has codimension one. -/
theorem coheight_eq_one (y : closedPoints X) : coheight (y : X) = 1 := by
  have := isDiscreteValuationRing_stalk f y.2
  have h := ringKrullDim_stalk_eq_coheight (y : X)
  rw [IsPrincipalIdealRing.ringKrullDim_eq_one _
    (IsDiscreteValuationRing.not_isField _)] at h
  exact_mod_cast h.symm

/-- The generic point does not contribute to divisors. -/
theorem ord_genericPoint [IsLocallyNoetherian X] (z : X.functionField) :
    Scheme.ord z (genericPoint X) = 0 :=
  Scheme.ord_eq_zero_of_coheight_neq_one (by
    have h := ringKrullDim_stalk_eq_coheight (genericPoint X)
    have : IsField (X.presheaf.stalk (genericPoint X)) :=
      Field.toIsField X.functionField
    rw [ringKrullDim_eq_zero_of_isField this] at h
    intro he
    rw [he] at h
    exact zero_ne_one (α := WithBot ℕ∞) h) _

/-- The order at a closed point is the order at its place. -/
theorem ord_toPlace [IsLocallyNoetherian X] (y : closedPoints X) (z : X.functionField) :
    Scheme.ord z (y : X) =
      (letI := functionFieldAlgebra f; CurveField.ord (toPlace f y) z) := by
  let _ := functionFieldAlgebra f
  have := isDiscreteValuationRing_stalk f y.2
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hv : (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk (y : X))).valuation
      X.functionField = CurveField.valuation (toPlace f y) := by
    refine CurveField.valuation_eq_of_le_one_iff (HeightOneSpectrum.valuation_exists_uniformizer _ _)
      (HeightOneSpectrum.valuation_exists_uniformizer _ _) fun w ↦ ?_
    rw [CurveField.valuation_le_one_iff, mem_toPlace_ring_iff]
    refine ⟨fun h ↦ IsDiscreteValuationRing.exists_lift_of_le_one h, ?_⟩
    rintro ⟨a, rfl⟩
    exact HeightOneSpectrum.valuation_le_one _ a
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one (coheight_eq_one f y)]
  change Multiplicative.toAdd
    ((Ring.ordFrac (X.presheaf.stalk (y : X)) z).unzeroD 1) = _
  rw [Ring.ordFrac_eq_valuation_inv, hv, CurveField.ord]
  have h0 := (Valuation.ne_zero_iff (CurveField.valuation (toPlace f y))).2 hz
  rw [← exp_log h0, ← exp_neg, log_exp]
  rfl

omit [AlgebraicGeometry.IsIntegral X] in
/-- A closed point is rational. -/
theorem residueDegree_eq_one (y : closedPoints X) : f.residueDegree (y : X) = 1 := by
  have h : (Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).Γevaluation (f y) ≫
      f.residueFieldMap (y : X) = (residueFieldIsoBase f (y : X) y.2).inv := by
    apply Spec.map_injective
    refine Eq.trans ?_ (SpecMap_residueFieldIsoBase_inv f (y : X) y.2).symm
    rw [Spec.map_comp, Spec.map_comp, Category.assoc,
      ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    congr 1
    rw [Scheme.fromSpecResidueField]
    conv_rhs => rw [← Category.comp_id (Spec.map _ ≫ _), ← toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.assoc, Scheme.fromSpecStalk_toSpecΓ_assoc]
    rw [← Spec.map_comp_assoc]
    rfl
  have hsurj : Function.Surjective (f.residueFieldMap (y : X)) := fun b ↦ by
    obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso
      (residueFieldIsoBase f (y : X) y.2).inv).2 b
    rw [← h] at ha
    exact ⟨(Spec (.of k)).Γevaluation (f y) ((Scheme.ΓSpecIso (.of k)).inv a), ha⟩
  let := (f.residueFieldMap (y : X)).hom.toAlgebra
  exact (LinearEquiv.ofBijective (Algebra.linearMap _ _)
    ⟨(f.residueFieldMap (y : X)).hom.injective, hsurj⟩).finrank_eq.symm.trans
      (Module.finrank_self _)

/-- The degree of a rational section as a sum over the places. -/
theorem sectionDegree_eq_finsum_place [IsLocallyNoetherian X] (L : X.Modules) {U : X.Opens}
    (s : Γ(L, U)) :
    letI := functionFieldAlgebra f
    L.sectionDegree f s =
      ∑ᶠ P : Place k X.functionField, L.orderAt s ((placeEquiv f).symm P : X) := by
  let _ := functionFieldAlgebra f
  rw [← finsum_comp_equiv (placeEquiv f)]
  simp only [Equiv.symm_apply_apply]
  have h0 : ∀ x ∉ closedPoints X, L.orderAt s x = 0 := fun x hx ↦ by
    obtain rfl := (eq_genericPoint_or_isClosed f x).resolve_right hx
    rw [Scheme.Modules.orderAt]
    split_ifs with hn
    · obtain ⟨V, t, -, -, W, hU, hV, _, a, -, -, hord⟩ := hn.choose_spec
      rw [← hord, ord_genericPoint]
    · rfl
  rw [Scheme.Modules.sectionDegree,
    finsum_set_coe_eq_finsum_mem (f := fun x ↦ L.orderAt s x) (closedPoints X), finsum_mem_def]
  refine finsum_congr fun x ↦ ?_
  by_cases hx : x ∈ closedPoints X
  · rw [Set.indicator_of_mem hx, residueDegree_eq_one f ⟨x, hx⟩, Nat.cast_one, mul_one]
  · rw [Set.indicator_of_notMem hx, h0 x hx, zero_mul]

end ClassicalLanglands.CurveBridge
