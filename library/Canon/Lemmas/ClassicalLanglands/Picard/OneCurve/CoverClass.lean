import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Cover
import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.PointClass
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.ChartSectionBaseChange

/-!
# A twist by a bundle on the curve with a chart section

The bundles of the points are pulled back from the ground field, so translating by points is
twisting by the pullback of a bundle of degree zero on the curve.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.exists_tensor_isChartSection`: a bundle over a
  field has a chart section after a twist to degree the genus by points.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k} {K : Type u} [Field K]
  [Algebra k K]

namespace Bundle

variable (K) in
/-- The ideal bundle of a point is the bundle of the point seen as a point of the second chart. -/
theorem exists_iso_ofSection (e : C.A →ₐ[k] k) :
    Nonempty (Iso (point C K e) (ofSection C (((Algebra.ofId k K).comp e).comp C.i₁))) := by
  have he : C.evalOverlap ((Algebra.ofId k K).comp e) = C.evalAt (K := K) e :=
    Algebra.TensorProduct.ext' fun r a ↦ by simp [evalOverlap, evalAt]
  have h₀ := (pointTable_ideal₀ C K e).trans
    ((C.sectionIdeal₀_comp ((Algebra.ofId k K).comp e)).trans (by rw [he]; rfl)).symm
  have h₁ := (pointTable_ideal₁ C K e).trans
    ((C.sectionIdeal₁_comp ((Algebra.ofId k K).comp e)).trans (by rw [he]; rfl)).symm
  have h := (pointTable_ideal C K e).trans
    ((C.sectionIdeal_comp ((Algebra.ofId k K).comp e)).trans (by rw [he]; rfl)).symm
  exact ⟨⟨LinearEquiv.ofEq _ _ h₀, LinearEquiv.ofEq _ _ h₁, LinearEquiv.ofEq _ _ h,
    fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

end Bundle

namespace BundleClass

variable (K) in
/-- The class of a point over `K` is pulled back from the ground field. -/
theorem baseChange_point (e : C.A →ₐ[k] k) :
    baseChange K (mk (Bundle.point C k e)) = mk (Bundle.point C K e) := by
  obtain ⟨i⟩ := Bundle.exists_iso_ofSection k e
  obtain ⟨j⟩ := Bundle.exists_iso_ofSection K e
  obtain ⟨g, h₀, h₁, h⟩ :=
    C.exists_ofSection_baseChange_iso (((Algebra.ofId k k).comp e).comp C.i₁) K
  have hmap : C.sectionMap (((Algebra.ofId k k).comp e).comp C.i₁) K =
      ((Algebra.ofId k K).comp e).comp C.i₁ := AlgHom.ext fun a ↦ rfl
  rw [baseChange_mk, mk_eq_mk_iff]
  exact ⟨(i.baseChange K).trans ((g.toIso h₀ h₁ h).trans (hmap ▸ j.symm))⟩

/-- The class of a translate by points. -/
theorem mk_addPoints (L : C.Bundle K) (E : List (C.A →ₐ[k] k)) :
    mk (L.addPoints E) =
      mk L * baseChange K ((E.map fun e ↦ mk (Bundle.point C k e)).prod)⁻¹ := by
  induction E generalizing L with
  | nil => simp [Bundle.addPoints]
  | cons e E ih =>
    rw [Bundle.addPoints, ih, Bundle.addPoint, mk_tensor, mk_dual, ← baseChange_point K e,
      List.map_cons, List.prod_cons, mul_inv, map_mul, map_inv, map_inv, mul_assoc]

/-- The class of a translate by minus points. -/
theorem mk_removePoints (L : C.Bundle K) (E : List (C.A →ₐ[k] k)) :
    mk (L.removePoints E) =
      mk L * baseChange K ((E.map fun e ↦ mk (Bundle.point C k e)).prod) := by
  induction E generalizing L with
  | nil => simp [Bundle.removePoints]
  | cons e E ih =>
    rw [Bundle.removePoints, ih, Bundle.removePoint, mk_tensor, ← baseChange_point K e,
      List.map_cons, List.prod_cons, map_mul, mul_assoc]

end BundleClass

namespace Bundle

/-- Over a field a bundle of degree `d` has a chart section after twisting by the pullback of a
bundle of degree `g - d` on the curve, given by points. -/
theorem exists_tensor_isChartSection {L : C.Bundle K} (d : ℤ)
    (he : L.euler = (trivial C K).euler + d) :
    ∃ E E' : List (C.A →ₐ[k] k), (E.length : ℤ) - E'.length = d - (trivial C k).h1 ∧
      ∃ (c : (L.tensor ((((trivial C k).addPoints E).removePoints E').dual.baseChange K)).M₀ ×
          (L.tensor ((((trivial C k).addPoints E).removePoints E').dual.baseChange K)).M₁)
        (b : ULift.{u} (Fin (trivial C k).h1) → C.A),
        (L.tensor ((((trivial C k).addPoints E).removePoints E').dual.baseChange K)).IsChartSection
          c b := by
  have := C.infinite_point
  have hg := h1_trivial C K
  set g := (trivial C k).h1
  let A : List (C.A →ₐ[k] k) := List.replicate ((g : ℤ) - d).toNat (Classical.arbitrary _)
  let B : List (C.A →ₐ[k] k) := List.replicate (d - g).toNat (Classical.arbitrary _)
  have hA : A.length = ((g : ℤ) - d).toNat := List.length_replicate
  have hB : B.length = (d - (g : ℤ)).toNat := List.length_replicate
  let L₀ := (L.addPoints A).removePoints B
  have h₀ := exists_translate_isChartSection (L := L₀) (by
    rw [euler_removePoints, euler_addPoints, he, hA, hB, hg]
    omega)
  rw [hg] at h₀
  obtain ⟨E, E', hlen, c, b, hc⟩ := h₀
  refine ⟨B ++ E', A ++ E, by simp only [List.length_append, hA, hB]; omega, ?_⟩
  have hξ : BundleClass.mk
        (L.tensor ((((trivial C k).addPoints (B ++ E')).removePoints (A ++ E)).dual.baseChange K)) =
      BundleClass.mk ((L₀.addPoints E).removePoints E') := by
    rw [BundleClass.mk_tensor, ← BundleClass.baseChange_mk, BundleClass.mk_dual,
      BundleClass.mk_removePoints, BundleClass.mk_removePoints, BundleClass.mk_addPoints,
      BundleClass.mk_addPoints, BundleClass.mk_removePoints, BundleClass.mk_addPoints,
      BundleClass.mk_trivial, one_mul]
    simp only [List.map_append, List.prod_append, map_inv, map_mul, mul_inv, inv_inv,
      BundleClass.baseChange_baseChange]
    ac_rfl
  obtain ⟨e⟩ := BundleClass.mk_eq_mk_iff.1 hξ
  exact ⟨_, b, hc.map e.symm⟩

end Bundle

end ClassicalLanglands.Picard.TwoChartCurve
