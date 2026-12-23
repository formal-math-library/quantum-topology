/-
The contact planes along a curve in a symplectisation.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.SmoothSections

/-!
# The contact planes along a curve

## Main results

* `FarFloer.Taubes.isLineField_contactPart`: the contact planes along a curve in a symplectisation
  are a field of complex lines.
-/

universe u

open EmbeddedContact Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}

theorem contactPart_apply (z : v.Domain) (w : ℝ × Space) : contactPart α v z w =
    (0, w.2 - contactCovector α (v.map z).2 w.2 • reebVector α (v.map z).2) :=
  rfl

theorem contactPart_of_eq_zero {z : v.Domain} {w : Space}
    (hw : contactCovector α (v.map z).2 w = 0) : contactPart α v z (0, w) = (0, w) := by
  rw [contactPart_apply, hw, zero_smul, sub_zero]

theorem finrank_ker_contactCovector (hα : IsContactForm o α) (x : M) :
    Module.finrank ℝ (contactCovector α x).ker = 2 := by
  have h1 := (contactCovector α x).toLinearMap.finrank_range_add_finrank_ker
  have h2 : (contactCovector α x).range = ⊤ := LinearMap.range_eq_top.2 fun r =>
    ⟨r • reebVector α x, by
      refine (map_smul (contactCovector α x) r _).trans ?_
      rw [(contactCovector_apply x _).trans (isReebVector_reebVector hα x).1, smul_eq_mul, mul_one]⟩
  have h3 : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  have h4 : Module.finrank ℝ (contactCovector α x).range = 1 := by
    rw [h2, finrank_top, Module.finrank_self]
  have h5 := h1.trans h3
  rw [h4] at h5
  omega

/-- **The contact planes along a curve are a field of complex lines.** -/
theorem isLineField_contactPart (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) :
    IsLineField α J v (contactPart α v) where
  isSmoothAlong {η U} hU _ hη := by
    refine ⟨contMDiffOn_const, fun z hz => ?_⟩
    have h := hη.2.contMDiffAt (hU.mem_nhds hz)
    have h1 := Manifold.contMDiffAt_add_along h (Manifold.contMDiffAt_smul_along
      ((hη.contMDiffOn_contactCovector hα.1 hU).contMDiffAt (hU.mem_nhds hz)).neg
      ((isStableStructure_of_isContactForm hα hJ).contMDiff.contMDiffAt.comp z
        (Bundle.contMDiffAt_totalSpace.1 h).1))
    refine (h1.congr_of_eventuallyEq (.of_forall fun z => ?_)).contMDiffWithinAt
    have h2 (a : ℝ) (w R : Space) : w - a • R = w + -a • R := by rw [neg_smul, sub_eq_add_neg]
    exact congrArg (Bundle.TotalSpace.mk (v.map z).2) (h2 _ _ _)
  apply_apply {z} _ w := by
    have h := (isComplexPlane hα hJ (v.map z).2).apply_reeb
    refine Prod.ext rfl ?_
    simp only [contactPart_apply, map_sub, map_smul, h, smul_eq_mul, mul_one, sub_self, zero_smul,
      sub_zero]
  apply_complexStructure {z} _ w := by
    have h := isComplexPlane hα hJ (v.map z).2
    let L : Space →L[ℝ] Space := J (v.map z).2
    have hR : L (reebVector α (v.map z).2) = 0 :=
      (isStableStructure_of_isContactForm hα hJ).complex_field (v.map z).2
    have hL (w : Space) : contactCovector α (v.map z).2 (L w) = 0 := h.apply_structure w
    refine Prod.ext ?_ ?_
    · change 0 = -contactCovector α (v.map z).2 (contactPart α v z w).2
      rw [contactPart_apply, map_sub, map_smul, h.apply_reeb, smul_eq_mul, mul_one, sub_self,
        neg_zero]
    · change w.1 • reebVector α (v.map z).2 + L w.2 - contactCovector α (v.map z).2
        (w.1 • reebVector α (v.map z).2 + L w.2) • reebVector α (v.map z).2 =
          (0 : ℝ) • reebVector α (v.map z).2 + L (contactPart α v z w).2
      rw [contactPart_apply, map_add, map_smul, hL, h.apply_reeb, map_sub, map_smul, hR]
      simp
  finrank_range {z} _ := by
    have h1 : (contactPart α v z).range =
        (contactCovector α (v.map z).2).ker.map (LinearMap.inr ℝ ℝ Space) := by
      have h := (isComplexPlane hα hJ (v.map z).2).apply_reeb
      ext w
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨(contactPart α v z w).2, ?_, rfl⟩
        change contactCovector α (v.map z).2 (contactPart α v z w).2 = 0
        rw [contactPart_apply, map_sub, map_smul, h, smul_eq_mul, mul_one, sub_self]
      · rintro ⟨w, hw, rfl⟩
        refine ⟨(0, w), ?_⟩
        change contactCovector α (v.map z).2 w = 0 at hw
        change contactPart α v z (0, w) = (0, w)
        rw [contactPart_apply, hw, zero_smul, sub_zero]
    rw [h1]
    exact (Submodule.equivMapOfInjective _ LinearMap.inr_injective _).symm.finrank_eq.trans
      (finrank_ker_contactCovector hα _)

end FarFloer.Taubes
