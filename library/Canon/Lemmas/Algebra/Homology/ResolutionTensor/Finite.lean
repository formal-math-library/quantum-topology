/-
Finiteness of tensor products of resolutions.
-/
import Canon.Lemmas.Algebra.Homology.ProjectiveDimensionDevissage
import Canon.Lemmas.Algebra.Homology.ResolutionTensor
import Mathlib.RingTheory.Flat.Stability

/-!
# Finiteness of tensor products of resolutions

Over a Noetherian ring a finitely generated module of projective dimension at most `d` has a
resolution by finitely generated flat modules in the degrees `[-d, 0]`.  So for any flat
resolution, a Noetherian algebra and a finitely generated module over the algebra, the base
change tensored with that module has finitely generated cohomology, in those degrees only.

## Main results

* `CochainComplex.exists_finite_flat_resolution`
* `CochainComplex.finite_homology_map_of_resolution`
-/

universe u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace CochainComplex

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- A finitely generated module of projective dimension at most `d` over a Noetherian ring has a
resolution by finitely generated flat modules in the degrees `[-d, 0]`. -/
theorem exists_finite_flat_resolution (d : ℕ) (M : ModuleCat.{u} A) [Module.Finite A M]
    [HasProjectiveDimensionLE M d] :
    ∃ (P : CochainComplex (ModuleCat.{u} A) ℤ)
      (π : P ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M), QuasiIso π ∧
      P.IsStrictlyGE (-d) ∧ P.IsStrictlyLE 0 ∧
      ∀ i, Module.Flat A (P.X i) ∧ Module.Finite A (P.X i) := by
  let single := HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0
  have hsingle (M : ModuleCat.{u} A) (hflat : Module.Flat A M) (hfin : Module.Finite A M) (i : ℤ) :
      Module.Flat A ((single.obj M).X i) ∧ Module.Finite A ((single.obj M).X i) := by
    by_cases hi : i = 0
    · subst hi
      let e := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).toLinearEquiv
      exact ⟨Module.Flat.of_linearEquiv e, Module.Finite.equiv e.symm⟩
    · have := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi)
      exact ⟨inferInstance, inferInstance⟩
  refine induction_projectiveDimension (fun d M =>
    ∃ (P : CochainComplex (ModuleCat.{u} A) ℤ) (π : P ⟶ single.obj M), QuasiIso π ∧
      P.IsStrictlyGE (-d) ∧ P.IsStrictlyLE 0 ∧
      ∀ i, Module.Flat A (P.X i) ∧ Module.Finite A (P.X i)) ?_ ?_ d M
  · intro M hfin hM
    have : Module.Projective A M := (IsProjective.iff_projective M).2 hM
    refine ⟨single.obj M, 𝟙 _, inferInstance, ?_, ?_, hsingle M inferInstance hfin⟩
    · exact (isStrictlyGE_iff _ _).2 fun i hi =>
        HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
    · exact (isStrictlyLE_iff _ _).2 fun i hi =>
        HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
  · rintro d S hS hfin hP ⟨P, π, hπ, hge, hle, hterms⟩
    have : Module.Projective A S.X₂ := (IsProjective.iff_projective S.X₂).2 hP
    let φ := π ≫ single.map S.f
    let a := mappingCone.map φ (single.map S.f) π (𝟙 _) (Category.comp_id _)
    have : QuasiIso a := quasiIso_mappingConeMap _ _ _ _ _
    let b : mappingCone (single.map S.f) ⟶ single.obj S.X₃ :=
      mappingCone.descShortComplex (S.map single)
    have : QuasiIso b := mappingCone.quasiIso_descShortComplex (hS.map_of_exact single)
    have hX (i : ℤ) : IsZero (P.X (i + 1)) → IsZero ((single.obj S.X₂).X i) →
        IsZero ((mappingCone φ).X i) := fun h₁ h₂ =>
      IsZero.of_iso (biprod_isZero_iff _ _ |>.2 ⟨h₁, h₂⟩)
        (HomologicalComplex.homotopyCofiber.XIsoBiprod φ i (i + 1) rfl)
    refine ⟨mappingCone φ, a ≫ b, inferInstance, ?_, ?_, fun i => ?_⟩
    · exact (isStrictlyGE_iff _ _).2 fun i hi =>
        hX i (P.isZero_of_isStrictlyGE (-d) _ (by push_cast at hi; omega))
          (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by push_cast at hi; omega))
    · exact (isStrictlyLE_iff _ _).2 fun i hi =>
        hX i (P.isZero_of_isStrictlyLE 0 _ (by omega))
          (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega))
    · obtain ⟨_, _⟩ := hterms (i + 1)
      obtain ⟨_, _⟩ := hsingle S.X₂ inferInstance hfin i
      let e := ((HomologicalComplex.homotopyCofiber.XIsoBiprod φ i (i + 1) rfl) ≪≫
        ModuleCat.biprodIsoProd _ _).toLinearEquiv
      have : Module.Flat A (P.X (i + 1) × (single.obj S.X₂).X i) := Module.Flat.prod_of_flat
      exact ⟨Module.Flat.of_linearEquiv e, Module.Finite.equiv e.symm⟩

variable {B : Type u} [CommRing B] [IsNoetherianRing B] (f : A →+* B)

/-- Base change of a flat resolution followed by the tensor product with a finitely generated
module over the larger ring has finitely generated cohomology, in the degrees `[-d, 0]` only. -/
theorem finite_homology_map_of_resolution (d : ℕ) {M : ModuleCat.{u} A} [Module.Finite A M]
    [HasProjectiveDimensionLE M d] {F : CochainComplex (ModuleCat.{u} A) ℤ} [F.IsStrictlyLE 0]
    (hF : ∀ i, Module.Flat A (F.X i))
    (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M) [QuasiIso π]
    (L : ModuleCat.{u} B) [Module.Finite B L] (i : ℤ) :
    let G := ModuleCat.extendScalars.{u, u, u} f ⋙ tensorRight L
    Module.Finite B (((G.mapHomologicalComplex _).obj F).homology i) ∧
      (i < -d ∨ 0 < i → IsZero (((G.mapHomologicalComplex _).obj F).homology i)) := by
  intro G
  have := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).left_adjoint_additive
  have hG (S : ShortComplex (ModuleCat.{u} A)) (hS : S.ShortExact) (h : Module.Flat A S.X₃) :
      (S.map G).ShortExact := by
    let := f.toAlgebra
    have := h
    exact shortExact_map_tensorRight L (ModuleCat.shortExact_map_extendScalars f hS h)
      (inferInstanceAs (Module.Flat B (TensorProduct A B S.X₃)))
  obtain ⟨P, ρ, hρ, hge, hle, hterms⟩ := exists_finite_flat_resolution d M
  obtain ⟨g, hg, -⟩ := exists_quasiIso_of_resolution π (projectiveResolution M)
  obtain ⟨g', hg', -⟩ := exists_quasiIso_of_resolution ρ (projectiveResolution M)
  have hR := flat_cochainComplex (projectiveResolution M)
  have := (quasiIso_map_of_flat G hG g 0 hR hF).quasiIsoAt i
  have := (quasiIso_map_of_flat G hG g' 0 hR fun i => (hterms i).1).quasiIsoAt i
  let e := (isoOfQuasiIsoAt ((G.mapHomologicalComplex _).map g) i).symm ≪≫
    isoOfQuasiIsoAt ((G.mapHomologicalComplex _).map g') i
  refine ⟨?_, fun hi => IsZero.of_iso ?_ e⟩
  · let S := ((G.mapHomologicalComplex _).obj P).sc i
    have : Module.Finite B S.X₂ := by
      let := f.toAlgebra
      have := (hterms i).2
      exact inferInstanceAs (Module.Finite B (TensorProduct B (TensorProduct A B (P.X i)) L))
    have : Module.Finite B S.cycles :=
      Module.Finite.of_injective S.iCycles.hom ((ModuleCat.mono_iff_injective _).1 inferInstance)
    have : Module.Finite B (((G.mapHomologicalComplex _).obj P).homology i) :=
      Module.Finite.of_surjective S.homologyπ.hom ((ModuleCat.epi_iff_surjective _).1 inferInstance)
    exact Module.Finite.equiv e.toLinearEquiv.symm
  · refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
      (ShortComplex.exact_of_isZero_X₂ _ (G.map_isZero ?_))
    rcases hi with hi | hi
    · exact P.isZero_of_isStrictlyGE (-d) i hi
    · exact P.isZero_of_isStrictlyLE 0 i hi

end CochainComplex
