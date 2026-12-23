/-
Cohomology of associated bundles on two affine charts in rows of torsor algebras.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Bundle
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.OpenPair
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.AssociatedBundle
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine

/-!
# Cohomology of associated bundles through two charts

Let a torsor `P` on `Y` restrict to the torsors of algebras `T₀`, `T₁` on two affine charts
covering `Y` and to that of `T` on their affine intersection. The sections over a chart of the
bundle of a representation are linearly the rows of the algebra; the global sections are the
kernel and `H¹` is the cokernel of the difference of the two restrictions of rows.

## Main definitions

* `ClassicalLanglands.BunG.Chart.rowsEquiv`: sections over a chart as rows.
* `ClassicalLanglands.BunG.Chart.rowsDiff`: the difference of the restrictions of rows.
* `ClassicalLanglands.BunG.Chart.sectionsEquiv`: global sections as its kernel.
* `ClassicalLanglands.BunG.Chart.cohomologyOneEquiv`: `H¹` as its cokernel.
-/

noncomputable section

universe w₁ w₂ u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TopologicalSpace
open AlgebraicGeometry BeilinsonDrinfeldGrassmannian
open HopfAlgebra (AffineTorsor)
open scoped TensorProduct

namespace ClassicalLanglands.BunG.Chart

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [CommRing B] [Algebra k B]
  {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} {T : AffineTorsor k H B}
  {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y}
  {q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot}
  (hq : IsBaseChange T.torsor P j q) {U : Y.left.Opens}
  {V : FDComod.{u, u} k H} {n : ℕ} (b : Module.Basis (Fin n) k V)

omit [Algebra.FinitePresentation k H] in
/-- Scalars act on twisted functions through the structure map. -/
theorem app_baseToSections (a : k) :
    (P.proj.left.app U).hom (Scheme.Modules.baseToSections Y.hom U a) =
      algebraMap k (totalSections Y.hom P.proj.left U) a := by
  show (Y.hom.appLE ⊤ U le_top ≫ P.proj.left.app U).hom
      ((Scheme.ΓSpecIso (.of k)).inv.hom a) =
    ((P.proj.left ≫ Y.hom).appLE ⊤ (P.proj.left ⁻¹ᵁ U) le_top).hom
      ((Scheme.ΓSpecIso (.of k)).inv.hom a)
  rw [Scheme.Hom.app_eq_appLE]
  exact congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of k)).inv.hom a))
    (Scheme.Hom.appLE_comp_appLE P.proj.left Y.hom ⊤ U _ le_top le_rfl)

/-- The rows of a scalar multiple of a section. -/
theorem sectionRows_baseSMul (hU : ∀ x, j.left x ∈ U) (a : k)
    (s : equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U) :
    sectionRows hq hU b (Scheme.Modules.baseToSections Y.hom U a • s) =
      a • sectionRows hq hU b s := by
  refine Subtype.ext (funext fun i ↦ ?_)
  have h : (Scheme.Modules.baseToSections Y.hom U a • s).1 = a • s.1 := by
    show Scheme.Modules.baseToSections Y.hom U a • s.1 = _
    rw [smul_total, app_baseToSections, algebraMap_smul]
  show funMap hq hU (TensorProduct.equivFinsuppOfBasisRight b _ i) =
    a • funMap hq hU (TensorProduct.equivFinsuppOfBasisRight b s.1 i)
  rw [h, map_smul, Finsupp.smul_apply, map_smul]

section Equiv

variable (hj : IsOpenImmersion j.left) (hU : (U : Set Y.left) = Set.range j.left)

/-- **Sections over a chart are linearly the rows of the algebra.** -/
def rowsEquiv :
    letI := Scheme.Modules.sectionsModuleOver Y.hom (P.associatedBundle V) U
    Γ(P.associatedBundle V, U) ≃ₗ[k]
      T.rows fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V b l i) :=
  letI := Scheme.Modules.sectionsModuleOver Y.hom (P.associatedBundle V) U
  have hmem : ∀ x, j.left x ∈ U := fun x ↦ hU.ge ⟨x, rfl⟩
  LinearEquiv.ofBijective
    ({ toFun := fun s ↦ sectionRows hq hmem b s
       map_add' := (sectionRows hq hmem b).map_add
       map_smul' := fun a s ↦ by
         show sectionRows hq hmem b (show equivariantSections Y.hom P.proj.left P.schemeAct
           P.schemeAct_proj V U from Scheme.Modules.baseToSections Y.hom U a • s) = _
         exact sectionRows_baseSMul hq b hmem a _ } :
      Γ(P.associatedBundle V, U) →ₗ[k]
        T.rows fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V b l i))
    (bijective_sectionRows hq hmem b hj fun _ hx ↦ hU.le hx)

end Equiv

section Pair

variable {B₀ B₁ : Type u} [CommRing B₀] [Algebra k B₀] [CommRing B₁] [Algebra k B₁]
  {φ₀ : B₀ →ₐ[k] B} {φ₁ : B₁ →ₐ[k] B} {T₀ : AffineTorsor k H B₀} {T₁ : AffineTorsor k H B₁}
  (f₀ : AffineTorsor.Hom φ₀ T₀ T) (f₁ : AffineTorsor.Hom φ₁ T₁ T)
  (c : Fin n → Fin n → H)

/-- The difference of the restrictions of rows from two charts to their intersection. -/
def rowsDiff : T₀.rows c × T₁.rows c →ₗ[k] T.rows c :=
  f₀.mapRows.comp (LinearMap.fst k _ _) - f₁.mapRows.comp (LinearMap.snd k _ _)

variable {j₀ : (Spec (.of B₀)).asOver (Spec (.of k)) ⟶ Y}
  {j₁ : (Spec (.of B₁)).asOver (Spec (.of k)) ⟶ Y}
  {q₀ : (Spec (.of T₀)).asOver (Spec (.of k)) ⟶ P.tot}
  {q₁ : (Spec (.of T₁)).asOver (Spec (.of k)) ⟶ P.tot}
  (hj : IsOpenPair j₀ j₁)
  (hpb : IsPullback (algHomEquivSpec φ₀) (algHomEquivSpec φ₁) j₀ j₁)
  (h₀ : IsBaseChange T₀.torsor P j₀ q₀) (h₁ : IsBaseChange T₁.torsor P j₁ q₁)
  (hw : f₀.specMap ≫ q₀ = f₁.specMap ≫ q₁)

/-- The rows over the first chart. -/
abbrev leftEquiv := rowsEquiv h₀ b hj.left (U := openLeft hj) rfl

/-- The rows over the second chart. -/
abbrev rightEquiv := rowsEquiv h₁ b hj.right (U := openRight hj) rfl

/-- The rows over the intersection. -/
abbrev interEquiv :=
  rowsEquiv (f₀.isBaseChange.comp h₀) b (isOpenImmersion_inter hj hpb)
    (U := openLeft hj ⊓ openRight hj) (coe_openLeft_inf_openRight hj hpb)

include hw in
/-- The Čech difference of sections is the difference of rows. -/
theorem interEquiv_twoCechDiff
    (p : Γ(P.associatedBundle V, openLeft hj) × Γ(P.associatedBundle V, openRight hj)) :
    interEquiv b f₀ hj hpb h₀
        (Scheme.Modules.twoCechDiff Y.hom (P.associatedBundle V) (openLeft hj) (openRight hj) p) =
      rowsDiff f₀ f₁ (fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V b l i))
        (leftEquiv b hj h₀ p.1, rightEquiv b hj h₁ p.2) := by
  rw [Scheme.Modules.twoCechDiff_apply, map_sub]
  show _ = f₀.mapRows _ - f₁.mapRows _
  congr 1
  · exact Subtype.ext (sectionRows_res h₀ (fun x ↦ (⟨x, rfl⟩ : j₀.left x ∈ openLeft hj))
      b _ _ f₀ rfl inf_le_left p.1)
  · exact Subtype.ext (sectionRows_res h₁ (fun x ↦ (⟨x, rfl⟩ : j₁.left x ∈ openRight hj))
      b _ _ f₁ hw.symm inf_le_right p.2)

include hw in
/-- **Global sections are the pairs of rows that agree on the intersection.** -/
def sectionsEquiv :
    (Scheme.Modules.sectionsFunctor Y.hom).obj (P.associatedBundle V) ≃ₗ[k]
      LinearMap.ker
        (rowsDiff f₀ f₁ (fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V b l i))) :=
  letI := Scheme.Modules.sectionsModuleOver Y.hom (P.associatedBundle V)
  (Scheme.Modules.sectionsEquivKerTwoCech Y.hom _ (openLeft_sup_openRight hj)).trans
    (LinearEquiv.ofSubmodules ((leftEquiv b hj h₀).prodCongr (rightEquiv b hj h₁)) _ _ (by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker]
      constructor
      · rintro ⟨p, hp, rfl⟩
        have h := interEquiv_twoCechDiff b f₀ f₁ hj hpb h₀ h₁ hw p
        rw [hp, map_zero] at h
        exact h.symm
      · intro hx
        refine ⟨_, (interEquiv b f₀ hj hpb h₀).injective ?_, LinearEquiv.apply_symm_apply _ x⟩
        rw [map_zero, interEquiv_twoCechDiff b f₀ f₁ hj hpb h₀ h₁ hw]
        simpa using hx))

variable [HasDerivedCategory.{w₁} Y.left.Modules]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} (CommRingCat.of k))] [Y.left.IsSeparated]

include hw in
/-- **`H¹` of an associated bundle is the cokernel of the difference of rows.** -/
def cohomologyOneEquiv :
    (T.rows (fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V b l i)) ⧸
        LinearMap.range
          (rowsDiff f₀ f₁ (fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V b l i)))) ≃ₗ[k]
      Scheme.Modules.cohomologyModule Y.hom (P.associatedBundle V) 1 :=
  letI := Scheme.Modules.sectionsModuleOver Y.hom (P.associatedBundle V)
  haveI := P.isQuasicoherent_associatedBundle V
  let g₀ : Spec (.of B₀) ⟶ Y.left := j₀.left
  let g₁ : Spec (.of B₁) ⟶ Y.left := j₁.left
  haveI : IsOpenImmersion g₀ := hj.left
  haveI : IsOpenImmersion g₁ := hj.right
  (Submodule.Quotient.equiv _ _ (interEquiv b f₀ hj hpb h₀).symm (by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨⟨v, w⟩, rfl⟩, rfl⟩
      refine ⟨((leftEquiv b hj h₀).symm v, (rightEquiv b hj h₁).symm w),
        (interEquiv b f₀ hj hpb h₀).injective ?_⟩
      rw [interEquiv_twoCechDiff b f₀ f₁ hj hpb h₀ h₁ hw]
      simp
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨_, (interEquiv_twoCechDiff b f₀ f₁ hj hpb h₀ h₁ hw p).symm⟩,
        LinearEquiv.symm_apply_apply _ _⟩)).trans
    (Scheme.Modules.cohomologyOneEquivTwoCech Y.hom _
      (isAffineOpen_opensRange g₀) (isAffineOpen_opensRange g₁) (openLeft_sup_openRight hj))

end Pair

end ClassicalLanglands.BunG.Chart
