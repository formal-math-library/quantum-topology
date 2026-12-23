import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Comparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.AffineDirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechResolution
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The Čech resolution computes derived direct image

On a separated scheme the terms of the Čech complex, for finitely many affine opens, of a module
over a sheaf of rings that is quasi-coherent over `O_X` belong to the class adapted to direct
image along any morphism to a separated scheme. So the Čech complex computes the derived direct
image of such modules, for example of quasi-coherent D-modules.

## Main results

* `ClassicalLanglands.hasAcyclicPreimages_cech`: the Čech terms are adapted to direct image.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands

variable {X Y : Scheme.{u}} {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (ι : X.ringCatSheaf ⟶ R') (D : X.Opens) (M : SheafOfModules.{u} R')

/-- A scalar restricts to `D ⊓ W` before or after mapping it to `R'`. -/
lemma smul_extendFromOpen (W : X.Opens) (r : Γ(X, W))
    (x : Γ((toModules ι).obj M, D ⊓ W)) :
    (show Γ((toModules ι).obj M, D ⊓ W) from
      r • (show Γ((toModules ι).obj ((extendFromOpen D R').obj M), W) from x)) =
      X.presheaf.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op r • x :=
  congrArg (fun a : R'.obj.obj (op (D ⊓ W)) ↦ a • (show M.val.obj (op (D ⊓ W)) from x))
    (ConcreteCategory.congr_hom (ι.hom.naturality (homOfLE (inf_le_right : D ⊓ W ≤ W)).op) r).symm

/-- Forgetting to `O_X`-modules commutes with extension from an open. -/
def toModulesExtendIso :
    (toModules ι).obj ((extendFromOpen D R').obj M) ≅
      Scheme.Modules.extendOpen D ((toModules ι).obj M) where
  hom := Scheme.Modules.homOfSections
    (M := (toModules ι).obj ((extendFromOpen D R').obj M))
    (fun W ↦ (Scheme.Modules.extendEquiv D ((toModules ι).obj M) W).symm.toAddMonoidHom)
    (fun {W V} h x ↦ (Scheme.Modules.extendEquiv D ((toModules ι).obj M) V).injective
      ((AddEquiv.apply_symm_apply _ _).trans ((Scheme.Modules.extendEquiv_res h _).trans
        (congrArg (fun z ↦ ((toModules ι).obj M).res (inf_le_inf_left D h) z)
          (AddEquiv.apply_symm_apply _ _))).symm))
    (fun W r x ↦ (Scheme.Modules.extendEquiv D ((toModules ι).obj M) W).injective
      ((AddEquiv.apply_symm_apply _ _).trans ((smul_extendFromOpen ι D M W r x).trans
        ((Scheme.Modules.extendEquiv_smul (M := (toModules ι).obj M) r
          ((Scheme.Modules.extendEquiv D ((toModules ι).obj M) W).symm x)).trans
          (congrArg (fun z ↦ X.presheaf.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op r • z)
            (AddEquiv.apply_symm_apply _ _))).symm)))
  inv := Scheme.Modules.homOfSections
    (M := Scheme.Modules.extendOpen D ((toModules ι).obj M))
    (N := (toModules ι).obj ((extendFromOpen D R').obj M))
    (fun W ↦ (Scheme.Modules.extendEquiv D ((toModules ι).obj M) W).toAddMonoidHom)
    (fun {W V} h x ↦ Scheme.Modules.extendEquiv_res h x)
    (fun W r x ↦ (Scheme.Modules.extendEquiv_smul r x).trans
      (smul_extendFromOpen ι D M W r _).symm)
  hom_inv_id := Scheme.Modules.hom_ext _ _ fun W ↦ by
    ext x
    exact (Scheme.Modules.extendEquiv D ((toModules ι).obj M) W).apply_symm_apply x
  inv_hom_id := Scheme.Modules.hom_ext _ _ fun W ↦ by
    ext x
    exact (Scheme.Modules.extendEquiv D ((toModules ι).obj M) W).symm_apply_apply x

variable {D M}

/-- An affine open meets the preimage of an affine open of a separated scheme in an affine
open. -/
theorem isAffineOpen_inf_preimage [Y.IsSeparated] (g : X ⟶ Y) (hD : IsAffineOpen D) {V : Y.Opens}
    (hV : IsAffineOpen V) : IsAffineOpen (D ⊓ g ⁻¹ᵁ V) := by
  have : IsAffine D := hD
  have : IsAffineHom (D.ι ≫ g) := MorphismProperty.of_postcomp (W := @IsAffineHom)
    (W' := @IsSeparated) _ (terminal.from Y) inferInstance inferInstance
  rw [← Scheme.Modules.image_preimage_ι]
  exact (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion D.ι).2 (hV.preimage (D.ι ≫ g))

/-- Extensions from affine opens of modules quasi-coherent over `O_X` are adapted to direct
image. -/
theorem hasAcyclicPreimages_extendFromOpen [X.IsSeparated] [Y.IsSeparated] (g : X ⟶ Y)
    (hD : IsAffineOpen D) (hM : ((toModules ι).obj M).IsQuasicoherent) :
    HasAcyclicPreimages ι g ((extendFromOpen D R').obj M) :=
  fun _ hV ↦ Scheme.Modules.IsAcyclicOn.of_iso (toModulesExtendIso ι D M).symm
    (Scheme.Modules.isAcyclicOn_extendOpen hD _ (isAffineOpen_inf_preimage g hD hV))

variable {κ : Type} [LinearOrder κ] [Fintype κ] {U : κ → X.Opens}

/-- The terms of the Čech complex of a module quasi-coherent over `O_X` are adapted to direct
image. -/
theorem hasAcyclicPreimages_cech [X.IsSeparated] [Y.IsSeparated] (g : X ⟶ Y)
    (haff : ∀ i, IsAffineOpen (U i)) (hM : ((toModules ι).obj M).IsQuasicoherent) (n : ℕ) :
    HasAcyclicPreimages ι g ((cech U M).X n) := by
  intro V hV
  refine Scheme.Modules.IsAcyclicOn.of_iso (PreservesProduct.iso (toModules ι)
    (fun s : FinsetComplex.Simplex κ n ↦ (cechSys U M).obj s.1)).symm
    (Scheme.Modules.isAcyclicOn_pi fun s ↦ ?_)
  exact hasAcyclicPreimages_extendFromOpen ι g
    (Scheme.Modules.isAffineOpen_finsetInf haff (Finset.card_pos.mp (by have := s.2; omega))) hM V hV

end ClassicalLanglands
