import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.CollageUniqueness
import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.SectionExtension

/-!
# Changing a section on the collage to an equivalent one on partial grids

A section over the collage read backwards is equivalent to one taking given values on partial
grids, equivalent to its own.

## Main definitions

* `Canon.PartialGrid.revGridMap`

## Main results

* `Canon.PartialGrid.exists_isEquivalentTo_of_grids`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon.PartialGrid

variable {n : ℕ} {F : SegalGamma ⥤ SSet.{u}}

variable (n) in
/-- Partial grids in the collage read backwards, as a map. -/
noncomputable def revGridMap : nerve (PartialGrid n) ⟶ revCollage n where
  app _ := ↾fun c ↦ revGrid c
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun c ↦ by
    show revGrid ((nerve (PartialGrid n)).map g c) = (revCollage n).map g (revGrid c)
    refine (congrArg SSet.opObjEquiv.symm ?_).trans
      (SSet.op_map (collage n : SSet.{0}) g (revGrid c)).symm
    refine (congrArg ((gridsIncl n).app m') (opChain_map g c)).trans ?_
    refine (NatTrans.naturality_apply (gridsIncl n) _ _).trans ?_
    exact congrArg ((collage n : SSet.{0}).map _) (Equiv.apply_symm_apply _ _).symm

instance mono_revGridMap : Mono (revGridMap n) := by
  have : ∀ m, Mono ((revGridMap n).app m) := fun m ↦ (mono_iff_injective _).2 fun c c' h ↦ by
    have h' := congrArg reverseChain (gridsIncl_app_injective m (SSet.opObjEquiv.symm.injective h))
    exact (reverseChain_opChain _).symm.trans (h'.trans (reverseChain_opChain _))
  exact NatTrans.mono_of_mono_app _

/-- **A section over the collage read backwards may be changed on partial grids to equivalent
values.** -/
theorem exists_isEquivalentTo_of_grids (hF : ∀ c, SSet.Quasicategory (F.obj c))
    (s : NerveSection (revCollageBase n) F) (B : NerveSection (revGridMap n ≫ revCollageBase n) F)
    (h : (s.pullback (revGridMap n)).IsEquivalentTo B.app) :
    ∃ t : NerveSection (revCollageBase n) F, s.IsEquivalentTo t.app ∧
      ∀ {m : SimplexCategoryᵒᵖ} (c : (nerve (PartialGrid n)).obj m),
        t.app ((revGridMap n).app m c) = B.app c :=
  NerveSection.exists_isEquivalentTo_of_mono hF (revGridMap n) s B h

end Canon.PartialGrid
