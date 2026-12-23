import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable
import Canon.Lemmas.InfinityCat.SectionsSmall.Invariance
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting

/-!
# The modules at one algebra have small fillers

The fibre of the families of modules over an algebra, at one position, is the category of modules
over the algebra, whose mapping spaces are small.

## Main results

* `DerivedGeometry.hasSmallFillers_fibre_moduleFamilyProj`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k]

/-- The modules at one algebra and one position have small fillers. -/
theorem hasSmallFillers_fibre_moduleFamilyProj (v : (DGAlgebra k) _⦋0⦌) :
    HasSmallFillers.{u}
      (fibre (moduleFamilyProj k) (v, NFin.pt.{u + 1} 1) : SSet.{u + 1}) := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, (algebraVertex_algebraOf v).symm⟩
  let F : (moduleFamily k).Subcomplex :=
    fibre (moduleFamilyProj k) (algebraVertex R, NFin.pt.{u + 1} 1)
  have h₁ : F.ι ≫ moduleFamilyToAlgebra k = SSet.const (algebraVertex R) := by
    have h := fibre_ι_comp (moduleFamilyProj k) (algebraVertex R, NFin.pt.{u + 1} 1) =≫ fst _ _
    rw [Category.assoc, moduleFamilyProj, lift_fst] at h
    exact h.trans (SSet.const_comp _ _)
  have h₂ : F.ι ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    have h := fibre_ι_comp (moduleFamilyProj k) (algebraVertex R, NFin.pt.{u + 1} 1) =≫ snd _ _
    rw [Category.assoc, moduleFamilyProj, lift_snd] at h
    exact h.trans (SSet.const_comp _ _)
  have h : moduleCategoryIncl R ≫ moduleFamilyProj k =
      SSet.const ((algebraVertex R, NFin.pt.{u + 1} 1) :
        (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) _⦋0⦌) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [moduleFamilyProj, Category.assoc, lift_fst]
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (fibre_ι_comp
        (moduleFamilyToAlgebra k) (algebraVertex R)))).trans ?_
      exact (comp_const _ _).trans (SSet.const_comp _ _).symm
    · rw [moduleFamilyProj, Category.assoc, lift_snd]
      refine (Category.assoc _ _ _).trans ?_
      exact (fibre_ι_comp _ _).trans (SSet.const_comp ((algebraVertex R, NFin.pt.{u + 1} 1) :
        (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) _⦋0⦌) (snd _ _)).symm
  refine HasSmallFillers.of_iso
    { hom := SSet.Subcomplex.lift (SSet.Subcomplex.lift F.ι (range_le_fibre _ _ _ h₁))
        (range_le_fibre _ _ _ h₂)
      inv := SSet.Subcomplex.lift (moduleCategoryIncl R) (range_le_fibre _ _ _ h)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
    (@hasSmallFillers_of_locallySmall _ (quasicategory_moduleCategory R)
      (exists_small_homSpace_moduleCategory R))
  · ext d x
    rfl
  · ext d x
    rfl

end DerivedGeometry
