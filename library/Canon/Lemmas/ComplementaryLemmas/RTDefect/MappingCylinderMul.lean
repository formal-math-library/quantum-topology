/-
The operators of mapping cylinders compose like the maps.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.MappingCylinder
import Canon.Lemmas.FurtherTheory.RTDefect.RegionProductUnique

/-!
# Composition of mapping cylinders

A map of a decorated sphere turns the strands and moves the punctures by a braid.  The operator of
its mapping cylinder is that of the turns followed by that of the braid, braids act by their
products, and turns are added.

## Main results

* `DefectTQFT.RTDefect.MappingCylinder.cylinderMap_mul`: a braid after a map.
* `DefectTQFT.RTDefect.MappingCylinder.cylinderMap_turn`: a map after turns.
-/

open CategoryTheory MonoidalCategory TensorCat Braid FurtherTheory.RTDefect

noncomputable section

universe v

namespace DefectTQFT.RTDefect.MappingCylinder

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} [LeftRigidCategory (regionProduct E d.regions).carrier]

/-- The operator of a map followed by a braid. -/
theorem cylinderMap_mul {β γ : BraidGroup (size d.marks)}
    (h : ∀ i, ends d (BraidGroup.toPerm _ β i) = ends d i)
    (h' : ∀ i, ends d (BraidGroup.toPerm _ γ i) = ends d i)
    (h'' : ∀ i, ends d (BraidGroup.toPerm _ (β * γ) i) = ends d i)
    (ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj)
    (f : (orderedTensor fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj) :
    cylinderMap h'' ρ f = cylinderMap h (fun _ _ => Iso.refl _) (cylinderMap h' ρ f) := by
  refine (equatorEquiv d).injective ?_
  simp only [cylinderMap, Equiv.apply_symm_apply, Iso.refl_inv, Iso.refl_hom]
  rw [orderedTensorHom_id, orderedTensorHom_id, Category.id_comp, Category.comp_id,
    Equiv.apply_symm_apply]
  rw [Anyon.braidMor_mul β γ _ _ _ (fun i => congrArg (endObj StrandLabel.obj) (h' i))
    fun i => congrArg (endObj StrandLabel.obj) (h i), Category.assoc]

/-- The operator of turns followed by a map. -/
theorem cylinderMap_turn {β : BraidGroup (size d.marks)}
    (h : ∀ i, ends d (BraidGroup.toPerm _ β i) = ends d i)
    (h' : ∀ i, ends d (BraidGroup.toPerm _ 1 i) = ends d i)
    (ρ σ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj)
    (f : (orderedTensor fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj) :
    cylinderMap h (fun b i => σ b i ≪≫ ρ b i) f = cylinderMap h ρ (cylinderMap h' σ f) := by
  refine congrArg (fun g => (equatorEquiv d).symm (equatorEquiv d g ≫ _)) ?_
  rw [cylinderMap, Anyon.braidMor_one, Category.comp_id, Equiv.symm_apply_apply]
  simp only [Iso.trans_inv, Iso.trans_hom, orderedTensorHom_comp, Category.assoc]

end DefectTQFT.RTDefect.MappingCylinder

end
