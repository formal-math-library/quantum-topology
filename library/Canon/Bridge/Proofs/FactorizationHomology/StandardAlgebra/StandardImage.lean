import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.DiskNerve
import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.StandardChoice
import Canon.Comodule.Symmetric

/-!
# The standard simplices of the disks and the comodules

* `FactorizationHomology.Bridge.comodDisk`: the map from the disks to `PrOp k`;
* `isBalancedBraidedImage_comodDisk`: it sends the standard simplices to the symmetric monoidal
  structure of comodules, with the trivial twist.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite PrTensor PrTensor.PrOp.Fam
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

variable (k : Type w) [Field k] (H : Type w) [CommRing H] [HopfAlgebra k H]

/-- The map from the disks to `PrOp k` of the comodules. -/
def comodDisk : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k :=
  diskTag.{w} ≫ stdMap k H

/-- In a symmetric monoidal category the identity is a twist. -/
theorem isTwist_refl_comod :
    TensorCat.IsTwist (Iso.refl (𝟭 (Comod.{w, w, w} k H))) := fun X Y => by
  simp

/-- The trivial twist gives the identity cell. -/
theorem twistCell_refl (A : Pr.{w, w, w+1} k) :
    twistCell A (Iso.refl (𝟭 A.carrier)) = 𝟙 (𝟙 (PrOp.Fam.single A)) :=
  cell_ext fun x => by
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl

theorem comodDisk_app {n : ℕ} (σ : (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋n⦌) :
    (comodDisk k H).app (op ⦋n⦌) σ = (stdMap k H).app (op ⦋n⦌) (diskTag.{w}.app (op ⦋n⦌) σ) :=
  rfl

/-- The value at two composable embeddings of planes. -/
theorem comodDisk_composite {a b c : Fin 4} (f : Disk2Op.PlanesEmbedding a.1 b.1)
    (g : Disk2Op.PlanesEmbedding b.1 c.1) {α : stdTag.{w} a ⟶ stdTag b}
    {β : stdTag.{w} b ⟶ stdTag c} (hf : α.hom.index = fun i => some (f.index i))
    (hg : β.hom.index = fun i => some (g.index i)) :
    (comodDisk k H).app (op ⦋2⦌) (Disk2Op.compositeSimplex f g) =
      (stdMap k H).app (op ⦋2⦌) (ComposableArrows.mk₂ α β) := by
  rw [comodDisk_app, diskTag_compositeSimplex, ← hf, ← hg, ← eq_stdMor α, ← eq_stdMor β]

/-- The value at an isotopy of planes. -/
theorem comodDisk_homotopy {a b : Fin 4}
    (K : unitInterval → Disk2Op.PlanesEmbedding a.1 b.1)
    (hindex : ∀ t, (K t).index = (K 1).index)
    (hcont : ∀ i, Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin 2) =>
      (K q.1).map i q.2) {α : stdTag.{w} a ⟶ stdTag b}
    (hf : α.hom.index = fun i => some ((K 1).index i)) :
    (comodDisk k H).app (op ⦋2⦌) (Disk2Op.homotopySimplex K hindex hcont) =
      (stdMap k H).app (op ⦋2⦌) (ComposableArrows.mk₂ α (𝟙 (stdTag b))) := by
  rw [comodDisk_app, diskTag_homotopySimplex, ← hf, ← eq_stdMor α]

theorem comodDisk_unit :
    (comodDisk k H).app (op ⦋1⦌) (Disk2Op.embeddingEdge Disk2Op.unitMap) =
      PrOp.edge (unitHom (comodPr k H)) := by
  refine Eq.trans ?_ (stdMap_unit k H)
  rw [comodDisk_app, diskTag_embeddingEdge (n := 0) (m := 1)]
  refine congrArg (fun α => (stdMap k H).app (op ⦋1⦌) (ComposableArrows.mk₁ α)) ?_
  exact (congrArg stdMor (funext fun i => i.elim0)).trans (eq_stdMor unitM).symm

/-- The standard simplices of the disks go to the structure of comodules. -/
theorem isBalancedBraidedImage_comodDisk :
    IsBalancedBraidedImage (comodDisk k H) (comodPr k H) (Iso.refl _)
      (Disk2Op.embeddingEdge Disk2Op.unitMap) Disk2Op.relationCells := by
  refine ⟨isTwist_refl_comod k H, ?_, isCocontinuousMultilinear_comodTensor k H,
    comodDisk_unit k H, ⟨_, 𝟙 _, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [twistCell_refl]
    exact (comodDisk_homotopy k H (a := 1) (b := 1) Disk2Op.rotationIsotopy _ _
      (α := 𝟙 (stdTag.{w} 1)) rfl).trans (stdMap_mk₂_id k H (stdStrict_id k H _))
  · exact (comodDisk_composite k H (a := 3) (b := 2) (c := 1) Disk2Op.mulLeftMap Disk2Op.mulMap
      (α := mulLeftM) (β := mulM) (funext fun i => by fin_cases i <;> rfl) rfl).trans
        (stdMap_mulLeft k H)
  · refine Eq.mpr ?_ (stdMap_assoc k H)
    exact congrArg₂ (PrOp.IsCompositeCell · · _ _ _)
      (comodDisk_composite k H (a := 3) (b := 2) (c := 1) Disk2Op.mulRightMap Disk2Op.mulMap
        (α := mulRightM) (β := mulM) (funext fun i => by fin_cases i <;> rfl) rfl)
      (comodDisk_homotopy k H (a := 3) (b := 1) Disk2Op.assocIsotopy _ _ (α := assocM) rfl)
  · refine Eq.mpr ?_ (stdMap_unitLeft k H)
    exact congrArg₂ (PrOp.IsCompositeCell · · _ _ _)
      (comodDisk_composite k H (a := 1) (b := 2) (c := 1) Disk2Op.unitLeftMap Disk2Op.mulMap
        (α := unitLeftM) (β := mulM) rfl rfl)
      (comodDisk_homotopy k H (a := 1) (b := 1) (Disk2Op.unitIsotopy .exp) _ _
        (α := 𝟙 (stdTag.{w} 1))
        (funext fun i => congrArg some (Subsingleton.elim (α := Fin 1) _ _)))
  · refine Eq.mpr ?_ (stdMap_unitRight k H)
    exact congrArg₂ (PrOp.IsCompositeCell · · _ _ _)
      (comodDisk_composite k H (a := 1) (b := 2) (c := 1) Disk2Op.unitRightMap Disk2Op.mulMap
        (α := unitRightM) (β := mulM) rfl rfl)
      (comodDisk_homotopy k H (a := 1) (b := 1) (Disk2Op.unitIsotopy .negExp) _ _
        (α := 𝟙 (stdTag.{w} 1))
        (funext fun i => congrArg some (Subsingleton.elim (α := Fin 1) _ _)))
  · refine Eq.mpr ?_ (stdMap_braid k H)
    exact congrArg₂ (PrOp.IsCompositeCell · · _ _ _)
      (comodDisk_composite k H (a := 2) (b := 2) (c := 1) Disk2Op.swapMap Disk2Op.mulMap
        (α := swapM) (β := mulM) (funext fun i => by fin_cases i <;> rfl) rfl)
      (comodDisk_homotopy k H (a := 2) (b := 1) Disk2Op.braidIsotopy _ _ (α := mulM) rfl)

end FactorizationHomology.Bridge

end
