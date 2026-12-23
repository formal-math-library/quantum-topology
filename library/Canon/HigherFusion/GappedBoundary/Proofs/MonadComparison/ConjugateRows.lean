import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ActionTransport
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.StrictReading
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.LegReading

/-!
# A homotopy at a composite row

The morphism that a homotopy of strict maps gives at the composite side of a row of two segments
is, read in the homotopy bicategory, the horizontal composite of those it gives at the two sides,
conjugated by the comparisons of the two witnesses.

## Main results

* `HigherFusion.EdgeHomotopy.readHom_map_rowMorphism_composite`
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace CobordismLow.DualLink
open BraidedDualizability.Reading
open Canon (MultiSimplex)
open HigherFusion.SplitColimits (readIso₃)
open scoped Bicategory

noncomputable section

namespace HigherFusion.EdgeHomotopy

variable {X : NUpleSimplicialSpace.{0} 3} {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
  {μ μ' : S ⋙ discrete ⟶ (truncation 2 1).obj X} (H : EdgeHomotopy μ μ') {x y z : X.Obj}
  {u : S.obj (op (biIndex 2 0))} {p q : (X.compSpace x y z).Obj}

/-- The image of an arrow along a map, as the class of its image with the ends of the arrow. -/
theorem eq_homMk_of_map_homMk_eq {P W : NUpleSimplicialSpace.{0} 2} (F : P ⟶ W) {p q : P.Obj}
    (v : (P.homSpace p q).Obj) {θ : hoCat.mk (objMap F p) ⟶ hoCat.mk (objMap F q)}
    (h : (hoCat.map F).map (hoCat.homMk v) = θ) :
    θ = hoCat.homMk (objMap (homSpaceMapOfEq F rfl rfl) v) := by
  rw [← h, hoCat.map_map_homMk, ← homSpaceMapOfEq_rfl]

/-- **A homotopy at a composite row** is the horizontal composite of its values at the sides. -/
theorem readHom_map_rowMorphism_composite (hX : IsCompleteNFoldSegal X)
    (hp : IsRow μ (compsSpan x y z) u p) (hq : IsRow μ' (compsSpan x y z) u q)
    {A A' : (X.homSpace x y).Obj} {B B' : (X.homSpace y z).Obj} {D D' : (X.homSpace x z).Obj}
    (pa : objMap (X.compFirst x y z) p = A) (pb : objMap (X.compSecond x y z) p = B)
    (pd : objMap (X.compComposite x y z) p = D) (qa : objMap (X.compFirst x y z) q = A')
    (qb : objMap (X.compSecond x y z) q = B') (qd : objMap (X.compComposite x y z) q = D')
    (rA : IsRow μ (arrowsSpan x y)
      (S.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op u) A)
    (rA' : IsRow μ' (arrowsSpan x y)
      (S.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op u) A')
    (rB : IsRow μ (arrowsSpan y z)
      (S.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op u) B)
    (rB' : IsRow μ' (arrowsSpan y z)
      (S.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op u) B')
    (rD : IsRow μ (arrowsSpan x z)
      (S.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 1) (𝟙 ⦋0⦌)).op u) D)
    (rD' : IsRow μ' (arrowsSpan x z)
      (S.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 1) (𝟙 ⦋0⦌)).op u) D')
    {θA : hoCat.mk A ⟶ hoCat.mk A'} (hA : θA = H.rowMorphism (N := arrowsSpan x y) rA rA')
    {θB : hoCat.mk B ⟶ hoCat.mk B'} (hB : θB = H.rowMorphism (N := arrowsSpan y z) rB rB')
    {θD : hoCat.mk D ⟶ hoCat.mk D'} (hD : θD = H.rowMorphism (N := arrowsSpan x z) rD rD') :
    (readHom hX (𝟙 X) x z).map θD ≫ (readIso₃ hX q qa qb qd).hom =
      (readIso₃ hX p pa pb pd).hom ≫
        (readHom hX (𝟙 X) x y).map θA ▷ (readHom hX (𝟙 X) y z).obj (hoCat.mk B) ≫
          (readHom hX (𝟙 X) x y).obj (hoCat.mk A') ◁ (readHom hX (𝟙 X) y z).map θB := by
  subst pa pb pd qa qb qd
  obtain ⟨v, hv⟩ := hoCat.exists_homMk_eq
    (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_compSpace hX x y z)).1
      (H.rowMorphism (N := compsSpan x y z) hp hq)
  have eD : θD = hoCat.homMk
      (objMap (homSpaceMapOfEq (X.compComposite x y z) rfl rfl) v) :=
    eq_homMk_of_map_homMk_eq (compCompositeMap x y z).spaceMap v ((congrArg _ hv).trans
      ((H.map_rowMorphism (compCompositeMap x y z) hp hq rD.1).trans hD.symm))
  have eA : θA = hoCat.homMk
      (objMap (homSpaceMapOfEq (X.compFirst x y z) rfl rfl) v) :=
    eq_homMk_of_map_homMk_eq (compFirstMap x y z).spaceMap v ((congrArg _ hv).trans
      ((H.map_rowMorphism (compFirstMap x y z) hp hq rA.1).trans hA.symm))
  have eB : θB = hoCat.homMk
      (objMap (homSpaceMapOfEq (X.compSecond x y z) rfl rfl) v) :=
    eq_homMk_of_map_homMk_eq (compSecondMap x y z).spaceMap v ((congrArg _ hv).trans
      ((H.map_rowMorphism (compSecondMap x y z) hp hq rB.1).trans hB.symm))
  subst eD eA eB
  with_reducible exact readHom_map_named hX (𝟙 X) rfl rfl rfl rfl rfl rfl v

end HigherFusion.EdgeHomotopy
