import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ConjugateRows
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.MovingCells

/-!
# Conjugate actions as conjugate values

A homotopy between two modules conjugates their values at the action step once it conjugates
their actions read in the homotopy bicategory, as its morphism at the composite row is the
horizontal composite of those at the two sides.

* `HigherFusion.EdgeHomotopy.comp_rowMorphism_of_readAct`
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open Canon (MultiSimplex)
open HigherFusion.SplitColimits (readIso₃)
open scoped Bicategory

noncomputable section

namespace HigherFusion.EdgeHomotopy

/-- The algebra of a square of conjugate actions. -/
theorem comp_eq_of_conjugate {K : Type*} [Category K] {D D' L L' T T' M : K} {θ : D ⟶ L}
    {φ : L ⟶ L'} {θA : D ⟶ D'} {θ' : D' ⟶ L'} {j : D ≅ T} {j' : D' ≅ T'} {P : T ⟶ M} {Q : M ⟶ T'}
    (h : (j.inv ≫ θ) ≫ φ = (P ≫ Q) ≫ j'.inv ≫ θ') (e : θA ≫ j'.hom = j.hom ≫ P ≫ Q) :
    θ ≫ φ = θA ≫ θ' := by
  rw [Category.assoc, Iso.inv_comp_eq] at h
  rw [h, (Iso.eq_comp_inv j').2 e]
  simp

variable {X : NUpleSimplicialSpace.{0} 3} {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
  {μ ν : S ⋙ discrete ⟶ (truncation 2 1).obj X} (H : EdgeHomotopy μ ν) {u z : X.Obj}
  {W : S.obj (op (biIndex 2 0))} {p q : (X.compSpace u u z).Obj}

/-- **Conjugate actions are conjugate values.** -/
theorem comp_rowMorphism_of_readAct (hX : IsCompleteNFoldSegal X)
    (hp : IsRow μ (compsSpan u u z) W p) (hq : IsRow ν (compsSpan u u z) W q)
    {t t' : (X.homSpace u u).Obj} {l l' tl tl' : (X.homSpace u z).Obj}
    (pa : objMap (X.compFirst u u z) p = t) (pb : objMap (X.compSecond u u z) p = l)
    (pd : objMap (X.compComposite u u z) p = tl) (qa : objMap (X.compFirst u u z) q = t')
    (qb : objMap (X.compSecond u u z) q = l') (qd : objMap (X.compComposite u u z) q = tl')
    (rt : IsRow μ (arrowsSpan u u)
      (S.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W) t)
    (rt' : IsRow ν (arrowsSpan u u)
      (S.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W) t')
    {uT uA : S.obj (op (biIndex 1 0))}
    (eT : uT = S.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W)
    (eA : uA = S.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 1) (𝟙 ⦋0⦌)).op W)
    (rT : IsRow μ (arrowsSpan u z) uT l) (rT' : IsRow ν (arrowsSpan u z) uT l')
    (rA : IsRow μ (arrowsSpan u z) uA tl) (rA' : IsRow ν (arrowsSpan u z) uA tl')
    {ψ : hoCat.mk t ⟶ hoCat.mk t'} (hψ : ψ = H.rowMorphism (N := arrowsSpan u u) rt rt')
    {φ : hoCat.mk l ⟶ hoCat.mk l'} (hφ : φ = H.rowMorphism (N := arrowsSpan u z) rT rT')
    {θA : hoCat.mk tl ⟶ hoCat.mk tl'} (hA : θA = H.rowMorphism (N := arrowsSpan u z) rA rA')
    {θ : hoCat.mk tl ⟶ hoCat.mk l} {θ' : hoCat.mk tl' ⟶ hoCat.mk l'}
    (h : readAct hX pa pb pd θ ≫ (readHom hX (𝟙 X) u z).map φ =
      ((readHom hX (𝟙 X) u u).map ψ ▷ _ ≫ _ ◁ (readHom hX (𝟙 X) u z).map φ) ≫
        readAct hX qa qb qd θ') :
    θ ≫ φ = θA ≫ θ' := by
  subst eT eA
  have e := H.readHom_map_rowMorphism_composite hX hp hq pa pb pd qa qb qd rt rt' rT rT' rA rA'
    hψ hφ hA
  have : (hoCat.map (homSpaceMap (𝟙 X) u z)).IsEquivalence := by
    rw [(congrArg hoCat.map (homSpaceMap_id X u z)).trans (hoCat.map_id _)]
    exact (inferInstance : (𝟭 (hoCat (X.homSpace u z))).IsEquivalence)
  refine (readHom hX (𝟙 X) u z).map_injective ?_
  refine ((readHom hX (𝟙 X) u z).map_comp _ _).trans (Eq.trans ?_
    ((readHom hX (𝟙 X) u z).map_comp _ _).symm)
  exact comp_eq_of_conjugate h e

end HigherFusion.EdgeHomotopy

end
