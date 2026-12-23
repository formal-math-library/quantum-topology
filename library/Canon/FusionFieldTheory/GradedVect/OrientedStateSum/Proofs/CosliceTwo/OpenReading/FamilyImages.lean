/-
Families of simplices and cells of squares under maps of marked spaces.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.MapFunctor
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SquareFamilies

/-!
# Images of squares with a degenerate side

A map of marked spaces carries a family of simplices to a family of simplices.  Up to the
comparisons of the pseudofunctor of the map it carries the bracket of two cells to the bracket of
their images, so the cell of a square to the cell of the image square, whose degenerate side is the
image followed by the comparison of identities.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SimplexFamily.image`: the image family.
* `FusionFieldTheory.CosliceTwo.SimplexFamily.cell_squareCell`: **images of squares.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {W W' : SimplicialObject (SimplicialObject SSet.{0})}

/-- An identification before a cell goes to one before its image. -/
theorem mapCell_eqToHom_comp (hW : IsPinned W) (hW' : IsPinned W') (φ : W ⟶ W') {a : ℕ}
    {x x₁ y : levelPoint W a} {x' x₁' y' : levelPoint W' a} (e : x = x₁) (e' : x' = x₁')
    (hx : mapPoint φ x = x') (hx₁ : mapPoint φ x₁ = x₁') (hy : mapPoint φ y = y')
    (f : hW.Cell x₁ y) :
    hW.mapCell hW' φ hx hy (eqToHom (congrArg HoPoint.mk e) ≫ f) =
      eqToHom (congrArg HoPoint.mk e') ≫ hW.mapCell hW' φ hx₁ hy f := by
  subst e e' hx
  simp

/-- The image of an identification is one. -/
theorem mapCell_eqToHom (hW : IsPinned W) (hW' : IsPinned W') (φ : W ⟶ W') {a : ℕ}
    {x y : levelPoint W a} {x' y' : levelPoint W' a} (e : x = y) (e' : x' = y')
    (hx : mapPoint φ x = x') (hy : mapPoint φ y = y') :
    hW.mapCell hW' φ hx hy (eqToHom (congrArg HoPoint.mk e)) =
      eqToHom (congrArg HoPoint.mk e') := by
  subst e e' hx
  exact hW.mapCell_id hW' φ

namespace SimplexFamily

variable {P : Type} [Preorder P] (G : SimplexFamily W P)

/-- The image of a family. -/
def image (φ : W ⟶ W') : SimplexFamily W' P where
  simplex N c := mapPoint φ (G.simplex N c)
  levelMap_simplex θ c :=
    (levelMap_mapPoint φ θ _).trans (congrArg (mapPoint φ) (G.levelMap_simplex θ c))

variable {S S' : Type} {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
  {h : IsMarked σ} {h' : IsMarked σ'} (F : MarkMap h h') {a b c o : MarkedBicat h}
  {f : MarkedArr h a b} {g : MarkedArr h b c} {p q r : P}

/-- The image of a cell out of an edge of a family. -/
abbrev imageAt (hpq : p ≤ q) (α : h.isPinned.Cell (G.edge hpq) f.edge) :
    h'.isPinned.Cell ((G.image F.space).edge hpq) (F.arr f).edge :=
  h.isPinned.mapCell h'.isPinned F.space rfl rfl α

/-- **Images of brackets.** -/
theorem imageAt_chainBracket (hpq : p ≤ q) (hqr : q ≤ r)
    (α : h.isPinned.Cell (G.edge hpq) f.edge) (β : h.isPinned.Cell (G.edge hqr) g.edge) :
    G.imageAt F (hpq.trans hqr) (G.chainBracket hpq hqr α β) ≫ F.compCell f g =
      (G.image F.space).chainBracket hpq hqr (G.imageAt F hpq α) (G.imageAt F hqr β) := by
  let C₃ := threeChain hpq hqr
  have h01 : (0 : Fin 3) ≤ 1 := by decide
  have h12 : (1 : Fin 3) ≤ 2 := by decide
  have h02 : (0 : Fin 3) ≤ 2 := by decide
  simp only [chainBracket, imageAt]
  refine (congrArg (· ≫ F.compCell f g) (mapCell_eqToHom_comp _ _ F.space
    (G.edgeOf_simplex C₃ h02).symm ((G.image F.space).edgeOf_simplex C₃ h02).symm _
    (IsPinned.mapPoint_edgeOf F.space (G.simplex 2 C₃) 0 2) _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  refine (F.toArr_bracket h01 h12 _ _).trans ?_
  exact congrArg₂ (bracket _ _)
    (mapCell_eqToHom_comp _ _ F.space (G.edgeOf_simplex C₃ h01)
      ((G.image F.space).edgeOf_simplex C₃ h01) _ rfl _ _)
    (mapCell_eqToHom_comp _ _ F.space (G.edgeOf_simplex C₃ h12)
      ((G.image F.space).edgeOf_simplex C₃ h12) _ rfl _ _)

/-- The image of an isomorphism out of an edge of a family. -/
def imageIso (hpq : p ≤ q) (α : (⟨G.edge hpq⟩ : HoPoint _) ≅ f.point) :
    (⟨(G.image F.space).edge hpq⟩ : HoPoint (h'.isPinned.segal 1)) ≅ (F.arr f).point :=
  @asIso _ _ _ _ (G.imageAt F hpq α.hom) (h.isPinned.isIso_mapCell h'.isPinned F.space α.hom)

/-- The image of a degenerate side, followed by the comparison of identities. -/
def imageSide (hpq : p ≤ q) (τ : (⟨G.edge hpq⟩ : HoPoint _) ≅ (idArr o).point) :
    (⟨(G.image F.space).edge hpq⟩ : HoPoint (h'.isPinned.segal 1)) ≅ (idArr (F.obj o)).point :=
  G.imageIso F hpq τ ≪≫ asIso (F.idCell o)

variable {p' q' : P} {f₀ : MarkedArr h a o} {t : MarkedArr h a b} {g₀ : MarkedArr h b o}

/-- **Images of squares.** -/
theorem cell_squareCell (hpq : p ≤ q) (hqq' : q ≤ q') (hpp' : p ≤ p') (hp'q' : p' ≤ q')
    (α : (⟨G.edge hpq⟩ : HoPoint _) ≅ f₀.point)
    (τ : (⟨G.edge hqq'⟩ : HoPoint _) ≅ (idArr o).point)
    (θ : (⟨G.edge hpp'⟩ : HoPoint _) ≅ t.point) (β : (⟨G.edge hp'q'⟩ : HoPoint _) ≅ g₀.point) :
    F.cell (G.squareCell hpq hqq' hpp' hp'q' α τ θ β) ≫ F.compCell t g₀ =
      (G.image F.space).squareCell hpq hqq' hpp' hp'q' (G.imageIso F hpq α) (G.imageSide F hqq' τ)
        (G.imageIso F hpp' θ) (G.imageIso F hp'q' β) := by
  let U := G.sideIso hpq hqq' α τ
  have hU : G.imageAt F (hpq.trans hqq') U.hom =
      ((G.image F.space).sideIso hpq hqq' (G.imageIso F hpq α) (G.imageSide F hqq' τ)).hom := by
    change G.imageAt F _ (G.chainBracket hpq hqq' α.hom τ.hom ≫ (rightUnitorIso f₀).hom) =
      (G.image F.space).chainBracket hpq hqq' (G.imageAt F hpq α.hom)
          (G.imageAt F hqq' τ.hom ≫ F.idCell o) ≫ (rightUnitorIso (F.arr f₀)).hom
    refine (h.isPinned.mapCell_comp h'.isPinned F.space
      (hy := (rfl : mapPoint F.space (compArr f₀ (idArr o)).edge = _)) _ _).trans ?_
    change G.imageAt F _ (G.chainBracket hpq hqq' α.hom τ.hom) ≫
      F.cell (rightUnitorIso f₀).hom = _
    rw [F.cell_rightUnitorIso, ← Category.assoc, G.imageAt_chainBracket F hpq hqq',
      ← Category.assoc, chainBracket_horCell, Category.comp_id]
  refine (cancel_epi ((G.image F.space).sideIso hpq hqq' (G.imageIso F hpq α)
    (G.imageSide F hqq' τ)).hom).1 (Eq.trans ?_
      ((G.image F.space).sideIso_comp_squareCell hpq hqq' hpp' hp'q' _ _ _ _).symm)
  rw [← hU]
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (h.isPinned.mapCell_comp h'.isPinned F.space _ _).symm).trans ?_)
  exact (congrArg (fun u => G.imageAt F _ u ≫ F.compCell t g₀)
    (G.sideIso_comp_squareCell hpq hqq' hpp' hp'q' α τ θ β)).trans
      (G.imageAt_chainBracket F hpp' hp'q' θ.hom β.hom)

end SimplexFamily

end FusionFieldTheory.CosliceTwo
