import Canon.CobordismLow.Framed.SquareCell
import Canon.Lemmas.CobordismLow.CirclePair
import Canon.Lemmas.CobordismLow.CircleTwistComposite
import Canon.Lemmas.CobordismLow.Companions.Canonical
import Canon.Lemmas.CobordismLow.Companions.Family
import Canon.Lemmas.CobordismLow.Companions.StructureRelabellings
import Canon.Lemmas.CobordismLow.Companions.Tensor

/-!
# Tests of the cells of squares

The cell of the identity square is the unitality square, cells paste along bijections and along
gluing and side by side, carry cells to their transfers and are comparisons between bordisms
of arcs; at the square exchanging two circles the cell carries a turn of the one circle to a
turn of the other, which is a different cell, so the exchange and the identity have different
cells.
-/

noncomputable section

open CategoryTheory Bicategory Set

namespace CobordismLow.SquareCellSanity

open FramedPoints FramedTwoCell TwistedCylinder
open FramedBordism (Relabelling SquareCore)

variable {X X' X'' Y Y' Y'' Z Z' : FramedPoints} {f : X ⟶ Y} {g : X' ⟶ Y'} {h : X'' ⟶ Y''}
  {k : Y ⟶ Z} {k' : Y' ⟶ Z'} {φ : X.Bijection X'} {ψ : Y.Bijection Y'} {φ' : X'.Bijection X''}
  {ψ' : Y'.Bijection Y''} {χ : Z.Bijection Z'}

/-- The identity square of a bordism gives the unitality square. -/
theorem coreCell_refl (f : X ⟶ Y) :
    f ◁ (unitCell Y).hom ≫ (coreCell (Bijection.refl X) (Bijection.refl Y)
        (SquareCore.ofMap (Relabelling.refl f).toFun)
        (SquareCore.isOver_ofMap (M := f) (N := f) (Relabelling.refl f))).hom =
      (idNat f).hom ≫ (unitCell X).hom ▷ f := by
  rw [coreCell_eq _ (Relabelling.refl f) rfl]
  exact squareCell_refl f

/-- The choice of a relabelling does not matter: every relabelling that agrees with a core on the
points of the bordism gives its cell, whatever it does elsewhere. -/
theorem coreCell_eq_of_eqOn {F : SurfaceSpace → SurfaceSpace}
    (h : SquareCore.IsOver φ ψ (SquareCore.ofMap F : SquareCore f g)) (r : Relabelling φ ψ f g)
    (hr : EqOn F r.toFun (FramedBordism.toSurface f).carrier) :
    coreCell φ ψ (SquareCore.ofMap F) h = squareCell r :=
  coreCell_eq h r (funext fun q ↦ hr q.2)

/-- The square of a bijection between identities gives the two unitors. -/
theorem coreCell_idPoints (φ : X.Bijection X') :
    (coreCell φ φ (SquareCore.ofMap (Relabelling.idPoints φ).toFun)
        (SquareCore.isOver_ofMap (M := 𝟙 X) (N := 𝟙 X') (Relabelling.idPoints φ))).hom =
      (λ_ (arcsHom φ)).hom ≫ (ρ_ (arcsHom φ)).inv := by
  rw [coreCell_eq _ (Relabelling.idPoints φ) rfl]
  exact squareCell_idPoints φ

/-- Squares over composable bijections paste. -/
theorem coreCell_trans (r : Relabelling φ ψ f g) (s : Relabelling φ' ψ' g h) :
    f ◁ (compCell ψ ψ').hom ≫ (coreCell (φ.trans φ') (ψ.trans ψ')
        (SquareCore.ofMap (r.trans s).toFun) (SquareCore.isOver_ofMap (r.trans s))).hom =
      (pasteNat (coreCell φ ψ (SquareCore.ofMap r.toFun) (SquareCore.isOver_ofMap r))
          (coreCell φ' ψ' (SquareCore.ofMap s.toFun) (SquareCore.isOver_ofMap s))).hom ≫
        (compCell φ φ').hom ▷ h := by
  rw [coreCell_eq _ (r.trans s) rfl, coreCell_eq _ r rfl, coreCell_eq _ s rfl]
  exact squareCell_trans r s

/-- A square carries a cell on one bordism to its transfer on the other. -/
theorem coreCell_naturality {M N : X ⟶ Y} {M' N' : X' ⟶ Y'} (r : Relabelling φ ψ M M')
    (r' : Relabelling φ ψ N N') (x : M ⟶ N) :
    x ▷ arcsHom ψ ≫ (coreCell φ ψ _ (SquareCore.isOver_ofMap r')).hom =
      (coreCell φ ψ _ (SquareCore.isOver_ofMap r)).hom ≫ arcsHom φ ◁ transfer r r' x := by
  rw [coreCell_eq _ r' rfl, coreCell_eq _ r rfl]
  exact squareCell_naturality r r' rfl

/-- Between bordisms of arcs, the cell of a square is the comparison of arcs. -/
theorem coreCell_eq_arcsComparison {α : X.Bijection Y} {β : X'.Bijection Y'}
    (hf : FramedBordism.IsArcsOver α f) (hg : FramedBordism.IsArcsOver β g)
    (r : Relabelling φ ψ f g) (h₁ : FramedBordism.IsArcsOver (α.trans ψ) (f ≫ arcsHom ψ))
    (h₂ : FramedBordism.IsArcsOver (α.trans ψ) (arcsHom φ ≫ g)) :
    coreCell φ ψ (SquareCore.ofMap r.toFun) (SquareCore.isOver_ofMap r) =
      arcsComparison h₁ h₂ := by
  obtain ⟨L, hL, ⟨a⟩⟩ := id hf
  obtain ⟨L', hL', ⟨b⟩⟩ := id hg
  rw [coreCell_eq _ r rfl, squareCell_eq_sheetCell a b r]
  exact (arcsComparison_eq_sheetCell h₁ h₂ _ _).symm

/-- Squares side by side give the union of their cells. -/
theorem coreCell_disjUnion {W W' : FramedPoints} {l : Z ⟶ W} {l' : Z' ⟶ W'}
    {ω : W.Bijection W'} (r : Relabelling φ ψ f g) (s : Relabelling χ ω l l') :
    sumHom f l ◁ (sumArcsCell ψ ω).hom ≫
        (coreCell (f := sumHom f l) (g := sumHom g l') _ _
          (SquareCore.ofMap (r.disjUnion s).toFun)
          (SquareCore.isOver_ofMap (r.disjUnion s))).hom =
      (compDisjUnionIso f l (arcsHom ψ) (arcsHom ω)).inv ≫
        sumHom₂ (coreCell φ ψ _ (SquareCore.isOver_ofMap r)).hom
          (coreCell χ ω _ (SquareCore.isOver_ofMap s)).hom ≫
        (compDisjUnionIso (arcsHom φ) (arcsHom χ) g l').hom ≫
        (sumArcsCell φ χ).hom ▷ sumHom g l' := by
  rw [coreCell_eq _ (r.disjUnion s) rfl, coreCell_eq _ r rfl, coreCell_eq _ s rfl]
  exact squareCell_disjUnion r s

/-- Squares of glued bordisms paste. -/
theorem coreCell_glue (r : Relabelling φ ψ f g) (s : Relabelling ψ χ k k') :
    (coreCell (f := f ≫ k) (g := g ≫ k') φ χ (SquareCore.ofMap (r.glue s).toFun)
        (SquareCore.isOver_ofMap (r.glue s))).hom =
      (α_ f k _).hom ≫
        f ◁ (coreCell ψ χ (SquareCore.ofMap s.toFun) (SquareCore.isOver_ofMap s)).hom ≫
        (α_ f _ k').inv ≫
          (coreCell φ ψ (SquareCore.ofMap r.toFun) (SquareCore.isOver_ofMap r)).hom ▷ k' ≫
            (α_ _ g k').hom := by
  rw [coreCell_eq _ (r.glue s) rfl, coreCell_eq _ r rfl, coreCell_eq _ s rfl]
  exact squareCell_glue r s

/-- The circle as a 1-morphism. -/
abbrev circleHom : empty ⟶ empty :=
  circle

/-- A turn of the circle. -/
abbrev turn : circleHom ⟶ circleHom :=
  FramedTwoCell.mk (fullTwist 1)

/-- The square exchanging two circles. -/
abbrev exchange : SquareCore (sumHom circleHom circleHom) (sumHom circleHom circleHom) :=
  SquareCore.ofMap (Relabelling.braid circleHom circleHom).toFun

/-- The square exchanging two circles lies over the exchange of their empty ends. -/
theorem isOver_exchange :
    SquareCore.IsOver (Bijection.braid empty empty) (Bijection.braid empty empty) exchange :=
  SquareCore.isOver_ofMap (Relabelling.braid circleHom circleHom)

/-- The exchange of two circles carries a turn of the first to a turn of the second. -/
theorem coreCell_exchange :
    sumHom₂ turn (𝟙 circleHom) ▷ arcsHom (Bijection.braid empty empty) ≫
        (coreCell _ _ exchange isOver_exchange).hom =
      (coreCell _ _ exchange isOver_exchange).hom ≫
        arcsHom (Bijection.braid empty empty) ◁ sumHom₂ (𝟙 circleHom) turn := by
  rw [coreCell_eq _ (Relabelling.braid circleHom circleHom) rfl]
  exact squareCell_naturality _ _ (transfer_braid turn (𝟙 circleHom))

/-- The identity square of the circle gives the unitality square. -/
theorem coreCell_circle :
    circleHom ◁ (unitCell empty).hom ≫ (coreCell (Bijection.refl empty) (Bijection.refl empty)
        (SquareCore.ofMap (Relabelling.refl circleHom).toFun)
        (SquareCore.isOver_ofMap (M := circleHom) (N := circleHom)
          (Relabelling.refl circleHom))).hom =
      (idNat circleHom).hom ≫ (unitCell empty).hom ▷ circleHom :=
  coreCell_refl circleHom

/-- Of two circles, a turn of the first is not a turn of the second. -/
theorem sumHom₂_turn_ne : sumHom₂ turn (𝟙 circleHom) ≠ sumHom₂ (𝟙 circleHom) turn := fun h ↦
  TwistedCylinder.not_isEquivalent_fullTwist one_ne_zero
    (isEquivalent_of_disjUnion_circles rfl rfl (FramedTwoCell.mk_eq_mk_iff.1 h))

/-- The exchange of two circles and their identity have different cells, though both lie over the
one bijection of the empty ends. -/
theorem coreCell_exchange_ne :
    ∃ h : SquareCore.IsOver (Bijection.braid empty empty) (Bijection.braid empty empty)
      (SquareCore.ofMap (M := sumHom circleHom circleHom) (N := sumHom circleHom circleHom)
        (Relabelling.refl (sumHom circleHom circleHom)).toFun),
    coreCell _ _ exchange isOver_exchange ≠ coreCell _ _ _ h := by
  have e₂ : Bijection.braid empty empty = Bijection.refl (empty.disjUnion empty) :=
    Bijection.ext fun x ↦ absurd x.2 (by simp [FramedPoints.empty, FramedPoints.disjUnion])
  have h : SquareCore.IsOver (Bijection.braid empty empty) (Bijection.braid empty empty)
      (SquareCore.ofMap (M := sumHom circleHom circleHom) (N := sumHom circleHom circleHom)
        (Relabelling.refl (sumHom circleHom circleHom)).toFun) := by
    rw [e₂]
    exact SquareCore.isOver_ofMap (Relabelling.refl _)
  refine ⟨h, fun e ↦ ?_⟩
  have k : sumHom₂ (𝟙 circleHom) turn ▷ arcsHom (Bijection.braid empty empty) ≫
      (coreCell _ _ _ h).hom = (coreCell _ _ _ h).hom ≫
        arcsHom (Bijection.braid empty empty) ◁ sumHom₂ (𝟙 circleHom) turn := by
    have key : ∀ (φ ψ : (empty.disjUnion empty).Bijection (empty.disjUnion empty))
        (_ : φ = Bijection.refl _) (_ : ψ = Bijection.refl _) (h : SquareCore.IsOver φ ψ
          (SquareCore.ofMap (M := sumHom circleHom circleHom) (N := sumHom circleHom circleHom)
            (Relabelling.refl (sumHom circleHom circleHom)).toFun)),
        sumHom₂ (𝟙 circleHom) turn ▷ arcsHom ψ ≫ (coreCell φ ψ _ h).hom =
          (coreCell φ ψ _ h).hom ≫ arcsHom φ ◁ sumHom₂ (𝟙 circleHom) turn := by
      rintro _ _ rfl rfl h
      rw [coreCell_eq h (Relabelling.refl _) rfl]
      exact squareCell_naturality _ _ (transfer_refl _)
    exact key _ _ e₂ e₂ h
  have l := coreCell_exchange
  rw [e] at l
  have w := (cancel_mono (coreCell _ _ _ h).hom).1 (l.trans k.symm)
  rw [e₂] at w
  refine sumHom₂_turn_ne ?_
  have u := (cancel_epi (sumHom circleHom circleHom ◁ (unitCell (empty.disjUnion empty)).hom)).2 w
  rw [Bicategory.whisker_exchange, Bicategory.whisker_exchange, cancel_mono,
    Bicategory.whiskerRight_id, Bicategory.whiskerRight_id] at u
  exact (cancel_epi _).1 ((cancel_mono _).1 (by simpa only [Category.assoc] using u))

end CobordismLow.SquareCellSanity

end
