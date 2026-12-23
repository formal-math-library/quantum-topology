/-
Vertical gluings of representatives of 2-morphisms.
-/
import Canon.Lemmas.Bordism.BoundingRestrict
import Canon.Lemmas.Bordism.SignatureDisjointUnion
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Composite
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.CreaseSeams
import Canon.Lemmas.BordismPresentation.Signature.Proofs.TwoHomExists
import Canon.Lemmas.BordismPresentation.Signature.Stacked
import Canon.Lemmas.Manifold.ModelTopology

/-!
# Vertical gluings of representatives

Two representatives `x : f → g` and `y : g → h` of 2-morphisms are glued: over every vertical
gluing of their bordisms with stacked sides there is a representative whose bounding 4-manifold
is made of those of `x` and `y` glued along the bounding 3-manifold of `g`, with the crease
smoothed, so that each of its components still has a connected non-empty boundary.

## Main results

* `BordismB.CSig.exists_twoHom_isStackedGluing`, `BordismB.CSig.exists_isStackedGluing`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB.CSig

open ClosedOrientedManifold (empty)
open TwoBordism (stackLeft stackRight)
open BordismPresentation.Signature (IsStackedGluing exists_componentwise_gluing_of_seams)

variable {A B : Obj} {f g h : Hom A B}

/-- **Representatives have a stacked gluing over every stacked gluing of their bordisms.** -/
theorem exists_twoHom_isStackedGluing (x : TwoHom f g) (y : TwoHom g h)
    {Z : TwoBordism f.bordism h.bordism} {j₁ : x.bordism.carrier → Z.carrier}
    {j₂ : y.bordism.carrier → Z.carrier}
    (hZ : TwoBordism.IsVerticalGluing x.bordism y.bordism Z j₁ j₂)
    (gZ : Unoriented.BordismB.TwoBordism.IsVGluing stackLeft stackRight x.bordism.forget
      y.bordism.forget Z.forget j₁ j₂) :
    ∃ (C : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1)))
      (iS : f.bounding.carrier → C.carrier)
      (iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier)
      (iX : Z.carrier → C.carrier)
      (iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier)
      (iT : h.bounding.carrier → C.carrier)
      (hC : IsClosedUpBordism Z C iS iIn iX iOut iT)
      (W : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) C.carrier C.orientation)
      (hW : IsComponentwise fun p => W.collar (Manifold.halfLineMk 0, p))
      (i₁ : x.bounding.carrier → W.carrier) (i₂ : y.bounding.carrier → W.carrier),
      IsStackedGluing x y ⟨Z, C, iS, iIn, iX, iOut, iT, hC, W, hW⟩ j₁ j₂ i₁ i₂ := by
  obtain ⟨C, iS, iIn, iX, iOut, iT, Rx, Ry, nx, ny, rx, ry, hC, hA, hB, hP, pS, pX, pI, pO, qT,
    qX, qI, qO⟩ := exists_stacked_of_isVGluing x y hZ gZ
  have : IsEmpty (emptyBordism (empty 1) (empty 1)).carrier := inferInstanceAs (IsEmpty Empty)
  have := C.boundarylessManifold
  have : LocallyPathConnectedSpace
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) :=
    ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).locallyPathConnectedSpace
  have : LocallyConnectedSpace g.bounding.carrier :=
    ChartedSpace.locallyConnectedSpace
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) _
  have : LocallyConnectedSpace C.carrier :=
    ChartedSpace.locallyConnectedSpace
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) _
  obtain ⟨W, i₁, i₂, -, -, hW, hcw, hiU, hiV, -⟩ :=
    exists_componentwise_gluing_of_seams (F := g.bounding.carrier)
      (cU := Rx.targetCollar) (cV := Ry.sourceCollar) (cF := g.bounding.targetCollar)
      (oF := -g.bounding.orientation) (oF' := g.bounding.orientation)
      (uA := nx) (ιA := x.inclTarget) (ιB := y.inclSource) (vB := ny) (u := rx) (v := ry)
      hA.1 hB.1 (Manifold.Orientation.neg_neg _).symm hP.1
      Rx.isLocalDiffeomorph_targetCollar Rx.injective_targetCollar
      Ry.isLocalDiffeomorph_sourceCollar Ry.injective_sourceCollar
      g.bounding.isLocalDiffeomorph_targetCollar g.bounding.injective_targetCollar
      (boundary_eq_targetCollar g.bounding) g.componentwise
      x.bounding.isLocalDiffeomorph_collar x.bounding.injective_collar x.bounding.reverses_collar
      x.bounding.boundary_eq x.componentwise
      y.bounding.isLocalDiffeomorph_collar y.bounding.injective_collar y.bounding.reverses_collar
      y.bounding.boundary_eq y.componentwise
  have hl : ∀ {P : Type} {a : P → x.closed.carrier} {b : P → C.carrier},
      IsStackedPiece nx rx a b → ∀ p,
        W.collar (Manifold.halfLineMk 0, b p) = i₁ (x.boundaryIncl (a p)) := fun hab p => by
    obtain ⟨q, h₁, h₂⟩ := hab p
    rw [← h₁, ← h₂]
    exact hiU q
  have hr : ∀ {P : Type} {a : P → y.closed.carrier} {b : P → C.carrier},
      IsStackedPiece ny ry a b → ∀ p,
        W.collar (Manifold.halfLineMk 0, b p) = i₂ (y.boundaryIncl (a p)) := fun hab p => by
    obtain ⟨q, h₁, h₂⟩ := hab p
    rw [← h₁, ← h₂]
    exact hiV q
  exact ⟨C, iS, iIn, iX, iOut, iT, hC, W, hcw, i₁, i₂, hZ, gZ, hW, hl pS, hr qT, hl pX, hr qX,
    fun u p => ⟨hl pI (u, p), hr qI (u, p)⟩, fun u p => ⟨hl pO (u, p), hr qO (u, p)⟩⟩

/-- **Any two composable representatives have a stacked gluing.** -/
theorem exists_isStackedGluing (x : TwoHom f g) (y : TwoHom g h) :
    ∃ (z : TwoHom f h) (j₁ : x.bordism.carrier → z.bordism.carrier)
      (j₂ : y.bordism.carrier → z.bordism.carrier) (i₁ : x.bounding.carrier → z.bounding.carrier)
      (i₂ : y.bounding.carrier → z.bounding.carrier), IsStackedGluing x y z j₁ j₂ i₁ i₂ := by
  obtain ⟨Z, j₁, j₂, hZ, gZ⟩ := TwoBordism.exists_isVerticalGluing_isVGluing
    (TwoBordism.isGluing_stack A.manifold) (TwoBordism.isGluing_stack B.manifold) x.bordism
    y.bordism
  obtain ⟨C, iS, iIn, iX, iOut, iT, hC, W, hW, i₁, i₂, h'⟩ :=
    exists_twoHom_isStackedGluing x y hZ gZ
  exact ⟨⟨Z, C, iS, iIn, iX, iOut, iT, hC, W, hW⟩, j₁, j₂, i₁, i₂, h'⟩

end BordismB.CSig

end
