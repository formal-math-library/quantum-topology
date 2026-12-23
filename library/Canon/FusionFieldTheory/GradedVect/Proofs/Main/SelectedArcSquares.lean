/-
The arrows of the closed arcs over the squares of the regular boundary.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.EmptyCollapse
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.HeadedLift
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.LiftedPairing
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.PointClass
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.RegularPairing
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedArcConjugates
import Canon.FusionFieldTheory.Proofs.LaxCoslice.NamedPairs

/-!
# The arrows of the closed arcs over the squares of the regular boundary

A lift of the regular boundary of `Vec_G^ω` out of the unit is realised in the undercategory over
the value of a theory of curves. For shifted cells of a lift of the theory with this object at the
point, the arrows of the closed arcs are conjugates of the cell of the two squares at the regular
boundary.

## Main results

* `FusionFieldTheory.exists_arcSquares`: **the arrows at the cap over the two squares.**
-/

open CategoryTheory Simplicial Opposite Canon.Bordism CobordismLow
open HigherCat hiding cellIndex pinned mapSpace decalage
open HigherCat.Bridge (pinned pinnedι mapPoint levelPoint levelMap vertexApp)
open TensorCat hiding IsInvertible
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (directionSimplices forgetLast)
open CobordismGeneral.Values (planeCapBoundary)
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Extension (targetMap modelMap toModel)
open FusionFieldTheory.Codiagonal (pointIndex unitLabel unitPoint labelMap_unitPoint decalage
  realiseUnder joinIndex joinRight joinRestrict onLevels shiftLevels lineIndex lineMap)
open FusionFieldTheory.CircleValue (curves joinCurves collapsedCurves headRestrict
  tailRestrict pointFrom unitVertices cylinderStart cylinderStop IsShiftedUpToPath rowBack
  emptyLine shiftedValue edgeSquare edgeTriangle arcCurve fromTotal)
open FusionFieldTheory.Dualizable FusionFieldTheory.Boundary
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim
open FusionFieldTheory.BicatCoslice (IsStrong homMk)
open Canon (mapSpace)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory

open TensorCat.FinTensorCat (vect)

universe w₁ w₂ v₁ v₂ u₁ u₂

/-- Squares under a named image of an object, with the coherence of the cell of their composite,
as squares under that image. -/
theorem exists_imageSquares {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] (Φ : B ⥤ᵖ D) {o : B} {p q : D} (h : Φ.obj o = p)
    {G₀ G₁ G₂ : BicatCoslice o} (r : G₀ ⟶ G₁) (t : G₁ ⟶ G₂) {c : p ⟶ q} {c' : q ⟶ p}
    {w : p ⟶ q} (β : c ⟶ w) (δ : w ≫ c' ⟶ 𝟙 p) {K : c ≫ c' ⟶ 𝟙 p}
    (hK : K = β ▷ c' ≫ δ)
    (k₀ : (BicatCoslice.map Φ h).obj G₀ ⟶ (⟨p, 𝟙 p⟩ : BicatCoslice p))
    (k₁ : (BicatCoslice.map Φ h).obj G₁ ⟶ (⟨q, w⟩ : BicatCoslice p))
    (k₂ : (BicatCoslice.map Φ h).obj G₂ ⟶ (⟨p, 𝟙 p⟩ : BicatCoslice p))
    (hk : IsStrong k₀ ∧ IsStrong k₁ ∧ IsStrong k₂)
    (hr : (BicatCoslice.map Φ h).map r ≫ k₁ =
      k₀ ≫ homMk (X := ⟨p, 𝟙 p⟩) (Y := ⟨q, w⟩) c ((λ_ c).hom ≫ β))
    (ht : (BicatCoslice.map Φ h).map t ≫ k₂ =
      k₁ ≫ homMk (X := ⟨q, w⟩) (Y := ⟨p, 𝟙 p⟩) c' δ) :
    ∃ (P : Φ.obj o ⟶ p) (P₁ : Φ.obj o ⟶ q) (β' : P ≫ c ⟶ P₁) (δ' : P₁ ≫ c' ⟶ P)
      (l₀ : (BicatCoslice.map Φ rfl).obj G₀ ⟶ ⟨p, P⟩)
      (l₁ : (BicatCoslice.map Φ rfl).obj G₁ ⟶ ⟨q, P₁⟩)
      (l₂ : (BicatCoslice.map Φ rfl).obj G₂ ⟶ ⟨p, P⟩),
      IsStrong l₀ ∧ IsStrong l₁ ∧ IsStrong l₂ ∧
        (BicatCoslice.map Φ rfl).map r ≫ l₁ =
          l₀ ≫ homMk (X := ⟨p, P⟩) (Y := ⟨q, P₁⟩) c β' ∧
        (BicatCoslice.map Φ rfl).map t ≫ l₂ =
          l₁ ≫ homMk (X := ⟨q, P₁⟩) (Y := ⟨p, P⟩) c' δ' ∧
        P ◁ K ≫ (ρ_ P).hom = (α_ P c c').inv ≫ β' ▷ c' ≫ δ' ∧
        ∀ {X : p ⟶ q} (ex : w ≅ X) {δ₁ : X ≫ c' ⟶ 𝟙 p}, δ = ex.hom ▷ c' ≫ δ₁ →
          ∃ γ : P ≫ X ≅ P₁, P ◁ (β ≫ ex.hom) ≫ γ.hom = β' ∧
            P ◁ δ₁ ≫ (ρ_ P).hom = (α_ _ _ _).inv ≫ γ.hom ▷ c' ≫ δ' := by
  subst h hK
  exact ⟨𝟙 _, w, _, δ, k₀, k₁, k₂, hk.1, hk.2.1, hk.2.2, hr, ht, by simp,
    fun {X} ex {δ₁} hδ₁ ↦ ⟨Bicategory.whiskerLeftIso (𝟙 _) ex.symm ≪≫ Bicategory.leftUnitor w,
      by simp, by subst hδ₁; simp⟩⟩

set_option backward.isDefEq.respectTransparency false

/-- **The pairing at named units.** A map out of a target with duals carries an object under the
unit to one of an exact pairing under any units which are the images of the units. -/
theorem exists_pairing_at_units {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) {hC' : IsSymmetricMonoidalComplete C'}
    (F : C ⟶ C') {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {a : LabelBicat hC oneLabel}
    (f : unitLabel p hC oneLabel ⟶ a) {U : ∀ r, LabelBicat hC' r}
    (h : ∀ r, (targetMap hC hC' F r).obj (unitLabel p hC r) = U r)
    (hU : ∀ {r r' : SegalGamma} (g : r ⟶ r'), (labelMap hC' g).obj (U r) = U r') :
    ∃ Y, Nonempty (ExactPairing (show gammaLevel (UnderUnits.diagram hU) 1 from
      (BicatCoslice.map (targetMap hC hC' F oneLabel) (h oneLabel)).obj ⟨a, f⟩) Y) := by
  obtain rfl : (fun r ↦ (targetMap hC hC' F r).obj (unitLabel p hC r)) = U := funext h
  exact CircleValue.exists_liftedPairing hC hd f F hU

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  {hC' : IsSymmetricMonoidalComplete C'}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model C'))}
  {k : Type} [Field k] (F : C ⟶ C') (R : TCReading k (LabelBicat hC' oneLabel))
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model C} {π : pointDiagram ⟶ model C}
  (hcut : planeInclusion ≫ g =
    Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
  (s : directionSimplices _⦋0⦌)

-- The composite of the lift, the pairing and the squares is one elaboration.
set_option maxHeartbeats 2000000 in
include hcut in
/-- **The arrows at the cap over the two squares.** For a lift of the theory with the realised
regular boundary at the point, and cells and arrows of the closed arcs as given for it by
`exists_arcMemberAt`, the classes at the cap are conjugates of the cell of the two squares, and
the halves of values at the head of these cells are conjugates of the two squares. -/
theorem exists_arcSquares (hd : HasDuals C)
    {L : levelPoint (pinned (diagramCells (model C))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
        (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)))
    (hLp : ∀ i : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      pinPoint (pointCell π 0 0))
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (ha : a.mark = pointCell π 0 0) {f₁ : a ⟶ b} {f₂ : b ⟶ a}
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model C))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model C))) L 1 2)
    -- the lift of the regular boundary, realised, and shifted cells of a lift over it
    (p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌) {a' : LabelBicat hC oneLabel}
    {f : unitLabel p hC oneLabel ⟶ a'} {x₀ : ((Codiagonal.obj (decalage C)).obj (1 : ℕ)).Obj}
    (hx₀ : hoCat.mk x₀ = (realiseUnder p hC oneLabel).obj ⟨a', f⟩)
    {v : (coherentNat curves (Functor.uncurry.obj (Codiagonal.obj (decalage C)))) _⦋0⦌}
    (hval : SSet.π₀.mk ((coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌) v) =
      SSet.π₀.mk x₀)
    {ej : joinIndex ⋙ Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj (decalage C))) ⟶ model (decalage C)}
    (hej : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ ej =
      Functor.whiskerLeft joinIndex (fromTotal (decalage C)) ≫ joinRestrict (decalage C))
    {gj : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C} (hgs : IsShiftedUpToPath gj)
    -- those cells on collapsed curves and the arrows of the closed arcs, as in `exists_arcMemberAt`
    {φ₀ : forgetLast ⋙ collapsedCurves ⟶ model C}
    {W₀ : joinIndex ⋙ collapsedCurves ⟶ onLevels shiftLevels ⋙ model C}
    {K₁ K₂ : joinCurves ⋙ MonoidalCategory.tensorRight (Δ[1] : SSet.{0}) ⟶
      onLevels shiftLevels ⋙ model C}
    {ζ : (collapsedCurves.obj (lineIndex 0 ⦋0⦌)) _⦋0⦌}
    {d : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    {Φ : (closedArcs : SSet.{0}) ⟶ arrowsInto (pinned (diagramCells (model C)) _⦋1⦌) d}
    {Gm : MonoidalCategoryStruct.tensorObj Δ[1] (closedArcs : SSet.{0}) ⟶
      (diagramCells (model C) _⦋2⦌) _⦋0⦌}
    {H : MonoidalCategoryStruct.tensorObj Δ[1] (closedArcs : SSet.{0}) ⟶
      (pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌}
    (hK₁₀ : cylinderStart joinCurves ≫ K₁ =
      Functor.whiskerLeft joinIndex (strictHom v) ≫ ej ≫ gj)
    (hK₁₂ : cylinderStop joinCurves ≫ K₁ = cylinderStart joinCurves ≫ K₂)
    (hK₂₂ : cylinderStop joinCurves ≫ K₂ = Functor.whiskerLeft joinIndex CircleValue.collapse ≫ W₀)
    (hφ₀ : Functor.whiskerLeft forgetLast CircleValue.collapse ≫ φ₀ = strictHom u)
    (hWh : W₀ ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (hWt : W₀ ≫ tailRestrict (model C) = Functor.whiskerRight joinRight collapsedCurves ≫ φ₀)
    (hq : ∀ {T : SSet.{0}} (k : T ⟶ emptyCurves.toDiagram.obj (Local.Index.mk 1 (cellIndex 0 0))),
      k ≫ emptyCurves.ι.app _ ≫ curves.map (rowBack 1 0) ≫ CircleValue.collapse.app _ =
        SSet.const ((collapsedCurves.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) ζ))
    (hτ : (Φ ≫ hoPullback.snd _ _) ≫
        ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
      closedArcs.ι ≫ (strictHom u).app (Local.Index.mk 1 (cellIndex 1 0)))
    (hτc : (Φ ≫ hoPullback.snd _ _) ≫ squareColumns (pinned (diagramCells (model C))) (op ⦋0⦌) =
      SSet.const (pinPoint (pointCell π 0 0), pinPoint (pointCell π 0 0)))
    (hd' : (((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌)).app _ d =
      (shiftedValue W₀ 1 0 0).app (op ⦋0⦌)
        ((collapsedCurves.map (lineMap 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌)
          ((collapsedCurves.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) ζ)))
    (hQ : Φ ≫ hoPullback.fst _ _ ≫
        ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋1⦌) =
      edgeSquare W₀ (arcCurve CircleValue.collapse))
    (hpath : Φ ≫ hoPullback.path _ _ = MonoidalClosed.curry
      (CartesianMonoidalCategory.lift H (SSet.const d)))
    (hH : H ≫ ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
      Gm ≫ sideFace (model C) 1 1)
    (hG₀ : pathSpace.incl _ 0 ≫ Gm = edgeTriangle W₀ (arcCurve CircleValue.collapse))
    (hG₁ : pathSpace.incl _ 1 ≫ Gm =
      edgeTriangle W₀ (arcCurve CircleValue.collapse) ≫ sideFace (model C) 1 0 ≫
        firstDegenerate (model C))
    (hGt : Gm ≫ sideFace (model C) 1 0 =
      CartesianMonoidalCategory.snd _ _ ≫ edgeTriangle W₀ (arcCurve CircleValue.collapse) ≫
        sideFace (model C) 1 0)
    (hHv : H ≫ vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2) =
      SSet.const (pinPoint (pointCell π 0 0)))
    {q₀ : ((pinned (diagramCells (model C)) _⦋0⦌) _⦋0⦌) _⦋0⦌}
    (hq₀ : SSet.π₀.mk q₀ = SSet.π₀.mk (pinPoint (pointCell π 0 0)))
    (hdv : ∀ i : Fin 2, (vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋0⦌) i).app _ d =
      ![q₀, pinPoint (pointCell π 0 0)] i)
    (hQv : ∀ i : Fin 2, Φ ≫ hoPullback.fst _ _ ≫
        vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋1⦌) i =
      SSet.const (((pinned (diagramCells (model C)) _⦋0⦌).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _ (![q₀, pinPoint (pointCell π 0 0)] i)))
    {i : (targetMap hC hC' F oneLabel).obj (unitLabel p hC oneLabel) ⟶ R.pt (vect k)}
    {j : R.pt (VecG.finTensorCat k ω) ⟶ (targetMap hC hC' F oneLabel).obj a'}
    (hi : IsInvertible i) (hj : IsInvertible j)
    (hf : Nonempty ((targetMap hC hC' F oneLabel).map f ≅
      i ≫ R.one (vectRegular (VecG.finTensorCat k ω)) ≫ j))
    -- the squares at the regular boundary
    {x : FinTensorCat.{0, 0, 1} k → LabelBicat hN oneLabel}
    {e : ∀ D, Bicategory.Equivalence ((toModelReading hN R).pt D) (x D)}
    {o : LabelBicat hN noLabel} (ux : ∀ D, TensorObj hN (x D) (x (vect k)) (x D))
    {zu : TripleObj hN (x (vect k)) (x (vect k)) (x (vect k))} {t : LabelBicat hN oneLabel}
    {wm : TensorObj hN (x (VecG.finTensorCat k ω)) (x (VecG.finTensorCat k ω).mop) (x E)}
    {wt : TensorObj hN (x E) (x (VecG.finTensorCat k ω)) t}
    {wt' : TensorObj hN (x (VecG.finTensorCat k ω)) (x E) t}
    {zt : TripleObj hN (x (VecG.finTensorCat k ω)) (x (VecG.finTensorCat k ω).mop)
      (x (VecG.finTensorCat k ω))}
    (hu : TripleObj.Bracketing zu (ux (vect k)) (ux (vect k)) (ux (vect k)) (ux (vect k)))
    (ht : TripleObj.Bracketing zt wm wt wm.swap wt')
    (hv : (labelMap hN (SegalGamma.unitHom oneLabel)).obj o = x (vect k))
    (hue : (labelMap hN (SegalGamma.unitHom twoLabel)).obj o = (ux (vect k)).pair)
    (hzu : (labelMap hN (SegalGamma.unitHom threeLabel)).obj o = zu.triple)
    (hx : ∀ D, (labelMap hN (gammaToZero 1)).obj (x D) = o ∧
      (labelMap hN inlLabel).obj (x D) = (ux D).pair ∧
      (labelMap hN inrLabel).obj (x D) = (ux D).swap.pair)
    {u₀ : x (vect k) ⟶ x (VecG.finTensorCat k ω)}
    (hu₁ : u₀ = ((toModelReading hN R).conj e).one (vectRegular (VecG.finTensorCat k ω)))
    {v₀ : x (vect k) ⟶ x (VecG.finTensorCat k ω).mop}
    (hv₁ : v₀ = ((toModelReading hN R).conj e).one (vectRegular (VecG.finTensorCat k ω).mop))
    {c : x (vect k) ⟶ x E} {ev : x E ⟶ x (vect k)} (hev : IsEvaluation wm.swap ev)
    (adjb : Bicategory.Adjunction
      ((TensorObj.bendBefore (ux (VecG.finTensorCat k ω)).swap wm.swap ev).obj v₀) u₀)
    (β : c ⟶ (TensorObj.tensor (ux (vect k)) wm.swap).obj (v₀, u₀))
    (ε₀ : (TensorObj.tensor (ux (vect k)) wm).obj (u₀, v₀) ≫ ev ⟶ 𝟙 (x (vect k)))
    (hzig : homMk (X := (⟨x (VecG.finTensorCat k ω), u₀⟩ : BicatCoslice (x (vect k))))
        (Y := ⟨t, (TensorObj.tensor (ux (vect k)) wt).obj
          ((TensorObj.tensor (ux (vect k)) wm).obj (u₀, v₀), u₀)⟩)
        ((TensorObj.tensor (ux (VecG.finTensorCat k ω)) wt').obj (𝟙 _, c))
        (bracketedCell hu ht (TensorObj.unitRightIso (ux (vect k)) (ux (VecG.finTensorCat k ω))
          (hx _).2.1 (hx _).2.1 (hx _).1 (hx _).1 hv) β u₀) ≫
      homMk (Y := ⟨x (VecG.finTensorCat k ω), u₀⟩)
        (evBesideSelf wt (ux (VecG.finTensorCat k ω)).swap ev)
        (closedCell wt (TensorObj.unitLeftIso (ux (vect k)) (ux (VecG.finTensorCat k ω)).swap
          ((hx _).2.2.trans (congrArg TensorObj.pair (swap_eq_self (ux (vect k)) o hue)))
          (hx _).2.2 (hx _).1 (hx _).1 hv) ε₀ u₀) =
      𝟙 (⟨x (VecG.finTensorCat k ω), u₀⟩ : BicatCoslice (x (vect k))))
    (hunit : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN (modelMap F)
        oneLabel).obj ((targetMap hC (Local.isSymmetricMonoidalComplete_curry_model hC)
          (toModel C) oneLabel).obj (unitLabel p hC oneLabel)) = x (vect k)) :
    ∃ (e₀ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC)
        hN (modelMap F) oneLabel).obj a) (x (vect k)))
      (e₁ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC)
        hN (modelMap F) oneLabel).obj b) (x E))
      (j₁ : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN (modelMap F)
        oneLabel).map f₁ ≅ (e₀.hom ≫ c) ≫ e₁.inv)
      (j₂ : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN (modelMap F)
        oneLabel).map f₂ ≅ e₁.hom ≫ ev ≫ e₀.inv),
      (∀ r : (HigherCat.mapSpace (pinned (diagramCells (model C)) _⦋1⦌)
          (edgeOf (pinned (diagramCells (model C))) L 0 2) d) _⦋0⦌,
        (sourceIncl (pinned (diagramCells (model C)) _⦋1⦌) d _).app (op ⦋0⦌) r =
            Φ.app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)) →
        ∀ v : (⟨edgeOf (pinned (diagramCells (model C))) L 0 2⟩ : HoPoint
            ((isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC)
              oneLabel).isPinned.segal 1)) ⟶ ⟨d⟩,
          HoPoint.arrow v =
              ⟨edgeOf (pinned (diagramCells (model C))) L 0 2, d, SSet.π₀.mk r⟩ →
          ∃ (g' : a ⟶ a) (ψ : f₁ ≫ f₂ ⟶ g')
            (o' : g'.point ⟶ (⟨d⟩ : HoPoint ((isMarked_label
              (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel).isPinned.segal 1)))
            (t' : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN (modelMap F)
              oneLabel).map g' ≅ e₀.hom ≫ 𝟙 _ ≫ e₀.inv),
            IsIso o' ∧
            v = bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide) (by decide)
                (eqToHom (congrArg HoPoint.mk h₁.symm)) (eqToHom (congrArg HoPoint.mk h₂.symm)) ≫
              (show (f₁ ≫ f₂).point ⟶ g'.point from ψ) ≫ o' ∧
            (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN (modelMap F)
                oneLabel).map₂ ψ ≫ t'.hom =
              (conjugateMapCompIso (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC)
                  hN (modelMap F) oneLabel) e₀ e₁ j₁ j₂).hom ≫
                e₀.hom ◁ (((β ≫ (exchangeIso (wm := wm)
                    (swap_eq_self (ux (vect k)) o hue) rfl).hom.app (v₀, u₀)) ▷ ev ≫ ε₀) ▷
                  e₀.inv)) ∧
      -- the halves at the same conjugations
      ∀ {Fa : a ⟶ a} {F₁ R₁ : a ⟶ b} (w : Fa ≫ R₁ ≅ F₁) {cf : f₁ ⟶ R₁} {cg : R₁ ≫ f₂ ⟶ 𝟙 a},
        Extension.IsRowValue W₀ q₀ (Extension.cutsAt (SimplexCategory.δ (2 : Fin 3))
          (topCurve CircleValue.collapse s)) (Fa ◁ cf ≫ w.hom) →
        Extension.IsRowValue W₀ q₀ (Extension.cutsAt (SimplexCategory.δ (0 : Fin 3))
          (topCurve CircleValue.collapse s))
          (w.inv ▷ f₂ ≫ (α_ _ _ _).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom) →
        ∃ m : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN (modelMap F)
            oneLabel).map R₁ ≅
              (e₀.hom ≫ (TensorObj.tensor (ux (vect k)) wm).obj (u₀, v₀)) ≫ e₁.inv,
          (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN (modelMap F)
              oneLabel).map₂ cf ≫ m.hom =
            j₁.hom ≫ (e₀.hom ◁ (β ≫ (exchangeIso (wm := wm)
              (swap_eq_self (ux (vect k)) o hue) rfl).hom.app (v₀, u₀))) ▷ e₁.inv ∧
          (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN (modelMap F)
              oneLabel).map₂ cg ≫ ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
                (modelMap F) oneLabel).mapId a).hom ≫ e₀.unit.hom ≫ e₀.hom ◁ (λ_ e₀.inv).inv =
            (conjugateMapCompIso (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC)
                hN (modelMap F) oneLabel) e₀ e₁ m j₂).hom ≫ e₀.hom ◁ (ε₀ ▷ e₀.inv) := by
  have hM := Local.isSymmetricMonoidalComplete_curry_model hC
  -- units in the model, the point named so that it is never unfolded, and the pairing over them
  obtain ⟨pp, hpp⟩ : ∃ pp : (((Functor.curry.obj (model C)).obj (0 : ℕ)).obj
      (op pointIndex)) _⦋0⦌,
      (((toModel C).app (0 : ℕ)).app (op pointIndex)).app (op ⦋0⦌) p = pp := ⟨_, rfl⟩
  have hU : ∀ r, (targetMap hC hM (toModel C) r).obj (unitLabel p hC r) =
      (⟨unitPoint _ pp r⟩ : LabelBicat hM r) := fun r ↦
    congrArg MarkedBicat.mk (Codiagonal.mapPoint_unitPoint_target (toModel C) hpp r)
  obtain ⟨Y, ⟨P⟩⟩ := exists_pairing_at_units hC hd (toModel C) f hU (hC' := hM)
    (labelMap_unitPoint pp hM)
  let := (UnderUnits.segalDiagram (U := fun r ↦ (⟨unitPoint _ pp r⟩ : LabelBicat hM r))
    (labelMap_unitPoint pp hM)).monoidalCategory
  let := (UnderUnits.segalDiagram (U := fun r ↦ (⟨unitPoint _ pp r⟩ : LabelBicat hM r))
    (labelMap_unitPoint pp hM)).symmetricCategory
  -- the halves of the circle, named by boxes
  obtain ⟨g₁, g₂, θ, kk, y, e₀₀, e₀₁, hs₀, ht₀, e₁₀, e₁₁, hs₁, ht₁, hyt, hys, hr, hs⟩ :=
    BicatCoslice.exists_namedPair (Local.isInjectivelyFibrant_model
        (Local.isTarget_of_isSymmetricMonoidalComplete hC))
      (isSegalSpace_cells_row hM oneLabel) (isSegalSpace_cells_column hM oneLabel)
      P.coevaluation' ((β_ _ Y).hom ≫ P.evaluation')
  obtain ⟨hpoint⟩ := CircleValue.nonempty_valueClass_iso hC (pp := pp) hpp hval hx₀ (hU oneLabel)
  have hclass : SSet.π₀.mk ((EdgePairs.read W₀ 1).app (op ⦋0⦌)
      (topCurve CircleValue.collapse s)) = SSet.π₀.mk y :=
    CircleValue.π₀_mk_read_topCurve hC p hej hgs hK₁₀ hK₁₂ hK₂₂ s pp P hpoint (Iso.refl _)
      (Iso.refl _) (Iso.refl _) e₀₀ e₀₁ hs₀ ht₀ e₁₀ e₁₁ hs₁ ht₁
      ((Category.comp_id _).trans (hr.symm.trans (Category.id_comp _).symm))
      ((Category.comp_id _).trans (hs.symm.trans (Category.id_comp _).symm)) y hyt hys
  -- the two squares in the model
  have hunit' : (targetMap hM hN (modelMap F) oneLabel).obj
      (⟨unitPoint _ pp oneLabel⟩ : LabelBicat hM oneLabel) = x (vect k) :=
    (congrArg (targetMap hM hN (modelMap F) oneLabel).obj (hU oneLabel)).symm.trans hunit
  obtain ⟨k₀, k₁, k₂, hk₀, hk₁, hk₂, hsq₁, hsq₂⟩ := exists_regularPairingSquares F R hi hj hf ux
    hu ht hv hue hzu hx hu₁ hv₁ hev adjb β ε₀ hzig
    (U₀ := fun r ↦ (⟨unitPoint _ pp r⟩ : LabelBicat hM r)) (labelMap_unitPoint pp hM)
    (hU oneLabel) hunit' P P.coevaluation' ((β_ _ Y).hom ≫ P.evaluation') (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨P₀, P₁, β', δ', l₀, l₁, l₂, hl₀, hl₁, hl₂, hq₁, hq₂, hK, hfac⟩ :=
    exists_imageSquares (targetMap hM hN (modelMap F) oneLabel) hunit' P.coevaluation'
      ((β_ _ Y).hom ≫ P.evaluation') β
      ((exchangeIso (wm := wm) (swap_eq_self (ux (vect k)) o hue) rfl).hom.app (v₀, u₀) ▷ ev ≫ ε₀)
      (K := (β ≫ (exchangeIso (wm := wm) (swap_eq_self (ux (vect k)) o hue) rfl).hom.app
        (v₀, u₀)) ▷ ev ≫ ε₀) (by simp)
      k₀ k₁ k₂ ⟨hk₀, hk₁, hk₂⟩ hsq₁ hsq₂
  rw [hr] at hq₁
  rw [hs] at hq₂
  obtain ⟨e₀, e₁, j₁, j₂, h, hhalf⟩ := exists_arcConjugates CircleValue.collapse ζ hC hcut hφ₀ s
    hq hWh hWt hL hLp ha h₁ h₂ hτ hτc hd' hQ hpath hH hG₀ hG₁ hGt hHv hq₀ hdv hQv
    (targetMap hM hN (modelMap F) oneLabel) y hclass hyt hys
    e₀₀ e₀₁ hs₀ ht₀ e₁₀ e₁₁ hs₁ ht₁ hl₀ hl₁ hl₂ hq₁ hq₂ _ hK
  obtain ⟨γ, hγ, hγ'⟩ := hfac
    ((exchangeIso (wm := wm) (swap_eq_self (ux (vect k)) o hue) rfl).app (v₀, u₀)) (δ₁ := ε₀) rfl
  refine ⟨e₀, e₁, j₁, j₂, h, ?_⟩
  intro Fa F₁ R₁ w cf cg hf' hg'
  exact BicatCoslice.HasConjugateHalves.of_values _ w (hhalf γ hγ hγ' hf' hg')


end FusionFieldTheory
