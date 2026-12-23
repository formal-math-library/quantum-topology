/-
The loops of caps at a selected point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedCapEdge
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedCapLift
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedNerve

/-!
# The loops of caps at a selected point

At a selected point of the trivial cocycle the squares over the lifts whose image is that of the
selected square give the loops of caps over the nerve of the group: the plane theory of the point
has at the square of the cap the selected square up to a path, and the nerve maps to the lifts with
the loops of the member.

## Main results

* `FusionFieldTheory.Colour.exists_capLift_selected`: **the loops of caps over the nerve.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace decalage
open HigherCat.Bridge
open CobordismLow
open CobordismLow.Local (model toPoint)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions directionSimplices forgetLast colouredFields)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismGeneral.Values (planeVertex)
open HigherCat.NUpleSimplicialSpace (truncation)
open TensorCat
open FusionFieldTheory.Codiagonal (lifts proj)
open FusionFieldTheory.Extension (modelUnit)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim FusionFieldTheory.Powers
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Colour

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {P : TCPresentation k A}
  {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {hD₃ : IsSymmetricMonoidalComplete D}
  {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  {T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c : FinBimodCat k (FinTensorCat.vect k) E}
  (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)

variable {GZ : Canon.GammaSpace.{0} 3}

/-- The selected square in the model of the truncation, pushed along a map of models. -/
abbrev pushedSquare
    (a₁ : model (D ⋙ truncation 2 1) ⟶
      model (Functor.curry.obj (model (D ⋙ truncation 2 1)))) :
    (((diagramCells (model (Functor.curry.obj (model (D ⋙ truncation 2 1))))) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
  (((diagramCellsMap a₁).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (cornerBox S.corner)

/-- **The loops of caps at a selected point.** Squares over parameters of the lifts with the sides
of the cap and as image the selected square give the loops of caps over the nerve of the group. -/
theorem exists_capLift_selected (hω : ω = 1)
    (hF : ∀ n K, IsComponentInclusion (((Functor.whiskerRight ι (truncation 2 1)).app n).app K))
    (hd : HasDuals D)
    (hZ : GZ.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : Canon.IsInjectivelyFibrant GZ)
    (Φ : D ⟶ Bridge.ofGammaSpace GZ) (hΦ : ∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K))
    (r : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj GZ) ⟶
      Functor.curry.obj (model (D ⋙ truncation 2 1)))
    (hr : Functor.whiskerRight Φ (truncation 2 1) ≫
      CosliceTwo.doubleUnit (CosliceTwo.firstTwo.obj GZ) ≫ r = modelUnit (D ⋙ truncation 2 1))
    {ρ : model (D ⋙ truncation 2 1) ⟶ Functor.uncurry.obj (CosliceTwo.firstTwo.obj GZ)}
    (hρ : Canon.InjectiveReplacement.unit (Functor.uncurry.obj (D ⋙ truncation 2 1)) ≫ ρ =
      Functor.uncurry.map (Functor.whiskerRight Φ (truncation 2 1)))
    (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π)
    (hg : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π)
    (hcut : planeInclusion ≫ g =
      Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
    {T₀ : SSet.{0}} (l : T₀ ⟶ lifts (proj (D ⋙ truncation 2 1)) (rowsBase u))
    (t₀ : T₀ _⦋0⦌) (hl₀ : l.app (op ⦋0⦌) t₀ = S.lifting.base)
    (hl : ∀ γ, ∃ m : Δ[1] ⟶ T₀, (∀ i, intervalVertex i ≫ m = SSet.const t₀) ∧
      m ≫ l = circleProj ≫ S.lifting.loop γ)
    {point : TwoDim.pointDiagram ⟶ model (CosliceTwo.familyObj (CosliceTwo.levels GZ))}
    (hW : Functor.whiskerRight emptyCurves.ι (tensorRight T₀) ≫
        strictHom (familyTheory (l ≫ selectedCurves S.lifting ρ)) =
      Canon.mapSpace.proj _ T₀ ≫ toPoint emptyCurves.toDiagram ≫ point)
    (σ : T₀ ⟶ ((diagramCells (model (CosliceTwo.familyObj (CosliceTwo.levels GZ)))) _⦋1⦌) _⦋1⦌)
    (hc : σ ≫ squareColumns (diagramCells (model _)) (op ⦋1⦌) =
      lift (SSet.const (pointCell point 0 1)) (SSet.const (pointCell point 0 1)))
    (hrows : σ ≫ squareRows (diagramCells (model _)) =
      lift (SSet.const (pointCell point 1 0))
        (lift (SSet.const ((topCut.app (op ⦋0⦌) (cornerSquare planeVertex)).1)) (𝟙 T₀) ≫
          (strictHom (familyTheory (l ≫ selectedCurves S.lifting ρ))).app
            (CobordismLow.Local.Index.mk 1 (cellIndex 1 0))))
    (hσ : σ ≫ squaresMap (levelsForget r) = SSet.const (pushedSquare S (targetPush ρ r)))
    {g₂ : planeRegular.toDiagram ⟶ model (CosliceTwo.familyObj (CosliceTwo.levels GZ))}
    {t₂ : fieldBord (frameType 2 2) ⟶ model (CosliceTwo.familyObj (CosliceTwo.levels GZ))}
    (htg₂ : planeRegular.ι ≫ t₂ = g₂)
    (he₂ : emptyPlane.ι ≫ g₂ = toPoint emptyPlane.toDiagram ≫ point)
    (hcut₂ : planeInclusion ≫ g₂ = Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫
      strictHom ((l ≫ selectedCurves S.lifting ρ).app (op ⦋0⦌) t₀))
    (ht₂ : (restrictFields (CosliceTwo.familyObj (CosliceTwo.levels GZ))).app (op ⦋0⦌)
        ((Bridge.coherentNatIso (fieldBord (frameType 2 2)) (Functor.uncurry.obj
          (CosliceTwo.familyObj (CosliceTwo.levels GZ)))).inv.app (op ⦋0⦌) (mapSpace.ofHom t₂)) =
      (forgetColourTheory (CosliceTwo.familyObj (CosliceTwo.levels GZ))).app (op ⦋0⦌)
        ((l ≫ selectedCurves S.lifting ρ).app (op ⦋0⦌) t₀))
    (P₂ : SSet.Edge (σ.app (op ⦋0⦌) t₀) ((idleValue t₂).app (op ⦋0⦌) (cornerSquare planeVertex)))
    (hP₂ : (squareRim (model _)).app (op ⦋1⦌) P₂.edge =
      (Rims (model _)).σ 0 ((squareRim (model _)).app (op ⦋0⦌) (σ.app (op ⦋0⦌) t₀))) :
    ∃ (x₁ : (hoPullback (restrictFields _) (forgetColourTheory
        (Functor.curry.obj (model (D ⋙ truncation 2 1))))) _⦋0⦌)
      (φ : nerve (SingleObj G) ⟶ hoPullback (curveTheoriesMap (levelsForget r)) (SSet.const
        ((hoPullback.snd (restrictFields _) (forgetColourTheory _)).app (op ⦋0⦌) x₁) : Δ[0] ⟶ _))
      (z : (hoPullback (capFamiliesMap (levelsForget r)) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋0⦌),
      SSet.π₀.mk x₁ = SSet.π₀.mk ((fibreInclusion _
          (curveImage (modelUnit (D ⋙ truncation 2 1)) u)).app (op ⦋0⦌)
        ((fieldsFibreMap (modelUnit (D ⋙ truncation 2 1)) u).app (op ⦋0⦌)
          (strictVertex (restrictFields _) _ S.plane_restrict))) ∧
      (∃ f : nerve (SingleObj G) ⟶ lifts (proj (D ⋙ truncation 2 1)) (rowsBase u),
        f.app (op ⦋0⦌) ((CategoryTheory.Functor.const (Fin 1)).obj (SingleObj.star G)) =
            S.lifting.base ∧
          (∀ γ : G, pathArrow (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌)
            (ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from γ)))) =
              pathArrow (circleProj ≫ S.lifting.loop γ⁻¹)) ∧
          φ ≫ hoPullback.fst _ _ = f ≫ selectedCurves S.lifting ρ) ∧
      φ ≫ hoPullback.path _ _ = SSet.const ((pathSpace.const _).app (op ⦋0⦌)
        ((hoPullback.snd (restrictFields _) (forgetColourTheory _)).app (op ⦋0⦌) x₁)) ∧
      (∀ v : (nerve (SingleObj G)) _⦋0⦌,
        (hoFibreMap (capFamiliesMap_snd (levelsForget r)) x₁).app (op ⦋0⦌) z =
          φ.app (op ⦋0⦌) v) ∧
      SSet.π₀.mk ((hoPullback.fst (restrictFields _) _).app (op ⦋0⦌)
          ((hoPullback.fst (capFamiliesMap (levelsForget r)) _).app (op ⦋0⦌) z)) =
        SSet.π₀.mk ((Bridge.coherentNatIso _ (Functor.uncurry.obj
          (CosliceTwo.familyObj (CosliceTwo.levels GZ)))).inv.app (op ⦋0⦌) (mapSpace.ofHom t₂)) ∧
      ∀ e : (nerve (SingleObj G)) _⦋1⦌,
        ∃ a : (hoPullback (capFamiliesMap (levelsForget r))
            (SSet.const x₁ : Δ[0] ⟶ _)) _⦋1⦌,
          (∀ i, (hoPullback (capFamiliesMap (levelsForget r))
              (SSet.const x₁ : Δ[0] ⟶ _)).δ i a = z) ∧
            (hoFibreMap (capFamiliesMap_snd (levelsForget r)) x₁).app (op ⦋1⦌) a =
              φ.app (op ⦋1⦌) e := by
  obtain ⟨f, hs, hf⟩ := exists_map_nerve_selected S hω hF
  obtain ⟨P₁, hP₁⟩ := exists_idleEdge_map hC S.plane_cap (targetPush ρ r)
  obtain ⟨x₁, φ, z, hx₁, hfst, hq, hz, hzt, hedge⟩ := exists_selectedCapLift
    (G := G) (pp := pp) hD₃ hd hZ hZ' Φ hΦ r hr hρ S.plane_restrict
    S.plane_regular hu hg hcut S.lifting f hs hf l t₀ hl₀ hl hW planeVertex σ hc hrows hσ
    P₁ hP₁ htg₂ he₂ hcut₂ ht₂ P₂ hP₂
  exact ⟨x₁, φ, z, hx₁, ⟨f, hs, hf, hfst⟩, hq, hz, hzt, hedge⟩

end FusionFieldTheory.Colour
