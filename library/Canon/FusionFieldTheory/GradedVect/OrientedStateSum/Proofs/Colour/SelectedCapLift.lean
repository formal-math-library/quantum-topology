/-
The loops of caps over the colours of a selected point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.BaseTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactBase
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FamilyBase
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FamilyCurves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.PushedCapLoops
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedTheory
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Complete
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Main

/-!
# The loops of caps over the colours of a selected point

The lifts of a family of shifted cells are, read in the two-level lax coslice, theories of curves
over the pushed curves of the selected cap. When the loops of the lifts lift to parameters over
which squares with the sides of the selected cap are given, a map of the nerve of the group with
the arrows of these loops gives a family of theories of curves with the loops of caps over it.

## Main definitions

* `FusionFieldTheory.Colour.levelsCurves`: lifts as theories of curves of the coslice.
* `FusionFieldTheory.Colour.selectedCurves`: those of a family of lifts.

## Main results

* `FusionFieldTheory.Colour.levelsCurves_image`: **their image is constant.**
* `FusionFieldTheory.Colour.exists_capLift_of_image`: the loops of caps over any pushed cap.
* `FusionFieldTheory.Colour.exists_selectedCapLift`: **the loops of caps over the nerve.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace decalage
open CobordismLow.Local (model toPoint)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions directionSimplices forgetLast colouredFields)
open CobordismLow.DimensionTwo.DualPart
open HigherCat.NUpleSimplicialSpace (truncation)
open FusionFieldTheory.CircleValue (exactLifts exactBase curves joinCurves pointFrom unitVertices
  headRestrict tailRestrict rowTrack)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels pointIndex lifts proj)
open FusionFieldTheory.Extension (modelUnit)
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.TwoDim
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Colour

set_option backward.isDefEq.respectTransparency false

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {GZ : Canon.GammaSpace.{0} 3}

/-- The map of models along which caps are pushed. -/
abbrev targetPush
    (ρ : model (D ⋙ truncation 2 1) ⟶ Functor.uncurry.obj (CosliceTwo.firstTwo.obj GZ))
    (r : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj GZ) ⟶
      Functor.curry.obj (model (D ⋙ truncation 2 1))) :
    model (D ⋙ truncation 2 1) ⟶ model (Functor.curry.obj (model (D ⋙ truncation 2 1))) :=
  ρ ≫ Functor.uncurry.map (CosliceTwo.doubleUnit _ ≫ r) ≫ Canon.InjectiveReplacement.unit _

section Curves

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  (ρ : model B ⟶ Functor.uncurry.obj (CosliceTwo.firstTwo.obj GZ))
  {p : ((B.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {K : SSet.{0}}
  (W : joinCurves ⋙ tensorRight K ⟶ onLevels shiftLevels ⋙ model B)
  {φ : forgetLast ⋙ curves ⟶ model B}
  (hh : W ≫ headRestrict (model B) = pointFrom _ ≫ unitVertices B p)
  (ht : W ≫ tailRestrict (model B) = Canon.mapSpace.proj joinCurves K ≫ rowTrack φ)

/-- **Lifts as theories of curves** of the two-level lax coslice. -/
abbrev levelsCurves : K ⟶ coherentNat (forgetLast ⋙ curves)
    (Functor.uncurry.obj (CosliceTwo.familyObj (CosliceTwo.levels GZ))) :=
  exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫ rowTheories (CosliceTwo.firstRow GZ)

/-- **Their image is constant** at the pushed theory of curves. -/
theorem levelsCurves_image {B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (r : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj GZ) ⟶ B') :
    levelsCurves ρ W hh ht ≫ coherentNat.postcomp _
        (Functor.uncurry.map (CosliceTwo.forget GZ ≫ r)) =
      SSet.const ((Bridge.coherentNatIso (forgetLast ⋙ curves)
        (Functor.uncurry.obj B')).inv.app (op ⦋0⦌) (mapSpace.ofHom (φ ≫ ρ ≫
          Functor.uncurry.map (CosliceTwo.doubleUnit _ ≫ r) ≫
            Canon.InjectiveReplacement.unit (Functor.uncurry.obj B')))) := by
  rw [Category.assoc, Category.assoc, ← postcomp_rowTheories (firstRow_forget_comp GZ r)]
  have h := CircleValue.exactLifts_spec ρ W hh ht
  rw [← CircleValue.exactLifts_ι ρ W hh ht, SSet.comp_const] at h
  refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h).trans ((SSet.const_comp _ _).trans ?_)))
  rw [CircleValue.rowTheories_exactBase]

end Curves

variable {G : Type} [Group G]
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {t : fieldBord (frameType 2 2) ⟶ model (D ⋙ truncation 2 1)}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌}

/-- The theories of curves of the family of lifts in the two-level lax coslice. -/
abbrev selectedCurves (LF : LiftFamily u pp G)
    (ρ : model (D ⋙ truncation 2 1) ⟶ Functor.uncurry.obj (CosliceTwo.firstTwo.obj GZ)) :
    lifts (proj (D ⋙ truncation 2 1)) (rowsBase u) ⟶
      coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
        (Functor.uncurry.obj (CosliceTwo.familyObj (CosliceTwo.levels GZ))) :=
  levelsCurves ρ LF.joinCells LF.joinCells_head LF.joinCells_tail

/-- Loops lifting to parameters over which squares over a pushed cap are given give, over the
nerve of the group, the loops of caps over the pushed cap, for theories of curves over the pushed
ones. -/
theorem exists_capLift_of_image {C C' B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (Ψ : C ⟶ C')
    (hC : IsSymmetricMonoidalComplete C) (hCd : HasDuals C)
    (hC' : IsSymmetricMonoidalComplete C') (hC'd : HasDuals C')
    {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj B)) _⦋0⦌}
    {t : fieldBord (frameType 2 2) ⟶ model B}
    (ht : (restrictFields B).app (op ⦋0⦌) ((Bridge.coherentNatIso
        (fieldBord (frameType 2 2)) (Functor.uncurry.obj B)).inv.app
          (op ⦋0⦌) (mapSpace.ofHom t)) = (forgetColourTheory B).app (op ⦋0⦌) u)
    {g : planeRegular.toDiagram ⟶ model B} (htg : planeRegular.ι ≫ t = g)
    {pt : TwoDim.pointDiagram ⟶ model B}
    (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ pt)
    (he : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ pt)
    (hcut : planeInclusion ≫ g =
      Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
    (a : model B ⟶ model C') {L : SSet.{0}} [SSet.KanComplex L]
    (w₁ : L ⟶ coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C))
    (hw₀ : w₁ ≫ curveTheoriesMap Ψ = SSet.const (pushedCurves u a))
    (f : nerve (SingleObj G) ⟶ L) {b : L _⦋0⦌}
    (hs : f.app (op ⦋0⦌) ((CategoryTheory.Functor.const (Fin 1)).obj (SingleObj.star G)) = b)
    (l : G → (Δ[1] ⟶ L))
    (hf : ∀ γ : G, pathArrow (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from γ)))) =
        pathArrow (l γ⁻¹))
    {S : SSet.{0}} (π : S ⟶ L) (t₀ : S _⦋0⦌) (hπ : π.app (op ⦋0⦌) t₀ = b)
    (hl : ∀ γ, ∃ m : Δ[1] ⟶ S, (∀ i, intervalVertex i ≫ m = SSet.const t₀) ∧ m ≫ π = l γ)
    {point : TwoDim.pointDiagram ⟶ model C}
    (hW : Functor.whiskerRight emptyCurves.ι (tensorRight S) ≫
        strictHom (familyTheory (π ≫ w₁)) =
      Canon.mapSpace.proj _ S ≫ toPoint emptyCurves.toDiagram ≫ point)
    (s : directionSimplices _⦋0⦌) (σ : S ⟶ ((diagramCells (model C)) _⦋1⦌) _⦋1⦌)
    (hc : σ ≫ squareColumns (diagramCells (model _)) (op ⦋1⦌) =
      lift (SSet.const (pointCell point 0 1)) (SSet.const (pointCell point 0 1)))
    (hrows : σ ≫ squareRows (diagramCells (model _)) =
      lift (SSet.const (pointCell point 1 0))
        (lift (SSet.const ((topCut.app (op ⦋0⦌) (cornerSquare s)).1)) (𝟙 S) ≫
          (strictHom (familyTheory (π ≫ w₁))).app
            (CobordismLow.Local.Index.mk 1 (cellIndex 1 0))))
    {s₀ : (((diagramCells (model C')) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hσ : σ ≫ squaresMap Ψ = SSet.const s₀)
    (P₁ : SSet.Edge s₀ ((idleValue (t ≫ a)).app (op ⦋0⦌) (cornerSquare s)))
    (hP₁ : (squareRim (model _)).app (op ⦋1⦌) P₁.edge =
      (Rims (model _)).σ 0 ((squareRim (model _)).app (op ⦋0⦌) s₀))
    {g₂ : planeRegular.toDiagram ⟶ model C} {t₂ : fieldBord (frameType 2 2) ⟶ model C}
    (htg₂ : planeRegular.ι ≫ t₂ = g₂)
    (he₂ : emptyPlane.ι ≫ g₂ = toPoint emptyPlane.toDiagram ≫ point)
    (hcut₂ : planeInclusion ≫ g₂ = Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫
      strictHom ((π ≫ w₁).app (op ⦋0⦌) t₀))
    (ht₂ : (restrictFields C).app (op ⦋0⦌)
        ((Bridge.coherentNatIso (fieldBord (frameType 2 2)) (Functor.uncurry.obj
          C)).inv.app (op ⦋0⦌) (mapSpace.ofHom t₂)) =
      (forgetColourTheory C).app (op ⦋0⦌) ((π ≫ w₁).app (op ⦋0⦌) t₀))
    (P₂ : SSet.Edge (σ.app (op ⦋0⦌) t₀) ((idleValue t₂).app (op ⦋0⦌) (cornerSquare s)))
    (hP₂ : (squareRim (model _)).app (op ⦋1⦌) P₂.edge =
      (Rims (model _)).σ 0 ((squareRim (model _)).app (op ⦋0⦌) (σ.app (op ⦋0⦌) t₀))) :
    let x₁ := (strictCapPush C' u ht).app (op ⦋0⦌) (mapSpace.ofHom a)
    ∃ (φ : nerve (SingleObj G) ⟶ hoPullback (curveTheoriesMap Ψ) (SSet.const
        ((hoPullback.snd (restrictFields _) (forgetColourTheory _)).app (op ⦋0⦌) x₁) : Δ[0] ⟶ _))
      (z : (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋0⦌),
      φ ≫ hoPullback.fst _ _ = f ≫ w₁ ∧
      φ ≫ hoPullback.path _ _ = SSet.const ((pathSpace.const _).app (op ⦋0⦌)
        ((hoPullback.snd (restrictFields _) (forgetColourTheory _)).app (op ⦋0⦌) x₁)) ∧
      (∀ v : (nerve (SingleObj G)) _⦋0⦌,
        (hoFibreMap (capFamiliesMap_snd Ψ) x₁).app (op ⦋0⦌) z = φ.app (op ⦋0⦌) v) ∧
      SSet.π₀.mk ((hoPullback.fst (restrictFields C) _).app (op ⦋0⦌)
          ((hoPullback.fst (capFamiliesMap Ψ) _).app (op ⦋0⦌) z)) =
        SSet.π₀.mk ((Bridge.coherentNatIso _
          (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) (mapSpace.ofHom t₂)) ∧
      ∀ e : (nerve (SingleObj G)) _⦋1⦌,
        ∃ b : (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋1⦌,
          (∀ i, (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)).δ i b = z) ∧
            (hoFibreMap (capFamiliesMap_snd Ψ) x₁).app (op ⦋1⦌) b = φ.app (op ⦋1⦌) e := by
  intro x₁
  obtain ⟨hw, z, hz, hzt, hloop⟩ := exists_pushedCapLoops Ψ ht a hC hCd hC' hC'd hW hu htg he hcut
    (by rw [Category.assoc, hw₀, SSet.comp_const])
    s σ hc hrows hσ P₁ hP₁ t₀ htg₂ he₂ hcut₂ ht₂ P₂ hP₂
  have hu₁ : (hoPullback.snd (restrictFields _) (forgetColourTheory _)).app (op ⦋0⦌) x₁ =
      pushedCurves u a := by
    rw [← NatTrans.comp_app_apply, strictCapPush, hoPullback.lift_snd, NatTrans.comp_app_apply,
      mapSpace.precomp_ofHom]
  let N : L ⟶ hoPullback (curveTheoriesMap Ψ) (SSet.const
      ((hoPullback.snd (restrictFields _) (forgetColourTheory _)).app (op ⦋0⦌) x₁) : Δ[0] ⟶ _) :=
    hoPullback.lift (a := w₁) (b := SSet.stdSimplex.isTerminalObj₀.from _)
      ((hw₀.trans (congrArg SSet.const hu₁.symm)).trans (SSet.comp_const _ _).symm)
  have hN : π ≫ N = hoPullback.lift (a := π ≫ w₁)
      (b := SSet.stdSimplex.isTerminalObj₀.from S) (hw.trans (SSet.comp_const _ _).symm) :=
    (hoPullback.comp_lift _ _).trans
      (hoPullback.lift_congr _ rfl (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  obtain ⟨hz', hedge⟩ := loops_over_capFamilies Ψ hC hC' _ N f hs l hf π hπ hl z
    (by rw [hz, ← hN, NatTrans.comp_app_apply, hπ])
    (fun e he => by rw [hN]; exact hloop e he)
  exact ⟨f ≫ N, z, (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (hoPullback.lift_fst _)),
    by rw [Category.assoc, hoPullback.lift_path, ← Category.assoc w₁, hw₀, SSet.const_comp,
      SSet.comp_const, hu₁],
    fun v => hz'.trans (congrArg ((f ≫ N).app (op ⦋0⦌))
    (ComposableArrows.ext₀ (Subsingleton.elim _ _) :
      (CategoryTheory.Functor.const (Fin 1)).obj (SingleObj.star G) = v)), hzt, hedge⟩

/-- **The loops of caps over the colours of a selected point.** Let the loops of a family of lifts
lift to loops at `t₀` of parameters over which squares with the sides of the pushed cap are given.
Then over the nerve of the group, sent to the lifts by a map with the arrows of these loops, the
theories of curves of the lifts carry the loops of caps over the pushed cap. -/
theorem exists_selectedCapLift (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D)
    (hZ : GZ.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : Canon.IsInjectivelyFibrant GZ)
    (Φ : D ⟶ Bridge.ofGammaSpace GZ) (hΦ : ∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K))
    (r : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj GZ) ⟶
      Functor.curry.obj (model (D ⋙ truncation 2 1)))
    (hr : Functor.whiskerRight Φ (truncation 2 1) ≫
      CosliceTwo.doubleUnit (CosliceTwo.firstTwo.obj GZ) ≫ r = modelUnit (D ⋙ truncation 2 1))
    {ρ : model (D ⋙ truncation 2 1) ⟶ Functor.uncurry.obj (CosliceTwo.firstTwo.obj GZ)}
    (hρ : Canon.InjectiveReplacement.unit (Functor.uncurry.obj (D ⋙ truncation 2 1)) ≫ ρ =
      Functor.uncurry.map (Functor.whiskerRight Φ (truncation 2 1)))
    (ht : (restrictFields (D ⋙ truncation 2 1)).app (op ⦋0⦌) ((Bridge.coherentNatIso
        (fieldBord (frameType 2 2)) (Functor.uncurry.obj (D ⋙ truncation 2 1))).inv.app
          (op ⦋0⦌) (mapSpace.ofHom t)) =
      (forgetColourTheory (D ⋙ truncation 2 1)).app (op ⦋0⦌) u)
    {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
    (htg : planeRegular.ι ≫ t = g)
    {pt : TwoDim.pointDiagram ⟶ model (D ⋙ truncation 2 1)}
    (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ pt)
    (he : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ pt)
    (hcut : planeInclusion ≫ g =
      Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
    (LF : LiftFamily u pp G)
    (f : nerve (SingleObj G) ⟶ lifts (proj (D ⋙ truncation 2 1)) (rowsBase u))
    (hs : f.app (op ⦋0⦌) ((CategoryTheory.Functor.const (Fin 1)).obj (SingleObj.star G)) = LF.base)
    (hf : ∀ γ : G, pathArrow (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from γ)))) =
        pathArrow (circleProj ≫ LF.loop γ⁻¹))
    {S : SSet.{0}} (π : S ⟶ lifts (proj (D ⋙ truncation 2 1)) (rowsBase u))
    (t₀ : S _⦋0⦌) (hπ : π.app (op ⦋0⦌) t₀ = LF.base)
    (hl : ∀ γ, ∃ m : Δ[1] ⟶ S, (∀ i, intervalVertex i ≫ m = SSet.const t₀) ∧
      m ≫ π = circleProj ≫ LF.loop γ)
    {point : TwoDim.pointDiagram ⟶ model (CosliceTwo.familyObj (CosliceTwo.levels GZ))}
    (hW : Functor.whiskerRight emptyCurves.ι (tensorRight S) ≫
        strictHom (familyTheory (π ≫ selectedCurves LF ρ)) =
      Canon.mapSpace.proj _ S ≫ toPoint emptyCurves.toDiagram ≫ point)
    (s : directionSimplices _⦋0⦌)
    (σ : S ⟶ ((diagramCells (model (CosliceTwo.familyObj (CosliceTwo.levels GZ)))) _⦋1⦌) _⦋1⦌)
    (hc : σ ≫ squareColumns (diagramCells (model _)) (op ⦋1⦌) =
      lift (SSet.const (pointCell point 0 1)) (SSet.const (pointCell point 0 1)))
    (hrows : σ ≫ squareRows (diagramCells (model _)) =
      lift (SSet.const (pointCell point 1 0))
        (lift (SSet.const ((topCut.app (op ⦋0⦌) (cornerSquare s)).1)) (𝟙 S) ≫
          (strictHom (familyTheory (π ≫ selectedCurves LF ρ))).app
            (CobordismLow.Local.Index.mk 1 (cellIndex 1 0))))
    {s₀ : (((diagramCells (model (Functor.curry.obj (model (D ⋙ truncation 2 1))))) _⦋1⦌) _⦋1⦌)
      _⦋0⦌}
    (hσ : σ ≫ squaresMap (levelsForget r) = SSet.const s₀)
    (P₁ : SSet.Edge s₀ ((idleValue (t ≫ targetPush ρ r)).app (op ⦋0⦌) (cornerSquare s)))
    (hP₁ : (squareRim (model _)).app (op ⦋1⦌) P₁.edge =
      (Rims (model _)).σ 0 ((squareRim (model _)).app (op ⦋0⦌) s₀))
    {g₂ : planeRegular.toDiagram ⟶ model (CosliceTwo.familyObj (CosliceTwo.levels GZ))}
    {t₂ : fieldBord (frameType 2 2) ⟶ model (CosliceTwo.familyObj (CosliceTwo.levels GZ))}
    (htg₂ : planeRegular.ι ≫ t₂ = g₂)
    (he₂ : emptyPlane.ι ≫ g₂ = toPoint emptyPlane.toDiagram ≫ point)
    (hcut₂ : planeInclusion ≫ g₂ = Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫
      strictHom ((π ≫ selectedCurves LF ρ).app (op ⦋0⦌) t₀))
    (ht₂ : (restrictFields (CosliceTwo.familyObj (CosliceTwo.levels GZ))).app (op ⦋0⦌)
        ((Bridge.coherentNatIso (fieldBord (frameType 2 2)) (Functor.uncurry.obj
          (CosliceTwo.familyObj (CosliceTwo.levels GZ)))).inv.app (op ⦋0⦌) (mapSpace.ofHom t₂)) =
      (forgetColourTheory (CosliceTwo.familyObj (CosliceTwo.levels GZ))).app (op ⦋0⦌)
        ((π ≫ selectedCurves LF ρ).app (op ⦋0⦌) t₀))
    (P₂ : SSet.Edge (σ.app (op ⦋0⦌) t₀) ((idleValue t₂).app (op ⦋0⦌) (cornerSquare s)))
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
          (strictVertex (restrictFields _) _ ht))) ∧
      φ ≫ hoPullback.fst _ _ = f ≫ selectedCurves LF ρ ∧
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
  have hD₂ := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hD
  have hC := CosliceTwo.isSymmetricMonoidalComplete_levels hZ hZ'
  have hCd := CosliceTwo.hasDuals_levels hZ hZ'
    (hasDuals_of_isWeakEquivalence (by norm_num) hD
      (Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ) Φ hΦ hd)
  have hC' := CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hD₂
  have hC'd := hasDuals_curry_model hD₂
    (CobordismGeneral.Slices.hasDuals_truncation one_le_two hd)
  let W := LF.joinCells
  have hw₀ := levelsCurves_image ρ W LF.joinCells_head LF.joinCells_tail r
  have : SSet.KanComplex (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)) :=
    Codiagonal.kanComplex_lifts (Codiagonal.isSymmetricMonoidalComplete_under hD₂)
      (Codiagonal.isSymmetricMonoidalComplete_base
        (Codiagonal.isSymmetricMonoidalComplete_rowCells hD₂))
  obtain ⟨φ, z, hfst, hq, hz, hzt, hedge⟩ := exists_capLift_of_image (levelsForget r) hC hCd hC' hC'd ht
    htg
    hu
    he hcut (targetPush ρ r) (selectedCurves LF ρ) hw₀ f hs (fun γ => circleProj ≫ LF.loop γ) hf
    π t₀ hπ hl hW s σ hc hrows hσ P₁ hP₁ htg₂ he₂ hcut₂ ht₂ P₂ hP₂
  exact ⟨_, φ, z, π₀_mk_strictCapPush (modelUnit _) u ht
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC') _
    (unit_targetRetraction_comp hρ hr), hfst, hq, hz, hzt, hedge⟩

end FusionFieldTheory.Colour
