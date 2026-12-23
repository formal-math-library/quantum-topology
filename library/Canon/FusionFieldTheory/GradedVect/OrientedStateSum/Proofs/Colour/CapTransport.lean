/-
Loops of caps along a family of theories of curves.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.CapSquares
import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.IdleRims
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedNullTurn
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FamilyTransport

/-!
# Loops of caps along a family of theories of curves

The boundaries of a family of theories of curves which are a point on the empty curves are, on
the four sides, its values at the arc of the standard disc. So over such a family in the homotopy
fibre of a map of targets, a family of squares with those sides gives the loops of caps.

## Main results

* `FusionFieldTheory.Colour.curveBoundary_rimRestriction`: **the sides of a family.**
* `FusionFieldTheory.Colour.exists_capLoops`: **the loops of caps.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HigherBord Canon.Bordism HomotopicalAlgebra
open HigherCat hiding cellIndex pinned
open scoped SSet.modelCategoryQuillen
open CobordismLow.Opens (fieldBord)
open CobordismLow.Local (unitIndex part boundary model pointDiagram toPoint)
open CobordismLow.Slices (Directions directionSimplices forgetLast colouredFields)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.TwoDim
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Colour

set_option backward.isDefEq.respectTransparency false

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {T : SSet.{0}}

/-- The boundary of the standard disc as curves without colours. -/
def boundaryArcs :
    (part (boundary 1 unitIndex)).toDiagram ⟶ forgetLast ⋙ fieldBord (frameType 1 1) :=
  CobordismLow.Local.insertParam _ standardDiscVertex ≫
    pairingMap discRim.boundaryCurves discRim.boundaryCurves_natural ≫ forgetColour

variable (C) in
/-- The boundaries of theories of curves are restrictions along it. -/
theorem curveBoundary_eq_precomp :
    curveBoundary C =
      (Bridge.coherentNatIso _ _).hom ≫ mapSpace.precomp boundaryArcs (model C) := by
  rw [← Bridge.precomp_coherentNatIso, curveBoundary, rimBoundary, baseBoundary,
    lift_const_pair discRim.boundaryCurves discRim.boundaryCurves_natural standardDiscVertex
      (CobordismLow.Local.insertParam _ standardDiscVertex ≫
        pairingMap discRim.boundaryCurves discRim.boundaryCurves_natural) fun _ => rfl,
    boundaryArcs, ← Category.assoc (CobordismLow.Local.insertParam _ _),
    coherentNat.precomp_comp, Category.assoc]
  rfl

/-- The value of the boundary at a side is the curve of the standard disc there. -/
theorem sideMap_boundaryArcs {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌)
    (h : ¬Function.Surjective α.toOrderHom ∨ ¬Function.Surjective β.toOrderHom) :
    (((sideMap α β h ≫ boundaryArcs).app _).app (op ⦋0⦌))
        (𝟙 (CobordismLow.Local.Index.mk 1 (cellIndex a b))) =
      (faceCurves (sidePoint α β h)).app (op ⦋0⦌) standardDiscVertex := by
  refine congrArg (fun z => (forgetColour.app _).app (op ⦋0⦌)
    ((discRim.boundaryCurves _).app (op ⦋0⦌) z)) ?_
  exact Prod.ext (SSet.const_app_vertex (sidePoint α β h) standardDiscVertex).symm
    (SSet.const_app_vertex standardDiscVertex (sidePoint α β h))

/-- The sides of a family of boundaries of theories of curves. -/
theorem curveBoundary_sideValue
    (w : T ⟶ coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C))
    {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌)
    (h : ¬Function.Surjective α.toOrderHom ∨ ¬Function.Surjective β.toOrderHom) :
    w ≫ curveBoundary C ≫ sideValue (model C) α β h =
      lift (SSet.const ((faceCurves (sidePoint α β h)).app (op ⦋0⦌) standardDiscVertex)) (𝟙 T) ≫
        (strictHom (familyTheory w)).app (CobordismLow.Local.Index.mk 1 (cellIndex a b)) := by
  rw [curveBoundary_eq_precomp, strictHom_familyTheory, sideValue, ← sideMap_boundaryArcs α β h]
  simp only [Category.assoc]
  rw [← Category.assoc (mapSpace.precomp boundaryArcs _), ← Canon.mapSpace.precomp_comp,
    ← Category.assoc w]
  exact precomp_evalCorep_family _ _

/-- Off the top the sides of a family which is a point on the empty curves are the point. -/
theorem lift_const_faceCurves_not_top
    {w : T ⟶ coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)}
    {π : pointDiagram ⟶ model C}
    (hW : Functor.whiskerRight emptyCurves.ι (tensorRight T) ≫ strictHom (familyTheory w) =
      Canon.mapSpace.proj _ T ≫ toPoint emptyCurves.toDiagram ≫ π)
    {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌)
    (h : ¬Function.Surjective α.toOrderHom ∨ ¬Function.Surjective β.toOrderHom)
    (ht : ¬IsTopFace (squareFace α β)) :
    lift (SSet.const ((faceCurves (sidePoint α β h)).app (op ⦋0⦌) standardDiscVertex)) (𝟙 T) ≫
        (strictHom (familyTheory w)).app (CobordismLow.Local.Index.mk 1 (cellIndex a b)) =
      SSet.const (pointCell π a b) := by
  rw [faceCurves_not_top _ (by rwa [sidePoint_val]), SSet.const_app_vertex]
  have e := family_app_emptyCurves hW (SSet.const (emptyCurve (sidePoint α β h).1) : Δ[0] ⟶ _)
    fun L _ => emptyCurves.mem_map (SimplexCategory.const L.unop ⦋0⦌ 0).op
      (mem_emptyCurves_emptyCurve (sidePoint α β h).1)
  have := congrArg (lift (SSet.stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫ ·) e
  simpa [lift_whiskerRight_assoc, SSet.comp_const, pointCell] using this

/-- **The sides of a family.** On the four sides the boundaries of a family of theories of curves
which is a point on the empty curves are those of the idle square of the standard disc. -/
theorem curveBoundary_rimRestriction
    {w : T ⟶ coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)}
    {π : pointDiagram ⟶ model C}
    (hW : Functor.whiskerRight emptyCurves.ι (tensorRight T) ≫ strictHom (familyTheory w) =
      Canon.mapSpace.proj _ T ≫ toPoint emptyCurves.toDiagram ≫ π) :
    w ≫ curveBoundary C ≫ rimRestriction (model C) =
      lift (SSet.const (discSquares.app (op ⦋0⦌) standardDiscVertex)) (𝟙 T) ≫ idleRim hW := by
  refine hom_ext_rims ?_ ?_
  · rw [Category.assoc, Category.assoc, Category.assoc, rimRestriction_rows, idleRim_rows,
      comp_lift, comp_lift, comp_lift, curveBoundary_sideValue, curveBoundary_sideValue]
    refine congrArg₂ lift ?_ ?_
    · rw [SSet.comp_const]
      exact lift_const_faceCurves_not_top hW _ _ _
        fun h => absurd (h 0) (show ¬((0 : Fin 2) = 1) by decide)
    · rw [lift_whiskerRight_assoc, lift_whiskerRight_assoc, SSet.const_comp, SSet.const_comp]
      refine congrArg (fun x => lift (SSet.const x) (𝟙 T) ≫ _) ?_
      rw [faceCurves_top _ (by rw [sidePoint_val]; exact fun _ => rfl), sidePoint_val,
        ← discSquares_topCut]
      rfl
  · rw [Category.assoc, Category.assoc, Category.assoc, rimRestriction_columns, idleRim_columns,
      comp_lift, comp_lift, comp_lift, curveBoundary_sideValue, curveBoundary_sideValue,
      SSet.comp_const]
    exact congrArg₂ lift (lift_const_faceCurves_not_top hW _ _ _ (not_isTopFace_column 0))
      (lift_const_faceCurves_not_top hW _ _ _ (not_isTopFace_column 1))

section Family

variable {w : T ⟶ coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)}
  {π : pointDiagram ⟶ model C}
  (hW : Functor.whiskerRight emptyCurves.ι (tensorRight T) ≫ strictHom (familyTheory w) =
    Canon.mapSpace.proj _ T ≫ toPoint emptyCurves.toDiagram ≫ π)

include hW in
/-- **The sides of the squares of a theory of the plane over a member** of a family. -/
theorem idleValue_squareRim_member {g : planeRegular.toDiagram ⟶ model C}
    {t : fieldBord (frameType 2 2) ⟶ model C} (htg : planeRegular.ι ≫ t = g)
    (he : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π) (t₀ : T _⦋0⦌)
    (hcut : planeInclusion ≫ g = Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫
      strictHom (w.app (op ⦋0⦌) t₀)) :
    idleValue t ≫ squareRim (model C) = lift (𝟙 _) (SSet.const t₀) ≫ idleRim hW := by
  let f : (Δ[0] : SSet.{0}) ⟶ T := SSet.const t₀
  have hf : Functor.whiskerLeft (forgetLast ⋙ fieldBord (frameType 1 1))
      ((tensoringRight SSet.{0}).map f) ≫ strictHom (familyTheory w) =
        Canon.mapSpace.proj _ _ ≫ strictHom (w.app (op ⦋0⦌) t₀) := by
    rw [← strictHom_familyTheory_comp, SSet.const_comp, strictHom_familyTheory_const]
  have hW₀ : Functor.whiskerRight emptyCurves.ι (tensorRight (Δ[0] : SSet.{0})) ≫
      Canon.mapSpace.proj _ _ ≫ strictHom (w.app (op ⦋0⦌) t₀) =
        Canon.mapSpace.proj _ _ ≫ toPoint emptyCurves.toDiagram ≫ π := by
    have h := congrArg (Functor.whiskerLeft emptyCurves.toDiagram
      ((tensoringRight SSet.{0}).map f) ≫ ·) hW
    rw [← hf]
    refine Eq.trans ?_ (h.trans ?_)
    · rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ _) (NatTrans.ext (funext fun d => ?_))
      exact (whisker_exchange _ _).symm
    · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      ext d : 2
      exact whiskerLeft_fst _ _
  have e := idleRim_comp hW f hf hW₀
  rw [← idleValue_squareRim htg he hcut hW₀] at e
  have h := congrArg (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ·) e
  simp only [lift_fst_assoc, Category.id_comp, lift_whiskerLeft_assoc] at h
  simpa only [f, SSet.comp_const] using h.symm

/-- A family of squares with the sides of an idle square has its sides. -/
theorem squareRim_eq_idleRim (σ : T ⟶ ((diagramCells (model C)) _⦋1⦌) _⦋1⦌)
    (s : (idleSquares : SSet.{0}) _⦋0⦌)
    (hc : σ ≫ squareColumns (diagramCells (model C)) (op ⦋1⦌) =
      lift (SSet.const (pointCell π 0 1)) (SSet.const (pointCell π 0 1)))
    (hr : σ ≫ squareRows (diagramCells (model C)) =
      lift (SSet.const (pointCell π 1 0))
        (lift (SSet.const ((topCut.app (op ⦋0⦌) s).1)) (𝟙 T) ≫ (strictHom (familyTheory w)).app
          (CobordismLow.Local.Index.mk 1 (cellIndex 1 0)))) :
    σ ≫ squareRim (model C) = lift (SSet.const s) (𝟙 T) ≫ idleRim hW := by
  refine hom_ext_rims ?_ ?_
  · rw [Category.assoc, Category.assoc, rimRestriction_rows, squareBoundary_rows,
      Category.assoc, idleRim_rows, hr, comp_lift, SSet.comp_const, lift_whiskerRight_assoc,
      lift_whiskerRight_assoc, SSet.const_comp, SSet.const_comp]
    rfl
  · rw [Category.assoc, Category.assoc, rimRestriction_columns, squareBoundary_columns,
      Category.assoc, idleRim_columns, hc, comp_lift, SSet.comp_const]

variable (Ψ : C ⟶ C')
  {u₁ : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C')) _⦋0⦌}
  (hw : w ≫ curveTheoriesMap Ψ = SSet.const u₁)

include hW hw in
/-- The sides of the image family are those of the squares of a theory of the plane over the
image. -/
theorem idleRim_image {g : planeRegular.toDiagram ⟶ model C'}
    {t : fieldBord (frameType 2 2) ⟶ model C'} (htg : planeRegular.ι ≫ t = g)
    (he : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π ≫
      Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ))
    (hcut : planeInclusion ≫ g =
      Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u₁) :
    idleRim hW ≫ mapSpace.postcomp _ (Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ)) =
      fst _ _ ≫ idleValue t ≫ squareRim (model C') := by
  have hW₁ : strictHom (familyTheory w) ≫ Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ) =
      Canon.mapSpace.proj _ T ≫ strictHom u₁ := by
    rw [← strictHom_familyTheory_postcomp, hw, strictHom_familyTheory_const]
  have hW' : Functor.whiskerRight emptyCurves.ι (tensorRight T) ≫
      Canon.mapSpace.proj _ T ≫ strictHom u₁ =
        Canon.mapSpace.proj _ T ≫ toPoint emptyCurves.toDiagram ≫ π ≫
          Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ) := by
    rw [← hW₁, reassoc_of% hW]
  rw [idleRim_postcomp hW _ hW₁ hW']
  exact (idleValue_squareRim htg he hcut hW').symm

end Family

/-- The disc square of a strict cap is the square of its theory of the plane. -/
theorem exists_curveSquare_of_strictCap
    {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌}
    {g : planeRegular.toDiagram ⟶ model C} {π : pointDiagram ⟶ model C}
    (he : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π)
    {t : fieldBord (frameType 2 2) ⟶ model C} (htg : planeRegular.ι ≫ t = g)
    (ht : (restrictFields C).app (op ⦋0⦌) ((Bridge.coherentNatIso _
        (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) (mapSpace.ofHom t)) =
      (forgetColourTheory C).app (op ⦋0⦌) u) :
    ∃ q : (CurveSquares C) _⦋0⦌,
      (pullback.fst (squareBoundary (model C)) (curveBoundary C)).app (op ⦋0⦌) q =
          (idleValue t).app (op ⦋0⦌) (discSquares.app (op ⦋0⦌) standardDiscVertex) ∧
        (pullback.snd (squareBoundary (model C)) (curveBoundary C)).app (op ⦋0⦌) q = u ∧
        (capRimValue C).app (op ⦋0⦌)
            ((fibreInclusion C u).app (op ⦋0⦌) (strictVertex (restrictFields C) _ ht)) =
          (squaresRim C).app (op ⦋0⦌) q := by
  obtain ⟨z, hz, hzd⟩ := exists_strictDiscValue_eq he htg ht
  obtain ⟨q, hq, hqr⟩ := exists_curveSquare_of_strictDiscValue _ z hzd
  refine ⟨q, ?_, ?_, hqr⟩
  · rw [hq, hz]
    exact (idleValue_app t discCell _
      (insertParam_cellMap_app discMap standardDiscVertex).symm).symm
  · have h := congrArg ((hoPullback.snd _ _).app (op ⦋0⦌)) hqr
    rw [← NatTrans.comp_app_apply (capRimValue C), capRimValue_snd,
      ← NatTrans.comp_app_apply (squaresRim C), squaresRim_snd] at h
    refine h.symm.trans ?_
    rw [← NatTrans.comp_app_apply, fibreInclusion, hoPullback.map_snd, NatTrans.comp_app_apply,
      SSet.const_app_vertex]

/-- The boundary of a square of a theory of curves is that of the theory. -/
theorem squareBoundary_curveSquare (q : (CurveSquares C) _⦋0⦌) :
    (squareBoundary (model C)).app (op ⦋0⦌)
        ((pullback.fst (squareBoundary (model C)) (curveBoundary C)).app (op ⦋0⦌) q) =
      (curveBoundary C).app (op ⦋0⦌)
        ((pullback.snd (squareBoundary (model C)) (curveBoundary C)).app (op ⦋0⦌) q) := by
  suffices H : ∀ {X Y B : SSet.{0}} (f : X ⟶ B) (g : Y ⟶ B) (q : (pullback f g) _⦋0⦌),
      f.app (op ⦋0⦌) ((pullback.fst f g).app (op ⦋0⦌) q) =
        g.app (op ⦋0⦌) ((pullback.snd f g).app (op ⦋0⦌) q) from H _ _ q
  intro X Y B f g q
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.condition]

variable (Ψ : C ⟶ C')

/-- **Loops of caps from a family of squares over the boundaries.** Let a family of squares in
the homotopy fibre at the square `q₁` of a cap lie over the boundaries of a family `w` of theories
of curves, and at `t₀` be joined over the boundary to the square `q₂` of a cap over `w t₀`. Then a
point of the homotopy fibre of caps lies over the value of `w` at `t₀` and has loops over the
values at all loops at `t₀`. -/
theorem exists_capLoops_of_squares (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hC' : IsSymmetricMonoidalComplete C') (hD' : HasDuals C')
    {w : T ⟶ coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)}
    (x₁ : (hoPullback (restrictFields C') (forgetColourTheory C')) _⦋0⦌)
    (hw : w ≫ curveTheoriesMap Ψ = SSet.const
      ((hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) x₁))
    {q₁ : (CurveSquares C') _⦋0⦌}
    (hq₁u : (pullback.snd (squareBoundary (model C')) (curveBoundary C')).app (op ⦋0⦌) q₁ =
      (hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) x₁)
    (hq₁r : (capRimValue C').app (op ⦋0⦌) x₁ = (squaresRim C').app (op ⦋0⦌) q₁)
    {s₁ : (((diagramCells (model C')) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hq₁ : (pullback.fst (squareBoundary (model C')) (curveBoundary C')).app (op ⦋0⦌) q₁ = s₁)
    (t₀ : T _⦋0⦌) (x₂ : (hoPullback (restrictFields C) (forgetColourTheory C)) _⦋0⦌)
    {q₂ : (CurveSquares C) _⦋0⦌}
    (hq₂u : (pullback.snd (squareBoundary (model C)) (curveBoundary C)).app (op ⦋0⦌) q₂ =
      w.app (op ⦋0⦌) t₀)
    (hq₂r : (capRimValue C).app (op ⦋0⦌) x₂ = (squaresRim C).app (op ⦋0⦌) q₂)
    (a : T ⟶ hoPullback (squaresMap Ψ) (SSet.const s₁ : Δ[0] ⟶ _))
    (h : (w ≫ curveBoundary C) ≫ boundariesMap Ψ = SSet.stdSimplex.isTerminalObj₀.from T ≫
      SSet.const ((squareBoundary (model C')).app (op ⦋0⦌) s₁))
    (ha : a ≫ hoFibreMapTo (squareBoundary_squaresMap Ψ) rfl = hoPullback.lift h)
    (Q : (((diagramCells (model C)) _⦋1⦌) _⦋1⦌) _⦋1⦌)
    (hQ : (squareBoundary (model C)).app (op ⦋1⦌) Q =
      (mapSpace (part (boundary 1 unitIndex)).toDiagram (model C)).σ 0
        ((w ≫ curveBoundary C).app (op ⦋0⦌) t₀))
    (hQ₁ : (((diagramCells (model C)) _⦋1⦌) _⦋1⦌).δ 1 Q =
      (hoPullback.fst _ _).app (op ⦋0⦌) (a.app (op ⦋0⦌) t₀))
    (hQ₀ : (((diagramCells (model C)) _⦋1⦌) _⦋1⦌).δ 0 Q =
      (pullback.fst (squareBoundary (model C)) (curveBoundary C)).app (op ⦋0⦌) q₂) :
    let φ : T ⟶ hoPullback (curveTheoriesMap Ψ) (SSet.const
        ((hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) x₁) :
          Δ[0] ⟶ _) :=
      hoPullback.lift (a := w) (b := SSet.stdSimplex.isTerminalObj₀.from T)
        (hw.trans (SSet.comp_const _ _).symm)
    ∃ z : (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋0⦌,
      (hoFibreMap (capFamiliesMap_snd Ψ) x₁).app (op ⦋0⦌) z = φ.app (op ⦋0⦌) t₀ ∧
        SSet.π₀.mk ((hoPullback.fst (capFamiliesMap Ψ) _).app (op ⦋0⦌) z) = SSet.π₀.mk x₂ ∧
        ∀ e : T _⦋1⦌, (∀ i, T.δ i e = t₀) →
          ∃ a : (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋1⦌,
            (∀ i, (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)).δ i a = z) ∧
              (hoFibreMap (capFamiliesMap_snd Ψ) x₁).app (op ⦋1⦌) a = φ.app (op ⦋1⦌) e := by
  intro φ
  obtain ⟨r₁, hr₁, hr₁u⟩ := exists_lift_hoFibre_pullback (squareBoundary_squaresMap Ψ)
    (curveBoundary_boundariesMap Ψ) q₁ hq₁ hq₁u rfl
    ((congrArg _ hq₁u.symm).trans ((squareBoundary_curveSquare q₁).symm.trans (congrArg _ hq₁)))
    a φ (by rw [ha, hoPullback.lift_map])
  let r := r₁ ≫ hoFibreMapTo (squaresRim_rimSquaresMap Ψ).symm hq₁r.symm
  let p := hoFibreMap (capFamiliesMap_snd Ψ) x₁
  let θ := hoFibreMap (capFamiliesMap_capRimValue Ψ) x₁
  let p' := hoFibreMapTo (rimSquaresMap_snd Ψ).symm
    (x := (capRimValue C').app (op ⦋0⦌) x₁)
    (w := (hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) x₁)
    (by rw [← NatTrans.comp_app_apply, capRimValue_snd])
  have hr : r ≫ p' = φ := by
    rw [← hr₁u, Category.assoc]
    exact congrArg (r₁ ≫ ·) (hoFibreMapTo_comp _ _ _ squaresRim_snd squaresRim_snd _ _ _)
  have hθ : θ ≫ p' = p := hoFibreMap_comp_map _ _ _ _ _ _ capRimValue_snd capRimValue_snd
  -- instances
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d => (hC.2 d.1).2.1 d.2.unop
  have hK' : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C').obj d) :=
    fun d => (hC'.2 d.1).2.1 d.2.unop
  have (X : CobordismLow.Local.Diagram 2) :
      SSet.KanComplex (coherentNat X (Functor.uncurry.obj C)) :=
    Bridge.kanComplex_coherentNat X hK
  have (X : CobordismLow.Local.Diagram 2) :
      SSet.KanComplex (coherentNat X (Functor.uncurry.obj C')) :=
    Bridge.kanComplex_coherentNat X hK'
  have := kanComplex_stdSimplex_zero.{0}
  have := kanComplex_hoPullback (coherentNat.precomp (part (boundary 1 unitIndex)).ι
    (Functor.uncurry.obj C)) (𝟙 _)
  have := kanComplex_hoPullback (coherentNat.precomp (part (boundary 1 unitIndex)).ι
    (Functor.uncurry.obj C')) (𝟙 _)
  have : SSet.KanComplex (RimSquares C) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (RimSquares C') := kanComplex_hoPullback _ _
  have := kanComplex_hoPullback (rimSquaresMap Ψ)
    (SSet.const ((capRimValue C').app (op ⦋0⦌) x₁) : Δ[0] ⟶ _)
  have : Fibration (hoPullback.snd (restrictFields C) (forgetColourTheory C)) :=
    fibration_hoPullback_snd _ _
  have : Fibration (hoPullback.snd (restrictFields C') (forgetColourTheory C')) :=
    fibration_hoPullback_snd _ _
  have : Fibration (hoPullback.snd (hoPullback.snd (coherentNat.precomp
      (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C)) (𝟙 _))
        (forgetColourTheory C ≫ rimBoundary C)) := fibration_hoPullback_snd _ _
  have : Fibration (hoPullback.snd (hoPullback.snd (coherentNat.precomp
      (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C')) (𝟙 _))
        (forgetColourTheory C' ≫ rimBoundary C')) := fibration_hoPullback_snd _ _
  have : Fibration p := fibration_hoPullback_map _ _ _ _ _
  have : Fibration p' := fibration_hoPullback_map _ _ _ _ _
  -- a cap over the value at `t₀`
  let qa : (CurveSquares C) _⦋0⦌ := (hoPullback.fst _ _).app (op ⦋0⦌) (r₁.app (op ⦋0⦌) t₀)
  have hq : SSet.π₀.mk qa = SSet.π₀.mk q₂ := by
    have ea : r₁ ≫ hoPullback.fst _ _ ≫ pullback.fst _ _ = a ≫ hoPullback.fst _ _ := by
      rw [← hr₁, Category.assoc, hoPullback.map_fst]
    have hfa : (pullback.fst (squareBoundary (model C)) (curveBoundary C)).app (op ⦋0⦌) qa =
        (hoPullback.fst _ _).app (op ⦋0⦌) (a.app (op ⦋0⦌) t₀) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app ea (op ⦋0⦌)) t₀
    have hua : (pullback.snd (squareBoundary (model C)) (curveBoundary C)).app (op ⦋0⦌) qa =
        w.app (op ⦋0⦌) t₀ := by
      have eu : r₁ ≫ hoPullback.fst _ _ ≫ pullback.snd _ _ = w :=
        calc r₁ ≫ hoPullback.fst _ _ ≫ pullback.snd _ _ = φ ≫ hoPullback.fst _ _ := by
              rw [← hr₁u, Category.assoc, hoPullback.map_fst]
          _ = w := hoPullback.lift_fst _
      exact ConcreteCategory.congr_hom (NatTrans.congr_app eu (op ⦋0⦌)) t₀
    let L : Δ[1] ⟶ CurveSquares C :=
      pullback.lift (SSet.yonedaEquiv.symm Q) (SSet.const (w.app (op ⦋0⦌) t₀)) (by
        rw [SSet.yonedaEquiv_symm_comp, hQ, yonedaEquiv_symm_σ, SSet.const_comp]
        rfl)
    have hLend : ∀ (j : Fin 2) (q : (CurveSquares C) _⦋0⦌),
        (pullback.fst (squareBoundary (model C)) (curveBoundary C)).app (op ⦋0⦌) q =
          (((diagramCells (model C)) _⦋1⦌) _⦋1⦌).δ j Q →
        (pullback.snd (squareBoundary (model C)) (curveBoundary C)).app (op ⦋0⦌) q =
          w.app (op ⦋0⦌) t₀ →
          SSet.stdSimplex.δ j ≫ L = SSet.const q := fun j q h h' => by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_zero, SSet.const_comp, h]
      · rw [Category.assoc, pullback.lift_snd, SSet.comp_const, SSet.const_comp, h']
    refine SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv L) ?_ ?_)
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hLend 1 qa (hfa.trans hQ₁.symm) hua,
        SSet.yonedaEquiv_const]
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hLend 0 q₂ hQ₀.symm hq₂u,
        SSet.yonedaEquiv_const]
  obtain ⟨z₀, hfst₀, hz₀⟩ := exists_hoFibreMap_π₀_eq (capFamiliesMap_capRimValue Ψ)
    (liftsFrom_capRimValue hC' hD') x₁ x₂ (r.app (op ⦋0⦌) t₀) (by
      rw [hq₂r]
      refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ (squaresRim C)) hq).trans (SSet.mapπ₀_mk _ _))
      refine (congrArg SSet.π₀.mk ?_).trans (SSet.mapπ₀_mk _ _).symm
      have er : r ≫ hoPullback.fst _ _ = (r₁ ≫ hoPullback.fst _ _) ≫ squaresRim C := by
        rw [Category.assoc, Category.assoc, hoPullback.map_fst]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app er (op ⦋0⦌)) t₀)
  obtain ⟨ε⟩ := nonempty_edge_of_π₀_mk_eq _ hz₀
  obtain ⟨z, P, hzc, hz, hPz, hP₀, hPp⟩ :=
    exists_point_over (p := p) (p' := p') (θ := θ) hθ z₀ ε.edge ε.src_eq ε.tgt_eq
  refine ⟨z, hz.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) t₀),
    (Bridge.π₀_mk_app_eq (hoPullback.fst _ _) hzc).trans (congrArg SSet.π₀.mk hfst₀),
    fun e he => ?_⟩
  obtain ⟨c, hc, hcp⟩ := exists_loop_moved p' P (r.app (op ⦋1⦌) e)
    (fun i => by rw [← SSet.δ_naturality_apply, he, hP₀]) (by rw [hP₀]; exact hPp)
  exact exists_loop_of_rimSquares Ψ hC hD hC' hD' x₁ z (φ.app (op ⦋1⦌) e) c
    (fun i => (hc i).trans hPz)
    (hcp.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋1⦌)) e))

/-- **The loops of caps.** Let a family `w` of theories of curves, a point on the empty curves,
lie in the homotopy fibre at the theory of curves of a strict cap `x₁`, and let a family of squares
with the sides of the square of the corner, the point on bottom and sides and the values of `w` on
top, have constant image, joined over the sides to that of `x₁`, and be joined over the sides at a
point `t₀` to that of a strict cap over `w t₀`. Then a point of the homotopy fibre of caps at `x₁`
lies over the value of `w` at `t₀`, has its theory of the plane in the component of that of the
strict cap and has loops over the values at all loops at `t₀`. -/
theorem exists_capLoops (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hC' : IsSymmetricMonoidalComplete C') (hD' : HasDuals C')
    {w : T ⟶ coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)}
    {π : pointDiagram ⟶ model C}
    (hW : Functor.whiskerRight emptyCurves.ι (tensorRight T) ≫ strictHom (familyTheory w) =
      Canon.mapSpace.proj _ T ≫ toPoint emptyCurves.toDiagram ≫ π)
    {g₁ : planeRegular.toDiagram ⟶ model C'} {t₁ : fieldBord (frameType 2 2) ⟶ model C'}
    (htg₁ : planeRegular.ι ≫ t₁ = g₁)
    (he₁ : emptyPlane.ι ≫ g₁ = toPoint emptyPlane.toDiagram ≫ π ≫
      Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ))
    {u₁ : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C')) _⦋0⦌}
    (hcut₁ : planeInclusion ≫ g₁ =
      Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u₁)
    (ht₁ : (restrictFields C').app (op ⦋0⦌) ((Bridge.coherentNatIso _
        (Functor.uncurry.obj C')).inv.app (op ⦋0⦌) (mapSpace.ofHom t₁)) =
      (forgetColourTheory C').app (op ⦋0⦌) u₁)
    (x₁ : (hoPullback (restrictFields C') (forgetColourTheory C')) _⦋0⦌)
    (hx₁ : (fibreInclusion C' u₁).app (op ⦋0⦌) (strictVertex (restrictFields C') _ ht₁) = x₁)
    (hw : w ≫ curveTheoriesMap Ψ = SSet.const
      ((hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) x₁))
    (s : directionSimplices _⦋0⦌) (σ : T ⟶ ((diagramCells (model C)) _⦋1⦌) _⦋1⦌)
    (hc : σ ≫ squareColumns (diagramCells (model C)) (op ⦋1⦌) =
      lift (SSet.const (pointCell π 0 1)) (SSet.const (pointCell π 0 1)))
    (hr : σ ≫ squareRows (diagramCells (model C)) =
      lift (SSet.const (pointCell π 1 0))
        (lift (SSet.const ((topCut.app (op ⦋0⦌) (cornerSquare s)).1)) (𝟙 T) ≫
          (strictHom (familyTheory w)).app (CobordismLow.Local.Index.mk 1 (cellIndex 1 0))))
    {s₀ : (((diagramCells (model C')) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hσ : σ ≫ squaresMap Ψ = SSet.const s₀)
    (P₁ : SSet.Edge s₀ ((idleValue t₁).app (op ⦋0⦌) (cornerSquare s)))
    (hP₁ : (squareRim (model C')).app (op ⦋1⦌) P₁.edge =
      (Rims (model C')).σ 0 ((squareRim (model C')).app (op ⦋0⦌) s₀))
    (t₀ : T _⦋0⦌)
    {g₂ : planeRegular.toDiagram ⟶ model C} {t₂ : fieldBord (frameType 2 2) ⟶ model C}
    (htg₂ : planeRegular.ι ≫ t₂ = g₂)
    (he₂ : emptyPlane.ι ≫ g₂ = toPoint emptyPlane.toDiagram ≫ π)
    (hcut₂ : planeInclusion ≫ g₂ = Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫
      strictHom (w.app (op ⦋0⦌) t₀))
    (ht₂ : (restrictFields C).app (op ⦋0⦌) ((Bridge.coherentNatIso _
        (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) (mapSpace.ofHom t₂)) =
      (forgetColourTheory C).app (op ⦋0⦌) (w.app (op ⦋0⦌) t₀))
    (P₂ : SSet.Edge (σ.app (op ⦋0⦌) t₀) ((idleValue t₂).app (op ⦋0⦌) (cornerSquare s)))
    (hP₂ : (squareRim (model C)).app (op ⦋1⦌) P₂.edge =
      (Rims (model C)).σ 0 ((squareRim (model C)).app (op ⦋0⦌) (σ.app (op ⦋0⦌) t₀))) :
    let φ : T ⟶ hoPullback (curveTheoriesMap Ψ) (SSet.const
        ((hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) x₁) :
          Δ[0] ⟶ _) :=
      hoPullback.lift (a := w) (b := SSet.stdSimplex.isTerminalObj₀.from T)
        (hw.trans (SSet.comp_const _ _).symm)
    ∃ z : (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋0⦌,
      (hoFibreMap (capFamiliesMap_snd Ψ) x₁).app (op ⦋0⦌) z = φ.app (op ⦋0⦌) t₀ ∧
        SSet.π₀.mk ((hoPullback.fst (restrictFields C) _).app (op ⦋0⦌)
            ((hoPullback.fst (capFamiliesMap Ψ) _).app (op ⦋0⦌) z)) =
          SSet.π₀.mk ((Bridge.coherentNatIso _
            (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) (mapSpace.ofHom t₂)) ∧
        ∀ e : T _⦋1⦌, (∀ i, T.δ i e = t₀) →
          ∃ a : (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋1⦌,
            (∀ i, (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)).δ i a = z) ∧
              (hoFibreMap (capFamiliesMap_snd Ψ) x₁).app (op ⦋1⦌) a = φ.app (op ⦋1⦌) e := by
  intro φ
  have hu : (hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) x₁ = u₁ := by
    rw [← hx₁, ← NatTrans.comp_app_apply, fibreInclusion, hoPullback.map_snd,
      NatTrans.comp_app_apply, SSet.const_app_vertex]
  subst hu
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hT' := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC'
  have hF := CobordismLow.Local.isInjectivelyFibrant_model hT
  have hF' := CobordismLow.Local.isInjectivelyFibrant_model hT'
  have (X : CobordismLow.Local.Diagram 2) : SSet.KanComplex (mapSpace X (model C)) :=
    Canon.mapSpace.kanComplex hF
  have (X : CobordismLow.Local.Diagram 2) : SSet.KanComplex (mapSpace X (model C')) :=
    Canon.mapSpace.kanComplex hF'
  have : SSet.KanComplex (((diagramCells (model C')) _⦋1⦌) _⦋1⦌) := hF'.kanComplex_obj _
  have := fibration_squareBoundary hF
  have := fibration_squareBoundary hF'
  have := fibration_rimRestriction hF
  have := fibration_rimRestriction hF'
  -- the squares of the two caps
  obtain ⟨q₁, hq₁, hq₁u, hq₁r⟩ := exists_curveSquare_of_strictCap he₁ htg₁ ht₁
  rw [hx₁] at hq₁r
  obtain ⟨q₂, hq₂, hq₂u, hq₂r⟩ := exists_curveSquare_of_strictCap he₂ htg₂ ht₂
  let d := discSquares.app (op ⦋0⦌) standardDiscVertex
  have hb₁ : (squareBoundary (model C')).app (op ⦋0⦌) ((idleValue t₁).app (op ⦋0⦌) d) =
      (curveBoundary C').app (op ⦋0⦌)
        ((hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) x₁) := by
    exact (congrArg _ hq₁.symm).trans
      ((squareBoundary_curveSquare q₁).trans (congrArg _ hq₁u))
  have hb₂ : (squareBoundary (model C)).app (op ⦋0⦌) ((idleValue t₂).app (op ⦋0⦌) d) =
      (w ≫ curveBoundary C).app (op ⦋0⦌) t₀ := by
    rw [NatTrans.comp_app_apply w]
    exact (congrArg _ hq₂.symm).trans
      ((squareBoundary_curveSquare q₂).trans (congrArg _ hq₂u))
  -- the family of squares moved to the discs
  obtain ⟨a, ha, Q, hQ, hQ₁, hQ₀⟩ := exists_familyTransport (f := squareBoundary (model C))
    (f' := squareBoundary (model C')) (ρ := rimRestriction (model C))
    (squareBoundary_squaresMap Ψ) (rimRestriction_postcomp _)
    (isWeakEquivalence_rimRestriction hF
      (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC))
    (isWeakEquivalence_rimRestriction hF'
      (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC'))
    (idleRim hW) (idleValue t₁) (idleRim_image hW Ψ hw htg₁ he₁ hcut₁) (idleValue t₂) t₀
    (idleValue_squareRim_member hW htg₂ he₂ t₀ hcut₂) (cornerSquare s) d (π₀_mk_cornerSquare s)
    σ (squareRim_eq_idleRim hW σ (cornerSquare s) hc hr) hσ P₁ hP₁ P₂ hP₂ (w ≫ curveBoundary C)
    ((Category.assoc _ _ _).trans (curveBoundary_rimRestriction hW))
    (by
      rw [Category.assoc, curveBoundary_boundariesMap, reassoc_of% hw, SSet.const_comp, hb₁])
    hb₂
  obtain ⟨z, hz, hzx, hloop⟩ := exists_capLoops_of_squares Ψ hC hD hC' hD' x₁ hw hq₁u hq₁r hq₁
    t₀ _ hq₂u hq₂r a _ ha Q hQ hQ₁ (hQ₀.trans hq₂.symm)
  refine ⟨z, hz, (Bridge.π₀_mk_app_eq (hoPullback.fst (restrictFields C) _) hzx).trans
    (congrArg SSet.π₀.mk ?_), hloop⟩
  rw [← NatTrans.comp_app_apply, fibreInclusion, hoPullback.map_fst, Category.comp_id]
  rw [strictVertex, ← SSet.yonedaEquiv_comp, hoPullback.lift_fst, SSet.yonedaEquiv_const]

end FusionFieldTheory.Colour
