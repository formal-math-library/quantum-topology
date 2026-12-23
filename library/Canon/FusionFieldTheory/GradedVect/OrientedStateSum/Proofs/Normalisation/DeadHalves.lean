/-
The halves of a sphere read at two discs are not null.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedSides
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.DeadTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.DeadArrows
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Complete

/-!
# The halves of a sphere are not null

A surface of length two over a closed surface at a point has the lines of the values of one
oriented theory at the two discs.  If dead surfaces are so by components, pass to composites and to
folds, then a dead half kills the degenerate surface at the middle circle, and so the first half.
An invertible dead cell has zero circles, so neither half is null when the circle of the point is
not zero.

## Main results

* `FusionFieldTheory.Handles.dead_first_of_discs`: the argument on lines of length two.
* `FusionFieldTheory.CosliceTwo.SquareValues.IsDeadClass`: components of lines with dead surfaces.
* `FusionFieldTheory.CosliceTwo.SquareValues.not_isNullHom_halves`: **neither half is null.**
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.Bridge HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local CobordismGeneral.Values
open Canon.Bordism (structureClassType)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Extension (Signs)
open FusionFieldTheory.Handles (IsNullHom)

noncomputable section

namespace FusionFieldTheory.Handles

open CosliceTwo (lineLevel lineHom)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Long faces are dead with a short one when they are with the lengths of faces given. -/
theorem deadTriangles_of_faces
    {P : SSet.π₀ ((unitRelHom C 1).obj (op (lineLevel ⦋1⦌))) → Prop}
    (h : ∀ T : ((unitRelHom C 1).obj (op (lineLevel ⦋2⦌))) _⦋0⦌,
      P (SSet.π₀.mk (((unitRelHom C 1).map
          (lineHom (a := ⦋1⦌) (b := ⦋2⦌) (SimplexCategory.δ (2 : Fin 3))).op).app (op ⦋0⦌) T)) ∨
        P (SSet.π₀.mk (((unitRelHom C 1).map
          (lineHom (a := ⦋1⦌) (b := ⦋2⦌) (SimplexCategory.δ (0 : Fin 3))).op).app (op ⦋0⦌) T)) →
      P (SSet.π₀.mk (((unitRelHom C 1).map
          (lineHom (a := ⦋1⦌) (b := ⦋2⦌) (SimplexCategory.δ (1 : Fin 3))).op).app (op ⦋0⦌) T))) :
    DeadTriangles P :=
  h

/-- Faces of faces of lines. -/
theorem map_lineHom_comp {a b d : SimplexCategory} (c' : a ⟶ b) (c : b ⟶ d)
    (T : ((unitRelHom C 1).obj (op (lineLevel d))) _⦋0⦌) :
    ((unitRelHom C 1).map (lineHom c').op).app (op ⦋0⦌)
        (((unitRelHom C 1).map (lineHom c).op).app (op ⦋0⦌) T) =
      ((unitRelHom C 1).map (lineHom (c' ≫ c)).op).app (op ⦋0⦌) T := by
  have h : lineHom (c' ≫ c) = lineHom c' ≫ lineHom c := by
    funext i
    refine Fin.cases rfl (fun j ↦ j.elim0) i
  rw [h, op_comp, Functor.map_comp]
  rfl

/-- **A dead disc in a line of length two kills its first face**, when the other disc is that face
and the ends of the line are units. -/
theorem dead_first_of_discs (hS : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌)
    {P : SSet.π₀ ((unitRelHom C 1).obj (op (lineLevel ⦋1⦌))) → Prop}
    (htri : DeadTriangles P) (hfold : DeadFolds P)
    (T : ((unitRelHom C 1).obj (op (lineLevel ⦋2⦌))) _⦋0⦌)
    (w : (((C.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌)
    (h₀ : SSet.π₀.mk (((unitRelHom C 1).map
        (lineHom (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)).op).app (op ⦋0⦌) T) =
      SSet.π₀.mk (((relUnit (C.map (SegalGamma.unitHom (1 : ℕ)))).app
        (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w))
    (h₂ : SSet.π₀.mk (((unitRelHom C 1).map
        (lineHom (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)).op).app (op ⦋0⦌) T) =
      SSet.π₀.mk (((relUnit (C.map (SegalGamma.unitHom (1 : ℕ)))).app
        (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w))
    (hbirth : SSet.π₀.mk (lineSquare (((unitRelHom C 1).map
        (lineHom (a := ⦋1⦌) (b := ⦋2⦌) (SimplexCategory.δ (2 : Fin 3))).op).app (op ⦋0⦌) T)) =
      SSet.π₀.mk (discValue W orientedDisc))
    (hdeath : SSet.π₀.mk (lineSquare (((unitRelHom C 1).map
        (lineHom (a := ⦋1⦌) (b := ⦋2⦌) (SimplexCategory.δ (0 : Fin 3))).op).app (op ⦋0⦌) T)) =
      SSet.π₀.mk (discValue W reversedDisc))
    (h : P (SSet.π₀.mk (((unitRelHom C 1).map
        (lineHom (a := ⦋1⦌) (b := ⦋2⦌) (SimplexCategory.δ (0 : Fin 3))).op).app (op ⦋0⦌) T))) :
    P (SSet.π₀.mk (((unitRelHom C 1).map
        (lineHom (a := ⦋1⦌) (b := ⦋2⦌) (SimplexCategory.δ (2 : Fin 3))).op).app (op ⦋0⦌) T)) := by
  let v : zeroIndex (1 + 1) ⟶ (consFunctor 1).obj (⦋1⦌, lineLevel ⦋0⦌) :=
    fun _ ↦ SimplexCategory.const ⦋0⦌ _ 0
  let e : (C.obj (0 : ℕ)).Obj := ((C.obj (0 : ℕ)).map v.op).app (op ⦋0⦌) w
  have hC : IsCompleteNFoldSegal (C.obj ((1 : ℕ) : SegalGamma)) := hS.2 _
  let R := unitRelHom C 1
  let face : ∀ {a : SimplexCategory}, (a ⟶ ⦋2⦌) → (R.obj (op (lineLevel a))) _⦋0⦌ :=
    fun c ↦ (R.map (lineHom c).op).app (op ⦋0⦌) T
  obtain ⟨x, hx⟩ := exists_objLine e hC hS.1 (hS.2 _) (face (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1))
  have hu := π₀_mk_objLine_idHom e (m := 1) hS.1 w
  have hend : ∀ (c : ⦋1⦌ ⟶ ⦋2⦌) (i : Fin 2),
      (R.map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op).app (op ⦋0⦌) (face c) =
        face (SimplexCategory.const ⦋0⦌ ⦋2⦌ (c.toOrderHom i)) := fun c i ↦ by
    refine (map_lineHom_comp _ c T).trans ?_
    rw [SimplexCategory.const_comp]
  obtain ⟨f, hf⟩ := exists_arrowLine_of_ends e hC hS.1 (hS.2 _) (x := x) (y := unitHubLabel e)
    (face (SimplexCategory.δ (0 : Fin 3))) ((congrArg SSet.π₀.mk (hend _ 0)).trans hx.symm)
    ((congrArg SSet.π₀.mk (hend _ 1)).trans (h₂.trans hu.symm))
  obtain ⟨f', hf'⟩ := exists_arrowLine_of_ends e hC hS.1 (hS.2 _) (x := unitHubLabel e) (y := x)
    (face (SimplexCategory.δ (2 : Fin 3)))
    ((congrArg SSet.π₀.mk (hend _ 0)).trans (h₀.trans hu.symm))
    ((congrArg SSet.π₀.mk (hend _ 1)).trans hx.symm)
  have hsq : ∀ {ℓ ℓ'}, SSet.π₀.mk ℓ = SSet.π₀.mk ℓ' →
      SSet.π₀.mk (lineSquare (C := C) (m := 1) ℓ) = SSet.π₀.mk (lineSquare ℓ') :=
    fun h ↦ π₀_mk_app_eq _ (π₀_mk_app_eq _ h)
  have hdeg := dead_degenerate_of_disc hS hd W f f' (Iso.refl _) (Iso.refl _)
    ((hsq hf).trans hdeath) ((hsq hf').trans hbirth) htri hfold
    (Or.inl ((congrArg P hf).mpr h))
  -- the first face after the degenerate line at its end
  let τ : ⦋2⦌ ⟶ ⦋2⦌ := SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3)
  have key : ∀ c : ⦋1⦌ ⟶ ⦋2⦌, (R.map (lineHom c).op).app (op ⦋0⦌) (face τ) = face (c ≫ τ) :=
    fun c ↦ map_lineHom_comp c τ T
  refine (congrArg (fun t ↦ P (SSet.π₀.mk t)) ((key (SimplexCategory.δ (1 : Fin 3))).trans
    (congrArg face (?_ : SimplexCategory.δ (1 : Fin 3) ≫ τ = SimplexCategory.δ (2 : Fin 3))))).mp
      (htri (face τ) (Or.inr ?_))
  · decide
  · refine (congrArg P ?_).mp hdeg
    have hτ : SimplexCategory.δ (0 : Fin 3) ≫ τ =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 := by decide
    exact (π₀_mk_app_eq _ hx).trans (congrArg SSet.π₀.mk
      (((map_lineHom_comp _ _ T).trans (congrArg face hτ.symm)).trans (key _).symm))

end FusionFieldTheory.Handles

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}

/-- A component of lines is dead when a surface over it is. -/
def IsDeadClass {o : ((stepCells Z 1 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    (V : SquareValues (endsDomain Z 1 (totalPoint Z 1 (unitPointAt z₀ 1)))
      (closedSteps (Z := Z) 1 o))
    (hW : IsMarked (pinnedMark (stepSpace (closedSteps (Z := Z) 1 o))))
    (c : SSet.π₀ ((Handles.unitRelHom (familyObj (levels Z)) 1).obj (op (lineLevel ⦋1⦌)))) : Prop :=
  ∃ φ : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋1⦌)) _⦋0⦌,
    SSet.π₀.mk ((lineOfSurfaceAt z₀ 1 ⦋1⦌).app (op ⦋0⦌) φ) = c ∧ V.IsDeadLine hW φ

/-- The line of a face of a surface, as a face of its line. -/
theorem map_lineOfSurfaceAt_apply {m : ℕ} {a b : SimplexCategory} (c : a ⟶ b)
    (Φ : ((surfaces Z m (unitPointAt z₀ m)).obj (op b)) _⦋0⦌) :
    ((relHom (familyLineUnit (levels Z) m)).map (lineHom c).op).app (op ⦋0⦌)
        ((lineOfSurfaceAt z₀ m b).app (op ⦋0⦌) Φ) =
      (lineOfSurfaceAt z₀ m a).app (op ⦋0⦌)
        (((surfaces Z m (unitPointAt z₀ m)).map c.op).app (op ⦋0⦌) Φ) := by
  have e := ConcreteCategory.congr_hom
    (NatTrans.congr_app (surfaces_map_lineOfSurfaceAt z₀ m c) (op ⦋0⦌)) Φ
  exact e.symm

/-- The line of the image of a surface under a change of label. -/
theorem lineOfSurfaceAt_labelSurface {m m' : ℕ}
    (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ))
    (φ : ((surfaces Z m (unitPointAt z₀ m)).obj (op ⦋1⦌)) _⦋0⦌) :
    (lineOfSurfaceAt z₀ m' ⦋1⦌).app (op ⦋0⦌) (labelSurface f φ) =
      ((relHomMap (𝟙 _) ((familyObj (levels Z)).map f) (familyLineUnit_comp (levels Z) f)).app
        (op (lineLevel ⦋1⦌))).app (op ⦋0⦌) ((lineOfSurfaceAt z₀ m ⦋1⦌).app (op ⦋0⦌) φ) := by
  unfold labelSurface surfacesLabel
  dsimp only [hoPullbackFunctor.map]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (map_lineOfPairAt f (constantSimplex_unitPointAt z₀) ⦋1⦌ _ _) (op ⦋0⦌)) φ

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)
  {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  {V : SquareValues (endsDomain Z 1 (totalPoint Z 1 (unitPointAt z₀ 1)))
    (closedSteps (Z := Z) 1 (unitStep y 1))}
  {hW : IsMarked (pinnedMark (stepSpace (closedSteps (Z := Z) 1 (unitStep y 1))))}
  (hpath : ∀ x x', SSet.π₀.mk x = SSet.π₀.mk x' → (V.IsDeadLine hW x ↔ V.IsDeadLine hW x'))
  (htri : ∀ (ℓ : ((relHom (familyLineUnit (levels Z) 1)).obj (op (lineLevel ⦋2⦌))) _⦋0⦌)
      (φ : Fin 3 → ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋1⦌)) _⦋0⦌),
      (∀ i : Fin 3, SSet.π₀.mk ((lineOfSurfaceAt z₀ 1 ⦋1⦌).app (op ⦋0⦌) (φ i)) =
        SSet.π₀.mk (((relHom (familyLineUnit (levels Z) 1)).map
          (lineHom (a := ⦋1⦌) (b := ⦋2⦌) (SimplexCategory.δ i)).op).app (op ⦋0⦌) ℓ)) →
      V.IsDeadLine hW (φ 2) ∨ V.IsDeadLine hW (φ 0) → V.IsDeadLine hW (φ 1))

include hZ hZ' hpath in
/-- A surface is dead exactly when the component of its line is. -/
theorem isDeadLine_iff_isDeadClass (φ : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋1⦌)) _⦋0⦌)
    {c : SSet.π₀ ((Handles.unitRelHom (familyObj (levels Z)) 1).obj (op (lineLevel ⦋1⦌)))}
    (h : SSet.π₀.mk ((lineOfSurfaceAt z₀ 1 ⦋1⦌).app (op ⦋0⦌) φ) = c) :
    IsDeadClass V hW c ↔ V.IsDeadLine hW φ := by
  refine ⟨fun ⟨ψ, hψ, hd⟩ ↦ (hpath ψ φ ?_).1 hd, fun hd ↦ ⟨φ, h, hd⟩⟩
  exact π₀_mk_eq_of_line ⦋1⦌ (fun n ↦ isTarget_levels hZ hZ' n) (hψ.trans h.symm)

include hZ hZ' hpath htri in
/-- **Dead components pass to long faces.** -/
theorem deadTriangles_isDeadClass :
    Handles.DeadTriangles (C := familyObj (levels Z)) (IsDeadClass V hW) := by
  refine Handles.deadTriangles_of_faces fun T h ↦ ?_
  have hT : ∀ n, IsTarget ((levels Z).obj n) := fun n ↦ isTarget_levels hZ hZ' n
  choose φ hφ using fun i : Fin 3 ↦ exists_π₀_mk_line (z₀ := z₀) ⦋1⦌ hT
    (((relHom (familyLineUnit (levels Z) 1)).map
      (lineHom (a := ⦋1⦌) (b := ⦋2⦌) (SimplexCategory.δ i)).op).app (op ⦋0⦌) T)
  have key := fun i ↦ isDeadLine_iff_isDeadClass hZ hZ' hpath (φ i) (hφ i)
  exact (key 1).2 (htri T φ hφ (h.imp (key 2).1 (key 0).1))

include hZ hZ' hpath in
/-- **Dead components pass to folds.** -/
theorem deadFolds_isDeadClass
    (hfold : ∀ φ : ((surfaces Z 2 (unitPointAt z₀ 2)).obj (op ⦋1⦌)) _⦋0⦌,
      SSet.π₀.mk (surfaceStart (labelSurface (SegalGamma.segalMorphism 2 (0 : Fin 2)) φ)) =
        SSet.π₀.mk (surfaceStart (labelSurface (SegalGamma.segalMorphism 2 (1 : Fin 2)) φ)) →
      V.IsDeadLine hW (labelSurface (SegalGamma.segalMorphism 2 (0 : Fin 2)) φ) →
        V.IsDeadLine hW (labelSurface SegalGamma.fold φ)) :
    Handles.DeadFolds (C := familyObj (levels Z)) (IsDeadClass V hW) := by
  intro ℓ hs h
  have hT : ∀ n, IsTarget ((levels Z).obj n) := fun n ↦ isTarget_levels hZ hZ' n
  obtain ⟨Φ, hΦ⟩ := exists_π₀_mk_line (z₀ := z₀) (m := 2) ⦋1⦌ hT ℓ
  have key : ∀ p : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
      SSet.π₀.mk ((lineOfSurfaceAt z₀ 1 ⦋1⦌).app (op ⦋0⦌) (labelSurface p Φ)) =
        SSet.π₀.mk (Handles.linePart p ℓ) := fun p ↦
    (congrArg SSet.π₀.mk (lineOfSurfaceAt_labelSurface p Φ)).trans (π₀_mk_app_eq _ hΦ)
  have iff := fun p ↦ isDeadLine_iff_isDeadClass hZ hZ' hpath (labelSurface p Φ) (key p)
  have hstart : ∀ p, SSet.π₀.mk
      ((lineOfSurfaceAt z₀ 1 ⦋0⦌).app (op ⦋0⦌) (surfaceStart (labelSurface p Φ))) =
        SSet.π₀.mk (Handles.lineStart (Handles.linePart p ℓ)) := fun p ↦
    (congrArg SSet.π₀.mk (map_lineOfSurfaceAt_apply _ _).symm).trans (π₀_mk_app_eq _ (key p))
  exact (iff _).2 (hfold Φ (π₀_mk_eq_of_line ⦋0⦌ hT ((hstart _).trans (hs.trans (hstart _).symm)))
    ((iff _).1 h))

variable (hd : HasDuals (familyObj (levels Z)))
  (O : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
    (Functor.uncurry.obj (familyObj (levels Z)))) _⦋0⦌)
  {p : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋0⦌)) _⦋0⦌}
  (φ : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋2⦌)) _⦋0⦌)

include hZ hZ' hpath htri hd in
/-- **Neither half of a sphere is null**, when its lines are the values of one oriented theory at
the two discs, the cell of the first is invertible and the circle of the point is not zero. -/
theorem not_isNullHom_halves
    (hfold : ∀ φ : ((surfaces Z 2 (unitPointAt z₀ 2)).obj (op ⦋1⦌)) _⦋0⦌,
      SSet.π₀.mk (surfaceStart (labelSurface (SegalGamma.segalMorphism 2 (0 : Fin 2)) φ)) =
        SSet.π₀.mk (surfaceStart (labelSurface (SegalGamma.segalMorphism 2 (1 : Fin 2)) φ)) →
      V.IsDeadLine hW (labelSurface (SegalGamma.segalMorphism 2 (0 : Fin 2)) φ) →
        V.IsDeadLine hW (labelSurface SegalGamma.fold φ))
    {w : ((((familyObj (levels Z)).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
    (hpw : (lineOfSurfaceAt z₀ 1 ⦋0⦌).app (op ⦋0⦌) p =
      ((relUnit (familyLineUnit (levels Z) 1)).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w)
    {W : SSet.{0}} {j : W ⟶ (surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋1⦌)}
    (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z 1 (unitPointAt z₀ 1)).map i.op = SSet.const p)
    (c : W _⦋0⦌)
    (hφ : ((surfaces Z 1 (unitPointAt z₀ 1)).map (SimplexCategory.δ (1 : Fin 3)).op).app
      (op ⦋0⦌) φ = j.app (op ⦋0⦌) c)
    (hbirth : SSet.π₀.mk (Handles.lineSquare (C := familyObj (levels Z)) (m := 1)
        ((lineOfSurfaceAt z₀ 1 ⦋1⦌).app (op ⦋0⦌)
          (((surfaces Z 1 (unitPointAt z₀ 1)).map (SimplexCategory.δ (2 : Fin 3)).op).app
            (op ⦋0⦌) φ))) = SSet.π₀.mk (Handles.discValue O orientedDisc))
    (hdeath : SSet.π₀.mk (Handles.lineSquare (C := familyObj (levels Z)) (m := 1)
        ((lineOfSurfaceAt z₀ 1 ⦋1⦌).app (op ⦋0⦌)
          (((surfaces Z 1 (unitPointAt z₀ 1)).map (SimplexCategory.δ (0 : Fin 3)).op).app
            (op ⦋0⦌) φ))) = SSet.π₀.mk (Handles.discValue O reversedDisc))
    (ha : V.circleObj (hW := hW) (surfaceData φ) 0 = V.pointObj p)
    (he : V.circleObj (hW := hW) (surfaceData φ) 2 = V.pointObj p)
    (ho : V.lastObj (hW := hW) (surfaceData φ) = V.pointEnd p)
    (hi : (V.pointCircle (hW := hW) p).edge =
      (V.circleArr (hW := hW) (surfaceData φ) 0 0 le_rfl).edge)
    (hl : (V.pointCircle (hW := hW) p).edge =
      (V.circleArr (hW := hW) (surfaceData φ) 2 2 le_rfl).edge)
    (b : V.circleObj (hW := hW) (surfaceData φ) 1 ⟶ V.pointEnd p)
    (hb : b.edge = (V.circleArr (hW := hW) (surfaceData φ) 1 1 le_rfl).edge)
    (hiso : IsIso (V.surfaceHomAt (surfaceData φ) 0 1 (by decide) ha rfl ho hi hb))
    (hne : ¬IsZero (V.pointCircle (hW := hW) p)) :
    ¬IsNullHom (V.surfaceHomAt (surfaceData φ) 0 1 (by decide) ha rfl ho hi hb) ∧
      ¬IsNullHom (V.surfaceHomAt (surfaceData φ) 1 2 (by decide) rfl he ho hb hl) := by
  have hvertex : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, ((surfaces Z 1 (unitPointAt z₀ 1)).map
      (i ≫ SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) φ = p := fun i ↦ by
    rw [op_comp, Functor.map_comp]
    exact (congrArg (((surfaces Z 1 (unitPointAt z₀ 1)).map i.op).app (op ⦋0⦌)) hφ).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (hj i) (op ⦋0⦌)) c).trans
        (const_app_vertex p c))
  have hfirst : ¬V.IsDead hW (surfaceData φ) 0 1 (by decide) := fun h ↦ hne
    (IsNullHom.isZero_of_isIso
      ((V.isNullHom_surfaceHomAt_iff _ ha rfl ho hi hb).2 h))
  let S := surfaces Z 1 (unitPointAt z₀ 1)
  let δ : Fin 3 → (⦋1⦌ ⟶ ⦋2⦌) := fun i ↦ SimplexCategory.δ i
  let T := (lineOfSurfaceAt z₀ 1 ⦋2⦌).app (op ⦋0⦌) φ
  have hline : ∀ {a : SimplexCategory} (d : a ⟶ ⦋2⦌),
      ((relHom (familyLineUnit (levels Z) 1)).map (lineHom d).op).app (op ⦋0⦌) T =
        (lineOfSurfaceAt z₀ 1 a).app (op ⦋0⦌) ((S.map d.op).app (op ⦋0⦌) φ) :=
    fun d ↦ map_lineOfSurfaceAt_apply d φ
  have hu : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, SSet.π₀.mk (((relHom (familyLineUnit (levels Z) 1)).map
      (lineHom (i ≫ δ 1)).op).app (op ⦋0⦌) T) = SSet.π₀.mk (((relUnit
        (familyLineUnit (levels Z) 1)).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w) := fun i ↦
    congrArg SSet.π₀.mk ((hline (i ≫ δ 1)).trans ((congrArg
      ((lineOfSurfaceAt z₀ 1 ⦋0⦌).app (op ⦋0⦌)) (hvertex i)).trans hpw))
  have hedge : ∀ d : ⦋1⦌ ⟶ ⦋2⦌, IsDeadClass V hW (SSet.π₀.mk
      (((relHom (familyLineUnit (levels Z) 1)).map (lineHom d).op).app (op ⦋0⦌) T)) ↔
      V.IsDead hW (surfaceData φ) (d.toOrderHom 0) (d.toOrderHom 1)
        (d.toOrderHom.monotone (by decide)) := fun d ↦
    (isDeadLine_iff_isDeadClass hZ hZ' hpath _ (congrArg SSet.π₀.mk (hline d).symm)).trans
      (isDeadLine_face_iff d φ)
  refine ⟨fun h ↦ hfirst ((V.isNullHom_surfaceHomAt_iff (by decide) ha rfl ho hi hb).1 h),
    fun h ↦ hfirst ((hedge (δ 2)).1 ?_)⟩
  exact Handles.dead_first_of_discs (isSymmetricMonoidalComplete_levels hZ hZ') hd O
    (deadTriangles_isDeadClass hZ hZ' hpath htri) (deadFolds_isDeadClass hZ hZ' hpath hfold) T w
    (hu (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) (hu (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
    ((congrArg (fun t ↦ SSet.π₀.mk (Handles.lineSquare t)) (hline (δ 2))).trans hbirth)
    ((congrArg (fun t ↦ SSet.π₀.mk (Handles.lineSquare t)) (hline (δ 0))).trans hdeath)
    ((hedge (δ 0)).2 ((V.isNullHom_surfaceHomAt_iff (by decide) rfl he ho hb hl).1 h))

end FusionFieldTheory.CosliceTwo.SquareValues
