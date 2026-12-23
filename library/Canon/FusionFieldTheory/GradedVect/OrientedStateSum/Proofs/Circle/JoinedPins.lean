/-
The edges at the point of the family of lifts and of its cells of joins.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.LoopConjugation
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FamilyCurves

/-!
# Pinned values of joined cells

The family of lifts is joined to the family moved to collapsed curves by a homotopy whose first
column and outer faces are constant in time. Read at the point it is a homotopy of pinned edges,
also after any map of the curves. So the shifted cells of curves of the family have component
equivalences as pinned values when its values do, and loops of lifts have conjugate cells on them.

## Main definitions

* `FusionFieldTheory.Extension.cylinderFamily`: a homotopy in a power as a family on parameters
  and time.

## Main results

* `FusionFieldTheory.LiftFamily.isHomotopic_pinnedValue_joinCells`: **the homotopy of edges.**
* `FusionFieldTheory.LiftFamily.isComponentEquivalence_pinnedValue_joinCells`: the transfer.
* `FusionFieldTheory.LiftFamily.exists_conjugate_joinCells`: **conjugate cells of loops.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HigherBord CobordismLow
open HigherCat hiding cellIndex pinned decalage
open HigherCat.Bridge
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels edgesOver edgePins joinIndex lifts
  proj pointIndex pointLevel)

noncomputable section

namespace FusionFieldTheory.Extension

variable {J : Type} [SmallCategory J] {X X' Y Y' : J ⥤ SSet.{0}} {S K : SSet.{0}}

/-- The family of a restricted map into a power. -/
theorem comp_uncurryFamily (m : X' ⟶ X) (V : X ⟶ Y ⋙ ihom K) (d : J) :
    (uncurryFamily (m ≫ V)).app d = m.app d ▷ K ≫ (uncurryFamily V).app d := by
  change (β_ (X'.obj d) K).hom ≫ uncurry (m.app d ≫ V.app d) =
    m.app d ▷ K ≫ (β_ (X.obj d) K).hom ≫ uncurry (V.app d)
  rw [uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]

/-- A family is the family of the map it gives into the power. -/
theorem uncurryFamily_familyHom (Φ : X ⋙ tensorRight K ⟶ Y) :
    uncurryFamily (familyHom Φ (𝟙 K)) = Φ := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  change (β_ (X.obj d) K).hom ≫ uncurry (curry _) = _
  rw [uncurry_curry, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    SymmetricCategory.symmetry_assoc]

/-- A homotopy of maps into the power by parameters, as a family on parameters and time. -/
def cylinderFamily (H : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y ⋙ ihom K) :
    X ⋙ tensorRight (K ⊗ Δ[1]) ⟶ Y where
  app d := X.obj d ◁ (β_ K Δ[1]).hom ≫ (α_ (X.obj d) Δ[1] K).inv ≫ (uncurryFamily H).app d
  naturality d d' a := by
    have h : (X.map a ▷ (Δ[1] : SSet.{0})) ▷ K ≫ (uncurryFamily H).app d' =
        (uncurryFamily H).app d ≫ Y.map a := (uncurryFamily H).naturality a
    change X.map a ▷ (K ⊗ Δ[1]) ≫ X.obj d' ◁ (β_ K Δ[1]).hom ≫ (α_ _ _ _).inv ≫
        (uncurryFamily H).app d' =
      (X.obj d ◁ (β_ K Δ[1]).hom ≫ (α_ _ _ _).inv ≫ (uncurryFamily H).app d) ≫ Y.map a
    refine (whisker_exchange_assoc (X.map a) (β_ K (Δ[1] : SSet.{0})).hom _).symm.trans
      (Eq.trans ?_ (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm))
    exact congrArg (_ ≫ ·) ((associator_inv_naturality_left_assoc (X.map a) _ K _).trans
      (congrArg (_ ≫ ·) h))

/-- A map of the target acts on the family on parameters and time. -/
theorem cylinderFamily_comp (H : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y ⋙ ihom K) (ψ : Y ⟶ Y') :
    cylinderFamily H ≫ ψ = cylinderFamily (H ≫ Functor.whiskerRight ψ (ihom K)) := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  have h := congrArg (fun t ↦ NatTrans.app t d) (uncurryFamily_comp H ψ)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) h))))

/-- At an end of time the family on parameters and time is the family of that end. -/
theorem whiskerLeft_cylinderFamily (H : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y ⋙ ihom K)
    (e : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0})) (i : Fin 2)
    (he : ∀ d, e.app d =
      lift (𝟙 (X.obj d)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))) (d : J) :
    X.obj d ◁ lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
        (cylinderFamily H).app d = (uncurryFamily (e ≫ H)).app d := by
  have h : X.obj d ◁ lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
      X.obj d ◁ (β_ K (Δ[1] : SSet.{0})).hom ≫ (α_ (X.obj d) Δ[1] K).inv =
      lift (𝟙 (X.obj d)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ▷ K :=
    CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [SSet.comp_const]))
      (by simp)
  rw [comp_uncurryFamily, he d]
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (uncurryFamily H).app d) h))

/-- Restriction along a map of the source commutes with restriction of parameters. -/
theorem whiskerLeft_restrict {L : SSet.{0}} (m : X' ⟶ X) (V : X ⋙ tensorRight L ⟶ Y)
    (W : X ⋙ tensorRight K ⟶ Y) (j : K ⟶ L) (h : ∀ d, X.obj d ◁ j ≫ V.app d = W.app d) (d : J) :
    X'.obj d ◁ j ≫ (Functor.whiskerRight m (tensorRight L) ≫ V).app d =
      (Functor.whiskerRight m (tensorRight K) ≫ W).app d := by
  change X'.obj d ◁ j ≫ m.app d ▷ L ≫ V.app d = m.app d ▷ K ≫ W.app d
  rw [whisker_exchange_assoc, h]

/-- A homotopy constant in time and parameters gives a constant family. -/
theorem cylinderFamily_constPower (f : X ⟶ Y) :
    cylinderFamily ((Canon.mapSpace.proj X (Δ[1] : SSet.{0}) ≫ f) ≫ constPower Y K) =
      Canon.mapSpace.proj X (K ⊗ Δ[1]) ≫ f := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  change X.obj d ◁ (β_ K Δ[1]).hom ≫ (α_ (X.obj d) Δ[1] K).inv ≫
    (uncurryFamily ((Canon.mapSpace.proj X (Δ[1] : SSet.{0}) ≫ f) ≫ constPower Y K)).app d =
      fst _ _ ≫ f.app d
  rw [uncurryFamily_constPower]
  change X.obj d ◁ (β_ K Δ[1]).hom ≫ (α_ (X.obj d) Δ[1] K).inv ≫ fst _ _ ≫ fst _ _ ≫ f.app d = _
  rw [associator_inv_fst_fst_assoc, whiskerLeft_fst_assoc]

end FusionFieldTheory.Extension

namespace FusionFieldTheory.CircleValue

open FusionFieldTheory.Extension (familyHom uncurryFamily cylinderFamily whiskerLeft_restrict
  whiskerLeft_cylinderFamily
  uncurryFamily_familyHom cylinderFamily_comp cylinderFamily_constPower familyHom_comp
  familyHom_proj)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {K L : SSet.{0}} {φ : joinCurves ⟶ model C}

/-- Pinned values agree when the values at the point do. -/
theorem comp_pinnedValue (W : joinCurves ⋙ tensorRight K ⟶ onLevels shiftLevels ⋙ model C)
    (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K ≫ φ)
    (W' : joinCurves ⋙ tensorRight L ⟶ onLevels shiftLevels ⋙ model C)
    (hh' : W' ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (ht' : W' ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves L ≫ φ) (l : L ⟶ K)
    (hl : l ≫ pointValue W = pointValue W') :
    l ≫ pinnedValue W hh ht = pinnedValue W' hh' ht' :=
  (hoPullback.comp_lift _ _).trans
    (hoPullback.lift_congr _ hl (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The value at the point of a family agreeing with another along parameters. -/
theorem comp_pointValue_of_app {Z : Local.Diagram 2} (V : joinCurves ⋙ tensorRight K ⟶ Z)
    (V' : joinCurves ⋙ tensorRight L ⟶ Z) (l : L ⟶ K)
    (h : ∀ d, joinCurves.obj d ◁ l ≫ V.app d = V'.app d) :
    l ≫ pointValue V = pointValue V' := by
  change l ≫ lift (SSet.const pointCurve) (𝟙 K) ≫ V.app pointLevel =
    lift (SSet.const pointCurve) (𝟙 L) ≫ V'.app pointLevel
  rw [← h pointLevel, lift_whiskerLeft_assoc, comp_lift_assoc, SSet.comp_const, Category.comp_id,
    Category.id_comp]

/-- **A homotopy in the power by parameters is one of pinned values**, also after a map of the
curves, when it keeps the first column and the outer faces. -/
theorem isHomotopic_pinnedValue_of_cylinder (r : curves ⟶ curves)
    {H : joinCurves ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      onLevels shiftLevels ⋙ (model C ⋙ ihom K)}
    (hhH : H ≫ headRestrict (model C ⋙ ihom K) =
      pointFrom _ ≫ unitVertices C p ≫ constPower (onLevels colLevels ⋙ model C) K)
    (htH : H ≫ tailRestrict (model C ⋙ ihom K) = cylinderProj joinCurves ≫ φ ≫ constPower _ K)
    (W W' : joinCurves ⋙ tensorRight K ⟶ onLevels shiftLevels ⋙ model C)
    (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K ≫ φ)
    (hh' : W' ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (ht' : W' ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K ≫ φ)
    (h₀ : uncurryFamily (Y := onLevels shiftLevels ⋙ model C) (cylinderStart joinCurves ≫ H) = W)
    (h₁ : uncurryFamily (Y := onLevels shiftLevels ⋙ model C) (cylinderStop joinCurves ≫ H) = W') :
    Canon.IsHomotopic
      (pinnedValue (movedCurves r K ≫ W)
        (movedCurves_head hh r) (movedCurves_tail ht r))
      (pinnedValue (movedCurves r K ≫ W')
        (movedCurves_head hh' r) (movedCurves_tail ht' r)) := by
  let V : joinCurves ⋙ tensorRight (K ⊗ Δ[1]) ⟶ onLevels shiftLevels ⋙ model C := cylinderFamily H
  have hhV : V ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p := by
    have e₁ : V ≫ headRestrict (model C) =
        cylinderFamily (Y := onLevels colLevels ⋙ model C) (H ≫ headRestrict (model C ⋙ ihom K)) :=
      cylinderFamily_comp (Y := onLevels shiftLevels ⋙ model C) H _
    have e₂ : H ≫ headRestrict (model C ⋙ ihom K) =
        (Canon.mapSpace.proj joinCurves (Δ[1] : SSet.{0}) ≫ pointFrom joinCurves ≫
          unitVertices C p) ≫ constPower (onLevels colLevels ⋙ model C) K := by
      refine hhH.trans ?_
      simp only [← Category.assoc]
      exact congrArg (fun t => (t ≫ _) ≫ _)
        ((pointFrom_unique _).trans (pointFrom_unique _).symm)
    refine e₁.trans ((congrArg cylinderFamily e₂).trans
      ((cylinderFamily_constPower (pointFrom joinCurves ≫ unitVertices C p)).trans ?_))
    simp only [← Category.assoc]
    exact congrArg (· ≫ _) ((pointFrom_unique _).trans (pointFrom_unique _).symm)
  have htV : V ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves (K ⊗ Δ[1]) ≫ φ := by
    have e₁ : V ≫ tailRestrict (model C) =
        cylinderFamily (Y := model C) (H ≫ tailRestrict (model C ⋙ ihom K)) :=
      cylinderFamily_comp (Y := onLevels shiftLevels ⋙ model C) H _
    have e₂ : H ≫ tailRestrict (model C ⋙ ihom K) =
        (Canon.mapSpace.proj joinCurves (Δ[1] : SSet.{0}) ≫ φ) ≫ constPower (model C) K :=
      htH.trans (Category.assoc _ _ _).symm
    exact e₁.trans ((congrArg cylinderFamily e₂).trans (cylinderFamily_constPower φ))
  refine Canon.IsHomotopic.of_homotopy
    (pinnedValue _ (movedCurves_head hhV r) (movedCurves_tail htV r)) ?_ ?_
  · subst h₀
    exact comp_pinnedValue _ _ _ _ _ _ _ (comp_pointValue_of_app _ _ _
      (whiskerLeft_restrict (Functor.whiskerLeft joinIndex r) V _ _
        (whiskerLeft_cylinderFamily (Y := onLevels shiftLevels ⋙ model C) H
          (cylinderStart joinCurves) 0 fun _ ↦ rfl)))
  · subst h₁
    exact comp_pinnedValue _ _ _ _ _ _ _ (comp_pointValue_of_app _ _ _
      (whiskerLeft_restrict (Functor.whiskerLeft joinIndex r) V _ _
        (whiskerLeft_cylinderFamily (Y := onLevels shiftLevels ⋙ model C) H
          (cylinderStop joinCurves) 1 fun _ ↦ rfl)))

end FusionFieldTheory.CircleValue

namespace FusionFieldTheory.Boundary

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {k : SegalGamma} {x y : LabelBicat hC k} {f f' : x ⟶ y} {L : SSet.{0}}

/-- A loop of parameters has conjugate cells along homotopic maps to the edges. -/
theorem exists_conjugate_of_isHomotopic
    {a b : L ⟶ (pinned ((C.obj k).cells 1) _⦋1⦌) _⦋0⦌} (h : Canon.IsHomotopic a b)
    (l : circle ⟶ L) (hf : (l ≫ a).app (op ⦋0⦌) circleBase = f.edge)
    (hf' : (l ≫ b).app (op ⦋0⦌) circleBase = f'.edge) {η : f ⟶ f} {η' : f' ⟶ f'}
    (hη : IsPathCell η (circleProj ≫ l ≫ a)) (hη' : IsPathCell η' (circleProj ≫ l ≫ b)) :
    ∃ θ : f ≅ f', η ≫ θ.hom = θ.hom ≫ η' := by
  have : SSet.KanComplex ((pinned ((C.obj k).cells 1) _⦋1⦌) _⦋0⦌) :=
    (isMarked_label hC _).isPinned.segal 1 |>.1 0
  obtain ⟨T, h₀, h₁⟩ := (h.precomp l).exists_homotopy
  exact exists_conjugate_of_homotopyClass_eq (HomotopyClass.mk_eq_of_homotopy
    { h := T
      h₀ := h₀
      h₁ := h₁
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }) hf hf' hη hη'

end FusionFieldTheory.Boundary

namespace FusionFieldTheory.LiftFamily

open FusionFieldTheory.CircleValue (curves rowTrack pinnedValue movedCurves movedCurves_head
  movedCurves_tail)
open FusionFieldTheory.Extension (uncurryFamily uncurryFamily_familyHom familyHom_comp
  familyHom_proj)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {G : Type} [Mul G] (LF : LiftFamily u p G)
  (r : curves ⟶ curves)

/-- The pinned values of the family precomposed with a map of curves. -/
abbrev valuesPins :=
  pinnedValue (movedCurves r (lifts (proj C) (rowsBase u)) ≫ LF.values)
    (movedCurves_head LF.values_head r) (movedCurves_tail LF.values_tail r)

/-- The pinned values of the cells of curves of the family precomposed with a map of curves. -/
abbrev joinPins :=
  pinnedValue (movedCurves r (lifts (proj C) (rowsBase u)) ≫ LF.joinCells)
    (movedCurves_head LF.joinCells_head r) (movedCurves_tail LF.joinCells_tail r)

/-- **The homotopy of edges.** Read at the point along any map of curves, the values and the cells
of curves of the family are homotopic. -/
theorem isHomotopic_pinnedValue_joinCells :
    Canon.IsHomotopic (LF.valuesPins r) (LF.joinPins r) := by
  refine CircleValue.isHomotopic_pinnedValue_of_cylinder r LF.collapsing_head
    (LF.collapsing_tail.trans (congrArg (_ ≫ ·) ?_)) _ _ LF.values_head LF.values_tail
    LF.joinCells_head LF.joinCells_tail
    ((congrArg uncurryFamily LF.collapsing_start).trans (uncurryFamily_familyHom _))
    (congrArg uncurryFamily LF.collapsing_stop)
  exact (familyHom_comp LF.values _ (𝟙 _)).symm.trans
    ((congrArg (Extension.familyHom · (𝟙 _)) LF.values_tail).trans (familyHom_proj _ _))

/-- **Transfer**: the cells of curves give a component equivalence when the values do. -/
theorem isComponentEquivalence_pinnedValue_joinCells
    (hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C)))
    (h : IsComponentEquivalence (LF.valuesPins r)) : IsComponentEquivalence (LF.joinPins r) :=
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hM
  have : SSet.KanComplex (edgesOver (Functor.curry.obj (model C))
      (CircleValue.rowPoint (Functor.whiskerLeft joinIndex r ≫ rowTrack (strictHom u)))
      (CircleValue.modelUnit p)) :=
    have := Codiagonal.kanComplex_cellsAt hT shiftLevels pointLevel
    have := Codiagonal.kanComplex_cellsAt hT (𝟭 _) pointLevel
    have := Codiagonal.kanComplex_cellsAt hT colLevels pointLevel
    have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
    have : SSet.KanComplex ((Codiagonal.cellsAt (Functor.curry.obj (model C)) (𝟭 _) ⊗
        Codiagonal.cellsAt (Functor.curry.obj (model C)) colLevels).obj pointLevel) :=
      kanComplex_tensor ((Codiagonal.cellsAt (Functor.curry.obj (model C)) (𝟭 _)).obj pointLevel)
        ((Codiagonal.cellsAt (Functor.curry.obj (model C)) colLevels).obj pointLevel)
    kanComplex_hoPullback _ _
  h.of_isHomotopic (LF.isHomotopic_pinnedValue_joinCells r)

/-- **Conjugate cells of loops**: along values and cells of curves a loop of lifts has conjugate
cells at the point. -/
theorem exists_conjugate_joinCells
    (hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C)))
    (l : circle ⟶ lifts (proj C) (rowsBase u))
    {x y : LabelBicat hM ((1 : ℕ) : SegalGamma)} {f f' : x ⟶ y}
    (hf : (l ≫ LF.valuesPins r ≫ edgePins _ _ _).app (op ⦋0⦌) circleBase = f.edge)
    (hf' : (l ≫ LF.joinPins r ≫ edgePins _ _ _).app (op ⦋0⦌) circleBase = f'.edge)
    {η : f ⟶ f} {η' : f' ⟶ f'}
    (hη : Boundary.IsPathCell η (circleProj ≫ l ≫ LF.valuesPins r ≫ edgePins _ _ _))
    (hη' : Boundary.IsPathCell η' (circleProj ≫ l ≫ LF.joinPins r ≫ edgePins _ _ _)) :
    ∃ θ : f ≅ f', η ≫ θ.hom = θ.hom ≫ η' :=
  Boundary.exists_conjugate_of_isHomotopic
    ((LF.isHomotopic_pinnedValue_joinCells r).postcomp (edgePins _ _ _)) l hf hf' hη hη'

end FusionFieldTheory.LiftFamily
