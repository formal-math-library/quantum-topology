/-
Edges of the undercategories over grids with both ends at the unit.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.FlippedEdges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.ModelEdges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.PinnedStart

/-!
# Closed edges over grids and their lifts to the unit

The edges of the undercategories of the powers by grids with both ends at the unit are, up to
homotopy, their vertical parts with the end at the unit, as soon as a horizontal edge starting at
the unit is its end. If squares with a degenerate side at the end of the grid are composable
pairs, such an edge is the start of exactly one step of the grid which ends at the unit.

## Main definitions

* `FusionFieldTheory.CosliceTwo.closedEdges`, `closedVer`: the edges and their vertical parts.
* `FusionFieldTheory.CosliceTwo.edgesToUnit`: steps of the grid which end at the unit.

## Main results

* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_edgesToUnitStart`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (Index IsTarget model corepMap part vertexIndex)
open FusionFieldTheory.Codiagonal (pairIndex pairHom planeHom lineIndex restrict IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- Restriction to a rectangle is natural in the label. -/
theorem restrict_label (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) {r r' : ℕ}
    (g : @Quiver.Hom SegalGamma _ r r') {n a b : SimplexCategory} (f : a ⟶ n)
    (h : b ⟶ n) (hfh : IsBelow f h) :
    (Codiagonal.diagram C).map (X := lineIndex r n) (Y := lineIndex r' n) (g, 𝟙 _) ≫
        restrict C r' f h hfh =
      restrict C r f h hfh ≫
        (model C).map (X := Index.mk r (pairIndex a b)) (Y := Index.mk r' (pairIndex a b))
          (g, 𝟙 _) := by
  let u : lineIndex r n ⟶ lineIndex r' n := (g, 𝟙 _)
  let v : Index.mk r (pairIndex a b) ⟶ Index.mk r' (pairIndex a b) := (g, 𝟙 _)
  have e : Codiagonal.boxLift r' f h hfh ≫ Codiagonal.shapeMap u =
      corepMap v ≫ Codiagonal.boxLift r f h hfh := by
    refine (cancel_mono (part (Codiagonal.triangle r n)).ι).1 ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg (Codiagonal.boxLift r' f h hfh ≫ ·)
      (show Codiagonal.shapeMap u ≫ (part (Codiagonal.triangle r n)).ι =
        (part (Codiagonal.triangle r' n)).ι ≫ corepMap (Codiagonal.planeIndex u) from rfl)).trans
      ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine ((congrArg (· ≫ _) (Codiagonal.boxLift_ι f h hfh)).trans
      (CobordismLow.Local.corepMap_comp _ _)).trans (Eq.trans ?_
        ((congrArg (_ ≫ ·) (Codiagonal.boxLift_ι f h hfh)).trans
          (CobordismLow.Local.corepMap_comp _ _)).symm)
    exact congrArg corepMap (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((congrArg Quiver.Hom.op (funext fun i ↦ Category.comp_id (planeHom f h i))).trans
        (congrArg Quiver.Hom.op (funext fun i ↦ Category.id_comp (planeHom f h i))).symm))
  refine (Category.assoc _ _ _).symm.trans ?_
  refine ((congrArg (· ≫ _) ((Canon.mapSpace.precomp_comp _ _ _).symm.trans
    ((congrArg (Canon.mapSpace.precomp · (model C)) e).trans
      (Canon.mapSpace.precomp_comp _ _ _)))).trans (Category.assoc _ _ _)).trans ?_
  exact (congrArg (_ ≫ ·) (CobordismLow.Local.precomp_evalModel v)).trans
    (Category.assoc _ _ _).symm

/-- A comparison map followed by a map of cospans of diagrams. -/
theorem hoPullbackFunctor_lift_comp_map {J : Type*} [Category J] {W F G H F' G' H' : J ⥤ SSet.{0}}
    {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'} {a : W ⟶ F} {b : W ⟶ G}
    (w : a ≫ f = b ≫ g) (α : F ⟶ F') (β : G ⟶ G') (γ : H ⟶ H') (hα : f ≫ γ = α ≫ f')
    (hβ : g ≫ γ = β ≫ g') {a' : W ⟶ F'} {b' : W ⟶ G'} (w' : a' ≫ f' = b' ≫ g')
    (ha : a ≫ α = a') (hb : b ≫ β = b') :
    hoPullbackFunctor.lift w ≫ hoPullbackFunctor.map α β γ hα hβ = hoPullbackFunctor.lift w' :=
  NatTrans.ext (funext fun j ↦ (hoPullback.lift_map (a := a.app j) (b := b.app j)
    (NatTrans.congr_app w j) (α.app j) (β.app j) (γ.app j) (NatTrans.congr_app hα j)
    (NatTrans.congr_app hβ j)).trans
    (hoPullback.lift_congr _ (NatTrans.congr_app ha j) (NatTrans.congr_app hb j)))

section Closed

variable {J : Type*} [Category J] {T M W T' M' W' : J ⥤ SSet.{0}} (e₀ e₁ : T ⟶ M) (u : W ⟶ M)

/-- The points with both ends among given units. -/
abbrev closedPoints : J ⥤ SSet.{0} :=
  hoPullbackFunctor (lift e₀ e₁) (u ⊗ₘ u)

variable {e₀ e₁ u}

/-- A family of points with both ends among the units. -/
abbrev closedPointsLift {S : J ⥤ SSet.{0}} (s : S ⟶ T) (v₀ v₁ : S ⟶ W) (h₀ : s ≫ e₀ = v₀ ≫ u)
    (h₁ : s ≫ e₁ = v₁ ≫ u) : S ⟶ closedPoints e₀ e₁ u :=
  hoPullbackFunctor.lift (a := s) (b := lift v₀ v₁) (f := lift e₀ e₁) (g := u ⊗ₘ u)
    (CartesianMonoidalCategory.hom_ext _ _ (by simp [h₀]) (by simp [h₁]))

/-- The units as points with both ends among the units. -/
abbrev closedPointsUnit (s : W ⟶ T) (h₀ : s ≫ e₀ = u) (h₁ : s ≫ e₁ = u) :
    W ⟶ closedPoints e₀ e₁ u :=
  closedPointsLift s (𝟙 W) (𝟙 W) (h₀.trans (Category.id_comp u).symm)
    (h₁.trans (Category.id_comp u).symm)

variable {e₀' e₁' : T' ⟶ M'} {u' : W' ⟶ M'}

/-- Points with both ends among the units move along maps of edges, objects and units. -/
abbrev closedPointsMap (t : T ⟶ T') (m : M ⟶ M') (w : W ⟶ W') (h₀ : e₀ ≫ m = t ≫ e₀')
    (h₁ : e₁ ≫ m = t ≫ e₁') (hu : u ≫ m = w ≫ u') :
    closedPoints e₀ e₁ u ⟶ closedPoints e₀' e₁' u' :=
  hoPullbackFunctor.map t (w ⊗ₘ w) (m ⊗ₘ m)
    (CartesianMonoidalCategory.hom_ext _ _ (by simp [h₀]) (by simp [h₁]))
    (by rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hu])

/-- Families of closed points commute with maps of closed points. -/
theorem closedPointsLift_map {S S' : J ⥤ SSet.{0}} {s : S ⟶ T} {v₀ v₁ : S ⟶ W}
    {k₀ : s ≫ e₀ = v₀ ≫ u} {k₁ : s ≫ e₁ = v₁ ≫ u} {s' : S' ⟶ T'} {v₀' v₁' : S' ⟶ W'}
    {k₀' : s' ≫ e₀' = v₀' ≫ u'} {k₁' : s' ≫ e₁' = v₁' ≫ u'} (t : T ⟶ T') (m : M ⟶ M')
    (w : W ⟶ W') (h₀ : e₀ ≫ m = t ≫ e₀') (h₁ : e₁ ≫ m = t ≫ e₁') (hu : u ≫ m = w ≫ u')
    (a : S ⟶ S') (hs : s ≫ t = a ≫ s') (hv₀ : v₀ ≫ w = a ≫ v₀') (hv₁ : v₁ ≫ w = a ≫ v₁') :
    closedPointsLift s v₀ v₁ k₀ k₁ ≫ closedPointsMap t m w h₀ h₁ hu =
      a ≫ closedPointsLift s' v₀' v₁' k₀' k₁' := by
  have hb : lift v₀ v₁ ≫ (w ⊗ₘ w) = a ≫ lift v₀' v₁' := by simp [hv₀, hv₁]
  have hw : (a ≫ s') ≫ lift e₀' e₁' = (a ≫ lift v₀' v₁') ≫ (u' ⊗ₘ u') :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [k₀']) (by simp [k₁'])
  refine (hoPullbackFunctor_lift_comp_map _ _ _ _ _ _ hw hs hb).trans
    (NatTrans.ext (funext fun j ↦ ?_))
  have hs' : s' ≫ lift e₀' e₁' = lift v₀' v₁' ≫ (u' ⊗ₘ u') :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [k₀']) (by simp [k₁'])
  exact (hoPullback.comp_lift (NatTrans.congr_app hs' j) (a.app j)).symm

/-- A map of closed points carries units to units. -/
theorem closedPointsUnit_map {s : W ⟶ T} {k₀ : s ≫ e₀ = u} {k₁ : s ≫ e₁ = u} {s' : W' ⟶ T'}
    {k₀' : s' ≫ e₀' = u'} {k₁' : s' ≫ e₁' = u'} (t : T ⟶ T') (m : M ⟶ M') (w : W ⟶ W')
    (h₀ : e₀ ≫ m = t ≫ e₀') (h₁ : e₁ ≫ m = t ≫ e₁') (hu : u ≫ m = w ≫ u')
    (hs : s ≫ t = w ≫ s') :
    closedPointsUnit s k₀ k₁ ≫ closedPointsMap t m w h₀ h₁ hu =
      w ≫ closedPointsUnit s' k₀' k₁' :=
  closedPointsLift_map t m w h₀ h₁ hu w hs ((Category.id_comp w).trans (Category.comp_id w).symm)
    ((Category.id_comp w).trans (Category.comp_id w).symm)

/-- A map of closed points given by weak equivalences is one. -/
theorem isWeakEquivalence_closedPointsMap (t : T ⟶ T') (m : M ⟶ M') (w : W ⟶ W')
    (h₀ : e₀ ≫ m = t ≫ e₀') (h₁ : e₁ ≫ m = t ≫ e₁') (hu : u ≫ m = w ≫ u') (j : J)
    [SSet.KanComplex (T.obj j)] [SSet.KanComplex (M.obj j)] [SSet.KanComplex (W.obj j)]
    [SSet.KanComplex (T'.obj j)] [SSet.KanComplex (M'.obj j)] [SSet.KanComplex (W'.obj j)]
    (ht : IsWeakEquivalence (t.app j)) (hm : IsWeakEquivalence (m.app j))
    (hw : IsWeakEquivalence (w.app j)) :
    IsWeakEquivalence ((closedPointsMap t m w h₀ h₁ hu).app j) :=
  have : SSet.KanComplex (MonoidalCategory.tensorObj (W.obj j) (W.obj j)) :=
    kanComplex_tensor (W.obj j) (W.obj j)
  have : SSet.KanComplex (MonoidalCategory.tensorObj (M.obj j) (M.obj j)) :=
    kanComplex_tensor (M.obj j) (M.obj j)
  have : SSet.KanComplex (MonoidalCategory.tensorObj (W'.obj j) (W'.obj j)) :=
    kanComplex_tensor (W'.obj j) (W'.obj j)
  have : SSet.KanComplex (MonoidalCategory.tensorObj (M'.obj j) (M'.obj j)) :=
    kanComplex_tensor (M'.obj j) (M'.obj j)
  have : SSet.KanComplex ((M ⊗ M).obj j) := kanComplex_tensor (M.obj j) (M.obj j)
  have : SSet.KanComplex ((W ⊗ W).obj j) := kanComplex_tensor (W.obj j) (W.obj j)
  have : SSet.KanComplex ((M' ⊗ M').obj j) := kanComplex_tensor (M'.obj j) (M'.obj j)
  have : SSet.KanComplex ((W' ⊗ W').obj j) := kanComplex_tensor (W'.obj j) (W'.obj j)
  isWeakEquivalence_hoPullback_map_of_isWeakEquivalence ht
    (isWeakEquivalence_tensorHom_of_kanComplex hw hw)
    (isWeakEquivalence_tensorHom_of_kanComplex hm hm)
    (NatTrans.congr_app (show lift e₀ e₁ ≫ (m ⊗ₘ m) = t ≫ lift e₀' e₁' from
      CartesianMonoidalCategory.hom_ext _ _ (by simp [h₀]) (by simp [h₁])) j)
    (NatTrans.congr_app (show (u ⊗ₘ u) ≫ (m ⊗ₘ m) = (w ⊗ₘ w) ≫ (u' ⊗ₘ u') from by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hu]) j)

/-- Closed points of Kan complexes form Kan complexes. -/
theorem kanComplex_closedPoints (j : J) [SSet.KanComplex (T.obj j)] [SSet.KanComplex (M.obj j)]
    [SSet.KanComplex (W.obj j)] : SSet.KanComplex ((closedPoints e₀ e₁ u).obj j) :=
  have : SSet.KanComplex ((M ⊗ M).obj j) := kanComplex_tensor (M.obj j) (M.obj j)
  have : SSet.KanComplex ((W ⊗ W).obj j) := kanComplex_tensor (W.obj j) (W.obj j)
  kanComplex_hoPullback _ _

end Closed

/-- The unit label in the levels, naturally in the target. -/
abbrev levelUnit (a b : SimplexCategory) : levelEval 0 a b ⟶ levelEval 1 a b :=
  Functor.whiskerLeft modelFunctor ((evaluation _ _).map
    ((SegalGamma.unitHom (1 : ℕ), 𝟙 _) : Index.mk (0 : ℕ) (pairIndex a b) ⟶
      Index.mk (1 : ℕ) (pairIndex a b)))

/-- The unit label in the total spaces, naturally in the target. -/
abbrev totalUnit (n : SimplexCategory) : totalEval 0 n ⟶ totalEval 1 n :=
  Functor.whiskerLeft diagramFunctor ((evaluation _ _).map
    ((SegalGamma.unitHom (1 : ℕ), 𝟙 _) : lineIndex (0 : ℕ) n ⟶ lineIndex (1 : ℕ) n))

/-- A point of a line in the rectangle of a point. -/
abbrev restrictPoint (m : ℕ) : totalEval m ⦋0⦌ ⟶ levelEval m ⦋0⦌ ⦋0⦌ :=
  restrictNat m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)

/-- Restriction to a rectangle commutes with the unit label. -/
theorem totalUnit_restrictNat {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    totalUnit n ≫ restrictNat 1 f g h = restrictNat 0 f g h ≫ levelUnit a b :=
  NatTrans.ext (funext fun C ↦ restrict_label C (r := 0) (r' := 1)
    (SegalGamma.unitHom (1 : ℕ)) f g h)

/-- A vertex of an edge in the levels of a point. -/
abbrev edgeVertex (j : Fin 2) : totalEval 1 ⦋1⦌ ⟶ levelEval 1 ⦋0⦌ ⦋0⦌ :=
  restrictNat 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
    fun _ _ ↦ le_rfl

/-- The vertex of a degenerate edge. -/
theorem totalEvalMap_edgeVertex (j : Fin 2) :
    totalEvalMap 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ edgeVertex j = restrictPoint 1 := by
  refine NatTrans.ext (funext fun C ↦ ?_)
  exact (Codiagonal.map_restrict (C := C) (r := 1) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) fun _ _ ↦ le_rfl).trans
    (Codiagonal.restrict_congr (C := C) (r := 1) (hom_zero_ext _ _) (hom_zero_ext _ _) _)

/-- The objects of a point at the units. -/
abbrev gridPointUnit : totalEval 0 ⦋0⦌ ⟶ levelEval 1 ⦋0⦌ ⦋0⦌ :=
  restrictPoint 0 ≫ levelUnit ⦋0⦌ ⦋0⦌

/-- A vertex of an edge is the point of the vertex of the edge. -/
theorem totalEvalMap_restrictPoint (j : Fin 2) :
    totalEvalMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) ≫ restrictPoint 1 = edgeVertex j := by
  refine NatTrans.ext (funext fun C ↦ ?_)
  exact (Codiagonal.map_restrict (C := C) (r := 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
    (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)).trans
      (Codiagonal.restrict_congr (C := C) (r := 1) (Category.id_comp _) (Category.id_comp _) _)

/-- An edge at the unit label has its ends at the units. -/
theorem totalUnit_line_edgeVertex (j : Fin 2) :
    totalUnit ⦋1⦌ ≫ edgeVertex j =
      totalEvalMap 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) ≫ gridPointUnit := by
  refine (totalUnit_restrictNat _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ _) (NatTrans.ext (funext fun C ↦ ?_))
  exact ((Codiagonal.map_restrict (C := C) (r := 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
    (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)).trans
      (Codiagonal.restrict_congr (C := C) (r := 0) (Category.id_comp _) (Category.id_comp _) _)
      ).symm

variable (Z : Canon.GammaSpace.{0} 3)

/-- The units over the grids. -/
abbrev unitObjects : NUpleSimplicialSpace.{0} 2 :=
  gridValue Z Codiagonal.decalageFunctor (totalEval 0 ⦋0⦌)

/-- The objects over the grids. -/
abbrev gridObjects : NUpleSimplicialSpace.{0} 2 :=
  gridValue Z Codiagonal.decalageFunctor (levelEval 1 ⦋0⦌ ⦋0⦌)

/-- The units among the objects. -/
abbrev objectUnit : unitObjects Z ⟶ gridObjects Z :=
  gridValueMap Z Codiagonal.decalageFunctor (restrictPoint 0 ≫ levelUnit ⦋0⦌ ⦋0⦌)

/-- The ends of the edges. -/
abbrev edgeEnds :
    gridValue Z Codiagonal.decalageFunctor (totalEval 1 ⦋1⦌) ⟶ gridObjects Z ⊗ gridObjects Z :=
  lift (gridValueMap Z Codiagonal.decalageFunctor (edgeVertex 0))
    (gridValueMap Z Codiagonal.decalageFunctor (edgeVertex 1))

/-- **Edges with both ends at the unit.** -/
abbrev closedEdges : NUpleSimplicialSpace.{0} 2 :=
  closedPoints (gridValueMap Z Codiagonal.decalageFunctor (edgeVertex 0))
    (gridValueMap Z Codiagonal.decalageFunctor (edgeVertex 1)) (objectUnit Z)

/-- Vertical edges with the end at the unit. -/
abbrev closedVer : NUpleSimplicialSpace.{0} 2 :=
  hoPullbackFunctor (verticalVertex Z 1 1) (objectUnit Z)

/-- Horizontal edges with the start at the unit. -/
abbrev closedHor : NUpleSimplicialSpace.{0} 2 :=
  hoPullbackFunctor (gridValueMap Z Codiagonal.decalageFunctor
    (levelEvalMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌))) (objectUnit Z)

/-- The end of an edge is that of its vertical part. -/
theorem edgeEnds_snd :
    edgeEnds Z ≫ snd _ _ = gridValueMap Z Codiagonal.decalageFunctor
      (restrictNat 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌)
        (Codiagonal.isBelow_const_last _ _)) ≫ verticalVertex Z 1 1 := by
  rw [lift_snd]
  refine NatTrans.ext (funext fun q ↦ ?_)
  exact ((Codiagonal.restrict_levMap _ _ (Codiagonal.isBelow_const_last _ _) _ _).trans
    (Codiagonal.restrict_congr (Category.id_comp _) (Category.comp_id _) _)).symm

/-- The start of an edge is that of its horizontal part. -/
theorem edgeEnds_fst :
    edgeEnds Z ≫ fst _ _ = gridValueMap Z Codiagonal.decalageFunctor
      (restrictNat 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
        (Codiagonal.isBelow_const_zero _ _)) ≫ gridValueMap Z Codiagonal.decalageFunctor
          (levelEvalMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)) := by
  rw [lift_fst]
  refine NatTrans.ext (funext fun q ↦ ?_)
  exact ((Codiagonal.restrict_levMap _ _ (Codiagonal.isBelow_const_zero _ _) _ _).trans
    (Codiagonal.restrict_congr (Category.comp_id _) (Category.id_comp _) _)).symm

/-- The vertical part of a closed edge. -/
abbrev toVer : closedEdges Z ⟶ closedVer Z :=
  hoPullbackFunctor.map (gridValueMap Z Codiagonal.decalageFunctor
      (restrictNat 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌)
        (Codiagonal.isBelow_const_last _ _)))
    (snd _ _) (snd _ _) (edgeEnds_snd Z) (tensorHom_snd _ _)

/-- A degenerate edge at a unit has both ends there. -/
theorem totalUnit_edgeVertex (j : Fin 2) :
    (totalUnit ⦋0⦌ ≫ totalEvalMap 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫ edgeVertex j =
      restrictPoint 0 ≫ levelUnit ⦋0⦌ ⦋0⦌ := by
  rw [Category.assoc, totalEvalMap_edgeVertex, totalUnit_restrictNat]

/-- The units as closed edges. -/
def edgeUnit : unitObjects Z ⟶ closedEdges Z :=
  closedPointsUnit (gridValueMap Z Codiagonal.decalageFunctor
      (totalUnit ⦋0⦌ ≫ totalEvalMap 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)))
    (by rw [← Functor.whiskerLeft_comp, totalUnit_edgeVertex])
    (by rw [← Functor.whiskerLeft_comp, totalUnit_edgeVertex])

/-- The edges at the unit label over the grids. -/
abbrev lineUnits : NUpleSimplicialSpace.{0} 2 :=
  gridValue Z Codiagonal.decalageFunctor (totalEval 0 ⦋1⦌)

/-- **The edges at the unit label as closed edges.** -/
def lineUnit : lineUnits Z ⟶ closedEdges Z :=
  closedPointsLift (gridValueMap Z Codiagonal.decalageFunctor (totalUnit ⦋1⦌))
    (gridValueMap Z Codiagonal.decalageFunctor (totalEvalMap 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)))
    (gridValueMap Z Codiagonal.decalageFunctor (totalEvalMap 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)))
    (by rw [← Functor.whiskerLeft_comp, totalUnit_line_edgeVertex, Functor.whiskerLeft_comp])
    (by rw [← Functor.whiskerLeft_comp, totalUnit_line_edgeVertex, Functor.whiskerLeft_comp])

/-- A vertical edge degenerate at an object. -/
abbrev verDegenerate : gridObjects Z ⟶
    gridValue Z Codiagonal.decalageFunctor (levelEval 1 ⦋0⦌ ⦋1⦌) :=
  gridValueMap Z Codiagonal.decalageFunctor
    (levelEvalMap 1 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))

/-- The end of a degenerate vertical edge. -/
theorem verDegenerate_vertex (j : Fin 2) :
    verDegenerate Z ≫ verticalVertex Z 1 j = 𝟙 _ := by
  rw [← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp, ← Functor.map_comp]
  rw [show vertexIndex 1 (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
      vertexIndex 1 (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) = 𝟙 _ from
    Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ by
      fin_cases i <;> exact hom_zero_ext _ _))]
  rw [CategoryTheory.Functor.map_id, Functor.whiskerLeft_id', Functor.whiskerLeft_id']
  rfl

/-- The units as vertical edges with the end at the unit. -/
def verUnit : unitObjects Z ⟶ closedVer Z :=
  hoPullbackFunctor.lift (a := objectUnit Z ≫ verDegenerate Z) (b := 𝟙 _)
    (f := verticalVertex Z 1 1) (g := objectUnit Z)
    (by rw [Category.assoc, verDegenerate_vertex, Category.comp_id, Category.id_comp])

/-- The vertical part of a unit is a unit. -/
theorem edgeUnit_toVer : edgeUnit Z ≫ toVer Z = verUnit Z := by
  refine hoPullbackFunctor_lift_comp_map ?w _ _ _ _ _ _ ?_ (lift_snd _ _)
  case w =>
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp only [Category.assoc, lift_fst,
      lift_snd, tensorHom_fst, tensorHom_snd, lift_fst_assoc, lift_snd_assoc, Category.id_comp] <;>
      rw [← Functor.whiskerLeft_comp, totalUnit_edgeVertex]
  refine (Functor.whiskerLeft_comp _ _ _).symm.trans
    ((congrArg (gridValueMap Z Codiagonal.decalageFunctor) ?_).trans
      (Functor.whiskerLeft_comp _ _ _))
  rw [← totalUnit_restrictNat, Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) (NatTrans.ext (funext fun C ↦ ?_))
  exact (Codiagonal.map_restrict (C := C) (r := 1) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) (Codiagonal.isBelow_const_last _ _)).trans
    ((Codiagonal.restrict_congr (C := C) (r := 1) (hom_zero_ext _ _) (hom_zero_ext _ _) _).trans
      (Codiagonal.restrict_levMap (C := C) (r := 1) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
        (Codiagonal.isBelow_point _ _) (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).symm)

/-- The step of the grid in the second direction at a vertex. -/
abbrev gridStep (r : SimplexCategory) (j : Fin 2) :
    op (pairIndex r ⦋1⦌) ⟶ op (pairIndex r ⦋0⦌) :=
  (pairHom (𝟙 r) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op

/-- **Steps of closed edges which end at the unit.** -/
abbrev edgesToUnit (r : SimplexCategory) : SSet.{0} :=
  hoPullback ((closedEdges Z).map (gridStep r 1)) ((edgeUnit Z).app (op (pairIndex r ⦋0⦌)))

/-- The start of a step of closed edges. -/
abbrev edgesToUnitStart (r : SimplexCategory) :
    edgesToUnit Z r ⟶ (closedEdges Z).obj (op (pairIndex r ⦋0⦌)) :=
  hoPullback.fst _ _ ≫ (closedEdges Z).map (gridStep r 0)

variable {Z} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ'

/-- The units over the grids are Kan complexes. -/
theorem kanComplex_unitObjects (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((unitObjects Z).obj q) :=
  Codiagonal.kanComplex_obj (isTarget_gridDecalage hZ hZ' q) _

/-- The units over the grids are weakly contractible. -/
theorem isWeakEquivalence_toUnit_unitObjects (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((unitObjects Z).obj q)) := by
  let D := Codiagonal.decalage ((gridPower Z).obj q)
  let k : (Fin 2 → SimplexCategory)ᵒᵖ := op (pairIndex ⦋0⦌ ⦋0⦌)
  have h := (isTarget_gridDecalage hZ hZ' q).special 0 k
  have hiso : IsIso (toUnit (∏ᶜ fun _ : Fin 0 => (D.obj ((1 : ℕ) : SegalGamma)).obj k)) :=
    ⟨Limits.Pi.lift fun i => i.elim0, Limits.Pi.hom_ext _ _ fun i => i.elim0, toUnit_unique _ _⟩
  have hD : IsWeakEquivalence (toUnit ((D.obj (0 : ℕ)).obj k)) := by
    rw [toUnit_unique (toUnit ((D.obj (0 : ℕ)).obj k))
      (Limits.Pi.lift (fun β : Fin 0 => (D.map (SegalGamma.segalMorphism 0 β)).app k) ≫ toUnit _)]
    exact h.comp (@isWeakEquivalence_of_isIso _ _ _ hiso)
  have := Codiagonal.isIso_restrict_zero D 0
  exact (isWeakEquivalence_toUnit_iff (isWeakEquivalence_of_isIso
      (Codiagonal.restrict D 0 (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)))).2
    ((isWeakEquivalence_toUnit_iff (Codiagonal.isWeakEquivalence_toLevels D 0 k)).1 hD)

/-- Maps of grids are weak equivalences on the units. -/
theorem isWeakEquivalence_unitObjects_map {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') :
    IsWeakEquivalence ((unitObjects Z).map u) := by
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_toUnit_unitObjects hZ hZ' q') ?_
  rw [toUnit_unique ((unitObjects Z).map u ≫ toUnit _) (toUnit _)]
  exact isWeakEquivalence_toUnit_unitObjects hZ hZ' q

/-- Closed edges are Kan complexes. -/
theorem kanComplex_closedEdges (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((closedEdges Z).obj q) :=
  have := kanComplex_gridDecalage (m := 1) hZ hZ' ⦋0⦌ ⦋0⦌ q
  have := kanComplex_unitObjects hZ hZ' q
  have : SSet.KanComplex ((gridValue Z Codiagonal.decalageFunctor (totalEval 1 ⦋1⦌)).obj q) :=
    Codiagonal.kanComplex_obj (isTarget_gridDecalage hZ hZ' q) _
  have : SSet.KanComplex ((gridObjects Z ⊗ gridObjects Z).obj q) := kanComplex_tensor _ _
  have : SSet.KanComplex ((unitObjects Z ⊗ unitObjects Z).obj q) := kanComplex_tensor _ _
  kanComplex_hoPullback _ _

/-- Vertical edges with the end at the unit are Kan complexes. -/
theorem kanComplex_closedVer (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((closedVer Z).obj q) :=
  have := kanComplex_gridDecalage (m := 1) hZ hZ' ⦋0⦌ ⦋0⦌ q
  have := kanComplex_gridDecalage (m := 1) hZ hZ' ⦋0⦌ ⦋1⦌ q
  have := kanComplex_unitObjects hZ hZ' q
  kanComplex_hoPullback _ _

/-- Horizontal edges with the start at the unit are Kan complexes. -/
theorem kanComplex_closedHor (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((closedHor Z).obj q) :=
  have := kanComplex_gridDecalage (m := 1) hZ hZ' ⦋0⦌ ⦋0⦌ q
  have := kanComplex_gridDecalage (m := 1) hZ hZ' ⦋1⦌ ⦋0⦌ q
  have := kanComplex_unitObjects hZ hZ' q
  kanComplex_hoPullback _ _

/-- **A closed edge is its vertical part** when a horizontal edge starting at the unit is its
end. -/
theorem isWeakEquivalence_toVer (q : (Fin 2 → SimplexCategory)ᵒᵖ)
    (hhor : IsWeakEquivalence ((hoPullbackFunctor.fst _ _ ≫
      gridValueMap Z Codiagonal.decalageFunctor
        (levelEvalMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)) :
          closedHor Z ⟶ gridObjects Z).app q)) :
    IsWeakEquivalence ((toVer Z).app q) := by
  let M := (gridObjects Z).obj q
  let O := (unitObjects Z).obj q
  have : SSet.KanComplex M := kanComplex_gridDecalage (m := 1) hZ hZ' ⦋0⦌ ⦋0⦌ q
  have : SSet.KanComplex O := kanComplex_unitObjects hZ hZ' q
  have : SSet.KanComplex ((gridValue Z Codiagonal.decalageFunctor (totalEval 1 ⦋1⦌)).obj q) :=
    Codiagonal.kanComplex_obj (isTarget_gridDecalage hZ hZ' q) _
  have := kanComplex_gridDecalage (m := 1) hZ hZ' ⦋1⦌ ⦋0⦌ q
  have := kanComplex_gridDecalage (m := 1) hZ hZ' ⦋0⦌ ⦋1⦌ q
  have := kanComplex_closedHor hZ hZ' q
  have := kanComplex_closedVer hZ hZ' q
  have := kanComplex_vertexPower (op ⦋1⦌) M
  have := kanComplex_vertexPower (op ⦋1⦌) O
  have : SSet.KanComplex
      ((Codiagonal.total (Codiagonal.decalage ((gridPower Z).obj q)) 1).obj (op ⦋1⦌)) :=
    ‹SSet.KanComplex ((gridValue Z Codiagonal.decalageFunctor (totalEval 1 ⦋1⦌)).obj q)›
  let o : O ⟶ M := (objectUnit Z).app q
  let pw (A : SSet.{0}) : MonoidalCategory.tensorObj A A ⟶ (vertexPower.obj (op ⦋1⦌)).obj A :=
    vertexPower.lift (op ⦋1⦌) ![fst A A, snd A A]
  have hw : ∀ (A : SSet.{0}), IsIso (pw A) := fun A ↦
    ⟨lift (vertexPower.π (op ⦋1⦌) A 0) (vertexPower.π (op ⦋1⦌) A 1),
      CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, vertexPower.lift_π]; simp)
        (by rw [Category.assoc, lift_snd, vertexPower.lift_π]; simp),
      vertexPower.hom_ext fun v ↦ by
        rw [Category.assoc, vertexPower.lift_π, Category.id_comp]
        revert v
        exact Fin.forall_fin_two.2 ⟨lift_fst _ _, lift_snd _ _⟩⟩
  have ho : (o ⊗ₘ o) ≫ pw M = pw O ≫ (vertexPower.obj (op ⦋1⦌)).map o :=
    vertexPower.hom_ext fun v ↦ by
      rw [Category.assoc, vertexPower.lift_π, Category.assoc, vertexPower.map_π,
        ← Category.assoc (pw O), vertexPower.lift_π]
      revert v
      exact Fin.forall_fin_two.2 ⟨tensorHom_fst _ _, tensorHom_snd _ _⟩
  let E : (Codiagonal.total (Codiagonal.decalage ((gridPower Z).obj q)) 1).obj (op ⦋1⦌) ⟶
      MonoidalCategory.tensorObj M M := (edgeEnds Z).app q
  have h := isHomotopyPullback_pairPins (M := M) (O := O)
    (isHomotopyPullback_edge (C := Codiagonal.decalage ((gridPower Z).obj q)) (m := 1)
      (isTarget_gridDecalage hZ hZ' q))
    (ends := E ≫ pw M)
    (h₀ := (gridValueMap Z Codiagonal.decalageFunctor
      (levelEvalMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌))).app q)
    (w₁ := (verticalVertex Z 1 1).app q)
    (by rw [Category.assoc, vertexPower.lift_π]; exact NatTrans.congr_app (edgeEnds_fst Z) q)
    (by rw [Category.assoc, vertexPower.lift_π]; exact NatTrans.congr_app (edgeEnds_snd Z) q) o
  have hf : IsWeakEquivalence ((hoPullback.map (f := E) (g := o ⊗ₘ o) (f' := E ≫ pw M)
      (g' := (vertexPower.obj (op ⦋1⦌)).map o) (𝟙 _) (pw O) (pw M) (Category.id_comp _).symm
        ho)) :=
    have := hw M; have := hw O
    @isWeakEquivalence_of_isIso _ _ _ (hoPullback.isIso_map _ _ _ _ ho)
  have : SSet.KanComplex (hoPullback (E ≫ pw M) ((vertexPower.obj (op ⦋1⦌)).map o)) :=
    kanComplex_hoPullback _ _
  have : SSet.KanComplex (hoPullback ((gridValueMap Z Codiagonal.decalageFunctor
      (levelEvalMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌))).app q) o) :=
    kanComplex_closedHor hZ hZ' q
  have : SSet.KanComplex (hoPullback ((verticalVertex Z 1 1).app q) o) :=
    kanComplex_closedVer hZ hZ' q
  have hb := h.isWeakEquivalence_lift.comp
    (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence hhor _)
  refine (congrArg IsWeakEquivalence ?_).mp (hf.comp hb)
  refine (congrArg (_ ≫ ·) (hoPullback.lift_snd _)).trans
    ((hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (hoPullback.map_congr _ _ ?_ ?_ ?_))
  · exact Category.id_comp _
  · exact vertexPower.lift_π _ _
  · exact vertexPower.lift_π _ _

/-- The unit is terminal among vertical edges with the end at the unit. -/
theorem isWeakEquivalence_closedVerStart (r : SimplexCategory) :
    IsWeakEquivalence (hoPullback.fst ((closedVer Z).map (gridStep r 1))
        ((verUnit Z).app (op (pairIndex r ⦋0⦌))) ≫ (closedVer Z).map (gridStep r 0)) := by
  let V := gridValue Z Codiagonal.decalageFunctor (levelEval 1 ⦋0⦌ ⦋1⦌)
  let M := gridObjects Z
  let W := unitObjects Z
  let s₁ : (Fin 2 → SimplexCategory)ᵒᵖ := op (pairIndex r ⦋1⦌)
  let s₀ : (Fin 2 → SimplexCategory)ᵒᵖ := op (pairIndex r ⦋0⦌)
  let c : s₀ ⟶ s₁ := (pairHom (𝟙 r) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op
  have : SSet.KanComplex (V.obj s₁) := kanComplex_gridDecalage (m := 1) hZ hZ' ⦋0⦌ ⦋1⦌ s₁
  have : SSet.KanComplex (V.obj s₀) := kanComplex_gridDecalage (m := 1) hZ hZ' ⦋0⦌ ⦋1⦌ s₀
  have : SSet.KanComplex (M.obj s₁) := kanComplex_gridDecalage (m := 1) hZ hZ' ⦋0⦌ ⦋0⦌ s₁
  have : SSet.KanComplex (M.obj s₀) := kanComplex_gridDecalage (m := 1) hZ hZ' ⦋0⦌ ⦋0⦌ s₀
  have : SSet.KanComplex (W.obj s₁) := kanComplex_unitObjects hZ hZ' s₁
  have : SSet.KanComplex (W.obj s₀) := kanComplex_unitObjects hZ hZ' s₀
  have hσ : (verDegenerate Z).app s₀ ≫ (verticalVertex Z 1 1).app s₀ = 𝟙 _ :=
    NatTrans.congr_app (verDegenerate_vertex Z 1) s₀
  -- the units at the start of the grid are those at its end
  have hc : ∀ j, c ≫ gridStep r j = 𝟙 s₀ := fun j ↦ by
    rw [← op_comp, Codiagonal.pairHom_comp, Category.id_comp,
      SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ _) (𝟙 _),
      Codiagonal.pairHom_id, op_id]
  exact isWeakEquivalence_pinnedStart_of_pins (O := W.obj s₀) (O₁ := W.obj s₁)
    (a₀ := V.map (gridStep r 0)) (a₁ := V.map (gridStep r 1))
    (w := (verticalVertex Z 1 1).app s₁) (w' := (verticalVertex Z 1 1).app s₀)
    (m₀ := M.map (gridStep r 0)) (m₁ := M.map (gridStep r 1)) (σ := (verDegenerate Z).app s₀)
    (o₁ := (objectUnit Z).app s₁) (o' := (objectUnit Z).app s₀)
    (b₀ := W.map (gridStep r 0)) (b₁ := W.map (gridStep r 1)) (c := W.map c)
    ((verticalVertex Z 1 1).naturality _).symm ((verticalVertex Z 1 1).naturality _).symm hσ
    ((objectUnit Z).naturality _).symm ((objectUnit Z).naturality _).symm
    (by rw [← W.map_comp, hc, W.map_id]) (by rw [← W.map_comp, hc, W.map_id])
    (isWeakEquivalence_unitObjects_map hZ hZ' _)
    (isHomotopyPullback_modelEdges_flip (G := gridPower Z ⋙ Codiagonal.decalageFunctor) (m := 1)
      (r := r) (isTarget_gridDecalage hZ hZ') (hasEdgesPullback_decalage_flip hZ hZ'))

/-- **The unit is terminal among closed edges**: a closed edge is the start of one step of the
grid which ends at the unit. -/
theorem isWeakEquivalence_edgesToUnitStart (r : SimplexCategory)
    (hhor : ∀ q, IsWeakEquivalence ((hoPullbackFunctor.fst _ _ ≫
      gridValueMap Z Codiagonal.decalageFunctor
        (levelEvalMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)) :
          closedHor Z ⟶ gridObjects Z).app q)) :
    IsWeakEquivalence (edgesToUnitStart Z r) := by
  have := kanComplex_gridDecalage (m := 1) hZ hZ' ⦋0⦌ ⦋0⦌ (op (pairIndex r ⦋1⦌))
  have := kanComplex_gridDecalage (m := 1) hZ hZ' ⦋0⦌ ⦋0⦌ (op (pairIndex r ⦋0⦌))
  have := kanComplex_gridDecalage (m := 1) hZ hZ' ⦋0⦌ ⦋1⦌ (op (pairIndex r ⦋1⦌))
  have := kanComplex_gridDecalage (m := 1) hZ hZ' ⦋0⦌ ⦋1⦌ (op (pairIndex r ⦋0⦌))
  have := kanComplex_unitObjects hZ hZ' (op (pairIndex r ⦋0⦌))
  have := kanComplex_unitObjects hZ hZ' (op (pairIndex r ⦋1⦌))
  have := kanComplex_closedEdges hZ hZ' (op (pairIndex r ⦋1⦌))
  have := kanComplex_closedEdges hZ hZ' (op (pairIndex r ⦋0⦌))
  have := kanComplex_closedVer hZ hZ' (op (pairIndex r ⦋1⦌))
  have := kanComplex_closedVer hZ hZ' (op (pairIndex r ⦋0⦌))
  have := kanComplex_hoPullback ((closedVer Z).map (gridStep r 1))
    ((verUnit Z).app (op (pairIndex r ⦋0⦌)))
  have hc := fun q ↦ isWeakEquivalence_toVer hZ hZ' q (hhor q)
  have eu : (edgeUnit Z).app (op (pairIndex r ⦋0⦌)) ≫ (toVer Z).app (op (pairIndex r ⦋0⦌)) =
      𝟙 _ ≫ (verUnit Z).app (op (pairIndex r ⦋0⦌)) :=
    (NatTrans.congr_app (edgeUnit_toVer Z) _).trans (Category.id_comp _).symm
  have h := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (f := (closedEdges Z).map (gridStep r 1)) (g := (edgeUnit Z).app (op (pairIndex r ⦋0⦌)))
    (f' := (closedVer Z).map (gridStep r 1)) (g' := (verUnit Z).app (op (pairIndex r ⦋0⦌)))
    (hc (op (pairIndex r ⦋1⦌))) (isWeakEquivalence_id _) (hc (op (pairIndex r ⦋0⦌)))
    ((toVer Z).naturality _)
    eu
  refine IsWeakEquivalence.of_comp_right (hc (op (pairIndex r ⦋0⦌))) ?_
  refine (congrArg IsWeakEquivalence ?_).mp (h.comp
    (isWeakEquivalence_closedVerStart hZ hZ' r))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.map_fst _ _ _ _ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((toVer Z).naturality _).symm).trans
      (Category.assoc _ _ _).symm)))

end FusionFieldTheory.CosliceTwo
