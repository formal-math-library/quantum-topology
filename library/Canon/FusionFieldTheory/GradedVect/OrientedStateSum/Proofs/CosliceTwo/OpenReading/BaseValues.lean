/-
Values of squares over closed steps at a unit step, from the squares of the levels.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.BaseLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideFamily
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LevelsFamilies

/-!
# The base values of square values over the closed steps

At a unit step the squares of the levels at the units, with their pins, give values
of squares over the closed steps: their first values are the reading of the base family into the
hub, their unit values are the closed point, and their cells are the squares of the levels.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_baseValues`: **the values.**
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_stepsPins`: pinning the closed steps is a weak
  equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd toUnit)
open FusionFieldTheory.Codiagonal (pairIndex pairHom lastEntry)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3}

section Squares

variable {K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {k : K ⟶ stepCells Z 1 ⦋0⦌}
  {j₀ : stepCells Z 0 ⦋0⦌ ⟶ K} (hj : j₀ ≫ k = stepsUnit Z 1 ⦋0⦌)
  {X O O₀ X₀ : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {d₀ d₁ : X ⟶ O} {l : O₀ ⟶ O}
  {t : O ⟶ stepCells Z 1 ⦋0⦌} {κ : O₀ ⟶ K} (hκ : κ ≫ k = l ≫ t)
  {v : chainsTimes X ⟶ unitResolved Z 1} (hv : v ≫ unitTail Z 1 = snd _ _ ≫ d₁ ≫ t)

/-- A lifted pair of pins over the chains is the lift of the pair over the chains. -/
theorem lift_chainsPins {A H K' W : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {f : A ⟶ H}
    {g : K' ⟶ H} {a : W ⟶ A} {b : W ⟶ K'} (w : a ≫ f = b ≫ g)
    (w' : chainsInto ◁ a ≫ snd chainsInto A ≫ f = (snd chainsInto W ≫ b) ≫ g) :
    chainsInto ◁ hoPullbackFunctor.lift w ≫ chainsPins f g = hoPullbackFunctor.lift w' := by
  refine hoPullback_ext ?_ ?_ ?_
  · rw [Category.assoc, chainsPins, hoPullbackMk_fst, functorLift_fst,
      ← MonoidalCategory.whiskerLeft_comp, functorLift_fst]
  · rw [Category.assoc, chainsPins, hoPullbackMk_snd, functorLift_snd, ← Category.assoc,
      CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, functorLift_snd]
  · rw [Category.assoc, chainsPins, hoPullbackMk_path, functorLift_paths, ← Category.assoc,
      CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, functorLift_paths]
    rw [← Category.assoc (chainsInto ◁ a), CartesianMonoidalCategory.whiskerLeft_snd]
    simp only [Category.assoc]

/-- On a closed unit edge the closed edge square is the unit square with its pins. -/
theorem unit_closedEdgeSquare {s : X₀ ⟶ X} {e₀ e₁ : X₀ ⟶ O₀} (w₀ : s ≫ d₀ = e₀ ≫ l)
    (w₁ : s ≫ d₁ = e₁ ≫ l) {v₀ : chainsTimes X₀ ⟶ unitResolved Z 0}
    (hs : chainsInto ◁ s ≫ v = v₀ ≫ unitResolvedLabel Z 1)
    (he : v₀ ≫ unitTail Z 0 ≫ j₀ = snd _ _ ≫ e₁ ≫ κ) :
    chainsInto ◁ closedPointsLift (u := l) s e₀ e₁ w₀ w₁ ≫
        closedEdgeSquare hj d₀ d₁ hκ hv =
      v₀ ≫ unitZeroPins hj ≫ pinStart Z 1 hj := by
  have h₁ : (s ≫ 𝟙 X) ≫ (d₁ ≫ t) = (e₁ ≫ κ) ≫ k := by
    rw [Category.comp_id, Category.assoc, hκ, ← Category.assoc, w₁, Category.assoc]
  have h₂ : closedPointsLift (u := l) s e₀ e₁ w₀ w₁ ≫ lastEndPins d₀ d₁ hκ =
      hoPullbackFunctor.lift h₁ := by
    rw [lastEndPins, closedEdgePins, hoPullbackFunctor.map_comp]
    exact hoPullbackFunctor_lift_comp_map _ _ _ _ _ _ h₁ (by simp) (by simp [pinTail])
  have h₃ : chainsInto ◁ (s ≫ 𝟙 X) ≫ snd chainsInto X ≫ d₁ ≫ t =
      (snd chainsInto X₀ ≫ e₁ ≫ κ) ≫ k := by
    rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, h₁]
    simp only [Category.assoc]
  rw [closedEdgeSquare, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h₂,
    ← Category.assoc, lift_chainsPins h₁ h₃, ← Category.assoc, ← Category.assoc v₀]
  refine congrArg (· ≫ pinStart Z 1 hj) ?_
  have h₄ : (v₀ ≫ unitResolvedLabel Z 1) ≫ unitTail Z 1 = (v₀ ≫ unitTail Z 0 ≫ j₀) ≫ k := by
    simp only [Category.assoc, unitResolvedLabel_tail, hj]
  refine (hoPullbackFunctor_lift_comp_map _ _ _ _ _ _ h₄
    (by rw [Category.comp_id]; exact hs) (by rw [Category.comp_id]; exact he.symm)).trans ?_
  exact (comp_functorLift _ v₀ _ rfl rfl).symm

/-- The cell of the closed edge square is the cell of the square it was built from. -/
theorem closedEdgeSquare_cell (hj : j₀ ≫ k = stepsUnit Z 1 ⦋0⦌) (d₀ d₁ : X ⟶ O)
    (hκ : κ ≫ k = l ≫ t) (hv : v ≫ unitTail Z 1 = snd _ _ ≫ d₁ ≫ t) :
    closedEdgeSquare hj d₀ d₁ hκ hv ≫ hoPullbackFunctor.fst _ _ ≫ hoPullbackFunctor.fst _ _ =
      chainsInto ◁ hoPullbackFunctor.fst _ _ ≫ v ≫
        hoPullbackFunctor.fst (stepEnds Z 1) (unitPair Z 1) := by
  have a : pinStart Z 1 hj ≫ hoPullbackFunctor.fst _ _ ≫ hoPullbackFunctor.fst _ _ =
      hoPullbackFunctor.fst (unitTail Z 1) k ≫ hoPullbackFunctor.fst _ _ := by
    rw [← Category.assoc, pinStart, hoPullbackMk_fst, Category.assoc, unitToResolved,
      hoPullbackFunctor.map_fst, Category.comp_id]
  have b : overPins (unitTail Z 1) k v hv ≫ hoPullbackFunctor.fst (unitTail Z 1) k =
      hoPullbackFunctor.fst _ _ ≫ v :=
    hoPullbackFunctor.map_fst _ _ _ _ _
  have c : chainsPins (d₁ ≫ t) k ≫ hoPullbackFunctor.fst _ _ =
      chainsInto ◁ hoPullbackFunctor.fst (d₁ ≫ t) k :=
    hoPullbackMk_fst _ _ _ _ _
  have d : lastEndPins d₀ d₁ hκ ≫ hoPullbackFunctor.fst _ _ = hoPullbackFunctor.fst _ _ := by
    rw [lastEndPins, closedEdgePins, Category.assoc, hoPullbackFunctor.map_fst, ← Category.assoc,
      hoPullbackFunctor.map_fst, Category.comp_id, Category.comp_id]
  rw [closedEdgeSquare, Category.assoc, Category.assoc, Category.assoc, a, reassoc_of% b,
    reassoc_of% c, ← Category.assoc (chainsInto ◁ lastEndPins d₀ d₁ hκ),
    ← MonoidalCategory.whiskerLeft_comp, d]

end Squares

/-- A class on the source of a levelwise weak equivalence extends over it. -/
theorem exists_sameClass_comp_eq {J : Type} [SmallCategory J] {A B Y : J ⥤ SSet.{0}}
    (hY : Canon.IsInjectivelyFibrant Y) {i : A ⟶ B} (hi : Canon.IsLevelwiseWeakEquivalence i)
    (u : A ⟶ Y) : ∃ v : B ⟶ Y, SameClass (i ≫ v) u := by
  obtain ⟨c, hc⟩ := (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hi hY).bijective_mapπ₀.2
    (SSet.π₀.mk (Canon.mapSpace.ofHom u))
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨v, rfl⟩ := Canon.mapSpace.ofHom_surjective x
  rw [SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom] at hc
  exact ⟨v, hc⟩

/-- A class in the target of a levelwise weak equivalence of fibrant objects lifts. -/
theorem exists_sameClass_lift {J : Type} [SmallCategory J] {B Y Y' : J ⥤ SSet.{0}}
    (hY : Canon.IsInjectivelyFibrant Y) (hY' : Canon.IsInjectivelyFibrant Y') {k : Y ⟶ Y'}
    (hk : Canon.IsLevelwiseWeakEquivalence k) (u : B ⟶ Y') :
    ∃ v : B ⟶ Y, SameClass (v ≫ k) u := by
  obtain ⟨c, hc⟩ := (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise hk hY hY'
    B).bijective_mapπ₀.2 (SSet.π₀.mk (Canon.mapSpace.ofHom u))
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨v, rfl⟩ := Canon.mapSpace.ofHom_surjective x
  rw [SSet.mapπ₀_mk, Canon.mapSpace.postcomp_ofHom] at hc
  exact ⟨v, hc⟩

section Levels

variable (E : UnitExtensions Z)

/-- The tails of the unit extensions agree with the unit steps at the label. -/
theorem levelsPins_label :
    familyLabel (baseLevels Z) ⦋0⦌ ≫ baseTail (E.tail.app ((1 : ℕ) : SegalGamma)) =
    baseTail (E.tail.app ((0 : ℕ) : SegalGamma)) ≫ stepsUnit Z 1 ⦋0⦌ :=
  familyLabel_baseTail (E.tail_label 0 (SegalGamma.unitHom (1 : ℕ)))

/-- The levels square of the unit extensions at one label, with its pins. -/
abbrev levelsPinsSquare :
    chainsTimes (familyEdges (levels Z)) ⟶ closedPins (stepsUnit Z 1 ⦋0⦌) :=
  closedEdgeSquare (j₀ := 𝟙 _) (Category.id_comp _) (levelsEnd Z 1 0) (levelsEnd Z 1 1)
    (levelsPins_spec (j₀ := 𝟙 _) (Category.id_comp _) (levelsPins_label E))
    (levelsSquare_tail (fun e ↦ E.path_app_eval 1 e) (E.square_app_tail 1) (E.transport_app_tail 1))

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)
  (u : 𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⟶ stepCells Z 0 ⦋0⦌)

include hZ hZ' in
/-- At the last chain the levels square is the degenerate pins. -/
theorem sameClass_levelsPinsSquare_finish :
    SameClass (atChain 1 _ ≫ levelsPinsSquare E)
      (toUnit (familyEdges (levels Z)) ≫ u ≫ degeneratePins (stepsUnit Z 1 ⦋0⦌)) := by
  have h := sameClass_levelsPointPins hZ hZ' (E.point_app_tail 0) (E.point_app_tail 1)
    (familyLabel_objectPoint (E.point_label 1)) (j₀ := 𝟙 _) (Category.id_comp _)
    (levelsPins_label E) u
  have k := sameClass_levelsSquare_finish (fun e ↦ E.path_app_eval 1 e) (E.square_app_tail 1)
    (E.transport_app_tail 1) hZ hZ' (E.point_app_cells 1) (E.point_app_tail 1)
    (E.square_app_cells 1) (E.transport_app_cells 1) (isInjectivelyFibrant_stepCells 0 hZ' ⦋0⦌)
    (j₀ := 𝟙 _) (Category.id_comp _)
    (levelsPins_spec (j₀ := 𝟙 _) (Category.id_comp _) (levelsPins_label E))
    (kanComplex_levelsAt hZ hZ' 1 ⦋0⦌) (kanComplex_levelsAt hZ hZ' 0 ⦋0⦌) (u ≫ 𝟙 _) h
    (E.path_app_cells 1)
  have e : u ≫ 𝟙 _ = u := Category.comp_id u
  rw [e] at k
  exact k

include hZ hZ' in
/-- On the unit edges the levels square is the degenerate pins. -/
theorem sameClass_unit_levelsPinsSquare :
    SameClass (chainsInto ◁ familyUnit (levels Z) ≫ levelsPinsSquare E)
      (toUnit _ ≫ u ≫ degeneratePins (stepsUnit Z 1 ⦋0⦌)) := by
  rw [levelsPinsSquare, unit_closedEdgeSquare (v₀ := E.levelsSquareAt 0)
    (j₀ := 𝟙 _) (Category.id_comp _) _ _ _ _ (E.levelsSquareAt_label 1)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (levelsSquare_tail
        (fun e ↦ E.path_app_eval 0 e) (E.square_app_tail 0) (E.transport_app_tail 0))).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))]
  have h := sameClass_of_contractible (isInjectivelyFibrant_unitResolved (m := 0) hZ')
    (isWeakEquivalence_toUnit_unitResolved hZ hZ') (E.levelsSquareAt 0)
    (toUnit _ ≫ u ≫ zeroDegenerate Z)
  have k := Canon.mapSpace.π₀_mk_ofHom_comp_right h
    (unitZeroPins (j₀ := 𝟙 _) (Category.id_comp (stepsUnit Z 1 ⦋0⦌)) ≫
      pinStart Z 1 (j₀ := 𝟙 _) (Category.id_comp _))
  simpa only [Category.assoc, zeroDegenerate_pins, Category.id_comp] using k

include hZ hZ' u in
/-- At the first chain a reading over the levels square is the base reading. -/
theorem sameClass_levelsPinsSquare_start
    {g : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ hubCells Z 1}
    (hg : SameClass
      (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ g)
      (baseClosedHub Z))
    {A : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (e : A ⟶ familyEdges (modelFamily (levels Z)))
    {x : A ⟶ hubCells Z 1}
    {G : familyEdges (modelFamily (levels Z)) ⟶ closedPins (stepsUnit Z 1 ⦋0⦌)}
    (hG : SameClass (familyEdgesMap (modelFamilyUnit (levels Z)) ≫ G)
      (atChain 0 _ ≫ levelsPinsSquare E))
    (hx : SameClass (x ≫ hubPins (j₀ := 𝟙 _) (Category.id_comp (stepsUnit Z 1 ⦋0⦌))) (e ≫ G)) :
    SameClass x (e ≫ familyEdgesMap (modelFamilyMap (levelsBase Z)) ≫ g) := by
  obtain ⟨σ, hσ, hσ'⟩ := exists_rowStep hZ' (E.tail_app_cells 1)
  obtain ⟨τ₀, hτ₀, hτ₀'⟩ := exists_imageTransport (isInjectivelyFibrant_resolvedEnds (m := 1) hZ')
    (Canon.isInjectivelyFibrant_tensor (isInjectivelyFibrant_stepCells 1 hZ' ⦋0⦌)
      (isInjectivelyFibrant_stepCells 1 hZ' ⦋0⦌)) (isImageExtensible_resolvedImage hZ')
  exact sameClass_baseReading_of_squares hZ hZ' (E.point_app_tail 0) (E.point_app_tail 1)
    (familyLabel_objectPoint (E.point_label 1)) _ (levelsPins_label E) u
    (fun e ↦ E.path_app_eval 1 e) (E.square_app_tail 1) (E.transport_app_tail 1) hσ' hτ₀'
    (E.tail_app_cells 1) (E.tail_app_cells 0) (E.point_app_cells 1) (E.square_app_cells 1)
    (E.transport_app_cells 1) (E.path_app_cells 1) hσ hτ₀
    (isInjectivelyFibrant_stepCells 0 hZ' ⦋0⦌) (fun q ↦ isWeakEquivalence_id _)
    (isWeakEquivalence_toUnit_stepCells hZ ⦋0⦌) e hG hx hg

end Levels

/-- A degenerate step has the diagonal as its ends. -/
theorem stepMove_degenerate_ends (m : ℕ) :
    stepMove Z m (SimplexCategory.σ (0 : Fin 1)) ≫ stepEnds Z m = lift (𝟙 _) (𝟙 _) := by
  have := resolvedPoint_image Z m
  rwa [resolvedPoint, Category.assoc, resolve_image] at this

/-- The closed point at a degenerate unit step has the degenerate pins. -/
theorem closedStepsPoint_stepsPins {m : ℕ}
    (v₀ : ((stepCells Z 0 ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    (hy : y = ((stepMove Z 0 (SimplexCategory.σ (0 : Fin 1))).app (op (zeroIndex 2))).app (op ⦋0⦌)
      v₀) :
    closedStepsPoint m (unitStep y m) ≫
        stepsPins (j₀ := 𝟙 _) (Category.id_comp (stepsUnit Z m ⦋0⦌)) y =
      pointMapOf _ v₀ ≫ degeneratePins (stepsUnit Z m ⦋0⦌) := by
  subst hy
  let σ := SimplexCategory.σ (0 : Fin 1)
  have e : pointMapOf (stepCells Z m ⦋1⦌)
      (unitStep (((stepMove Z 0 σ).app (op (zeroIndex 2))).app (op ⦋0⦌) v₀) m) =
      pointMapOf _ v₀ ≫ stepsUnit Z m ⦋0⦌ ≫ stepMove Z m σ := by
    rw [← stepMove_stepsUnit, pointMapOf_comp]
    rfl
  have e' : pointMapOf (stepCells Z 0 ⦋1⦌) (((stepMove Z 0 σ).app _).app (op ⦋0⦌) v₀) =
      pointMapOf _ v₀ ≫ stepMove Z 0 σ := (pointMapOf_comp _ _).symm
  let o := unitStep (((stepMove Z 0 σ).app (op (zeroIndex 2))).app (op ⦋0⦌) v₀) m
  have p₁ : closedStepsPoint m o ≫ hoPullbackFunctor.fst (stepEnds Z m)
      (pointMapOf _ (endsPoint m o)) = pointMapOf _ o :=
    hoPullbackMk_fst _ _ _ _ _
  have p₂ : closedStepsPoint m o ≫ hoPullbackFunctor.snd (stepEnds Z m)
      (pointMapOf _ (endsPoint m o)) = 𝟙 _ :=
    hoPullbackMk_snd _ _ _ _ _
  have p₃ : closedStepsPoint m o ≫ hoPullbackPaths (stepEnds Z m)
      (pointMapOf _ (endsPoint m o)) = pointMapOf _ (endsPoint m o) ≫ constPaths _ :=
    hoPullbackMk_path _ _ _ _ _
  refine hoPullback_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (closedStepsPoint m o ≫ ·)
      (hoPullbackFunctor.map_fst _ _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (p₁.trans e)).trans ?_)))
    simp only [degeneratePins, resolvedPoint, Category.assoc, hoPullbackMk_fst, σ]
  · refine (Category.assoc _ _ _).trans ((congrArg (closedStepsPoint m o ≫ ·)
      (hoPullbackMap_snd ..)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) p₂).trans ((Category.id_comp _).trans
          ((congrArg (· ≫ _) e').trans ?_)))))
    rw [degeneratePins, Category.assoc, Category.assoc, hoPullbackMk_snd,
      ← Category.assoc (stepMove Z 0 σ), stepMove_degenerate_ends]
    simp
  · refine (Category.assoc _ _ _).trans ((congrArg (closedStepsPoint m o ≫ ·)
      (hoPullbackMap_paths ..)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) p₃).trans ?_)))
    refine ((congrArg (_ ≫ ·) (Functor.whiskerRight_id' _)).trans (Category.comp_id _)).trans ?_
    rw [endsPoint, ← pointMapOf_comp, e, degeneratePins]
    simp only [Category.assoc, hoPullbackMk_path, σ]
    rw [reassoc_of% stepMove_degenerate_ends (Z := Z) m]

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

/-- The steps of the unit, pinned at their ends. -/
def unitStepsPins : stepCells Z 0 ⦋1⦌ ⟶ closedPins (stepsUnit Z 1 ⦋0⦌) :=
  hoPullbackMk (stepsUnit Z 1 ⦋1⦌ ≫ resolve (stepEnds Z 1)) (stepEnds Z 0)
    ((stepsUnit Z 1 ⦋1⦌ ≫ stepEnds Z 1) ≫ constPaths _)
    (by rw [Category.assoc, constPaths_eval, Category.comp_id, Category.assoc, resolve_image])
    (by rw [Category.assoc, constPaths_eval, Category.comp_id, stepsUnit_stepEnds])

/-- The closed point at a cell of the unit has the pins of that cell. -/
theorem closedStepsPoint_unitStepsPins
    (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌) :
    closedStepsPoint 1 (unitStep y 1) ≫
        stepsPins (j₀ := 𝟙 _) (Category.id_comp (stepsUnit Z 1 ⦋0⦌)) y =
      pointMapOf _ y ≫ unitStepsPins := by
  have e : pointMapOf (stepCells Z 1 ⦋1⦌) (unitStep y 1) =
      pointMapOf _ y ≫ stepsUnit Z 1 ⦋1⦌ := (pointMapOf_comp _ _).symm
  refine hoPullback_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (closedStepsPoint 1 _ ≫ ·)
      (hoPullbackFunctor.map_fst _ _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) ((hoPullbackMk_fst _ _ _ _ _).trans e)).trans ?_)))
    simp only [unitStepsPins, Category.assoc, hoPullbackMk_fst]
  · refine (Category.assoc _ _ _).trans ((congrArg (closedStepsPoint 1 _ ≫ ·)
      (hoPullbackMap_snd ..)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (hoPullbackMk_snd _ _ _ _ _)).trans ((Category.id_comp _).trans ?_))))
    simp [unitStepsPins, hoPullbackMk_snd]
  · refine (Category.assoc _ _ _).trans ((congrArg (closedStepsPoint 1 _ ≫ ·)
      (hoPullbackMap_paths ..)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (hoPullbackMk_path _ _ _ _ _)).trans ?_)))
    refine ((congrArg (_ ≫ ·) (Functor.whiskerRight_id' _)).trans (Category.comp_id _)).trans ?_
    rw [endsPoint, ← pointMapOf_comp, e, unitStepsPins]
    simp only [Category.assoc, hoPullbackMk_path]

include hZ hZ' in
/-- The closed points at all cells of the unit have the degenerate pins, up to homotopy. -/
theorem sameClass_closedStepsPoint_stepsPins
    (v₀ : ((stepCells Z 0 ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌) :
    SameClass (closedStepsPoint 1 (unitStep y 1) ≫
        stepsPins (j₀ := 𝟙 _) (Category.id_comp (stepsUnit Z 1 ⦋0⦌)) y)
      (pointMapOf _ v₀ ≫ degeneratePins (stepsUnit Z 1 ⦋0⦌)) := by
  rw [← closedStepsPoint_stepsPins v₀ rfl, closedStepsPoint_unitStepsPins,
    closedStepsPoint_unitStepsPins]
  exact Canon.mapSpace.π₀_mk_ofHom_comp_right (sameClass_of_contractible
    (isInjectivelyFibrant_stepCells 0 hZ' ⦋1⦌) (isWeakEquivalence_toUnit_stepCells hZ ⦋1⦌) _ _) _

include hZ hZ' in
/-- The pins of closed steps form a weak equivalence. -/
theorem isWeakEquivalence_stepsPins (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence
      ((stepsPins (j₀ := 𝟙 _) (Category.id_comp (stepsUnit Z 1 ⦋0⦌)) y).app q) := by
  refine (Bridge.isWeakEquivalence_iff _).2 ?_
  rw [← closedHubMap_hubPins (j₀ := 𝟙 _) (Category.id_comp (stepsUnit Z 1 ⦋0⦌)) y,
    NatTrans.comp_app]
  exact (isWeakEquivalence_closedHubMap rfl hZ hZ' q).comp
    (isWeakEquivalence_hubPins _ hZ' (isInjectivelyFibrant_stepCells 0 hZ' ⦋0⦌)
      (fun q ↦ isWeakEquivalence_id _) q)

/-- The base rows see only the first column. -/
theorem isIso_baseRows_map (m : ℕ) (n : SimplexCategory) {q q' : (Fin 2 → SimplexCategory)ᵒᵖ}
    (u : q ⟶ q') [IsIso (Codiagonal.colLevels.map u.unop)] : IsIso ((baseRows Z m n).map u) := by
  have h : IsIso (u.unop 1) := (isIso_pi_iff (Codiagonal.colLevels.map u.unop)).1 inferInstance 1
  have : IsIso (lastEntry.map u.unop) := (isIso_pi_iff _).2 fun _ ↦ h
  have : IsIso (lastEntry.op.map u) := inferInstanceAs (IsIso (lastEntry.map u.unop).op)
  exact Functor.map_isIso (rowsAt (firstTwo.obj Z) ⋙ (evaluation _ _).obj (m : SegalGamma) ⋙
    (evaluation _ _).obj (op (Codiagonal.lineFunctor.obj n))) (lastEntry.op.map u)

/-- The closed base rows see only the first column. -/
theorem isIso_baseClosedRows_map {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q')
    [IsIso (Codiagonal.colLevels.map u.unop)] : IsIso ((baseClosedRows Z).map u) := by
  have := isIso_baseRows_map (Z := Z) 1 ⦋1⦌ u
  have := isIso_baseRows_map (Z := Z) 1 ⦋0⦌ u
  have := isIso_baseRows_map (Z := Z) 0 ⦋0⦌ u
  have : IsIso ((baseRows Z 0 ⦋0⦌ ⊗ baseRows Z 0 ⦋0⦌).map u) :=
    inferInstanceAs (IsIso ((baseRows Z 0 ⦋0⦌).map u ⊗ₘ (baseRows Z 0 ⦋0⦌).map u))
  have : IsIso ((baseRows Z 1 ⦋0⦌ ⊗ baseRows Z 1 ⦋0⦌).map u) :=
    inferInstanceAs (IsIso ((baseRows Z 1 ⦋0⦌).map u ⊗ₘ (baseRows Z 1 ⦋0⦌).map u))
  exact isIso_hoPullback_map _ _ _
    ((lift (baseRowsMove Z 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
      (baseRowsMove Z 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).naturality u).symm
    ((baseRowsLabel Z ⦋0⦌ ⊗ₘ baseRowsLabel Z ⦋0⦌).naturality u).symm

include hZ in
/-- A reading of the base family takes a value from any index with the same columns,
up to components. -/
theorem exists_π₀_map_of_baseFamily {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (f : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ Y)
    {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') [IsIso (Codiagonal.colLevels.map u.unop)]
    (e : ((familyEdges (modelFamily (baseFamily (firstTwo.obj Z)))).obj q') _⦋0⦌) :
    ∃ w : (Y.obj q) _⦋0⦌,
      SSet.π₀.mk ((f.app q').app (op ⦋0⦌) e) = SSet.π₀.mk ((Y.map u).app (op ⦋0⦌) w) := by
  let U := baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z)))
  have hU : IsWeakEquivalence (U.app q') := (isWeakEquivalence_baseClosedUnit hZ q').comp
    (isWeakEquivalence_familyEdgesUnit (kanComplex_baseFamily hZ) q')
  obtain ⟨c, hc⟩ := hU.bijective_mapπ₀.2 (SSet.π₀.mk e)
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  have := isIso_baseClosedRows_map (Z := Z) u
  refine ⟨((U ≫ f).app q).app (op ⦋0⦌) ((inv ((baseClosedRows Z).map u)).app (op ⦋0⦌) c), ?_⟩
  rw [SSet.mapπ₀_mk] at hc
  have h := congrArg (SSet.mapπ₀ (f.app q')) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  refine h.symm.trans (congrArg SSet.π₀.mk ?_)
  exact (congrArg (fun t ↦ ((U ≫ f).app q').app (op ⦋0⦌) t) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (IsIso.inv_hom_id ((baseClosedRows Z).map u)) (op ⦋0⦌)) c).symm).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app ((U ≫ f).naturality u) (op ⦋0⦌)) _)

/-- A map of families acts on the first edge by its component there. -/
theorem familyEdgesMap_fst {T T' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
    (φ : T ⟶ T') : familyEdgesMap φ ≫ hoPullbackFunctor.fst _ _ =
      hoPullbackFunctor.fst _ _ ≫ (φ.app (op ⦋1⦌)).app ((1 : ℕ) : SegalGamma) :=
  hoPullbackFunctor.map_fst _ _ _ _ _

/-- The unit of a model family is, at each label, the map to the replacement. -/
theorem modelFamilyUnit_app_app (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (j : SimplexCategoryᵒᵖ) (r : ℕ) :
    ((modelFamilyUnit T).app j).app (r : SegalGamma) = Codiagonal.toLevels (T.obj j) r :=
  NatTrans.ext (funext fun _ ↦ Category.id_comp _)

/-- Classes over chains pass through an edge to its target. -/
theorem sameClass_chains_pushout {D F F' L L' P Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (hY : Canon.IsInjectivelyFibrant Y) {e : D ⟶ F'} {f' : F' ⟶ L'} {a : D ⟶ L'} (ha : e ≫ f' = a)
    {i : F ⟶ F'} {f : F ⟶ L} {j : L ⟶ L'} (hij : f ≫ j = i ≫ f')
    (hi : Canon.IsLevelwiseWeakEquivalence i) {G : chainsTimes F' ⟶ P} {p : P ⟶ Y}
    {S : chainsTimes F ⟶ P} (hG : SameClass (chainsInto ◁ i ≫ G) S) {w : chainsTimes L ⟶ Y}
    (hS : S ≫ p = chainsInto ◁ f ≫ w) {Ψ : chainsTimes L' ⟶ Y}
    (hΨ : SameClass w (chainsInto ◁ j ≫ Ψ)) :
    SameClass (chainsInto ◁ e ≫ G ≫ p) (chainsInto ◁ a ≫ Ψ) := by
  subst ha
  have h₁ : SameClass ((chainsInto ◁ i ≫ G) ≫ p) (S ≫ p) :=
    Canon.mapSpace.π₀_mk_ofHom_comp_right hG p
  have h₂ : SameClass (chainsInto ◁ f ≫ w) (chainsInto ◁ f ≫ chainsInto ◁ j ≫ Ψ) :=
    Canon.mapSpace.π₀_mk_ofHom_comp_left (chainsInto ◁ f) hΨ
  have e₁ : chainsInto ◁ f ≫ chainsInto ◁ j ≫ Ψ = chainsInto ◁ i ≫ chainsInto ◁ f' ≫ Ψ := by
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hij,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hS] at h₁
  rw [e₁] at h₂
  have k : SameClass (G ≫ p) (chainsInto ◁ f' ≫ Ψ) := by
    refine sameClass_of_precomp hY (i := chainsInto ◁ i)
      (fun q ↦ (hi q).whiskerLeft (chainsInto.obj q)) ?_
    rw [← Category.assoc (chainsInto ◁ i) G]
    exact Eq.trans h₁ h₂
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  exact Canon.mapSpace.π₀_mk_ofHom_comp_left (chainsInto ◁ e) k

/-- The first edge of the ends is their arrow. -/
theorem endsEdges_fst (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌) :
    endsEdges z₀ ≫ hoPullbackFunctor.fst _ _ = endsArrow Z 1 (totalPoint Z 1 (totalUnitPoint z₀)) :=
  by
  unfold endsEdges familyPointed pointedToClosed endsArrow
  exact (hoPullbackFunctor.map_fst _ _ _ _ _).trans (Category.comp_id _)

include hZ hZ' in
/-- The cell of an extended levels square on the ends is the arrow read by any reading
of the levels square. -/
theorem sameClass_endsEdges_cell (E : UnitExtensions Z)
    (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)
    {G : chainsTimes (familyEdges (modelFamily (levels Z))) ⟶ closedPins (stepsUnit Z 1 ⦋0⦌)}
    (hG : SameClass (chainsInto ◁ familyEdgesMap (modelFamilyUnit (levels Z)) ≫ G)
      (levelsPinsSquare E))
    {Ψ : chainsTimes (levelsModel Z 1 ⦋1⦌) ⟶ stepCells Z 1 ⦋1⦌}
    (hΨ : SameClass (E.levelsSquareAt 1 ≫ hoPullbackFunctor.fst (stepEnds Z 1) (unitPair Z 1))
      (chainsInto ◁ Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) 1 ≫ Ψ)) :
    SameClass (chainsInto ◁ endsEdges z₀ ≫ G ≫ hoPullbackFunctor.fst _ _ ≫
        hoPullbackFunctor.fst _ _)
      (chainsInto ◁ endsArrow Z 1 (totalPoint Z 1 (totalUnitPoint z₀)) ≫ Ψ) := by
  have hS := closedEdgeSquare_cell (j₀ := 𝟙 _) (v := E.levelsSquareAt 1)
    (Category.id_comp (stepsUnit Z 1 ⦋0⦌))
    (levelsEnd Z 1 0) (levelsEnd Z 1 1)
    (levelsPins_spec (j₀ := 𝟙 _) (Category.id_comp _) (levelsPins_label E))
    (levelsSquare_tail (fun e ↦ E.path_app_eval 1 e) (E.square_app_tail 1) (E.transport_app_tail 1))
  refine sameClass_chains_pushout (f' := hoPullbackFunctor.fst _ _) (f := hoPullbackFunctor.fst _ _)
    (j := Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) 1)
    (isInjectivelyFibrant_stepCells 1 hZ' ⦋1⦌) (endsEdges_fst z₀) ?_ ?_ hG hS hΨ
  · have e := familyEdgesMap_fst (modelFamilyUnit (levels Z))
    rw [modelFamilyUnit_app_app (levels Z) (op ⦋1⦌) 1] at e
    exact e.symm
  · exact fun q ↦ (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_familyEdgesUnit
      (fun n ↦ (isTarget_levels hZ hZ' n).kan) q)

include hZ hZ' in
/-- **Square values over the closed steps at any unit step whose first values are the
reading of the base, whose unit values are the closed point, and whose cells are read by any
reading of the levels square.** -/
theorem exists_baseValues (E : UnitExtensions Z)
    (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)
    (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌) :
    ∃ (V : SquareValues (endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)))
        (closedSteps (Z := Z) 1 (unitStep y 1))),
      MovesAtStart V ∧
      (∀ a : SimplexCategoryᵒᵖ, (firstLine.op ⋙ closedSteps 1 (unitStep y 1)).map
            (SimplexCategory.const (shiftUp.obj a.unop) ⦋0⦌ 0).op ▷ Δ[1] ≫ V.head.app a =
          fst _ _ ≫ (firstLine.op ⋙ closedSteps 1 (unitStep y 1)).map
            (SimplexCategory.const a.unop ⦋0⦌ 0).op) ∧
      V.base = ((closedStepsPoint 1 (unitStep y 1)).app (op (zeroIndex 2))).app (op ⦋0⦌)
        PUnit.unit ∧
      (∀ g : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ hubCells Z 1,
        SameClass
          (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ g)
          (baseClosedHub Z) →
        SameClass ((atChain 0 _ ≫ V.value) ≫
            closedHubMap (m := 1) (y := y) (p := endsPoint 1 (unitStep y 1)) rfl)
          (endsBase z₀ ≫ g)) ∧
      (∀ {W : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
        (x : W ⟶ endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)))
        (z : W ⟶ ((modelFamily (levels Z)).obj (op ⦋1⦌)).obj ((0 : ℕ) : SegalGamma)),
        x ≫ endsEdges z₀ = z ≫ familyUnit (modelFamily (levels Z)) →
        SameClass (chainsInto ◁ x ≫ V.value)
          (toUnit _ ≫ closedStepsPoint 1 (unitStep y 1))) ∧
      ∀ Ψ : chainsTimes (levelsModel Z 1 ⦋1⦌) ⟶ stepCells Z 1 ⦋1⦌,
        SameClass (E.levelsSquareAt 1 ≫ hoPullbackFunctor.fst (stepEnds Z 1) (unitPair Z 1))
          (chainsInto ◁ Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) 1 ≫ Ψ) →
        SameClass (V.value ≫ hoPullbackFunctor.fst (stepEnds Z 1)
            (pointMapOf _ (endsPoint 1 (unitStep y 1))))
          (chainsInto ◁ endsArrow Z 1 (totalPoint Z 1 (totalUnitPoint z₀)) ≫ Ψ) := by
  let D := endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀))
  obtain ⟨c, -⟩ := (isWeakEquivalence_toUnit_stepCells hZ ⦋0⦌ (op (zeroIndex 2))).bijective_mapπ₀.2
    (SSet.π₀.mk (PUnit.unit : (𝟙_ SSet.{0}) _⦋0⦌))
  obtain ⟨v₀, rfl⟩ := SSet.π₀.mk_surjective c
  let Y := closedSteps (Z := Z) 1 (unitStep y 1)
  let P := closedPins (stepsUnit Z 1 ⦋0⦌)
  have hK := isInjectivelyFibrant_stepCells 0 hZ' ⦋0⦌
  have hY : Canon.IsInjectivelyFibrant Y := isInjectivelyFibrant_closedSteps 1 _ hZ'
  have hP : Canon.IsInjectivelyFibrant P := isInjectivelyFibrant_closedPins _ hZ' hK
  let S := stepsPins (j₀ := 𝟙 _) (Category.id_comp (stepsUnit Z 1 ⦋0⦌)) y
  have hS : Canon.IsLevelwiseWeakEquivalence S := isWeakEquivalence_stepsPins hZ hZ' y
  let c₀ := pointMapOf _ v₀ ≫ degeneratePins (stepsUnit Z 1 ⦋0⦌)
  have hpt : ∀ {W : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (t : W ⟶ 𝟙_ _),
      SameClass (t ≫ closedStepsPoint 1 (unitStep y 1) ≫ S) (t ≫ c₀) := fun t ↦
    Canon.mapSpace.π₀_mk_ofHom_comp_left t (sameClass_closedStepsPoint_stepsPins hZ hZ' v₀ y)
  let i := familyEdgesMap (modelFamilyUnit (levels Z))
  have hi : ∀ q, Canon.IsWeakEquivalence (i.app q) := fun q ↦ (Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_familyEdgesUnit (fun n ↦ (isTarget_levels hZ hZ' n).kan) q)
  obtain ⟨G, hG⟩ := exists_sameClass_comp_eq hP (i := chainsInto ◁ i)
    (fun q ↦ (hi q).whiskerLeft _) (levelsPinsSquare E)
  let R := chainsInto ◁ endsEdges z₀ ≫ G
  obtain ⟨v₁, hv₁⟩ := exists_sameClass_lift hY hP hS R
  have hG₁ : SameClass (atChain 1 _ ≫ G) (toUnit _ ≫ c₀) := by
    refine sameClass_of_precomp hP (i := i) hi ?_
    rw [← Category.assoc i, ← atChain_naturality, Category.assoc, ← Category.assoc i,
      CartesianMonoidalCategory.comp_toUnit]
    exact (Canon.mapSpace.π₀_mk_ofHom_comp_left (atChain 1 _) hG).trans
      (sameClass_levelsPinsSquare_finish E hZ hZ' (pointMapOf _ v₀))
  have hR : ∀ e, atChain e D ≫ R = endsEdges z₀ ≫ atChain e _ ≫ G := fun e ↦ by
    rw [← Category.assoc, atChain_naturality, Category.assoc]
  have hlast : SameClass (atChain 1 D ≫ v₁) (toUnit D ≫ closedStepsPoint 1 (unitStep y 1)) := by
    refine sameClass_of_postcomp hY hP hS ?_
    rw [Category.assoc, Category.assoc]
    refine ((Canon.mapSpace.π₀_mk_ofHom_comp_left (atChain 1 D) hv₁).trans ?_).trans (hpt _).symm
    rw [hR]
    refine (Canon.mapSpace.π₀_mk_ofHom_comp_left (endsEdges z₀) hG₁).trans ?_
    rw [← Category.assoc, CartesianMonoidalCategory.comp_toUnit]
  obtain ⟨val, hval, hsame⟩ := exists_sameClass_restrict_eq hY (atChain 1 D) v₁ hlast
  have hpins : SameClass (val ≫ S) R :=
    (Canon.mapSpace.π₀_mk_ofHom_comp_right hsame S).symm.trans hv₁
  have hfib := fun a ↦ isFibrantFamily_stepFamily hZ' a
  obtain ⟨H, h₀, h₁, hs, -⟩ := exists_headHomotopy (G := closedFamily y)
    (isFibrantFamily_hoFamily _ _ (hfib ⦋1⦌) isFibrantFamily_unit
      (isFibrantFamily_tensor (hfib ⦋0⦌) (hfib ⦋0⦌)))
    (fun r a ↦ isWeakEquivalence_closedSteps_line r (unitStep y r) hZ hZ' a)
  let V : SquareValues D Y :=
    { value := val
      base := ((closedStepsPoint 1 (unitStep y 1)).app (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit
      value_last := hval.trans (congrArg (toUnit _ ≫ ·)
        (eq_pointMapOf (closedStepsPoint 1 (unitStep y 1))))
      head := H ((1 : ℕ) : SegalGamma)
      head_start := h₀ ((1 : ℕ) : SegalGamma)
      head_end := h₁ ((1 : ℕ) : SegalGamma) }
  have hbase : ∀ g, SameClass
        (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ g)
        (baseClosedHub Z) →
      SameClass ((atChain 0 D ≫ val) ≫
          closedHubMap (m := 1) (y := y) (p := endsPoint 1 (unitStep y 1)) rfl)
        (endsBase z₀ ≫ g) := fun g hg ↦ by
    rw [endsBase, Category.assoc (endsEdges z₀)]
    refine sameClass_levelsPinsSquare_start E hZ hZ' (pointMapOf _ v₀) hg (endsEdges z₀)
      (G := atChain 0 _ ≫ G) ?_ ?_
    · rw [← Category.assoc i, ← atChain_naturality, Category.assoc]
      exact Canon.mapSpace.π₀_mk_ofHom_comp_left (atChain 0 _) hG
    · refine (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) ((Category.assoc _ _ _).trans
        (congrArg ((atChain 0 D ≫ val) ≫ ·) (closedHubMap_hubPins _ _)))).trans ?_
      rw [Category.assoc, ← hR 0]
      exact Canon.mapSpace.π₀_mk_ofHom_comp_left (atChain 0 D) hpins
  refine ⟨V, fun {q q'} u _ a ↦ ?_, hs ((1 : ℕ) : SegalGamma), rfl, hbase,
    fun {W} x z hxz ↦ ?_, fun Ψ hΨ ↦ ?_⟩
  · obtain ⟨g, hg⟩ := exists_hubBaseReading hZ hZ'
    let f := g ≫ hubPins (j₀ := 𝟙 _) (Category.id_comp (stepsUnit Z 1 ⦋0⦌)) ≫
      hoPullbackFunctor.fst _ _ ≫ hoPullbackFunctor.fst _ _
    let pY := hoPullbackFunctor.fst (stepEnds Z 1) (pointMapOf _ (endsPoint 1 (unitStep y 1)))
    have hp : S ≫ hoPullbackFunctor.fst _ _ ≫ hoPullbackFunctor.fst _ _ = pY := by
      have e : S ≫ hoPullbackFunctor.fst _ _ = pY ≫ resolve (stepEnds Z 1) :=
        hoPullbackFunctor.map_fst _ _ _ _ _
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans
        ((Category.assoc _ _ _).trans
        ((congrArg (pY ≫ ·) (resolve_cell _)).trans (Category.comp_id _))))
    have h := Canon.mapSpace.π₀_mk_ofHom_comp_right (hbase g hg)
      (hubPins (j₀ := 𝟙 _) (Category.id_comp (stepsUnit Z 1 ⦋0⦌)) ≫
        hoPullbackFunctor.fst _ _ ≫ hoPullbackFunctor.fst _ _)
    have hl : ((atChain 0 D ≫ val) ≫ closedHubMap (m := 1) (y := y)
          (p := endsPoint 1 (unitStep y 1)) rfl) ≫
        hubPins (j₀ := 𝟙 _) (Category.id_comp (stepsUnit Z 1 ⦋0⦌)) ≫
          hoPullbackFunctor.fst _ _ ≫ hoPullbackFunctor.fst _ _ = (atChain 0 D ≫ val) ≫ pY :=
      (Category.assoc _ _ _).trans (congrArg ((atChain 0 D ≫ val) ≫ ·)
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (closedHubMap_hubPins _ _)).trans hp)))
    replace h : SameClass ((atChain 0 D ≫ val) ≫ pY) (endsBase z₀ ≫ f) :=
      ((congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) hl).symm.trans h).trans
        (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) (Category.assoc _ _ _))
    obtain ⟨w, hw⟩ := exists_π₀_map_of_baseFamily hZ f u
      (((endsBase z₀).app q').app (op ⦋0⦌) a)
    refine ⟨w, Eq.trans ?_ hw⟩
    refine (congrArg (fun t ↦ SSet.π₀.mk ((pY.app q').app (op ⦋0⦌) t)) ?_).trans
      (π₀_mk_app_eq_of_sameClass (isInjectivelyFibrant_stepCells 1 hZ' ⦋1⦌) h a)
    exact ((V.valueMap_app _ a).symm.trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (V.atChain_value_app q') (op ⦋0⦌)) a).symm)
  · refine sameClass_of_postcomp hY hP hS ?_
    rw [Category.assoc, Category.assoc]
    refine Eq.trans ?_ (hpt _).symm
    refine (Canon.mapSpace.π₀_mk_ofHom_comp_left (chainsInto ◁ x) hpins).trans ?_
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hxz,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    let iU := ((modelFamilyUnit (levels Z)).app (op ⦋1⦌)).app ((0 : ℕ) : SegalGamma)
    have h : SameClass (chainsInto ◁ familyUnit (modelFamily (levels Z)) ≫ G) (toUnit _ ≫ c₀) := by
      refine sameClass_of_precomp hP (i := chainsInto ◁ iU) (fun q ↦
        ((Bridge.isWeakEquivalence_iff _).2
          (Extension.isWeakEquivalence_modelUnit _ _ q)).whiskerLeft _) ?_
      rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← familyUnit_map,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Category.assoc _ (toUnit _),
        CartesianMonoidalCategory.comp_toUnit]
      exact (Canon.mapSpace.π₀_mk_ofHom_comp_left (chainsInto ◁ familyUnit (levels Z)) hG).trans
        (sameClass_unit_levelsPinsSquare E hZ hZ' (pointMapOf _ v₀))
    refine (Canon.mapSpace.π₀_mk_ofHom_comp_left (chainsInto ◁ z) h).trans ?_
    rw [← Category.assoc, CartesianMonoidalCategory.comp_toUnit]
  · have hp : S ≫ hoPullbackFunctor.fst _ _ ≫ hoPullbackFunctor.fst _ _ =
        hoPullbackFunctor.fst (stepEnds Z 1) (pointMapOf _ (endsPoint 1 (unitStep y 1))) := by
      have e : S ≫ hoPullbackFunctor.fst _ _ =
          hoPullbackFunctor.fst _ _ ≫ resolve (stepEnds Z 1) :=
        hoPullbackFunctor.map_fst _ _ _ _ _
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans
        ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (resolve_cell _)).trans (Category.comp_id _))))
    rw [← hp, ← Category.assoc]
    exact (Canon.mapSpace.π₀_mk_ofHom_comp_right hpins _).trans
      ((congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) (Category.assoc _ _ _)).trans
        (sameClass_endsEdges_cell hZ hZ' E z₀ hG hΨ))

end FusionFieldTheory.CosliceTwo
