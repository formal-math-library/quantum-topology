/-
The pins at the units are contractible and the points at the units are degenerate in them.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.EdgeExtensions
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.UnitEdges

/-!
# Pins at the units

The cells of the label zero are contractible, hence so are the pins at the units and the cells at
a unit of the label zero.  So points valued in cells at a unit of the label zero are, with their
pins, homotopic to the degenerate point of a unit.

## Main results

* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_toUnit_stepCells`: the cells of the label zero.
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_toUnit_unitPins`: **contractible pins.**
* `FusionFieldTheory.CosliceTwo.sameClass_unitPointPins`: **the points at units are degenerate.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd toUnit)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Lift

variable {J : Type} [SmallCategory J] {W F G H : J ⥤ SSet.{0}} {f : F ⟶ H} {g : G ⟶ H}
  {a : W ⟶ F} {b : W ⟶ G} (w : a ≫ f = b ≫ g)

/-- The first part of a lift by constant paths. -/
theorem functorLift_fst : hoPullbackFunctor.lift w ≫ hoPullbackFunctor.fst f g = a :=
  NatTrans.ext (funext fun j ↦ hoPullback.lift_fst (NatTrans.congr_app w j))

/-- The second part of a lift by constant paths. -/
theorem functorLift_snd : hoPullbackFunctor.lift w ≫ hoPullbackFunctor.snd f g = b :=
  NatTrans.ext (funext fun j ↦ hoPullback.lift_snd (NatTrans.congr_app w j))

/-- The paths of a lift by constant paths. -/
theorem functorLift_paths :
    hoPullbackFunctor.lift w ≫ hoPullbackPaths f g = (a ≫ f) ≫ constPaths H :=
  NatTrans.ext (funext fun j ↦ hoPullback.lift_path (NatTrans.congr_app w j))

/-- Lifts commute with composites on the left. -/
theorem comp_functorLift {W' : J ⥤ SSet.{0}} (h : W' ⟶ W) {a' : W' ⟶ F} {b' : W' ⟶ G}
    (w' : a' ≫ f = b' ≫ g) (ha : h ≫ a = a') (hb : h ≫ b = b') :
    h ≫ hoPullbackFunctor.lift w = hoPullbackFunctor.lift w' :=
  NatTrans.ext (funext fun j ↦ (hoPullback.comp_lift (NatTrans.congr_app w j) (h.app j)).trans
    (hoPullback.lift_congr _ (NatTrans.congr_app ha j) (NatTrans.congr_app hb j)))

end Lift

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The units commute with moves of steps. -/
theorem stepMove_stepsUnit {a b : SimplexCategory} (x : a ⟶ b) :
    stepMove Z 0 x ≫ stepsUnit Z m a = stepsUnit Z m b ≫ stepMove Z m x :=
  NatTrans.ext (funext fun _ ↦ (Z.map_comp _ _).symm.trans ((congrArg Z.map
    (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))).trans (Z.map_comp _ _)))

/-- At the label zero the unit is the identity. -/
theorem stepsUnit_zero (n : SimplexCategory) : stepsUnit Z 0 n = 𝟙 (stepCells Z 0 n) :=
  (congrArg (stepFamily Z n).map (SegalGamma.hom_zero_ext _ _)).trans ((stepFamily Z n).map_id _)

/-- The cells at a unit, from the label zero. -/
def unitResolvedLabel : unitResolved Z 0 ⟶ unitResolved Z m :=
  hoPullbackFunctor.map (stepsUnit Z m ⦋1⦌) (𝟙 _ ⊗ₘ stepsUnit Z m ⦋0⦌)
    (stepsUnit Z m ⦋0⦌ ⊗ₘ stepsUnit Z m ⦋0⦌) (stepsUnit_stepEnds Z m).symm
    (by rw [unitPair, stepsUnit_zero Z ⦋0⦌, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
        simp only [Category.id_comp, Category.comp_id])

/-- Its strict end. -/
theorem unitResolvedLabel_tail :
    unitResolvedLabel Z m ≫ unitTail Z m = unitTail Z 0 ≫ stepsUnit Z m ⦋0⦌ := by
  have h : unitResolvedLabel Z m ≫ hoPullbackFunctor.snd _ _ =
      hoPullbackFunctor.snd _ _ ≫ (𝟙 _ ⊗ₘ stepsUnit Z m ⦋0⦌) :=
    hoPullbackMap_snd ..
  rw [← Category.assoc, h, Category.assoc, CartesianMonoidalCategory.tensorHom_snd, Category.assoc]

/-- The degenerate step at a unit of the label zero. -/
def zeroDegenerate : stepCells Z 0 ⦋0⦌ ⟶ unitResolved Z 0 :=
  hoPullbackMk (stepMove Z 0 (SimplexCategory.σ (0 : Fin 1))) (lift (𝟙 _) (𝟙 _))
    (lift (𝟙 _) (𝟙 _) ≫ constPaths _)
    (by
      rw [Category.assoc, constPaths_eval, Category.comp_id, ← resolvedPoint_image, resolvedPoint,
        Category.assoc, resolve_image])
    (by
      rw [Category.assoc, constPaths_eval, Category.comp_id, unitPair, stepsUnit_zero,
        CartesianMonoidalCategory.lift_map, Category.comp_id])

variable {Z} {m} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ in
/-- **The cells of the label zero are contractible.** -/
theorem isWeakEquivalence_toUnit_stepCells (n : SimplexCategory)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (toUnit ((stepCells Z 0 n).obj q)) := by
  have h : IsWeakEquivalence (toUnit ((hubPlace.op ⋙
      ((HigherCat.Bridge.ofGammaSpace Z).obj (0 : ℕ)).curry.obj (op n)).obj q)) :=
    (Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ).1.isWeakEquivalence_toUnit_obj_zero
      (op ((consFunctor 2).obj (n, hubPlace.obj q.unop)))
  rw [← CartesianMonoidalCategory.toUnit_unique ((hubIso Z 0 n).hom.app q ≫ toUnit _) (toUnit _)]
  exact (isWeakEquivalence_of_isIso ((hubIso Z 0 n).hom.app q)).comp h

include hZ' in
/-- The pins at the units are fibrant. -/
theorem isInjectivelyFibrant_unitPins :
    Canon.IsInjectivelyFibrant (unitPins (stepsUnit Z m ⦋0⦌)) :=
  isInjectivelyFibrant_hoPullbackFunctor (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌)
    (isInjectivelyFibrant_stepCells 0 hZ' ⦋0⦌) (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌)

include hZ hZ' in
/-- **The pins at the units are contractible.** -/
theorem isWeakEquivalence_toUnit_unitPins (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((unitPins (stepsUnit Z m ⦋0⦌)).obj q)) := by
  have := (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌).kanComplex_obj q
  have := (isInjectivelyFibrant_stepCells 0 hZ' ⦋0⦌).kanComplex_obj q
  rw [← CartesianMonoidalCategory.toUnit_unique
    ((hoPullbackFunctor.snd (𝟙 _) (stepsUnit Z m ⦋0⦌)).app q ≫ toUnit _) (toUnit _)]
  exact (isWeakEquivalence_hoPullback_snd_of_isIso _ _).comp
    (isWeakEquivalence_toUnit_stepCells hZ ⦋0⦌ q)

include hZ hZ' in
/-- The cells at a unit of the label zero are contractible. -/
theorem isWeakEquivalence_toUnit_unitResolved (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((unitResolved Z 0).obj q)) := by
  have := (isInjectivelyFibrant_stepCells 0 hZ' ⦋1⦌).kanComplex_obj q
  have : SSet.KanComplex ((stepCells Z 0 ⦋0⦌).obj q) :=
    (isInjectivelyFibrant_stepCells 0 hZ' ⦋0⦌).kanComplex_obj q
  have : SSet.KanComplex ((stepCells Z 0 ⦋0⦌ ⊗ stepCells Z 0 ⦋0⦌).obj q) :=
    kanComplex_tensor ((stepCells Z 0 ⦋0⦌).obj q) ((stepCells Z 0 ⦋0⦌).obj q)
  have hd := (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toUnit_stepCells hZ ⦋0⦌ q)
  let C := (stepCells Z 0 ⦋0⦌).obj q
  have hP : IsWeakEquivalence (toUnit (C ⊗ C)) := by
    rw [CartesianMonoidalCategory.toUnit_unique (toUnit _)
      ((toUnit C ⊗ₘ toUnit C) ≫ (λ_ (𝟙_ SSet.{0})).hom)]
    exact ((Bridge.isWeakEquivalence_iff _).1 (hd.tensorHom hd)).comp
      (isWeakEquivalence_of_isIso _)
  have hP' : IsWeakEquivalence (toUnit ((stepCells Z 0 ⦋0⦌ ⊗ stepCells Z 0 ⦋0⦌).obj q)) := hP
  have he : IsWeakEquivalence ((stepEnds Z 0).app q) := by
    refine IsWeakEquivalence.of_comp_right hP' ?_
    rw [CartesianMonoidalCategory.comp_toUnit]
    exact isWeakEquivalence_toUnit_stepCells hZ ⦋1⦌ q
  rw [← CartesianMonoidalCategory.toUnit_unique
    ((hoPullbackFunctor.snd (stepEnds Z 0) (unitPair Z 0)).app q ≫ toUnit _) (toUnit _)]
  exact (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence he _).comp hP'

variable {K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {k : K ⟶ stepCells Z m ⦋0⦌}
  {j₀ : stepCells Z 0 ⦋0⦌ ⟶ K} (hj : j₀ ≫ k = stepsUnit Z m ⦋0⦌)

/-- The cells at a unit of the label zero, pinned at their units. -/
def unitZeroPins : unitResolved Z 0 ⟶ hoPullbackFunctor (unitTail Z m) k :=
  hoPullbackFunctor.lift (a := unitResolvedLabel Z m) (b := unitTail Z 0 ≫ j₀)
    (by simp only [unitResolvedLabel_tail, Category.assoc, hj])

/-- The degenerate step of the label zero, pinned, is degenerate. -/
theorem zeroDegenerate_pins :
    zeroDegenerate Z ≫ unitZeroPins hj ≫ pinStart Z m hj = j₀ ≫ degeneratePins k := by
  have hl : ∀ {A A' : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (f : A ⟶ A'),
      constPaths A ≫ Functor.whiskerRight f (ihom Δ[1]) = f ≫ constPaths A' := fun f ↦
    constPaths_whiskerRight f
  have hs : zeroDegenerate Z ≫ unitResolvedLabel Z m ≫ hoPullbackFunctor.snd _ _ =
      lift (𝟙 _) (stepsUnit Z m ⦋0⦌) := by
    rw [show unitResolvedLabel Z m ≫ hoPullbackFunctor.snd _ _ =
      hoPullbackFunctor.snd _ _ ≫ (𝟙 _ ⊗ₘ stepsUnit Z m ⦋0⦌) from hoPullbackMap_snd ..,
      zeroDegenerate, ← Category.assoc, hoPullbackMk_snd, CartesianMonoidalCategory.lift_map,
      Category.id_comp, Category.id_comp]
  have hz₁ : unitZeroPins hj ≫ hoPullbackFunctor.fst (unitTail Z m) k = unitResolvedLabel Z m :=
    functorLift_fst _
  have hz₂ : unitZeroPins hj ≫ hoPullbackFunctor.snd (unitTail Z m) k = unitTail Z 0 ≫ j₀ :=
    functorLift_snd _
  have hz₃ : unitZeroPins hj ≫ hoPullbackPaths (unitTail Z m) k =
      (unitResolvedLabel Z m ≫ unitTail Z m) ≫ constPaths _ :=
    functorLift_paths _
  have ht : zeroDegenerate Z ≫ unitTail Z 0 = 𝟙 _ := by
    rw [← Category.assoc, zeroDegenerate, hoPullbackMk_snd, CartesianMonoidalCategory.lift_snd]
  refine hoPullback_ext ?_ ?_ ?_
  · simp only [Category.assoc]
    rw [pinStart, hoPullbackMk_fst, reassoc_of% hz₁, degeneratePins, hoPullbackMk_fst,
      ← Category.assoc j₀, hj]
    refine hoPullback_ext ?_ ?_ ?_
    · simp only [Category.assoc]
      rw [unitToResolved, hoPullbackFunctor.map_fst, Category.comp_id, unitResolvedLabel,
        hoPullbackFunctor.map_fst, zeroDegenerate, ← Category.assoc, hoPullbackMk_fst,
        resolvedPoint, Category.assoc, resolve_cell, Category.comp_id, stepMove_stepsUnit]
    · simp only [Category.assoc]
      rw [unitToResolved_image, reassoc_of% hs, resolvedPoint_image, unitPair,
        CartesianMonoidalCategory.lift_map, Category.id_comp, Category.comp_id,
        CartesianMonoidalCategory.comp_lift, Category.comp_id]
    · simp only [Category.assoc]
      rw [show unitToResolved Z m ≫ hoPullbackPaths (stepEnds Z m) (𝟙 _) =
        hoPullbackPaths (stepEnds Z m) (unitPair Z m) ≫ Functor.whiskerRight (𝟙 _) (ihom Δ[1]) from
        hoPullbackMap_paths .., Functor.whiskerRight_id']
      erw [Category.comp_id]
      rw [show unitResolvedLabel Z m ≫ hoPullbackPaths (stepEnds Z m) (unitPair Z m) =
        hoPullbackPaths (stepEnds Z 0) (unitPair Z 0) ≫
          Functor.whiskerRight (stepsUnit Z m ⦋0⦌ ⊗ₘ stepsUnit Z m ⦋0⦌) (ihom Δ[1]) from
        hoPullbackMap_paths .., zeroDegenerate, ← Category.assoc, hoPullbackMk_path, Category.assoc,
        hl, resolvedPoint, Category.assoc, resolve, hoPullbackMk_path, ← Category.assoc,
        ← Category.assoc (stepMove Z m _) (stepEnds Z m), ← Category.assoc]
      refine congrArg (· ≫ constPaths _) ?_
      rw [CartesianMonoidalCategory.lift_map, Category.id_comp]
      have := resolvedPoint_image Z m
      rw [resolvedPoint, Category.assoc, resolve_image] at this
      rw [this, CartesianMonoidalCategory.comp_lift, Category.comp_id]
  · simp only [Category.assoc]
    rw [pinStart, hoPullbackMk_snd, CartesianMonoidalCategory.comp_lift (unitZeroPins hj),
      reassoc_of% hz₁, hz₂, CartesianMonoidalCategory.comp_lift, reassoc_of% hs,
      ← Category.assoc (zeroDegenerate Z) (unitTail Z 0), ht, Category.id_comp,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, degeneratePins,
      hoPullbackMk_snd, CartesianMonoidalCategory.comp_lift, Category.comp_id]
  · simp only [Category.assoc]
    rw [pinStart, hoPullbackMk_path, degeneratePins, hoPullbackMk_path]
    refine pathsProduct_ext ?_ ?_
    · simp only [Category.assoc]
      rw [pairedPaths_fst, hl, reassoc_of% hz₁]
      rw [reassoc_of% hs, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
        CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, reassoc_of% hj]
    · simp only [Category.assoc]
      rw [pairedPaths_snd, hz₃, hl, unitResolvedLabel_tail]
      rw [Category.assoc (unitTail Z 0), ← Category.assoc (zeroDegenerate Z) (unitTail Z 0), ht,
        Category.id_comp, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
        reassoc_of% hj]

variable {O O₀ : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : O₀ ⟶ O}
  {t : O ⟶ stepCells Z m ⦋0⦌} {p : O ⟶ unitResolved Z m} (hp : p ≫ unitTail Z m = t)
  {p₀ : O₀ ⟶ unitResolved Z 0} (hp₀ : l ≫ p = p₀ ≫ unitResolvedLabel Z m)

include hp hp₀ hj in
/-- The pins of points valued at the label zero. -/
theorem unitPointPins_spec : (p₀ ≫ unitTail Z 0 ≫ j₀) ≫ k = l ≫ t := by
  rw [Category.assoc, Category.assoc, hj, ← unitResolvedLabel_tail, ← hp, reassoc_of% hp₀]

include hZ hZ' hp₀ in
/-- **The points at units are degenerate** with their pins, when their values come from the label
zero. -/
theorem sameClass_unitPointPins (u : 𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⟶ stepCells Z 0 ⦋0⦌) :
    SameClass (unitPointPins l t (p₀ ≫ unitTail Z 0 ≫ j₀) p hp (unitPointPins_spec hj hp hp₀) ≫
        pinStart Z m hj)
      (toUnit O₀ ≫ (u ≫ j₀) ≫ degeneratePins k) := by
  have e : unitPointPins l t (p₀ ≫ unitTail Z 0 ≫ j₀) p hp (unitPointPins_spec hj hp hp₀) =
      p₀ ≫ unitZeroPins hj :=
    (comp_functorLift _ p₀ _ hp₀.symm rfl).symm
  have h := sameClass_of_contractible (isInjectivelyFibrant_unitResolved (m := 0) hZ')
    (isWeakEquivalence_toUnit_unitResolved hZ hZ') p₀ (toUnit O₀ ≫ u ≫ zeroDegenerate Z)
  have h' := Canon.mapSpace.π₀_mk_ofHom_comp_right h (unitZeroPins hj ≫ pinStart Z m hj)
  rw [Category.assoc (toUnit O₀), Category.assoc u, zeroDegenerate_pins] at h'
  rw [e, Category.assoc, Category.assoc u]
  exact h'

end FusionFieldTheory.CosliceTwo
