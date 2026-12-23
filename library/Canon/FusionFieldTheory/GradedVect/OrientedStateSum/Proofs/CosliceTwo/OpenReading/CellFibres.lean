/-
Maps of chains of steps agreeing at the last chain are compared by their components.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SumFibres
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ValueFibres
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.UnitPins
import Canon.Lemmas.HigherCat.EndomorphismFold

/-!
# Maps of chains of steps relative to the last chain

The maps of a diagram to the steps at a label form a space with sums: the sums are given by the
pairs at the label two and their fold, and the unit is the contractible space of maps to the
steps at the label zero.  Restriction along the last chain has a section, so two maps of the
chains with one unit value at the last chain which are homotopic are homotopic relative to it.

## Main results

* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_lift_postcomp_stepFamily`: pairs of maps to
  steps.
* `FusionFieldTheory.CosliceTwo.π₀_mk_strictVertex_atChain_eq`: **homotopic maps are homotopic
  relative to the last chain.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra HigherCat
open CartesianMonoidalCategory (lift fst snd toUnit)
open SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ in
/-- The steps at the label two are pairs of steps at the label one. -/
theorem isWeakEquivalence_lift_stepFamily (n : SimplexCategory)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (lift (((stepFamily Z n).map (SegalGamma.segalMorphism 2 0)).app q)
      (((stepFamily Z n).map (SegalGamma.segalMorphism 2 1)).app q)) := by
  have h := (Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ).1.2 2
    (op ((stepPlace n).obj q.unop))
  let P : Fin 2 → SSet.{0} := fun _ ↦ (stepCells Z 1 n).obj q
  have hi : IsIso (lift (Limits.Pi.π P 0) (Limits.Pi.π P 1)) :=
    ⟨Limits.Pi.lift (Fin.cases (fst _ _) fun i ↦ match i with | 0 => snd _ _),
      Limits.Pi.hom_ext _ _ fun i ↦ by
        rw [Category.assoc, Limits.Pi.lift_π, Category.id_comp]
        fin_cases i
        exacts [CartesianMonoidalCategory.lift_fst _ _, CartesianMonoidalCategory.lift_snd _ _],
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp; rfl)⟩
  let φ : ∀ β : Fin 2, (stepCells Z 2 n).obj q ⟶ P β := fun β ↦
    ((stepFamily Z n).map (SegalGamma.segalMorphism 2 β)).app q
  have e : lift (φ 0) (φ 1) =
      Limits.Pi.lift φ ≫ lift (Limits.Pi.π P 0) (Limits.Pi.π P 1) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  change IsWeakEquivalence (lift (φ 0) (φ 1))
  rw [e]
  exact IsWeakEquivalence.comp h (isWeakEquivalence_of_isIso _)

include hZ hZ' in
/-- Maps to the steps at the label two are pairs of maps. -/
theorem isWeakEquivalence_lift_postcomp_stepFamily (n : SimplexCategory)
    (A : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    IsWeakEquivalence (lift
      (Canon.mapSpace.postcomp A ((stepFamily Z n).map (SegalGamma.segalMorphism 2 0)))
      (Canon.mapSpace.postcomp A ((stepFamily Z n).map (SegalGamma.segalMorphism 2 1)))) := by
  have h := isInjectivelyFibrant_stepCells 1 hZ' n
  let a : stepCells Z 2 n ⟶ stepCells Z 1 n := (stepFamily Z n).map (SegalGamma.segalMorphism 2 0)
  let b : stepCells Z 2 n ⟶ stepCells Z 1 n := (stepFamily Z n).map (SegalGamma.segalMorphism 2 1)
  have := isIso_mapSpace_lift_postcomp A (stepCells Z 1 n) (stepCells Z 1 n)
  have e : lift (Canon.mapSpace.postcomp A a) (Canon.mapSpace.postcomp A b) =
      Canon.mapSpace.postcomp A (lift a b) ≫
        lift (Canon.mapSpace.postcomp A (fst _ _)) (Canon.mapSpace.postcomp A (snd _ _)) := by
    rw [CartesianMonoidalCategory.comp_lift, ← Canon.mapSpace.postcomp_comp,
      ← Canon.mapSpace.postcomp_comp, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd]
  change IsWeakEquivalence (lift (Canon.mapSpace.postcomp A a) (Canon.mapSpace.postcomp A b))
  rw [e]
  exact IsWeakEquivalence.comp ((Bridge.isWeakEquivalence_iff _).1
    (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (fun q ↦ (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_lift_stepFamily hZ n q))
      (isInjectivelyFibrant_stepCells 2 hZ' n) (Canon.isInjectivelyFibrant_tensor h h) A))
    (isWeakEquivalence_of_isIso _)

include hZ hZ' in
/-- Maps to the steps at the label zero form a contractible space. -/
theorem isWeakEquivalence_toUnit_mapSpace_stepCells (n : SimplexCategory)
    (A : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    IsWeakEquivalence (toUnit (Canon.mapSpace A (stepCells Z 0 n))) := by
  have h : IsIso (toUnit (Canon.mapSpace A (𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})))) := by
    have : ∀ l, IsIso ((toUnit (Canon.mapSpace A
        (𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})))).app l) := fun l ↦ by
      rw [isIso_iff_bijective]
      exact ⟨fun _ _ _ ↦ CartesianMonoidalCategory.toUnit_unique _ _,
        fun _ ↦ ⟨toUnit _, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  rw [← CartesianMonoidalCategory.toUnit_unique
    (Canon.mapSpace.postcomp A (toUnit (stepCells Z 0 n)) ≫ toUnit _) (toUnit _)]
  exact ((Bridge.isWeakEquivalence_iff _).1 (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
    (g := toUnit (stepCells Z 0 n))
    (fun q ↦ (Bridge.isWeakEquivalence_iff _).2 ((congrArg IsWeakEquivalence
      (CartesianMonoidalCategory.toUnit_unique _ _)).mp (isWeakEquivalence_toUnit_stepCells hZ n q)))
    (isInjectivelyFibrant_stepCells 0 hZ' n)
    (fun _ B _ _ _ _ ↦ ⟨toUnit B, CartesianMonoidalCategory.toUnit_unique _ _⟩) A)).comp
    (isWeakEquivalence_of_isIso _)

include hZ hZ' in
/-- **Homotopic maps of chains to the steps are homotopic relative to the last chain** when they
are one unit there. -/
theorem π₀_mk_strictVertex_atChain_eq {n : SimplexCategory}
    (D : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (y₀ : ((stepCells Z 0 n).obj (op (zeroIndex 2))) _⦋0⦌)
    {z : (Canon.mapSpace D (stepCells Z 1 n)) _⦋0⦌}
    (hz : z = Canon.mapSpace.ofHom (toUnit D ≫ pointMapOf (stepCells Z 0 n) y₀ ≫
      (stepFamily Z n).map (SegalGamma.unitHom (1 : ℕ))))
    {x y : (Canon.mapSpace (chainsTimes D) (stepCells Z 1 n)) _⦋0⦌}
    (hx : (Canon.mapSpace.precomp (atChain 1 D) _).app (op ⦋0⦌) x = z)
    (hy : (Canon.mapSpace.precomp (atChain 1 D) _).app (op ⦋0⦌) y = z)
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    SSet.π₀.mk (strictVertex (Canon.mapSpace.precomp (atChain 1 D) _) x hx) =
      SSet.π₀.mk (strictVertex (Canon.mapSpace.precomp (atChain 1 D) _) y hy) := by
  have hS := fun r : ℕ ↦ isInjectivelyFibrant_stepCells r hZ' n
  have := fun r : ℕ ↦ Canon.mapSpace.kanComplex (X := D) (hS r)
  have := fun r : ℕ ↦ Canon.mapSpace.kanComplex (X := chainsTimes D) (hS r)
  have := Canon.mapSpace.fibration_precomp (atChain 1 D) (hS 0)
  let F := stepFamily Z n
  let W := chainsTimes D
  let R := fun r : ℕ ↦ Canon.mapSpace.precomp (atChain 1 D) (stepCells Z r n)
  let g := fun (B : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) {r r' : ℕ}
    (f : @Quiver.Hom SegalGamma _ r r') ↦
      Canon.mapSpace.postcomp (Y := stepCells Z r n) (Y' := stepCells Z r' n) B (F.map f)
  have hn : ∀ {r r' : ℕ} (f : @Quiver.Hom SegalGamma _ r r'), R r ≫ g D f = g W f ≫ R r' :=
    fun f ↦ precomp_postcomp _ _
  have hc : ∀ B {r r' r'' : ℕ} (f : @Quiver.Hom SegalGamma _ r r')
      (f' : @Quiver.Hom SegalGamma _ r' r''), g B f ≫ g B f' = g B (f ≫ f') := fun B r r' r'' f f' ↦
    ((Canon.mapSpace.postcomp_comp _ _ _).symm.trans (congrArg (Canon.mapSpace.postcomp B)
      (F.map_comp f f').symm))
  have h1 : ∀ B (r : ℕ), g B (@CategoryStruct.id SegalGamma _ r) = 𝟙 _ := fun B r ↦ by
    change Canon.mapSpace.postcomp B (F.map (@CategoryStruct.id SegalGamma _ r)) = _
    rw [F.map_id]
    rfl
  have hins : ∀ i : Fin 2, SegalGamma.insertion i ≫ SegalGamma.fold = 𝟙 _ := fun i ↦ by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  have hone := fun i : Fin 2 ↦ SegalGamma.insertion_comp_segalMorphism_self i
  have hother : ∀ {i j : Fin 2}, i ≠ j → SegalGamma.insertion i ≫ SegalGamma.segalMorphism 2 j =
      SegalGamma.zeroHom (1 : ℕ) ≫ SegalGamma.unitHom (1 : ℕ) :=
    fun h ↦ SegalGamma.insertion_comp_segalMorphism_of_ne h
  refine π₀_mk_strictVertex_eq_of_sum (R 1) (r₀ := R 0) (r₂ := R 2)
    (u := g W (SegalGamma.unitHom (1 : ℕ))) (u' := g D (SegalGamma.unitHom (1 : ℕ)))
    (t := g W (SegalGamma.zeroHom (1 : ℕ))) (t' := g D (SegalGamma.zeroHom (1 : ℕ)))
    (p := g W (SegalGamma.segalMorphism 2 0)) (p' := g D (SegalGamma.segalMorphism 2 0))
    (q := g W (SegalGamma.segalMorphism 2 1)) (q' := g D (SegalGamma.segalMorphism 2 1))
    (σ := g W SegalGamma.fold) (σ' := g D SegalGamma.fold)
    (i := g W (SegalGamma.insertion 0)) (i' := g D (SegalGamma.insertion 0))
    (j' := g D (SegalGamma.insertion 1))
    (hn _) (hn _) (hn _) (hn _) (hn _)
    (isWeakEquivalence_lift_postcomp_stepFamily hZ hZ' n W)
    (isWeakEquivalence_lift_postcomp_stepFamily hZ hZ' n D) (hn _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (isWeakEquivalence_toUnit_mapSpace_stepCells hZ hZ' n W)
    (isWeakEquivalence_toUnit_mapSpace_stepCells hZ hZ' n D)
    (s := Canon.mapSpace.precomp (snd chainsInto D) _) ?_
    (e₀ := Canon.mapSpace.ofHom (toUnit W ≫ pointMapOf _ y₀))
    (z₀ := Canon.mapSpace.ofHom (toUnit D ≫ pointMapOf _ y₀)) ?_ ?_ ?_ hx hy h
  · rw [hc, hc, SegalGamma.hom_zero_ext (_ ≫ SegalGamma.insertion 0)
      (SegalGamma.unitHom (1 : ℕ) ≫ SegalGamma.insertion 1)]
  · rw [hc, hone, h1]
  · rw [hc, hc, hother (by decide)]
  · rw [hc, hc, hother (by decide)]
  · rw [hc, hc, hother (by decide)]
  · rw [hc, hone, h1]
  · rw [hc, hins, h1]
  · rw [hc, hins, h1]
  · rw [hc, hone, h1]
  · rw [hc, hins, h1]
  · rw [hc, SegalGamma.hom_zero_ext (_ ≫ SegalGamma.zeroHom (1 : ℕ)) (𝟙 _), h1]
  · rw [← Canon.mapSpace.precomp_comp, atChain, CartesianMonoidalCategory.lift_snd,
      Canon.mapSpace.precomp_id]
  · rw [Canon.mapSpace.precomp_ofHom, ← Category.assoc, CartesianMonoidalCategory.comp_toUnit]
  · rw [hz]
    exact (Canon.mapSpace.postcomp_ofHom _ _).trans
      (congrArg Canon.mapSpace.ofHom (Category.assoc _ _ _))
  · rw [hz]
    refine (Canon.mapSpace.precomp_ofHom _ _).trans
      (Eq.trans ?_ (Canon.mapSpace.postcomp_ofHom _ _).symm)
    exact congrArg Canon.mapSpace.ofHom ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (CartesianMonoidalCategory.comp_toUnit _)).trans
        (Category.assoc _ _ _).symm))

end FusionFieldTheory.CosliceTwo
