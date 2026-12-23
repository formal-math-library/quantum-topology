import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelModelStructure
import Canon.AlgebraicTopology.ModelCategory.CofibrantlyGenerated
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.MorphismProperty.Limits

universe v u

open CategoryTheory Limits HomotopicalAlgebra

namespace LevelModelStructureSanity

/-- The level-`n` functor `X ↦ Xₙ` from symmetric spectra of simplicial sets to simplicial
sets (forgetting basepoint and `Σₙ`-action). -/
def levelFunctor (n : ℕ) : SSet.SymmetricSpectrum.{u} ⥤ SSet.{u} where
  obj X := X.X n
  map f := SSet.SymmetricSpectrum.Hom.app f n
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The weak equivalences of simplicial sets, `SSet.IsWeakEquivalence`, as the class of
weak equivalences of `SSet` (Mathlib has cofibrations and fibrations for `SSet`, not these). -/
abbrev sSetWeakEquivalences : CategoryWithWeakEquivalences SSet.{u} :=
  ⟨fun _ _ f ↦ SSet.IsWeakEquivalence f⟩

attribute [local instance] sSetWeakEquivalences

open SSet.modelCategoryQuillen in
/-- HSS's injective fibrations are the fibrations of the generic injective level structure
(`HomotopicalAlgebra.injectiveFibrations` of `CofibrantlyGenerated`) at the level functors.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 5.1.1, part 3.
Catalogue: ht-def-injective-fibration. -/
theorem injectiveFibrations_eq_levelInjective :
    SSet.SymmetricSpectrum.injectiveFibrations.{u} =
      HomotopicalAlgebra.injectiveFibrations levelFunctor.{u} := by
  unfold SSet.SymmetricSpectrum.injectiveFibrations HomotopicalAlgebra.injectiveFibrations
  congr 1
  ext X Y f
  exact and_congr (forall_congr' fun n ↦ HomotopicalAlgebra.cofibration_iff _) Iff.rfl

/-- A level acyclic cofibration that is an injective fibration is an isomorphism (it lifts
against itself).
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 5.1.1, part 3.
Catalogue: ht-def-injective-fibration. -/
theorem isIso_of_injectiveFibration_of_levelAcyclicCofibration
    {X Y : SSet.SymmetricSpectrum.{u}} (f : X ⟶ Y)
    (hf : SSet.SymmetricSpectrum.injectiveFibrations f)
    (ha : SSet.SymmetricSpectrum.levelAcyclicCofibrations f) : IsIso f := by
  have := hf f ha
  have sq : CommSq (𝟙 X) f f (𝟙 Y) := ⟨by rw [Category.id_comp, Category.comp_id]⟩
  exact ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩

variable {C : Type u} [Category.{v} C]

/-- The two component functors `Arrow C ⥤ C`, source (`false`) and target (`true`). -/
def arrowComponent (C : Type u) [Category.{v} C] : Bool → Arrow C ⥤ C
  | false => Arrow.leftFunc
  | true => Arrow.rightFunc

/-- The map from the initial arrow `𝟙 ⊥` to `b`. -/
noncomputable def fromInitialArrow [HasInitial C] (b : Arrow C) : Arrow.mk (𝟙 (⊥_ C)) ⟶ b :=
  Arrow.homMk (initial.to b.left) (initial.to b.right) (initial.hom_ext _ _)

/-- HHR's clause: an arrow `X₁ → X₂` is projectively cofibrant (the map from the initial arrow is
a projective cofibration) iff `X₁` is cofibrant and `X₁ → X₂` is a cofibration.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, (B.91),
(B.92).
Catalogue: ht-def-projective-model-structure. -/
theorem projectiveArrow_cofibrant_iff [CategoryWithCofibrations C] [HasPushouts C] [HasInitial C]
    [(cofibrations C).RespectsIso] (b : Arrow C) :
    cofibrations (ProjectiveArrow C) (fromInitialArrow b) ↔
      cofibrations C (initial.to b.left) ∧ cofibrations C b.hom := by
  have e : pushout.inr (𝟙 (⊥_ C)) (initial.to b.left) ≫
      Arrow.pushoutCorner (fromInitialArrow b) = b.hom :=
    Arrow.inr_pushoutCorner (fromInitialArrow b)
  have key := ((cofibrations C).cancel_left_of_respectsIso
    (pushout.inr (𝟙 (⊥_ C)) (initial.to b.left))
    (Arrow.pushoutCorner (fromInitialArrow b))).symm.trans
    (iff_of_eq (congrArg (fun g ↦ cofibrations C g) e))
  change cofibrations C (initial.to b.left) ∧
      cofibrations C (Arrow.pushoutCorner (fromInitialArrow b)) ↔ _
  exact and_congr Iff.rfl key

/-- The projective weak equivalences and fibrations are the generic level ones
(`CofibrantlyGenerated`) for the source and target functors.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, (B.91),
(B.92).
Catalogue: ht-def-projective-model-structure. -/
theorem projectiveArrow_levelwise [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]
    {a b : Arrow C} (φ : a ⟶ b) :
    (weakEquivalences (ProjectiveArrow C) φ ↔
        HomotopicalAlgebra.levelWeakEquivalences (arrowComponent C) φ) ∧
      (fibrations (ProjectiveArrow C) φ ↔
        HomotopicalAlgebra.levelFibrations (arrowComponent C) φ) := by
  refine ⟨⟨fun h i ↦ ?_, fun h ↦ ⟨h false, h true⟩⟩, ⟨fun h i ↦ ?_, fun h ↦ ⟨h false, h true⟩⟩⟩ <;>
    cases i
  exacts [h.1, h.2, h.1, h.2]

/-- In a model category every projective cofibration of arrows is componentwise a cofibration:
`φ.right` is the pushout of `φ.left` followed by the corner map.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, (B.91),
(B.92).
Catalogue: ht-def-projective-model-structure. -/
theorem projectiveArrow_cofibration_components [ModelCategory C] [HasPushouts C]
    {a b : Arrow C} (φ : a ⟶ b) (h : cofibrations (ProjectiveArrow C) φ) :
    cofibrations C φ.left ∧ cofibrations C φ.right := by
  have h' : cofibrations C φ.left ∧ cofibrations C (Arrow.pushoutCorner φ) := h
  refine ⟨h'.1, ?_⟩
  rw [← Arrow.inl_pushoutCorner φ]
  exact (cofibrations C).comp_mem _ _ ((cofibrations C).pushout_inl _ _ h'.1) h'.2

/-- The map from `a` to the terminal arrow `𝟙 ⊤`. -/
noncomputable def toTerminalArrow [HasTerminal C] (a : Arrow C) : a ⟶ Arrow.mk (𝟙 (⊤_ C)) :=
  Arrow.homMk (terminal.from a.left) (terminal.from a.right) (terminal.hom_ext _ _)

/-- Cisinski's dual clause: an arrow `X → Y` is injectively fibrant (the map to the terminal arrow
is an injective fibration) iff `Y` is fibrant and `X → Y` is a fibration.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.4.2.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Proposition A.2.9.19.
Catalogue: ht-def-injective-model-structure. -/
theorem injectiveArrow_fibrant_iff [CategoryWithFibrations C] [HasPullbacks C] [HasTerminal C]
    [(fibrations C).RespectsIso] (a : Arrow C) :
    fibrations (InjectiveArrow C) (toTerminalArrow a) ↔
      fibrations C (terminal.from a.right) ∧ fibrations C a.hom := by
  have e : Arrow.pullbackGap (toTerminalArrow a) ≫
      pullback.fst (terminal.from a.right) (𝟙 (⊤_ C)) = a.hom :=
    Arrow.pullbackGap_fst (toTerminalArrow a)
  have cancel : ∀ {X Y Z : C} (g : X ⟶ Y) (i : Y ⟶ Z), IsIso i →
      (fibrations C g ↔ fibrations C (g ≫ i)) :=
    fun g i _ ↦ ((fibrations C).cancel_right_of_respectsIso g i).symm
  have key := (cancel (Arrow.pullbackGap (toTerminalArrow a))
    (pullback.fst (terminal.from a.right) (𝟙 (⊤_ C))) (pullback_fst_iso_of_right_iso _ _)).trans
    (iff_of_eq (congrArg (fun g ↦ fibrations C g) e))
  change fibrations C (terminal.from a.right) ∧
      fibrations C (Arrow.pullbackGap (toTerminalArrow a)) ↔ _
  exact and_congr Iff.rfl key

/-- The injective weak equivalences and cofibrations are the generic level ones
(`CofibrantlyGenerated`) for the source and target functors.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.4.2.
See more: Lurie, Higher Topos Theory (arXiv version), arXiv:math/0608040, Proposition A.2.9.19;
Example A.2.9.22.
Catalogue: ht-def-injective-model-structure. -/
theorem injectiveArrow_levelwise [CategoryWithWeakEquivalences C] [CategoryWithCofibrations C]
    {a b : Arrow C} (φ : a ⟶ b) :
    (weakEquivalences (InjectiveArrow C) φ ↔
        HomotopicalAlgebra.levelWeakEquivalences (arrowComponent C) φ) ∧
      (cofibrations (InjectiveArrow C) φ ↔
        HomotopicalAlgebra.levelCofibrations (arrowComponent C) φ) := by
  refine ⟨⟨fun h i ↦ ?_, fun h ↦ ⟨h false, h true⟩⟩, ⟨fun h i ↦ ?_, fun h ↦ ⟨h false, h true⟩⟩⟩ <;>
    cases i
  exacts [h.1, h.2, h.1, h.2]

/-- In a model category every injective fibration of arrows is componentwise a fibration:
`φ.left` is the gap map followed by the pullback of `φ.right`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.4.2.
See more: Lurie, Higher Topos Theory (arXiv version), arXiv:math/0608040, Proposition A.2.9.19;
Example A.2.9.22.
Catalogue: ht-def-injective-model-structure. -/
theorem injectiveArrow_fibration_components [ModelCategory C] [HasPullbacks C]
    {a b : Arrow C} (φ : a ⟶ b) (h : fibrations (InjectiveArrow C) φ) :
    fibrations C φ.left ∧ fibrations C φ.right := by
  have h' : fibrations C φ.right ∧ fibrations C (Arrow.pullbackGap φ) := h
  refine ⟨?_, h'.1⟩
  rw [← Arrow.pullbackGap_snd φ]
  exact (fibrations C).comp_mem _ _ h'.2 ((fibrations C).pullback_snd _ _ h'.1)

end LevelModelStructureSanity
