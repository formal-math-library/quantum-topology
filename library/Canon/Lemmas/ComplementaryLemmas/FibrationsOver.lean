import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.AlgebraicTopology.ModelCategory.Over
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Localization.FiniteProducts
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

/-!
# Fibrations over an object and their homotopy category

A weak equivalence between fibrations over an object `B` of a model category stays a weak
equivalence under base change along any map to `B`. So the homotopy category of the fibrations over
`B`, and of the levelwise fibrations over a diagram `C`, has finite products, which are fibre
products.

## Main definitions

* `ComplementaryLemmas.FibrationsOver`: the levelwise fibrations over a diagram in a model category.
* `ComplementaryLemmas.FibrationsOver.weakEquivalences`: their levelwise weak equivalences.

## Main results

* `ComplementaryLemmas.weakEquivalence_of_isPullback`: weak equivalences between fibrations are stable
  under base change.
* `ComplementaryLemmas.FibrationsOver.preservesFiniteProducts_Q`: the functor to the homotopy category
  preserves finite products.
-/

open CategoryTheory Limits HomotopicalAlgebra

namespace ComplementaryLemmas

section Stability

variable {T : Type*} [Category* T]

/-- A product of two objects over `B` is a fibre product. -/
theorem isPullback_of_isLimit_discrete {B : T} {F : Discrete WalkingPair ⥤ Over B} {c : Cone F}
    (hc : IsLimit c) : IsPullback (c.π.app ⟨.left⟩).left (c.π.app ⟨.right⟩).left
      (F.obj ⟨.left⟩).hom (F.obj ⟨.right⟩).hom := by
  have := Over.isPullback_of_binaryFan_isLimit _
    ((IsLimit.postcomposeHomEquiv (diagramIsoPair F) c).symm hc)
  simpa [BinaryFan.fst, BinaryFan.snd] using this

variable (P : MorphismProperty T) (J : Type*) [Category* J]

/-- A property of maps that is stable under composition and base change is stable under fibre
products. -/
instance isClosedUnderLimitsOfShape_overObj {B : T} [P.IsStableUnderComposition]
    [P.IsStableUnderBaseChange] :
    (P.overObj (X := B)).IsClosedUnderLimitsOfShape (Discrete WalkingPair) where
  limitsOfShape_le := by
    rintro X ⟨h⟩
    have hX := isPullback_of_isLimit_discrete h.isLimit
    have : X.hom = (h.π.app ⟨.left⟩).left ≫ (h.diag.obj ⟨.left⟩).hom :=
      (Over.w (h.π.app ⟨.left⟩)).symm
    rw [MorphismProperty.overObj_iff, this]
    exact P.comp_mem _ _ (P.of_isPullback hX.flip (h.prop_diag_obj _)) (h.prop_diag_obj _)

instance isStableUnderComposition_functorCategory [P.IsStableUnderComposition] :
    (P.functorCategory J).IsStableUnderComposition :=
  ⟨fun _ _ hf hg j => P.comp_mem _ _ (hf j) (hg j)⟩

instance containsIdentities_functorCategory [P.ContainsIdentities] :
    (P.functorCategory J).ContainsIdentities :=
  ⟨fun _ _ => P.id_mem _⟩

end Stability

section BaseChange

variable {M : Type*} [Category* M] [ModelCategory M] {B A X Y P Q : M} {x : X ⟶ B} {y : Y ⟶ B}
  {q : A ⟶ B} {p₁ : P ⟶ X} {p₂ : P ⟶ A} {q₁ : Q ⟶ Y} {q₂ : Q ⟶ A}

/-- Trivial fibrations over `B` are stable under base change along maps to `B`. -/
theorem weakEquivalence_of_isPullback_of_fibration (hP : IsPullback p₁ p₂ x q)
    (hQ : IsPullback q₁ q₂ y q) (f : X ⟶ Y) [Fibration f] [WeakEquivalence f] (hf : f ≫ y = x)
    (g : P ⟶ Q) (h₁ : g ≫ q₁ = p₁ ≫ f) (h₂ : g ≫ q₂ = p₂) : WeakEquivalence g := by
  have h : IsPullback p₁ g f q₁ := .of_bot (by rwa [h₂, hf]) h₁.symm hQ
  exact (weakEquivalence_iff _).2 ((trivialFibrations M).of_isPullback h
    (mem_trivialFibrations _)).2

/-- Brown's factorisation of a weak equivalence between fibrations over `B`: it is a section of a
trivial fibration followed by a trivial fibration. -/
theorem exists_brownFactorization [Fibration x] [Fibration y] (f : X ⟶ Y) [WeakEquivalence f]
    (hf : f ≫ y = x) : ∃ (Z : M) (z : Z ⟶ B) (i : X ⟶ Z) (p : Z ⟶ Y) (r : Z ⟶ X), i ≫ p = f ∧
      i ≫ r = 𝟙 X ∧ p ≫ y = z ∧ r ≫ x = z ∧ trivialFibrations M p ∧ trivialFibrations M r := by
  have fib {Z : M} (z : Z ⟶ B) [Fibration z] : IsFibrant (Over.mk z) :=
    (isFibrant_iff_of_isTerminal (Over.homMk z : Over.mk z ⟶ Over.mk (𝟙 B)) Over.mkIdTerminal).2
      ((fibrations_over_iff _ _).2 ‹_›)
  have := fib x
  have := fib y
  let f' : Over.mk x ⟶ Over.mk y := Over.homMk f
  have : WeakEquivalence f' := (weakEquivalences_over_iff _ _).2 ‹_›
  obtain ⟨F⟩ : Nonempty (FibrantBrownFactorization f') := inferInstance
  exact ⟨_, _, F.i.left, F.p.left, F.r.left, congrArg (·.left) F.fac, congrArg (·.left) F.i_r,
    Over.w F.p, Over.w F.r, mem_trivialFibrations _, mem_trivialFibrations _⟩

/-- Weak equivalences between fibrations over `B` are stable under base change along maps to `B`. -/
theorem weakEquivalence_of_isPullback (hP : IsPullback p₁ p₂ x q) (hQ : IsPullback q₁ q₂ y q)
    [Fibration x] [Fibration y] (f : X ⟶ Y) [WeakEquivalence f] (hf : f ≫ y = x) (g : P ⟶ Q)
    (h₁ : g ≫ q₁ = p₁ ≫ f) (h₂ : g ≫ q₂ = p₂) : WeakEquivalence g := by
  obtain ⟨Z, z, i, p, r, hip, hir, hp, hr, tp, tr⟩ := exists_brownFactorization f hf
  obtain ⟨_, _⟩ := (mem_trivialFibrations_iff p).1 tp
  obtain ⟨_, _⟩ := (mem_trivialFibrations_iff r).1 tr
  have hR := IsPullback.of_hasPullback z q
  let p' := hQ.lift (pullback.fst z q ≫ p) (pullback.snd z q) (by rw [Category.assoc, hp, hR.w])
  let r' := hP.lift (pullback.fst z q ≫ r) (pullback.snd z q) (by rw [Category.assoc, hr, hR.w])
  let j := hR.lift (p₁ ≫ i) p₂ (by rw [Category.assoc, ← hp, reassoc_of% hip, hf, hP.w])
  have : WeakEquivalence p' := weakEquivalence_of_isPullback_of_fibration hR hQ p hp p'
    (hQ.lift_fst _ _ _) (hQ.lift_snd _ _ _)
  have : WeakEquivalence r' := weakEquivalence_of_isPullback_of_fibration hR hP r hr r'
    (hP.lift_fst _ _ _) (hP.lift_snd _ _ _)
  have : WeakEquivalence j := weakEquivalence_of_postcomp_of_fac (g := r') (fg := 𝟙 P)
    (hP.hom_ext (by simp [j, r', hir]) (by simp [j, r']))
  have : g = j ≫ p' := hQ.hom_ext (by simp [j, p', h₁, hip]) (by simp [j, p', h₂])
  exact this ▸ inferInstance

/-- A fibre product of two weak equivalences between fibrations over `B` is a weak equivalence. -/
theorem weakEquivalence_of_isPullback_of_isPullback {A' : M} {q' : A' ⟶ B} {q₂ : Q ⟶ A'}
    (hP : IsPullback p₁ p₂ x q) (hQ : IsPullback q₁ q₂ y q') [Fibration x] [Fibration y]
    [Fibration q] [Fibration q'] (f : X ⟶ Y) (g : A ⟶ A') [WeakEquivalence f] [WeakEquivalence g]
    (hf : f ≫ y = x) (hg : g ≫ q' = q) (h : P ⟶ Q) (h₁ : h ≫ q₁ = p₁ ≫ f) (h₂ : h ≫ q₂ = p₂ ≫ g) :
    WeakEquivalence h := by
  have hR := IsPullback.of_hasPullback y q
  let a := hR.lift (p₁ ≫ f) p₂ (by rw [Category.assoc, hf, hP.w])
  let b := hQ.lift (pullback.fst y q) (pullback.snd y q ≫ g) (by rw [Category.assoc, hg, hR.w])
  have : WeakEquivalence a :=
    weakEquivalence_of_isPullback hP hR f hf a (hR.lift_fst _ _ _) (hR.lift_snd _ _ _)
  have : WeakEquivalence b := weakEquivalence_of_isPullback hR.flip hQ.flip g hg b
    (hQ.lift_snd _ _ _) (hQ.lift_fst _ _ _)
  have : h = a ≫ b := hQ.hom_ext (by simp [a, b, h₁]) (by simp [a, b, h₂])
  exact this ▸ inferInstance

end BaseChange

variable {M J : Type*} [Category* M] [ModelCategory M] [Category* J] (C : J ⥤ M)

/-- The levelwise fibrations over a diagram `C` in a model category. -/
abbrev FibrationsOver := (((fibrations M).functorCategory J).overObj (X := C)).FullSubcategory

namespace FibrationsOver

/-- The levelwise weak equivalences between levelwise fibrations over `C`. -/
abbrev weakEquivalences : MorphismProperty (FibrationsOver C) :=
  ((HomotopicalAlgebra.weakEquivalences M).functorCategory J).over.inverseImage (ObjectProperty.ι _)

instance : (weakEquivalences C).IsStableUnderProductsOfShape WalkingPair where
  condition X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ := by
    intro k
    have : HasBinaryProducts (Over C) := Over.ConstructProducts.over_binaryProduct_of_pullback
    have fib (X : Discrete WalkingPair ⥤ FibrationsOver C) (j) : Fibration
        (((evaluation J M).obj k).map ((X ⋙ ObjectProperty.ι _).obj j).hom) :=
      (fibration_iff _).2 ((X.obj j).property k)
    have we (j) : WeakEquivalence ((f.app j).hom.left.app k) := (weakEquivalence_iff _).2 (hf j k)
    have isPullback {X : Discrete WalkingPair ⥤ FibrationsOver C} {c : Cone X} (h : IsLimit c) :=
      (isPullback_of_isLimit_discrete (isLimitOfPreserves (ObjectProperty.ι _) h)).map
        ((evaluation J M).obj k)
    have := fib X₁
    have := fib X₂
    exact (weakEquivalence_iff _).1 (weakEquivalence_of_isPullback_of_isPullback
      (isPullback h₁) (isPullback h₂)
      ((f.app ⟨.left⟩).hom.left.app k) ((f.app ⟨.right⟩).hom.left.app k)
      (congr_app (Over.w (f.app ⟨.left⟩).hom) k) (congr_app (Over.w (f.app ⟨.right⟩).hom) k) _
      (congr_arg (fun g => g.hom.left.app k) (hφ ⟨.left⟩))
      (congr_arg (fun g => g.hom.left.app k) (hφ ⟨.right⟩)))

instance : (weakEquivalences C).IsStableUnderProductsOfShape PEmpty where
  condition X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ := by
    have : IsIso φ := isIso_of_isTerminal
      (isLimitChangeEmptyCone _ h₁ (asEmptyCone _) (Iso.refl _))
      (isLimitChangeEmptyCone _ h₂ (asEmptyCone _) (Iso.refl _)) φ
    intro k
    have : IsIso ((Over.Hom.left ((ObjectProperty.ι _).map φ)).app k) :=
      inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget C ⋙ (evaluation J M).obj k).map φ))
    exact mem_weakEquivalences _

instance : (weakEquivalences C).ContainsIdentities := ⟨fun _ _ => MorphismProperty.id_mem _ _⟩

instance : HasFiniteProducts (FibrationsOver C) :=
  have : HasBinaryProducts (Over C) := Over.ConstructProducts.over_binaryProduct_of_pullback
  hasFiniteProducts_of_has_binary_and_terminal

instance hasFiniteProducts : HasFiniteProducts (weakEquivalences C).Localization :=
  have : HasBinaryProducts (weakEquivalences C).Localization :=
    Localization.hasProductsOfShape (weakEquivalences C).Q (weakEquivalences C) _
  have : HasTerminal (weakEquivalences C).Localization :=
    Localization.hasProductsOfShape (weakEquivalences C).Q (weakEquivalences C) _
  hasFiniteProducts_of_has_binary_and_terminal

/-- The functor from the levelwise fibrations over `C` to their homotopy category preserves finite
products. -/
instance preservesFiniteProducts_Q : PreservesFiniteProducts (weakEquivalences C).Q :=
  have := Localization.preservesProductsOfShape (weakEquivalences C).Q (weakEquivalences C)
    WalkingPair
  have := Localization.preservesProductsOfShape (weakEquivalences C).Q (weakEquivalences C) PEmpty
  .of_preserves_binary_and_terminal _

end FibrationsOver

end ComplementaryLemmas
