import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelCofibration
import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

universe v u

open CategoryTheory Limits

namespace SSet.SymmetricSpectrum

/-- An injective fibration of symmetric spectra of simplicial sets: a map with the right lifting
property against every level trivial cofibration (a level cofibration, every `fₙ` a monomorphism,
that is a level equivalence). ⸢Injective⸣ names the lifting property, not a monomorphism.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 5.1.1, part 3.
Catalogue: ht-def-injective-fibration. -/
def injectiveFibrations : MorphismProperty SSet.SymmetricSpectrum.{u} :=
  levelAcyclicCofibrations.rlp

end SSet.SymmetricSpectrum

namespace CategoryTheory.Arrow

variable {C : Type u} [Category.{v} C]

/-- The corner map `X₂ ∪_{X₁} Y₁ → Y₂` of a map `φ : (X₁ → X₂) ⟶ (Y₁ → Y₂)` of arrows,
induced on the pushout of `X₁ → X₂` and `φ.left : X₁ → Y₁` by `φ.right` and `Y₁ → Y₂`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, (B.91),
(B.92).
Catalogue: ht-def-projective-model-structure. -/
noncomputable def pushoutCorner [HasPushouts C] {a b : Arrow C} (φ : a ⟶ b) :
    pushout a.hom φ.left ⟶ b.right :=
  pushout.desc φ.right b.hom φ.w.symm

/-- The gap map `X₀ → Y₀ ×_{Y₁} X₁` of a map `φ : (X₀ → Y₀) ⟶ (X₁ → Y₁)` of arrows,
into the pullback of `φ.right : Y₀ → Y₁` and `X₁ → Y₁`, with components `X₀ → Y₀` and `φ.left`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.4.2.
See more: Lurie, Higher Topos Theory (arXiv version), arXiv:math/0608040, Proposition A.2.9.19;
Example A.2.9.22; Verity, Weak complicial sets, Part I, arXiv:math/0604414; Perrone, Notes on
Category Theory, arXiv:1912.10642, Definition 3.2.22.
Catalogue: ht-def-injective-model-structure. -/
noncomputable def pullbackGap [HasPullbacks C] {a b : Arrow C} (φ : a ⟶ b) :
    a.left ⟶ pullback φ.right b.hom :=
  pullback.lift a.hom φ.left φ.w.symm

/-- The corner map restricts to `φ.right` on `X₂`. -/
@[simp] lemma inl_pushoutCorner [HasPushouts C] {a b : Arrow C} (φ : a ⟶ b) :
    pushout.inl a.hom φ.left ≫ pushoutCorner φ = φ.right :=
  pushout.inl_desc _ _ _

/-- The corner map restricts to `Y₁ → Y₂` on `Y₁`. -/
@[simp] lemma inr_pushoutCorner [HasPushouts C] {a b : Arrow C} (φ : a ⟶ b) :
    pushout.inr a.hom φ.left ≫ pushoutCorner φ = b.hom :=
  pushout.inr_desc _ _ _

/-- The gap map followed by the projection to `Y₀` is `X₀ → Y₀`. -/
@[simp] lemma pullbackGap_fst [HasPullbacks C] {a b : Arrow C} (φ : a ⟶ b) :
    pullbackGap φ ≫ pullback.fst φ.right b.hom = a.hom :=
  pullback.lift_fst _ _ _

/-- The gap map followed by the projection to `X₁` is `φ.left`. -/
@[simp] lemma pullbackGap_snd [HasPullbacks C] {a b : Arrow C} (φ : a ⟶ b) :
    pullbackGap φ ≫ pullback.snd φ.right b.hom = φ.left :=
  pullback.lift_snd _ _ _

end CategoryTheory.Arrow

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C]

/-- The projective cofibrations of arrows: `φ : (X₁ → X₂) ⟶ (Y₁ → Y₂)` with `X₁ → Y₁` a
cofibration and the corner map `X₂ ∪_{X₁} Y₁ → Y₂` a cofibration.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, (B.91),
(B.92).
Catalogue: ht-def-projective-model-structure. -/
def projectiveArrowCofibrations [CategoryWithCofibrations C] [HasPushouts C] :
    MorphismProperty (Arrow C) :=
  fun _ _ φ ↦ cofibrations C φ.left ∧ cofibrations C (Arrow.pushoutCorner φ)

/-- The arrow category `Arr(C)` with the projective structure: weak equivalences and fibrations
componentwise, cofibrations `projectiveArrowCofibrations` (HHR's `SG_1` for `C = SG`).
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, (B.91),
(B.92).
Catalogue: ht-def-projective-model-structure. -/
def ProjectiveArrow := Arrow C

/-- The category structure of `ProjectiveArrow C`: that of `Arrow C`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, (B.91),
(B.92).
Catalogue: ht-def-projective-model-structure. -/
instance : Category.{v} (ProjectiveArrow C) := inferInstanceAs (Category (Arrow C))

/-- Projective weak equivalences: both components are weak equivalences of `C`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, (B.91),
(B.92).
Catalogue: ht-def-projective-model-structure. -/
instance [CategoryWithWeakEquivalences C] : CategoryWithWeakEquivalences (ProjectiveArrow C) :=
  ⟨fun _ _ φ ↦
    weakEquivalences C (CommaMorphism.left φ) ∧ weakEquivalences C (CommaMorphism.right φ)⟩

/-- Projective fibrations: both components are fibrations of `C`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, (B.91),
(B.92).
Catalogue: ht-def-projective-model-structure. -/
instance [CategoryWithFibrations C] : CategoryWithFibrations (ProjectiveArrow C) :=
  ⟨fun _ _ φ ↦
    fibrations C (CommaMorphism.left φ) ∧ fibrations C (CommaMorphism.right φ)⟩

/-- Projective cofibrations: `projectiveArrowCofibrations`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, (B.91),
(B.92).
Catalogue: ht-def-projective-model-structure. -/
instance [CategoryWithCofibrations C] [HasPushouts C] :
    CategoryWithCofibrations (ProjectiveArrow C) :=
  ⟨projectiveArrowCofibrations C⟩

/-- The injective fibrations of arrows: `φ : (X₀ → Y₀) ⟶ (X₁ → Y₁)` with `Y₀ → Y₁` a fibration
and the gap map `X₀ → Y₀ ×_{Y₁} X₁` a fibration. For `C = sSet/A` with the covariant model
structure these are the covariant fibrations, which between left fibrant objects over `A` are
exactly the left fibrations (Cisinski, Theorem 4.4.14); the ⸢left fibration⸣ of §5.4.2 is this
shorthand, not a statement about arbitrary objects.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.4.2.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Proposition A.2.9.19 (F).
Catalogue: ht-def-injective-model-structure. -/
def injectiveArrowFibrations [CategoryWithFibrations C] [HasPullbacks C] :
    MorphismProperty (Arrow C) :=
  fun _ _ φ ↦ fibrations C φ.right ∧ fibrations C (Arrow.pullbackGap φ)

/-- The arrow category `Arr(C)` with the injective structure: weak equivalences and cofibrations
componentwise, fibrations `injectiveArrowFibrations` (Cisinski's `Arr(sSet/A)` for `C = sSet/A`
with the covariant model structure).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.4.2.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Example A.2.9.22; Cisinski, Univalent
universes for elegant models of homotopy types, arXiv:1406.0058.
Catalogue: ht-def-injective-model-structure. -/
def InjectiveArrow := Arrow C

/-- The category structure of `InjectiveArrow C`: that of `Arrow C`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.4.2.
See more: Lurie, Higher Topos Theory (arXiv version), arXiv:math/0608040, Proposition A.2.9.19;
Example A.2.9.22; Verity, Weak complicial sets, Part I, arXiv:math/0604414; Perrone, Notes on
Category Theory, arXiv:1912.10642, Definition 3.2.22.
Catalogue: ht-def-injective-model-structure. -/
instance : Category.{v} (InjectiveArrow C) := inferInstanceAs (Category (Arrow C))

/-- Injective weak equivalences: both components are weak equivalences of `C`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.4.2.
See more: Lurie, Higher Topos Theory (arXiv version), arXiv:math/0608040, Proposition A.2.9.19;
Example A.2.9.22; Verity, Weak complicial sets, Part I, arXiv:math/0604414; Perrone, Notes on
Category Theory, arXiv:1912.10642, Definition 3.2.22.
Catalogue: ht-def-injective-model-structure. -/
instance [CategoryWithWeakEquivalences C] : CategoryWithWeakEquivalences (InjectiveArrow C) :=
  ⟨fun _ _ φ ↦
    weakEquivalences C (CommaMorphism.left φ) ∧ weakEquivalences C (CommaMorphism.right φ)⟩

/-- Injective cofibrations: both components are cofibrations of `C`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.4.2.
See more: Lurie, Higher Topos Theory (arXiv version), arXiv:math/0608040, Proposition A.2.9.19;
Example A.2.9.22; Verity, Weak complicial sets, Part I, arXiv:math/0604414; Perrone, Notes on
Category Theory, arXiv:1912.10642, Definition 3.2.22.
Catalogue: ht-def-injective-model-structure. -/
instance [CategoryWithCofibrations C] : CategoryWithCofibrations (InjectiveArrow C) :=
  ⟨fun _ _ φ ↦
    cofibrations C (CommaMorphism.left φ) ∧ cofibrations C (CommaMorphism.right φ)⟩

/-- Injective fibrations: `injectiveArrowFibrations`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.4.2.
See more: Lurie, Higher Topos Theory (arXiv version), arXiv:math/0608040, Proposition A.2.9.19;
Example A.2.9.22; Verity, Weak complicial sets, Part I, arXiv:math/0604414; Perrone, Notes on
Category Theory, arXiv:1912.10642, Definition 3.2.22.
Catalogue: ht-def-injective-model-structure. -/
instance [CategoryWithFibrations C] [HasPullbacks C] :
    CategoryWithFibrations (InjectiveArrow C) :=
  ⟨injectiveArrowFibrations C⟩

end HomotopicalAlgebra
