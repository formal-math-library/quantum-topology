import Canon.Lemmas.CategoryTheory.Monoidal.ConvolutionPush
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The convolution product is linear

Let the tensor products and the pullback functors of a family of symmetric monoidal categories be
linear.  Then morphisms of pushforwards are linear in the arrows that define them, and the
convolution product is linear.

## Main results

* `CategoryTheory.HasPush.pushMap_add`, `CategoryTheory.HasPush.pushMap_smul`: morphisms of
  pushforwards.
* `CategoryTheory.monoidalPreadditive_convolution`, `CategoryTheory.monoidalLinear_convolution`: the
  convolution product.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory GradedSystem

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {U E E₁ : S} {d : E ⟶ U} {c : 𝒜 E} {d₁ : E₁ ⟶ U} {c₁ : 𝒜 E₁} [∀ A, Preadditive (𝒜 A)]
  {R : Type*} [Semiring R] [∀ A, Linear R (𝒜 A)]

namespace TensorPullback

variable {B B' : S} {p : B ⟶ E} {q : B ⟶ B'} {p' : B' ⟶ E₁} {r : E ⟶ E₁} (e : q ≫ p' = p ≫ r)

theorem squareArrow_add [∀ {A B : S} (f : A ⟶ B), (F.map f).Additive]
    (φ ψ : c ⟶ (F.map r).obj c₁) : squareArrow e (φ + ψ) = squareArrow e φ + squareArrow e ψ := by
  rw [squareArrow, Functor.map_add, Preadditive.add_comp, squareArrow, squareArrow]

theorem squareArrow_smul [∀ {A B : S} (f : A ⟶ B), (F.map f).Linear R] (t : R)
    (φ : c ⟶ (F.map r).obj c₁) : squareArrow e (t • φ) = t • squareArrow e φ := by
  rw [squareArrow, Functor.map_smul, Linear.smul_comp, squareArrow]

end TensorPullback

variable [CartesianMonoidalCategory S]

namespace GradedSystem

variable [∀ A, MonoidalPreadditive (𝒜 A)] {B B₁ : S} {a : 𝒜 B} {a₁ : 𝒜 B₁} {r : B ⟶ E}
  {r₁ : B₁ ⟶ E₁} (φ : a ⟶ (F.map r).obj c)

theorem exteriorArrow_add [∀ {A B : S} (f : A ⟶ B), (F.map f).Additive]
    (φ₁ ψ₁ : a₁ ⟶ (F.map r₁).obj c₁) :
    exteriorArrow φ (φ₁ + ψ₁) = exteriorArrow φ φ₁ + exteriorArrow φ ψ₁ := by
  rw [exteriorArrow, TensorPullback.squareArrow_add, MonoidalPreadditive.tensor_add,
    Preadditive.add_comp, exteriorArrow, exteriorArrow]

theorem exteriorArrow_smul [∀ A, MonoidalLinear R (𝒜 A)]
    [∀ {A B : S} (f : A ⟶ B), (F.map f).Linear R] (t : R) (φ₁ : a₁ ⟶ (F.map r₁).obj c₁) :
    exteriorArrow φ (t • φ₁) = t • exteriorArrow φ φ₁ := by
  have h {A : S} {X X' Y Y' : 𝒜 A} (f : X ⟶ X') (g : Y ⟶ Y') : f ⊗ₘ (t • g) = t • (f ⊗ₘ g) := by
    simp [tensorHom_def]
  rw [exteriorArrow, TensorPullback.squareArrow_smul, h, Linear.smul_comp, exteriorArrow]

end GradedSystem

variable [MonObj U] {D : Type*} [Category* D] {E' : D ⥤ 𝒜 U} [Preadditive D] [Linear R D]

attribute [local instance] Hom.monoid Hom.commMonoid

namespace HasPush

section Push

variable [E'.Full] [E'.Faithful] (h : HasPush F d c E') (h₁ : HasPush F d₁ c₁ E') {r : E ⟶ E₁}
  (w : r ≫ d₁ = d)

theorem pushMap_add [∀ {A B : S} (f : A ⟶ B), (F.map f).Additive] [E'.Additive]
    (φ ψ : c ⟶ (F.map r).obj c₁) :
    h.pushMap h₁ r w (φ + ψ) = h.pushMap h₁ r w φ + h.pushMap h₁ r w ψ := by
  refine h.hom_ext ?_
  rw [E'.map_add, Functor.map_add, Preadditive.comp_add, arrow_comp_pushMap, arrow_comp_pushMap,
    arrow_comp_pushMap, Preadditive.add_comp]

theorem pushMap_smul [∀ {A B : S} (f : A ⟶ B), (F.map f).Linear R] [E'.Linear R] (t : R)
    (φ : c ⟶ (F.map r).obj c₁) : h.pushMap h₁ r w (t • φ) = t • h.pushMap h₁ r w φ := by
  refine h.hom_ext ?_
  rw [E'.map_smul, Functor.map_smul, Linear.comp_smul, arrow_comp_pushMap, arrow_comp_pushMap,
    Linear.smul_comp]

end Push

variable [∀ A, MonoidalPreadditive (𝒜 A)] [BraidedCategory S] [IsCommMonObj U] [E'.IsEquivalence]
  [HasConvolution F U] {N N' M M' : D} (g : N ⟶ N')

theorem exteriorMap_add [∀ {A B : S} (f : A ⟶ B), (F.map f).Additive] [E'.Additive]
    (g₁ g₂ : M ⟶ M') :
    exteriorMap F E' g (g₁ + g₂) = exteriorMap F E' g g₁ + exteriorMap F E' g g₂ := by
  rw [exteriorMap, E'.map_add, Preadditive.add_comp, exteriorArrow_add, pushMap_add]
  rfl

theorem exteriorMap_smul [∀ A, MonoidalLinear R (𝒜 A)]
    [∀ {A B : S} (f : A ⟶ B), (F.map f).Linear R] [E'.Linear R] (t : R) (g₁ : M ⟶ M') :
    exteriorMap F E' g (t • g₁) = t • exteriorMap F E' g g₁ := by
  rw [exteriorMap, E'.map_smul, Linear.smul_comp, exteriorArrow_smul, pushMap_smul]
  rfl

end HasPush

variable (F E') [∀ A, MonoidalPreadditive (𝒜 A)] [∀ {A B : S} (f : A ⟶ B), (F.map f).Additive]
  [E'.Additive] [BraidedCategory S] [IsCommMonObj U] [E'.IsEquivalence] [HasConvolution F U]

/-- **The convolution product is additive.** -/
theorem monoidalPreadditive_convolution :
    letI := convolution F E'
    MonoidalPreadditive D := by
  let := convolution F E'
  let := symmetricConvolution F E'
  have h (N : D) {M M' : D} (f g : M ⟶ M') : N ◁ (f + g) = N ◁ f + N ◁ g := by
    rw [← cancel_epi (HasPush.baseTensorIso F E' N M).hom, ← id_tensorHom, ← id_tensorHom,
      ← id_tensorHom, ← HasPush.exteriorMap_comp_baseTensorIso, HasPush.exteriorMap_add,
      Preadditive.add_comp, HasPush.exteriorMap_comp_baseTensorIso,
      HasPush.exteriorMap_comp_baseTensorIso, Preadditive.comp_add]
  have h₀ (N M M' : D) : N ◁ (0 : M ⟶ M') = 0 := by
    simpa using h N (0 : M ⟶ M') 0
  have hb {N M M' : D} (f : M ⟶ M') : f ▷ N = (β_ M N).hom ≫ N ◁ f ≫ (β_ M' N).inv := by
    simp
  exact
    { whiskerLeft_zero {N M M'} := h₀ N M M'
      zero_whiskerRight {N M M'} := by rw [hb, h₀, Limits.zero_comp, Limits.comp_zero]
      whiskerLeft_add := h _
      add_whiskerRight f g := by
        rw [hb, h, Preadditive.add_comp, Preadditive.comp_add, ← hb, ← hb] }

/-- **The convolution product is linear.** -/
theorem monoidalLinear_convolution [∀ A, MonoidalLinear R (𝒜 A)]
    [∀ {A B : S} (f : A ⟶ B), (F.map f).Linear R] [E'.Linear R] :
    letI := convolution F E'
    haveI := monoidalPreadditive_convolution F E'
    MonoidalLinear R D := by
  let := convolution F E'
  let := symmetricConvolution F E'
  have := monoidalPreadditive_convolution F E'
  have h (N : D) {M M' : D} (t : R) (f : M ⟶ M') : N ◁ (t • f) = t • N ◁ f := by
    rw [← cancel_epi (HasPush.baseTensorIso F E' N M).hom, ← id_tensorHom, ← id_tensorHom,
      ← HasPush.exteriorMap_comp_baseTensorIso, HasPush.exteriorMap_smul, Linear.smul_comp,
      HasPush.exteriorMap_comp_baseTensorIso, Linear.comp_smul]
  have hb {N M M' : D} (f : M ⟶ M') : f ▷ N = (β_ M N).hom ≫ N ◁ f ≫ (β_ M' N).inv := by
    simp
  exact
    { whiskerLeft_smul N _ _ := h N
      smul_whiskerRight t _ _ f N := by rw [hb, h, Linear.smul_comp, Linear.comp_smul, ← hb] }

end CategoryTheory

end
