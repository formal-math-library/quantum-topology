import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Quantum symmetric algebras

Let `X` be an object of a braided monoidal category with the braiding `c`. The quantum symmetric
algebra of `X` is the tensor algebra of `X` with the relations `c = id` on `X ⊗ X`. The library
describes it by its universal property, `CategoryTheory.IsQuantumSymmetricAlgebra`. Here this is
compared with the quotient of the tensor algebra by a two-sided ideal, the algebra is shown to be
commutative, and it is computed for the objects on which `c - id` is an epimorphism.

## Main definitions

* `ComplementaryLemmas.QuantumSymmetric.idealMap`: the map onto the two-sided ideal.
* `ComplementaryLemmas.QuantumSymmetric.squareZero`: the algebra `1 ⊕ X` in which the product of two
  elements of `X` is zero.

## Main results

* `ComplementaryLemmas.QuantumSymmetric.exists_iso`: the universal property determines the algebra.
* `ComplementaryLemmas.QuantumSymmetric.of_tensorAlgebra`: the quotient of the tensor algebra has the
  universal property.
* `ComplementaryLemmas.QuantumSymmetric.isCommMonObj`: in a closed category with equalizers the algebra is
  commutative.
* `ComplementaryLemmas.QuantumSymmetric.isQuantumSymmetricAlgebra_inr`: if `c - id` is an epimorphism, for
  example if `c` is a scalar other than one over a field, then the algebra is `1 ⊕ X`.
-/

open CategoryTheory MonoidalCategory Limits MonObj

namespace ComplementaryLemmas.QuantumSymmetric

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Products in an algebra -/

section Products

variable {A : C} [MonObj A]

/-- The product with the unit on the left. -/
theorem one_tensor_mul {V : C} (h : V ⟶ A) : (η[A] ⊗ₘ h) ≫ μ = (λ_ V).hom ≫ h := by
  have h' : η[A] ⊗ₘ h = 𝟙_ C ◁ h ≫ η ▷ A := by
    rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp]
  rw [h', Category.assoc, MonObj.one_mul, leftUnitor_naturality]

/-- The product with the unit on the right. -/
theorem tensor_one_mul {V : C} (h : V ⟶ A) : (h ⊗ₘ η[A]) ≫ μ = (ρ_ V).hom ≫ h := by
  have h' : h ⊗ₘ η[A] = h ▷ 𝟙_ C ≫ A ◁ η := by
    rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp]
  rw [h', Category.assoc, MonObj.mul_one, rightUnitor_naturality]

/-- The product of three elements. -/
theorem mul_tensor_mul {W₁ W₂ V : C} (g₁ : W₁ ⟶ A) (g₂ : W₂ ⟶ A) (h : V ⟶ A) :
    (((g₁ ⊗ₘ g₂) ≫ μ) ⊗ₘ h) ≫ μ = (α_ W₁ W₂ V).hom ≫ (g₁ ⊗ₘ ((g₂ ⊗ₘ h) ≫ μ)) ≫ μ := by
  have h1 : ((g₁ ⊗ₘ g₂) ≫ μ) ⊗ₘ h = ((g₁ ⊗ₘ g₂) ⊗ₘ h) ≫ μ ▷ A := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have h2 : g₁ ⊗ₘ ((g₂ ⊗ₘ h) ≫ μ) = (g₁ ⊗ₘ (g₂ ⊗ₘ h)) ≫ A ◁ μ := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h1, h2, Category.assoc, Category.assoc, MonObj.mul_assoc, associator_naturality_assoc]

/-- Inserting the unit on both sides. -/
theorem unit_insert {Y : C} (r : Y ⟶ A) :
    (λ_ Y).inv ≫ 𝟙_ C ◁ (ρ_ Y).inv ≫ η[A] ▷ (Y ⊗ 𝟙_ C) ≫ A ◁ Y ◁ η[A] ≫ A ◁ r ▷ A ≫
      A ◁ μ ≫ μ = r := by
  have h1 : A ◁ Y ◁ η[A] ≫ A ◁ r ▷ A ≫ A ◁ μ = A ◁ (r ▷ 𝟙_ C) ≫ A ◁ (ρ_ A).hom := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      whisker_exchange_assoc, MonObj.mul_one, ← MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% h1, ← whisker_exchange_assoc, ← whisker_exchange_assoc, MonObj.one_mul]
  simp

end Products

/-! ### Uniqueness and universal property -/

section Unique

variable [BraidedCategory C]

/-- The algebra is determined by its generators up to an isomorphism of algebras. -/
theorem exists_iso {X A A' : C} [MonObj A] [MonObj A'] {ι : X ⟶ A} {ι' : X ⟶ A'}
    (h : IsQuantumSymmetricAlgebra ι) (h' : IsQuantumSymmetricAlgebra ι') :
    ∃ e : A ≅ A', IsMonHom e.hom ∧ ι ≫ e.hom = ι' := by
  obtain ⟨f, ⟨hf, hfι⟩, -⟩ := h.universal A' ι' h'.comm
  obtain ⟨g, ⟨hg, hgι⟩, -⟩ := h'.universal A ι h.comm
  refine ⟨⟨f, g, ?_, ?_⟩, hf, hfι⟩
  · exact (h.universal A ι h.comm).unique ⟨inferInstance, by rw [reassoc_of% hfι, hgι]⟩
      ⟨inferInstance, Category.comp_id ι⟩
  · exact (h'.universal A' ι' h'.comm).unique ⟨inferInstance, by rw [reassoc_of% hgι, hfι]⟩
      ⟨inferInstance, Category.comp_id ι'⟩

/-- Every commutative algebra that is a quotient of the tensor algebra of `X` is a quotient of the
quantum symmetric algebra of `X`. -/
theorem exists_epi {X T A B : C} [MonObj T] [MonObj A] [MonObj B] [IsCommMonObj B] {t : X ⟶ T}
    (hT : ∀ (D : C) [MonObj D] (j : X ⟶ D), ∃! f : T ⟶ D, IsMonHom f ∧ t ≫ f = j)
    {ι : X ⟶ A} (h : IsQuantumSymmetricAlgebra ι) (p : T ⟶ B) [IsMonHom p] [Epi p] :
    ∃ f : A ⟶ B, IsMonHom f ∧ Epi f ∧ ι ≫ f = t ≫ p := by
  obtain ⟨f, ⟨hf, hfι⟩, -⟩ := h.universal B (t ≫ p) (by
    rw [← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm])
  obtain ⟨g, ⟨hg, hgι⟩, -⟩ := hT A ι
  have hgf : g ≫ f = p := (hT B (t ≫ p)).unique ⟨inferInstance, by rw [reassoc_of% hgι, hfι]⟩
    ⟨inferInstance, rfl⟩
  exact ⟨f, hf, epi_of_epi_fac hgf, hfι⟩

end Unique

/-! ### The quotient of the tensor algebra -/

section TensorAlgebra

variable [Preadditive C] [BraidedCategory C]

/-- For an algebra `T` with a map `ι : X ⟶ T`, the map `T ⊗ (X ⊗ X) ⊗ T ⟶ T` whose image is the
two-sided ideal of the relations `c = id`, where `c` is the braiding of `X` with itself. -/
def idealMap {X T : C} [MonObj T] (ι : X ⟶ T) : T ⊗ (X ⊗ X) ⊗ T ⟶ T :=
  T ◁ (((β_ X X).hom - 𝟙 (X ⊗ X)) ≫ (ι ⊗ₘ ι) ≫ μ) ▷ T ≫ T ◁ μ ≫ μ

/-- The map onto the ideal is natural for maps of algebras. -/
theorem idealMap_comp {X T B : C} [MonObj T] [MonObj B] (ι : X ⟶ T) (f : T ⟶ B) [IsMonHom f] :
    idealMap ι ≫ f = (f ⊗ₘ (𝟙 (X ⊗ X) ⊗ₘ f)) ≫ idealMap (ι ≫ f) := by
  have hr : ((β_ X X).hom - 𝟙 (X ⊗ X)) ≫ ((ι ≫ f) ⊗ₘ (ι ≫ f)) ≫ μ =
      (((β_ X X).hom - 𝟙 (X ⊗ X)) ≫ (ι ⊗ₘ ι) ≫ μ) ≫ f := by
    rw [← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, Category.assoc,
      IsMonHom.mul_hom]
  rw [idealMap, idealMap, hr]
  generalize ((β_ X X).hom - 𝟙 (X ⊗ X)) ≫ (ι ⊗ₘ ι) ≫ μ = r
  simp only [Category.assoc, IsMonHom.mul_hom, ← id_tensorHom, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

variable [MonoidalPreadditive C]

/-- The tensor algebra modulo an ideal. Let `T` with `ι : X ⟶ T` be the tensor algebra of `X`, and
let `π : T ⟶ A` be its quotient by the two-sided ideal of the relations `c = id`. Then `A` is the
quantum symmetric algebra of `X`. -/
theorem of_tensorAlgebra {X T A : C} [MonObj T] [MonObj A] (ι : X ⟶ T)
    (hT : ∀ (B : C) [MonObj B] (j : X ⟶ B), ∃! f : T ⟶ B, IsMonHom f ∧ ι ≫ f = j)
    (π : T ⟶ A) [IsMonHom π] [Epi (π ⊗ₘ π)] (w : idealMap ι ≫ π = 0)
    (hπ : IsColimit (CokernelCofork.ofπ π w)) : IsQuantumSymmetricAlgebra (ι ≫ π) := by
  have : Epi π := Cofork.IsColimit.epi hπ
  have hcomm : ((β_ X X).hom - 𝟙 (X ⊗ X)) ≫ (ι ⊗ₘ ι) ≫ μ ≫ π = 0 := by
    have h := congrArg (· ≫ π) (unit_insert (((β_ X X).hom - 𝟙 (X ⊗ X)) ≫ (ι ⊗ₘ ι) ≫ μ))
    have w' := w
    simp only [idealMap, Category.assoc] at w' h
    rw [← h, w', comp_zero, comp_zero, comp_zero, comp_zero]
  refine ⟨?_, fun B _ j hj => ?_⟩
  · rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at hcomm
    rw [← tensorHom_comp_tensorHom, Category.assoc, ← IsMonHom.mul_hom, hcomm]
  · obtain ⟨f, ⟨hf, hfι⟩, hu⟩ := hT B j
    have h0 : ((β_ X X).hom - 𝟙 (X ⊗ X)) ≫ (j ⊗ₘ j) ≫ μ = 0 := by
      rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero, hj]
    have h1 : idealMap ι ≫ f = 0 := by
      rw [idealMap_comp, hfι, idealMap, h0]
      simp
    obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc' hπ f h1
    have hg' : π ≫ g = f := hg
    refine ⟨g, ⟨⟨?_, ?_⟩, by rw [Category.assoc, hg', hfι]⟩, ?_⟩
    · rw [← IsMonHom.one_hom π, Category.assoc, hg', IsMonHom.one_hom]
    · rw [← cancel_epi (π ⊗ₘ π), ← IsMonHom.mul_hom_assoc, hg', tensorHom_comp_tensorHom_assoc, hg',
        IsMonHom.mul_hom]
    · rintro g' ⟨hg1, hg2⟩
      rw [← cancel_epi π, hg']
      exact hu _ ⟨inferInstance, by rw [← hg2, Category.assoc]⟩

end TensorAlgebra

/-! ### Commutativity -/

section Commutative

variable [BraidedCategory C] {A : C} [MonObj A]

/-- Two maps into an algebra commute up to the braiding. -/
def Commutes {W V : C} (g : W ⟶ A) (h : V ⟶ A) : Prop :=
  (g ⊗ₘ h) ≫ μ = (β_ W V).hom ≫ (h ⊗ₘ g) ≫ μ

/-- If two elements commute with a third one, then so does their product. -/
theorem Commutes.mul_left {W₁ W₂ V : C} {g₁ : W₁ ⟶ A} {g₂ : W₂ ⟶ A} {h : V ⟶ A}
    (h₁ : Commutes g₁ h) (h₂ : Commutes g₂ h) : Commutes ((g₁ ⊗ₘ g₂) ≫ μ) h := by
  unfold Commutes at *
  have e1 : g₁ ⊗ₘ ((g₂ ⊗ₘ h) ≫ μ) = W₁ ◁ (β_ W₂ V).hom ≫ (g₁ ⊗ₘ ((h ⊗ₘ g₂) ≫ μ)) := by
    rw [h₂, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have e2 : ((g₁ ⊗ₘ h) ≫ μ) ⊗ₘ g₂ = (β_ W₁ V).hom ▷ W₂ ≫ (((h ⊗ₘ g₁) ≫ μ) ⊗ₘ g₂) := by
    rw [h₁, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have e3 : (g₁ ⊗ₘ ((h ⊗ₘ g₂) ≫ μ)) ≫ μ =
      (α_ W₁ V W₂).inv ≫ (((g₁ ⊗ₘ h) ≫ μ) ⊗ₘ g₂) ≫ μ := by
    rw [mul_tensor_mul, Iso.inv_hom_id_assoc]
  rw [mul_tensor_mul, e1, Category.assoc, e3, e2, Category.assoc, mul_tensor_mul,
    BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc]

/-- If an element commutes with two others, then it commutes with their product. -/
theorem Commutes.mul_right {W V₁ V₂ : C} {g : W ⟶ A} {h₁ : V₁ ⟶ A} {h₂ : V₂ ⟶ A}
    (H₁ : Commutes g h₁) (H₂ : Commutes g h₂) : Commutes g ((h₁ ⊗ₘ h₂) ≫ μ) := by
  unfold Commutes at *
  have e1 : ((g ⊗ₘ h₁) ≫ μ) ⊗ₘ h₂ = (β_ W V₁).hom ▷ V₂ ≫ (((h₁ ⊗ₘ g) ≫ μ) ⊗ₘ h₂) := by
    rw [H₁, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have e2 : h₁ ⊗ₘ ((g ⊗ₘ h₂) ≫ μ) = V₁ ◁ (β_ W V₂).hom ≫ (h₁ ⊗ₘ ((h₂ ⊗ₘ g) ≫ μ)) := by
    rw [H₂, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have e3 (W₁ W₂ W₃ : C) (f₁ : W₁ ⟶ A) (f₂ : W₂ ⟶ A) (f₃ : W₃ ⟶ A) :
      (f₁ ⊗ₘ ((f₂ ⊗ₘ f₃) ≫ μ)) ≫ μ = (α_ W₁ W₂ W₃).inv ≫ (((f₁ ⊗ₘ f₂) ≫ μ) ⊗ₘ f₃) ≫ μ := by
    rw [mul_tensor_mul, Iso.inv_hom_id_assoc]
  rw [e3, e1, Category.assoc, mul_tensor_mul, e2, Category.assoc, e3,
    BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc]

/-- The unit commutes with every element. -/
theorem Commutes.one_left {V : C} (h : V ⟶ A) : Commutes η[A] h := by
  unfold Commutes
  rw [one_tensor_mul, tensor_one_mul, braiding_rightUnitor_assoc]

/-- Every element commutes with the unit. -/
theorem Commutes.one_right {W : C} (g : W ⟶ A) : Commutes g η[A] := by
  unfold Commutes
  rw [one_tensor_mul, tensor_one_mul, braiding_leftUnitor_assoc]

/-- To commute with `ι` is an equation between two maps on `X ⊗ A`. -/
theorem commutes_iff_left {X V : C} (ι : X ⟶ A) (h : V ⟶ A) :
    X ◁ h ≫ ι ▷ A ≫ μ = X ◁ h ≫ (β_ X A).hom ≫ A ◁ ι ≫ μ ↔ Commutes ι h := by
  unfold Commutes
  rw [BraidedCategory.braiding_naturality_right_assoc, MonoidalCategory.tensorHom_def' ι h,
    MonoidalCategory.tensorHom_def h ι, Category.assoc, Category.assoc]

/-- To commute with all elements is an equation between two maps on `A ⊗ A`. -/
theorem commutes_iff_right {W : C} (g : W ⟶ A) :
    A ◁ g ≫ (β_ A A).inv ≫ μ = A ◁ g ≫ μ ↔ Commutes g (𝟙 A) := by
  unfold Commutes
  rw [BraidedCategory.braiding_inv_naturality_right_assoc, tensorHom_id, id_tensorHom,
    Iso.inv_comp_eq]

variable [MonoidalClosed C] [HasEqualizers C]

/-- A condition on elements of the quantum symmetric algebra that holds for the generators and for
the unit, and with two elements for their product, holds for all elements. -/
theorem eq_of_generators {X Y : C} {ι : X ⟶ A} (h : IsQuantumSymmetricAlgebra ι) (F G : Y ⊗ A ⟶ A)
    (hι : Y ◁ ι ≫ F = Y ◁ ι ≫ G) (h1 : Y ◁ η[A] ≫ F = Y ◁ η[A] ≫ G)
    (hm : ∀ {W₁ W₂ : C} (f₁ : W₁ ⟶ A) (f₂ : W₂ ⟶ A), Y ◁ f₁ ≫ F = Y ◁ f₁ ≫ G →
      Y ◁ f₂ ≫ F = Y ◁ f₂ ≫ G → Y ◁ ((f₁ ⊗ₘ f₂) ≫ μ) ≫ F = Y ◁ ((f₁ ⊗ₘ f₂) ≫ μ) ≫ G) :
    F = G := by
  let E := equalizer (MonoidalClosed.curry F) (MonoidalClosed.curry G)
  let e : E ⟶ A := equalizer.ι _ _
  have key {W : C} (f : W ⟶ A) (hf : Y ◁ f ≫ F = Y ◁ f ≫ G) : ∃ g : W ⟶ E, g ≫ e = f := by
    refine ⟨equalizer.lift f ?_, equalizer.lift_ι _ _⟩
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left, hf]
  have he : Y ◁ e ≫ F = Y ◁ e ≫ G := by
    have h := equalizer.condition (MonoidalClosed.curry F) (MonoidalClosed.curry G)
    rwa [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
      MonoidalClosed.curry_injective.eq_iff] at h
  obtain ⟨o, ho⟩ := key _ h1
  obtain ⟨m, hme⟩ := key _ (hm e e he he)
  obtain ⟨j, hj⟩ := key _ hι
  let : MonObj E :=
    { one := o
      mul := m
      one_mul := by
        rw [← cancel_mono e, Category.assoc, hme, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          ho, Category.id_comp, one_tensor_mul]
      mul_one := by
        rw [← cancel_mono e, Category.assoc, hme, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          ho, Category.id_comp, tensor_one_mul]
      mul_assoc := by
        rw [← cancel_mono e, Category.assoc, Category.assoc, Category.assoc, hme, ← tensorHom_id,
          ← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, hme,
          Category.id_comp, mul_tensor_mul] }
  have : IsMonHom e := ⟨ho, hme⟩
  obtain ⟨s, ⟨hs, hsj⟩, -⟩ := h.universal E j (by
    rw [← cancel_mono e, Category.assoc, Category.assoc, IsMonHom.mul_hom,
      tensorHom_comp_tensorHom_assoc, hj, h.comm])
  have hse : s ≫ e = 𝟙 A := (h.universal A ι h.comm).unique
    ⟨inferInstance, by rw [reassoc_of% hsj, hj]⟩ ⟨inferInstance, Category.comp_id ι⟩
  have h2 (H : Y ⊗ A ⟶ A) : H = Y ◁ s ≫ Y ◁ e ≫ H := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hse]
    simp
  rw [h2 F, he, ← h2 G]

/-- The quantum symmetric algebra is commutative. -/
theorem isCommMonObj {X : C} {ι : X ⟶ A} (h : IsQuantumSymmetricAlgebra ι) : IsCommMonObj A := by
  have h1 : Commutes ι (𝟙 A) := by
    rw [← commutes_iff_left, eq_of_generators h (ι ▷ A ≫ μ) ((β_ X A).hom ≫ A ◁ ι ≫ μ)]
    · rw [commutes_iff_left]
      exact h.comm.symm
    · rw [commutes_iff_left]
      exact .one_right ι
    · intro W₁ W₂ f₁ f₂ H₁ H₂
      rw [commutes_iff_left] at H₁ H₂ ⊢
      exact H₁.mul_right H₂
  have h2 : Commutes (𝟙 A) (𝟙 A) := by
    rw [← commutes_iff_right, eq_of_generators h ((β_ A A).inv ≫ μ) μ]
    · rwa [commutes_iff_right]
    · rw [commutes_iff_right]
      exact .one_left _
    · intro W₁ W₂ f₁ f₂ H₁ H₂
      rw [commutes_iff_right] at H₁ H₂ ⊢
      exact H₁.mul_left H₂
  unfold Commutes at h2
  exact ⟨by simpa using h2.symm⟩

end Commutative

/-! ### Objects on which `c - id` is an epimorphism -/

section SquareZero

variable [Preadditive C]

/-- If `c - id` is an epimorphism on `X ⊗ X`, the products of two generators vanish. -/
theorem mul_eq_zero [BraidedCategory C] {X A : C} [MonObj A] {ι : X ⟶ A}
    [Epi ((β_ X X).hom - 𝟙 (X ⊗ X))]
    (h : (β_ X X).hom ≫ (ι ⊗ₘ ι) ≫ μ = (ι ⊗ₘ ι) ≫ μ) : (ι ⊗ₘ ι) ≫ μ = 0 := by
  rw [← cancel_epi ((β_ X X).hom - 𝟙 (X ⊗ X)), comp_zero, Preadditive.sub_comp, h,
    Category.id_comp, sub_self]

variable [MonoidalPreadditive C] [HasBinaryBiproducts C]

/-- The algebra `1 ⊕ X` in which the product of two elements of `X` is zero. -/
@[reducible]
noncomputable def squareZero (X : C) : MonObj (𝟙_ C ⊞ X) where
  one := biprod.inl
  mul := biprod.lift ((biprod.fst ⊗ₘ biprod.fst) ≫ (λ_ _).hom)
    ((biprod.fst ⊗ₘ biprod.snd) ≫ (λ_ _).hom + (biprod.snd ⊗ₘ biprod.fst) ≫ (ρ_ _).hom)
  one_mul := by
    ext <;> simp [← tensorHom_id, tensorHom_comp_tensorHom_assoc]
  mul_one := by
    ext <;> simp [← id_tensorHom, tensorHom_comp_tensorHom_assoc, unitors_equal]
  mul_assoc := by
    ext
    · simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, biprod.lift_fst,
        Category.assoc, Category.id_comp]
      monoidal
    · simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, biprod.lift_fst,
        Category.assoc, Category.id_comp, biprod.lift_snd, Preadditive.comp_add,
        MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add, Preadditive.add_comp,
        add_assoc]
      congr 1
      · monoidal
      congr 1
      · monoidal
      · monoidal

attribute [local instance] squareZero

/-- In `1 ⊕ X` the product of two elements of `X` is zero. -/
theorem inr_mul_inr (X : C) :
    ((biprod.inr : X ⟶ 𝟙_ C ⊞ X) ⊗ₘ (biprod.inr : X ⟶ 𝟙_ C ⊞ X)) ≫ μ = 0 := by
  change _ ≫ biprod.lift _ _ = _
  ext <;> simp [tensorHom_comp_tensorHom_assoc]

/-- If `c - id` is an epimorphism on `X ⊗ X`, the quantum symmetric algebra of `X` is `1 ⊕ X`. -/
theorem isQuantumSymmetricAlgebra_inr [BraidedCategory C] (X : C)
    [Epi ((β_ X X).hom - 𝟙 (X ⊗ X))] :
    IsQuantumSymmetricAlgebra (biprod.inr : X ⟶ 𝟙_ C ⊞ X) where
  comm := by rw [inr_mul_inr, comp_zero]
  universal B _ j hj := by
    refine ⟨biprod.desc η j, ⟨⟨biprod.inl_desc _ _, ?_⟩, biprod.inr_desc _ _⟩, ?_⟩
    · change biprod.lift _ _ ≫ _ = _
      rw [show biprod.desc η j = biprod.fst ≫ η + biprod.snd ≫ j from biprod.desc_eq]
      simp only [MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add,
        Preadditive.add_comp, ← tensorHom_comp_tensorHom, Category.assoc, one_tensor_mul,
        tensor_one_mul, mul_eq_zero hj]
      simp only [biprod.lift_eq, Preadditive.add_comp, Category.assoc, Preadditive.comp_add,
        biprod.inl_fst_assoc, biprod.inr_snd_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc,
        zero_comp, comp_zero, add_zero, zero_add, unitors_equal]
      abel
    · rintro f ⟨hf, hfj⟩
      ext
      · rw [biprod.inl_desc]
        exact IsMonHom.one_hom f
      · rw [biprod.inr_desc, hfj]

end SquareZero

end ComplementaryLemmas.QuantumSymmetric
