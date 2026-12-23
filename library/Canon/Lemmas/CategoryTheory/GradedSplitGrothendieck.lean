/-
Classes, relations and the universal property of the split Grothendieck group of a graded
additive category.
-/
import Canon.CategoryTheory.Preadditive.GradedSplitGrothendieck
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The classes in `K₀` of a graded additive category

For a category `C` with zero morphisms, binary biproducts and grading shifts, the classes `[f]`
of the objects in `GradedSplitGrothendieckGroup C` satisfy `[f] = [f₁] + [f₂]` whenever
`f ≅ f₁ ⊕ f₂`, and `[f{s}] = qˢ [f]`; they span the module, and a function on the objects with
these two properties induces a linear map on it.

## Main results

* `CategoryTheory.GradedSplitGrothendieckGroup.of_eq_add_of_iso`, `of_shift`: the two relations.
* `CategoryTheory.GradedSplitGrothendieckGroup.of_eq_of_iso`: isomorphic objects have the same
  class.
* `CategoryTheory.GradedSplitGrothendieckGroup.span_range_of`: the classes span the module.
* `CategoryTheory.GradedSplitGrothendieckGroup.lift`: the linear map induced by a function on the
  objects that satisfies the two relations.
-/

namespace CategoryTheory.GradedSplitGrothendieckGroup

open Limits LaurentPolynomial

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  [HasShift C ℤ]

/-- The quotient map onto `K₀(C)` is surjective. -/
theorem mk_surjective : Function.Surjective (mk C) :=
  Submodule.mkQ_surjective (relations C)

/-- The kernel of the quotient map onto `K₀(C)` is the submodule of relations. -/
theorem mk_eq_zero_iff (x : C →₀ ℤ[T;T⁻¹]) : mk C x = 0 ↔ x ∈ relations C :=
  Submodule.Quotient.mk_eq_zero (relations C)

/-- The class of a multiple of a generator of the free module. -/
theorem mk_single (f : C) (r : ℤ[T;T⁻¹]) : mk C (Finsupp.single f r) = r • of f := by
  rw [of, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Relation (i) in the module `K₀(C)`. -/
theorem of_eq_add_of_iso {f f₁ f₂ : C} (e : f ≅ f₁ ⊞ f₂) : of f = of f₁ + of f₂ := by
  have h : mk C (Finsupp.single f 1 - (Finsupp.single f₁ 1 + Finsupp.single f₂ 1)) = 0 :=
    (mk_eq_zero_iff _).2 (Submodule.subset_span (Or.inl ⟨f, f₁, f₂, ⟨e⟩, rfl⟩))
  rw [map_sub, map_add, sub_eq_zero] at h
  exact h

/-- Relation (ii) in the module `K₀(C)`. -/
theorem of_shift (f : C) (s : ℤ) : of (f⟦s⟧) = (T s : ℤ[T;T⁻¹]) • of f := by
  have h : mk C (Finsupp.single (f⟦s⟧) 1 - Finsupp.single f (T s)) = 0 :=
    (mk_eq_zero_iff _).2 (Submodule.subset_span (Or.inr ⟨f, s, rfl⟩))
  rw [map_sub, sub_eq_zero] at h
  exact h.trans (mk_single f (T s))

/-- The classes `[f]` span the module `K₀(C)`. -/
theorem span_range_of :
    Submodule.span ℤ[T;T⁻¹] (Set.range (of : C → GradedSplitGrothendieckGroup C)) = ⊤ := by
  have key : ∀ y : C →₀ ℤ[T;T⁻¹], mk C y ∈
      Submodule.span ℤ[T;T⁻¹] (Set.range (of : C → GradedSplitGrothendieckGroup C)) := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | single f r =>
      rw [mk_single]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)
  refine top_unique fun x _ => ?_
  obtain ⟨y, rfl⟩ := mk_surjective x
  exact key y

/-- The classes `[f]` generate `K₀(C)` as an abelian group: `qˢ [f]` is the class `[f{s}]`. -/
theorem closure_range_of :
    AddSubgroup.closure (Set.range (of : C → GradedSplitGrothendieckGroup C)) = ⊤ := by
  have key : ∀ (p : ℤ[T;T⁻¹]) (f : C), p • of f ∈
      AddSubgroup.closure (Set.range (of : C → GradedSplitGrothendieckGroup C)) := by
    intro p f
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [add_smul]; exact add_mem hp hq
    | C_mul_T n a =>
      have h : (LaurentPolynomial.C a : ℤ[T;T⁻¹]) = a • (1 : ℤ[T;T⁻¹]) := by
        rw [zsmul_eq_mul, mul_one]; rfl
      rw [mul_smul, ← of_shift, h, smul_assoc, one_smul]
      exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self _)) a
  have key₂ : ∀ (p : ℤ[T;T⁻¹]),
      ∀ x ∈ AddSubgroup.closure (Set.range (of : C → GradedSplitGrothendieckGroup C)),
      p • x ∈ AddSubgroup.closure (Set.range (of : C → GradedSplitGrothendieckGroup C)) := by
    intro p x hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy => obtain ⟨f, rfl⟩ := hy; exact key p f
    | zero => rw [smul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
    | neg y _ hy => rw [smul_neg]; exact neg_mem hy
  have key' : ∀ x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range (of : C → GradedSplitGrothendieckGroup C)),
      x ∈ AddSubgroup.closure (Set.range (of : C → GradedSplitGrothendieckGroup C)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact AddSubgroup.subset_closure hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul p x _ hx => exact key₂ p x hx
  exact top_unique fun x _ => key' x (span_range_of (C := C) ▸ Submodule.mem_top)

/-- The linear map `K₀(C) → A` with `[f] ↦ φ f`, for a function `φ` from the objects to a
`ℤ[q, q⁻¹]`-module `A` that satisfies the two relations. -/
noncomputable def lift {A : Type*} [AddCommGroup A] [Module ℤ[T;T⁻¹] A] (φ : C → A)
    (h₁ : ∀ f f₁ f₂ : C, (f ≅ f₁ ⊞ f₂) → φ f = φ f₁ + φ f₂)
    (h₂ : ∀ (f : C) (s : ℤ), φ (f⟦s⟧) = (T s : ℤ[T;T⁻¹]) • φ f) :
    GradedSplitGrothendieckGroup C →ₗ[ℤ[T;T⁻¹]] A :=
  (relations C).liftQ (Finsupp.linearCombination ℤ[T;T⁻¹] φ) <| Submodule.span_le.2 <| by
    rintro x (⟨f, f₁, f₂, ⟨e⟩, rfl⟩ | ⟨f, s, rfl⟩)
    · simp [h₁ f f₁ f₂ e]
    · simp [h₂ f s]

/-- The value of the induced linear map on a class. -/
theorem lift_of {A : Type*} [AddCommGroup A] [Module ℤ[T;T⁻¹] A] (φ : C → A)
    (h₁ : ∀ f f₁ f₂ : C, (f ≅ f₁ ⊞ f₂) → φ f = φ f₁ + φ f₂)
    (h₂ : ∀ (f : C) (s : ℤ), φ (f⟦s⟧) = (T s : ℤ[T;T⁻¹]) • φ f) (f : C) :
    lift φ h₁ h₂ (of f) = φ f :=
  ((relations C).liftQ_apply _ _).trans (by simp)

/-- Two linear maps out of `K₀(C)` that agree on the classes of the objects are equal. -/
theorem linearMap_ext {A : Type*} [AddCommGroup A] [Module ℤ[T;T⁻¹] A]
    {L L' : GradedSplitGrothendieckGroup C →ₗ[ℤ[T;T⁻¹]] A} (h : ∀ f : C, L (of f) = L' (of f)) :
    L = L' :=
  LinearMap.ext_on_range span_range_of h

/-- An induction principle for `K₀(C)`: a property that holds for `0` and for the classes of the
objects and is preserved by sums and by multiplication by Laurent polynomials holds for every
element. -/
theorem induction_on {motive : GradedSplitGrothendieckGroup C → Prop}
    (x : GradedSplitGrothendieckGroup C) (zero : motive 0) (of : ∀ f : C, motive (of f))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (r : ℤ[T;T⁻¹]) (x), motive x → motive (r • x)) : motive x := by
  have hx : x ∈ Submodule.span ℤ[T;T⁻¹]
      (Set.range (GradedSplitGrothendieckGroup.of : C → GradedSplitGrothendieckGroup C)) :=
    span_range_of (C := C) ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨f, rfl⟩ := hy; exact of f
  | zero => exact zero
  | add y z _ _ hy hz => exact add y z hy hz
  | smul r y _ hy => exact smul r y hy

/-- Isomorphic objects have the same class in `K₀(C)`. -/
theorem of_eq_of_iso {f g : C} (e : f ≅ g) : (of f : GradedSplitGrothendieckGroup C) = of g := by
  have h : (of f : GradedSplitGrothendieckGroup C) + of f = of g + of f :=
    (of_eq_add_of_iso (Iso.refl (f ⊞ f))).symm.trans
      (of_eq_add_of_iso (biprod.mapIso e (Iso.refl f)))
  exact add_right_cancel h

end CategoryTheory.GradedSplitGrothendieckGroup
