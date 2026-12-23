import Canon.GradedModule.Shift
import Canon.Lemmas.GradedModule.Examples
import Mathlib.Algebra.MonoidAlgebra.Grading

/-!
# Tests for the grading shift

The shift `M⟦a⟧` has the same elements as `M`, with every degree raised by `a`; morphisms are
shifted to the same linear maps; the morphisms `M ⟶ N⟦a⟧` are the linear maps that lower the
degree by `a`, and for finitely generated `M` every linear map is in exactly one way a finite
sum of them. Examples: a module placed in degree `d` is shifted to the module placed in
degree `d + a`, and the variable of the Laurent polynomials, of degree `1`, has degree `2` in
the regular module shifted by `1`.
-/

namespace GradedModuleCatB.Shift.Sanity

universe u w

open CategoryTheory GradedModule

section General

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- The component of degree `n` of `M⟦a⟧` is the component of degree `n - a` of `M`. -/
theorem shift_deg_eq (M : GradedModuleCatB 𝒜) (a n : ℤ) : (M⟦a⟧).deg n = M.deg (n - a) :=
  rfl

/-- The shift raises the degree: the component of degree `d` of `M` is the component of
degree `d + a` of `M⟦a⟧`. -/
theorem shift_deg_add_eq (M : GradedModuleCatB 𝒜) (a d : ℤ) : (M⟦a⟧).deg (d + a) = M.deg d :=
  congrArg M.deg (add_sub_cancel_right d a)

/-- A morphism is shifted to the same linear map. -/
theorem shift_map_val_apply {M N : GradedModuleCatB 𝒜} (f : M ⟶ N) (a : ℤ) (x : M) :
    ((CategoryTheory.shiftFunctor (GradedModuleCatB 𝒜) a).map f).1 x = f.1 x :=
  rfl

/-- The morphisms from `M` to `N⟦a⟧` are the linear maps from `M` to `N` that send the
component of degree `n` into the component of degree `n - a`. -/
theorem existsUnique_hom_shift_of_linearMap {M N : GradedModuleCatB 𝒜} (a : ℤ) (g : M →ₗ[A] N)
    (hg : ∀ (n : ℤ) (x : M), x ∈ M.deg n → g x ∈ N.deg (n - a)) :
    ∃! f : M ⟶ N⟦a⟧, ∀ x : M, f.1 x = g x :=
  ⟨ofLinearMap (N := N⟦a⟧) g hg, fun _ => rfl, fun _ hf => hom_ext_apply hf⟩

/-- A morphism from `M` to `N⟦a⟧` lowers the degree by `a`. -/
theorem hom_shift_mem_deg {M N : GradedModuleCatB 𝒜} (a : ℤ) (f : M ⟶ N⟦a⟧) {n : ℤ} {x : M}
    (hx : x ∈ M.deg n) : f.1 x ∈ N.deg (n - a) :=
  hom_mem_deg f hx

/-- The isomorphism `M⟦a + b⟧ ≅ (M⟦a⟧)⟦b⟧` of the shift is the identity on elements. -/
theorem shiftFunctorAdd_hom_app_val_apply (M : GradedModuleCatB 𝒜) (a b : ℤ) (x : M) :
    ((shiftFunctorAdd (GradedModuleCatB 𝒜) a b).hom.app M).1 x = x :=
  rfl

/-- The isomorphism `M⟦0⟧ ≅ M` of the shift is the identity on elements. -/
theorem shiftFunctorZero_hom_app_val_apply (M : GradedModuleCatB 𝒜) (x : M) :
    ((shiftFunctorZero (GradedModuleCatB 𝒜) ℤ).hom.app M).1 x = x :=
  rfl

/-- The morphisms into the shifts exhaust the linear maps: every linear map out of a finitely
generated graded module `M` to `N` is a finite sum of morphisms `M ⟶ N⟦a⟧`. -/
theorem exists_hom_shift_sum_eq (M N : GradedModuleCatB 𝒜) [Module.Finite A M]
    (f : M →ₗ[A] N) :
    ∃ (s : Finset ℤ) (g : ∀ a : ℤ, M ⟶ N⟦a⟧), ∀ x : M, f x = ∑ a ∈ s, ((g a).1 x : N) := by
  obtain ⟨s, g, hg, hf⟩ := exists_linearMap_sum_eq M N f
  refine ⟨s, fun a => ofLinearMap (N := N⟦a⟧) (g a) (hg a), fun x => ?_⟩
  rw [hf, LinearMap.sum_apply]
  rfl

/-- The morphisms into different shifts are independent: if a finite sum of morphisms
`M ⟶ N⟦a⟧` is the zero map, each of them is zero. -/
theorem hom_shift_eq_zero_of_sum_eq_zero (M N : GradedModuleCatB 𝒜) (s : Finset ℤ)
    (g : ∀ a : ℤ, M ⟶ N⟦a⟧) (h : ∀ x : M, ∑ a ∈ s, ((g a).1 x : N) = 0) {a : ℤ}
    (ha : a ∈ s) : g a = 0 := by
  have h0 : ∑ b ∈ s, (show M →ₗ[A] N from (g b).1) = 0 :=
    LinearMap.ext fun x => (LinearMap.sum_apply _ _ _).trans (h x)
  have h1 := eq_zero_of_sum_linearMap_eq_zero M N s (fun b => (g b).1)
    (fun b n x hx => hom_mem_deg (g b) hx) h0 ha
  exact hom_ext h1

/-- A shift of a graded module is finitely generated projective exactly when the module
is. -/
theorem isFGProjective_shift_iff_self (M : GradedModuleCatB 𝒜) (a : ℤ) :
    isFGProjective 𝒜 (M⟦a⟧) ↔ isFGProjective 𝒜 M :=
  Iff.rfl

end General

section Concentrated

variable {K : Type u} [Ring K] (V : Type u) [AddCommGroup V] [Module K V]

/-- A module placed in degree `d` and shifted by `a` has the same components as the module
placed in degree `d + a`. -/
theorem shift_concentrated_deg (d a n : ℤ) :
    ((concentrated (K := K) V d)⟦a⟧).deg n = (concentrated (K := K) V (d + a)).deg n := by
  rw [shift_deg_eq]
  ext x
  by_cases h : n = d + a
  · subst h
    have h' : d + a - a = d := add_sub_cancel_right d a
    rw [h']
    exact iff_of_true (mem_concentrated_deg_self d x) (mem_concentrated_deg_self (d + a) x)
  · have h' : n - a ≠ d := fun hd => h (by omega)
    have h1 := mem_concentrated_deg_of_ne (K := K) (V := V) (x := x) h
    have h2 := mem_concentrated_deg_of_ne (K := K) (V := V) (x := x) h'
    exact ⟨fun hx => h1.2 (h2.1 hx), fun hx => h2.2 (h1.1 hx)⟩

/-- A module placed in degree `d`, shifted by `a`, is the module placed in degree `d + a`,
up to isomorphism. -/
theorem nonempty_shift_concentrated_iso (d a : ℤ) :
    Nonempty ((concentrated (K := K) V d)⟦a⟧ ≅ concentrated V (d + a)) :=
  ⟨isoOfLinearEquiv (M := (concentrated (K := K) V d)⟦a⟧) (N := concentrated V (d + a))
    (LinearEquiv.refl K V) fun n _ => by rw [shift_concentrated_deg]; exact Iff.rfl⟩

/-- Every morphism from a module placed in one degree to its shift by `a ≠ 0` is zero. -/
theorem hom_concentrated_shift_eq_zero {a : ℤ} (ha : a ≠ 0) (d : ℤ)
    (f : concentrated (K := K) V d ⟶ (concentrated (K := K) V d)⟦a⟧) : f = 0 := by
  refine hom_ext_apply fun x => ?_
  have h1 : f.1 x ∈ (concentrated (K := K) V d).deg (d - a) :=
    hom_mem_deg f (mem_concentrated_deg_self d x)
  exact (mem_concentrated_deg_of_ne (K := K) (V := V) (d := d) (n := d - a) (by omega)).1 h1

/-- The rational numbers placed in degree `0` are not isomorphic to their shift by `1`. -/
theorem not_nonempty_shift_iso_self :
    ¬ Nonempty ((concentrated (K := ℚ) ℚ 0)⟦(1 : ℤ)⟧ ≅ concentrated (K := ℚ) ℚ 0) := by
  rintro ⟨i⟩
  have h1 : (1 : ℚ) ∈ ((concentrated (K := ℚ) ℚ 0)⟦(1 : ℤ)⟧).deg 1 := by
    rw [shift_concentrated_deg]
    exact mem_concentrated_deg_self (0 + 1) (1 : ℚ)
  have h2 := (mem_concentrated_deg_of_ne (K := ℚ) (V := ℚ) (d := 0) (n := 1) one_ne_zero).1
    ((linearEquivOfIso_mem_deg i 1 (1 : ℚ)).1 h1)
  exact one_ne_zero (α := ℚ) ((linearEquivOfIso i).map_eq_zero_iff.1 h2)

end Concentrated

section Laurent

open AddMonoidAlgebra

/-- Over the Laurent polynomials with integer coefficients, graded by the exponent, the
variable has degree `2`, and no other degree, in the regular module shifted by `1`. -/
theorem single_mem_shift_regular_deg_iff (n : ℤ) :
    (single (1 : ℤ) (1 : ℤ) : AddMonoidAlgebra ℤ ℤ) ∈
      ((regular (grade ℤ : ℤ → Submodule ℤ (AddMonoidAlgebra ℤ ℤ)))⟦(1 : ℤ)⟧).deg n ↔ n = 2 := by
  change (single (1 : ℤ) (1 : ℤ) : AddMonoidAlgebra ℤ ℤ) ∈ grade ℤ (n - 1) ↔ n = 2
  rw [mem_grade_iff, coeff_single, Finsupp.support_single _ one_ne_zero,
    Finset.singleton_subset_singleton]
  omega

end Laurent

end GradedModuleCatB.Shift.Sanity
