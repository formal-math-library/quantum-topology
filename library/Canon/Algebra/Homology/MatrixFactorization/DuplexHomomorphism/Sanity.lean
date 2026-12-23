/-
Tests for homomorphisms of duplexes.
-/
import Canon.Algebra.Homology.MatrixFactorization.DuplexHomomorphism
import Canon.Algebra.Homology.MatrixFactorization.KoszulFactorization
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Tests for `Duplex.IsHomomorphism`

The first part links the notion with the morphisms of the category of duplexes of the library:
a pair of module homomorphisms is a homomorphism of duplexes exactly when it is the pair of
components of a morphism.

The second part gives the category and its linear structure: identities, composites, zero, sums
and scalar multiples of homomorphisms are homomorphisms; the kernels and the images of the two
components are carried into each other by the structure maps, so that they form duplexes; and
the inverse of a bijective homomorphism is a homomorphism.

The third part gives examples: multiplication by a scalar on any duplex, in particular
multiplication by `x` on the Koszul duplex `{x, y}` over `ℚ[x, y]`; the pair of structure maps
of a duplex, a homomorphism to the shifted duplex; and pairs that satisfy only one of the two
commutation conditions, or neither.
-/

namespace Duplex

universe v u

open CategoryTheory

section General

variable {R : Type u} [CommRing R] {w : R} {M N P : Duplex.{v} R w}

/-! ### Link with the category of duplexes -/

/-- A pair of module homomorphisms is a homomorphism of duplexes exactly when it is the pair of
components of a morphism of the category of duplexes. -/
theorem isHomomorphism_iff_exists_hom {f₀ : M.X₀ →ₗ[R] N.X₀} {f₁ : M.X₁ →ₗ[R] N.X₁} :
    IsHomomorphism M N f₀ f₁ ↔ ∃ f : M ⟶ N, f.f₀ = f₀ ∧ f.f₁ = f₁ :=
  ⟨fun h => ⟨⟨f₀, f₁, h.1, h.2⟩, rfl, rfl⟩, by
    rintro ⟨f, rfl, rfl⟩
    exact ⟨f.comm₀, f.comm₁⟩⟩

/-! ### The category of duplexes and its linear structure -/

/-- The pair of identity maps is a homomorphism from a duplex to itself. -/
theorem isHomomorphism_id (M : Duplex.{v} R w) :
    IsHomomorphism M M LinearMap.id LinearMap.id :=
  ⟨rfl, rfl⟩

/-- The composite of two homomorphisms of duplexes, formed componentwise, is a homomorphism. -/
theorem IsHomomorphism.comp {f₀ : M.X₀ →ₗ[R] N.X₀} {f₁ : M.X₁ →ₗ[R] N.X₁}
    {g₀ : N.X₀ →ₗ[R] P.X₀} {g₁ : N.X₁ →ₗ[R] P.X₁} (hg : IsHomomorphism N P g₀ g₁)
    (hf : IsHomomorphism M N f₀ f₁) : IsHomomorphism M P (g₀ ∘ₗ f₀) (g₁ ∘ₗ f₁) := by
  constructor
  · rw [LinearMap.comp_assoc, hf.1, ← LinearMap.comp_assoc, hg.1, LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, hf.2, ← LinearMap.comp_assoc, hg.2, LinearMap.comp_assoc]

/-- The pair of zero maps is a homomorphism between any two duplexes. -/
theorem isHomomorphism_zero (M N : Duplex.{v} R w) : IsHomomorphism M N 0 0 :=
  ⟨by rw [LinearMap.zero_comp, LinearMap.comp_zero],
    by rw [LinearMap.zero_comp, LinearMap.comp_zero]⟩

/-- The sum of two homomorphisms of duplexes is a homomorphism. -/
theorem IsHomomorphism.add {f₀ g₀ : M.X₀ →ₗ[R] N.X₀} {f₁ g₁ : M.X₁ →ₗ[R] N.X₁}
    (hf : IsHomomorphism M N f₀ f₁) (hg : IsHomomorphism M N g₀ g₁) :
    IsHomomorphism M N (f₀ + g₀) (f₁ + g₁) :=
  ⟨by rw [LinearMap.add_comp, LinearMap.comp_add, hf.1, hg.1],
    by rw [LinearMap.add_comp, LinearMap.comp_add, hf.2, hg.2]⟩

/-- A scalar multiple of a homomorphism of duplexes is a homomorphism. -/
theorem IsHomomorphism.smul {f₀ : M.X₀ →ₗ[R] N.X₀} {f₁ : M.X₁ →ₗ[R] N.X₁}
    (hf : IsHomomorphism M N f₀ f₁) (r : R) : IsHomomorphism M N (r • f₀) (r • f₁) :=
  ⟨by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf.1],
    by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf.2]⟩

/-- The kernels of the two components of a homomorphism form a duplex inside `M`: each structure
map of `M` carries the kernel of one component into the kernel of the other. -/
theorem IsHomomorphism.map_ker {f₀ : M.X₀ →ₗ[R] N.X₀} {f₁ : M.X₁ →ₗ[R] N.X₁}
    (hf : IsHomomorphism M N f₀ f₁) :
    (∀ x ∈ LinearMap.ker f₀, M.d₀ x ∈ LinearMap.ker f₁) ∧
      ∀ x ∈ LinearMap.ker f₁, M.d₁ x ∈ LinearMap.ker f₀ := by
  constructor
  · intro x hx
    have h := LinearMap.congr_fun hf.1 x
    simp only [LinearMap.comp_apply] at h
    rw [LinearMap.mem_ker, h, LinearMap.mem_ker.1 hx, map_zero]
  · intro x hx
    have h := LinearMap.congr_fun hf.2 x
    simp only [LinearMap.comp_apply] at h
    rw [LinearMap.mem_ker, h, LinearMap.mem_ker.1 hx, map_zero]

/-- The images of the two components of a homomorphism form a duplex inside `N`: each structure
map of `N` carries the image of one component into the image of the other. -/
theorem IsHomomorphism.map_range {f₀ : M.X₀ →ₗ[R] N.X₀} {f₁ : M.X₁ →ₗ[R] N.X₁}
    (hf : IsHomomorphism M N f₀ f₁) :
    (∀ y ∈ LinearMap.range f₀, N.d₀ y ∈ LinearMap.range f₁) ∧
      ∀ y ∈ LinearMap.range f₁, N.d₁ y ∈ LinearMap.range f₀ := by
  constructor
  · rintro _ ⟨x, rfl⟩
    have h := LinearMap.congr_fun hf.1 x
    simp only [LinearMap.comp_apply] at h
    exact ⟨M.d₀ x, h⟩
  · rintro _ ⟨x, rfl⟩
    have h := LinearMap.congr_fun hf.2 x
    simp only [LinearMap.comp_apply] at h
    exact ⟨M.d₁ x, h⟩

/-- The inverse of a homomorphism of duplexes with bijective components is a homomorphism. -/
theorem IsHomomorphism.symm {e₀ : M.X₀ ≃ₗ[R] N.X₀} {e₁ : M.X₁ ≃ₗ[R] N.X₁}
    (h : IsHomomorphism M N e₀.toLinearMap e₁.toLinearMap) :
    IsHomomorphism N M e₀.symm.toLinearMap e₁.symm.toLinearMap := by
  constructor
  · ext y
    have h1 := LinearMap.congr_fun h.1 (e₀.symm y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1 ⊢
    rw [← h1, LinearEquiv.symm_apply_apply]
  · ext y
    have h1 := LinearMap.congr_fun h.2 (e₁.symm y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1 ⊢
    rw [← h1, LinearEquiv.symm_apply_apply]

/-! ### Examples -/

/-- Multiplication by a scalar, on both modules, is a homomorphism from a duplex to itself. -/
theorem isHomomorphism_smul_id (M : Duplex.{v} R w) (r : R) :
    IsHomomorphism M M (r • LinearMap.id) (r • LinearMap.id) :=
  (isHomomorphism_id M).smul r

/-- The pair of structure maps of a duplex is a homomorphism from the duplex to its shift, the
duplex with the two modules and the two structure maps exchanged. -/
theorem isHomomorphism_d (M : Duplex.{v} R w) :
    IsHomomorphism M (shift.obj M) M.d₀ M.d₁ :=
  ⟨rfl, rfl⟩

end General

open MvPolynomial in
/-- Multiplication by `x` is a homomorphism from the Koszul duplex `{x, y}` over `ℚ[x, y]` to
itself. -/
theorem isHomomorphism_rankOne_mulLeft_X :
    IsHomomorphism (rankOne (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) rfl) (rankOne (X 0) (X 1) rfl)
      (LinearMap.mulLeft (MvPolynomial (Fin 2) ℚ) (X 0 : MvPolynomial (Fin 2) ℚ))
      (LinearMap.mulLeft (MvPolynomial (Fin 2) ℚ) (X 0 : MvPolynomial (Fin 2) ℚ)) := by
  constructor
  · refine LinearMap.ext fun (p : MvPolynomial (Fin 2) ℚ) => ?_
    change (X 0 : MvPolynomial (Fin 2) ℚ) * (X 0 * p) = X 0 * (X 0 * p)
    rfl
  · refine LinearMap.ext fun (p : MvPolynomial (Fin 2) ℚ) => ?_
    change (X 0 : MvPolynomial (Fin 2) ℚ) * (X 1 * p) = X 1 * (X 0 * p)
    ring

/-! ### Pairs that are not homomorphisms -/

/-- On the duplex `ℤ --0--> ℤ --1--> ℤ`, the pair of the identity and the zero map satisfies the
first commutation condition but is not a homomorphism. -/
theorem not_isHomomorphism_rankOne_zero_one :
    ¬ IsHomomorphism (rankOne (0 : ℤ) 1 rfl) (rankOne (0 : ℤ) 1 rfl) LinearMap.id 0 := by
  rintro ⟨-, h⟩
  have h1 := LinearMap.congr_fun h (1 : ℤ)
  have h2 : (1 : ℤ) * 1 = 1 * 0 := h1
  omega

/-- On the duplex `ℤ --1--> ℤ --0--> ℤ`, the pair of the identity and the zero map satisfies the
second commutation condition but is not a homomorphism. -/
theorem not_isHomomorphism_rankOne_one_zero :
    ¬ IsHomomorphism (rankOne (1 : ℤ) 0 rfl) (rankOne (1 : ℤ) 0 rfl) LinearMap.id 0 := by
  rintro ⟨h, -⟩
  have h1 := LinearMap.congr_fun h (1 : ℤ)
  have h2 : (0 : ℤ) = 1 * 1 := h1
  omega

/-- On the duplex `ℤ --2--> ℤ --3--> ℤ`, the identity on the first module and multiplication by
`5` on the second satisfy neither commutation condition. -/
theorem not_isHomomorphism_rankOne_two_three :
    ¬ (LinearMap.mulLeft ℤ (5 : ℤ) ∘ₗ (rankOne (2 : ℤ) 3 rfl).d₀ =
        (rankOne (2 : ℤ) 3 rfl).d₀ ∘ₗ LinearMap.id) ∧
      ¬ (LinearMap.id ∘ₗ (rankOne (2 : ℤ) 3 rfl).d₁ =
        (rankOne (2 : ℤ) 3 rfl).d₁ ∘ₗ LinearMap.mulLeft ℤ (5 : ℤ)) ∧
      ¬ IsHomomorphism (rankOne (2 : ℤ) 3 rfl) (rankOne (2 : ℤ) 3 rfl) LinearMap.id
        (LinearMap.mulLeft ℤ (5 : ℤ)) := by
  have key1 : ¬ (LinearMap.mulLeft ℤ (5 : ℤ) ∘ₗ (rankOne (2 : ℤ) 3 rfl).d₀ =
      (rankOne (2 : ℤ) 3 rfl).d₀ ∘ₗ LinearMap.id) := fun h => by
    have h1 := LinearMap.congr_fun h (1 : ℤ)
    have h2 : (5 : ℤ) * (2 * 1) = 2 * 1 := h1
    omega
  refine ⟨key1, fun h => ?_, fun h => key1 h.1⟩
  have h1 := LinearMap.congr_fun h (1 : ℤ)
  have h2 : (3 : ℤ) * 1 = 3 * (5 * 1) := h1
  omega

end Duplex
