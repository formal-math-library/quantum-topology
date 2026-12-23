/-
Tests for module homomorphisms.
-/
import Canon.Algebra.Module.Elementary.LinearMap
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for `Module.IsHomomorphism`

* The definition agrees with Mathlib's `IsLinearMap`, and the homomorphisms are the underlying
  functions of the bundled linear maps `M →ₗ[R] M'`.
* Examples: multiplication by a fixed scalar (here the commutativity of `R` is used), the first
  projection of a product, complex conjugation as a map of real vector spaces.
* Non-examples: the translation `x ↦ x + 1` of the integers; complex conjugation as a map of
  complex vector spaces, which respects addition but not the scalars; the function on the real
  plane that is `x` on the axis `y = 0` and `0` elsewhere, which commutes with the scalars but does
  not respect addition.
* Properties: a homomorphism maps `0` to `0`, opposites to opposites and linear combinations to
  linear combinations; homomorphisms are closed under composition and under pointwise sums.
-/

namespace Module

open ComplexConjugate

variable {R M M' M'' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [AddCommGroup M''] [Module R M'']

/-- The definition agrees with Mathlib's `IsLinearMap`. -/
theorem isHomomorphism_iff_isLinearMap (ρ : M → M') :
    IsHomomorphism R ρ ↔ IsLinearMap R ρ :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.map_add, h.map_smul⟩⟩

/-- The homomorphisms are the underlying functions of the bundled linear maps. -/
theorem isHomomorphism_iff_exists_linearMap (ρ : M → M') :
    IsHomomorphism R ρ ↔ ∃ f : M →ₗ[R] M', ⇑f = ρ := by
  constructor
  · intro h
    exact ⟨((isHomomorphism_iff_isLinearMap ρ).1 h).mk' ρ, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f.map_add, f.map_smul⟩

/-- Example. Multiplication by a fixed scalar `c` is a homomorphism: `c • (d • α) = d • (c • α)`
because `R` is commutative. -/
theorem isHomomorphism_smul (c : R) : IsHomomorphism R fun α : M => c • α :=
  ⟨fun α β => smul_add c α β, fun d α => smul_comm c d α⟩

/-- Example. The first projection `M × M' → M` is a homomorphism. -/
theorem isHomomorphism_fst : IsHomomorphism R (Prod.fst : M × M' → M) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Example. Complex conjugation is a homomorphism of real vector spaces. -/
theorem isHomomorphism_real_conj : IsHomomorphism ℝ fun z : ℂ => conj z :=
  ⟨fun z w => map_add _ z w, fun c z => by
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]⟩

/-- Non-example. Complex conjugation is not a homomorphism of complex vector spaces: it respects
addition, but `conj (i • 1) = -i` is not `i • conj 1 = i`. -/
theorem not_isHomomorphism_complex_conj : ¬ IsHomomorphism ℂ fun z : ℂ => conj z := by
  rintro ⟨-, h⟩
  have h1 := h Complex.I 1
  simp only [smul_eq_mul, mul_one, Complex.conj_I, map_one] at h1
  have h2 := congrArg Complex.im h1
  simp at h2
  norm_num at h2

/-- Non-example. The translation `x ↦ x + 1` of the integers is not a homomorphism of
`ℤ`-modules: it does not map `0` to `0`. -/
theorem not_isHomomorphism_add_one : ¬ IsHomomorphism ℤ fun x : ℤ => x + 1 := by
  rintro ⟨h, -⟩
  have := h 0 0
  norm_num at this

/-- Non-example. The function on the real plane equal to `x` at the points `(x, 0)` and to `0`
elsewhere commutes with the scalars, but it is not a homomorphism: it does not respect the sum
`(1, 0) + (0, 1)`. -/
theorem not_isHomomorphism_axis :
    ¬ IsHomomorphism ℝ fun p : ℝ × ℝ => if p.2 = 0 then p.1 else 0 := by
  rintro ⟨h, -⟩
  have := h (1, 0) (0, 1)
  norm_num at this

/-- Property. A homomorphism maps `0` to `0`. -/
theorem IsHomomorphism.map_zero {ρ : M → M'} (h : IsHomomorphism R ρ) : ρ 0 = 0 := by
  have := h.2 0 0
  simpa using this

/-- Property. A homomorphism maps opposites to opposites. -/
theorem IsHomomorphism.map_neg {ρ : M → M'} (h : IsHomomorphism R ρ) (α : M) :
    ρ (-α) = -ρ α := by
  have := h.2 (-1) α
  simpa using this

/-- Property. A homomorphism maps linear combinations to linear combinations. -/
theorem IsHomomorphism.map_sum_smul {ρ : M → M'} (h : IsHomomorphism R ρ) {ι : Type*}
    (s : Finset ι) (c : ι → R) (α : ι → M) :
    ρ (∑ i ∈ s, c i • α i) = ∑ i ∈ s, c i • ρ (α i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.map_zero
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, h.1, h.2, ih]

/-- Property. The composite of two homomorphisms is a homomorphism. -/
theorem IsHomomorphism.comp {ρ : M → M'} {σ : M' → M''} (hσ : IsHomomorphism R σ)
    (hρ : IsHomomorphism R ρ) : IsHomomorphism R (σ ∘ ρ) :=
  ⟨fun α β => by simp only [Function.comp_apply, hρ.1, hσ.1],
    fun c α => by simp only [Function.comp_apply, hρ.2, hσ.2]⟩

/-- Property. The pointwise sum of two homomorphisms is a homomorphism. -/
theorem IsHomomorphism.add {ρ σ : M → M'} (hρ : IsHomomorphism R ρ) (hσ : IsHomomorphism R σ) :
    IsHomomorphism R fun α => ρ α + σ α :=
  ⟨fun α β => by simp only [hρ.1, hσ.1, add_add_add_comm],
    fun c α => by simp only [hρ.2, hσ.2, smul_add]⟩

end Module
