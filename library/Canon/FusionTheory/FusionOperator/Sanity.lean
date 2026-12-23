import Canon.FusionTheory.FusionOperator
import Canon.Lemmas.FusionTheory.Examples

/-!
# Tests for splitting and fusion operators

The fusion operator `η†` takes the value `⟨η|ξ⟩` on a vector `ξ`, so that fusing after
splitting is `η† ξ = ⟨η|ξ⟩ id_c`. On an orthonormal basis of the splitting space this gives
`eᵢ† eⱼ = δᵢⱼ` and the resolution of the identity `∑ᵢ eᵢ eᵢ† = id`. The map `ψ ↦ ψ†` is
conjugate linear and a bijection onto the linear maps from the splitting space to `ℂ`; it is
Mathlib's map `innerₛₗ`. Values are computed for a pair of vortices of the Ising theory.
-/

namespace FusionTheory.FusionOperatorSanity

open Module
open scoped InnerProductSpace ComplexConjugate

section General

variable {M : Type*} [Fintype M] [DecidableEq M] (T : FusionTheory M) {a b c : M}

/-- The splitting operator of `ψ` sends the state `z` of the particle `c` to `z • ψ`. -/
theorem splittingOperator_apply (ψ : T.SplittingSpace a b c) (z : ℂ) :
    T.splittingOperator ψ z = z • ψ :=
  rfl

/-- The vector is the value of its splitting operator at `1`. -/
theorem splittingOperator_one (ψ : T.SplittingSpace a b c) : T.splittingOperator ψ 1 = ψ :=
  one_smul ℂ ψ

/-- Distinct vectors have distinct splitting operators. -/
theorem splittingOperator_injective :
    Function.Injective (T.splittingOperator (a := a) (b := b) (c := c)) := fun ψ φ h => by
  rw [← splittingOperator_one T ψ, h, splittingOperator_one]

/-- Dirac notation: the fusion operator `η† = ⟨η|` takes the value `⟨η|ξ⟩` on `ξ`. -/
theorem fusionOperator_apply (η ξ : T.SplittingSpace a b c) :
    T.fusionOperator η ξ = ⟪η, ξ⟫_ℂ := by
  have h := LinearMap.adjoint_inner_right (T.splittingOperator η) (1 : ℂ) ξ
  rw [splittingOperator_one] at h
  rw [← h]
  simp [fusionOperator]

/-- The inner product agrees with the composition of operators: splitting `c` into `a b` by
`ξ` and fusing back by `η†` is `η† ξ = ⟨η|ξ⟩ id_c`. -/
theorem fusionOperator_comp_splittingOperator (η ξ : T.SplittingSpace a b c) :
    T.fusionOperator η ∘ₗ T.splittingOperator ξ = ⟪η, ξ⟫_ℂ • LinearMap.id := by
  ext
  simp [fusionOperator_apply, splittingOperator_apply]

/-- On an orthonormal basis of the splitting space, `eᵢ† eⱼ = δᵢⱼ`. -/
theorem fusionOperator_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ (T.SplittingSpace a b c)) (i j : ι) :
    T.fusionOperator (e i) (e j) = if i = j then 1 else 0 := by
  rw [fusionOperator_apply]
  exact orthonormal_iff_ite.1 e.orthonormal i j

/-- In coordinates for an orthonormal basis, `ψ† φ = ∑ᵢ conj ψᵢ * φᵢ`. -/
theorem fusionOperator_repr {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ (T.SplittingSpace a b c)) (ψ φ : T.SplittingSpace a b c) :
    T.fusionOperator ψ φ = ∑ i, conj (e.repr ψ i) * e.repr φ i := by
  rw [fusionOperator_apply, ← e.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e.repr_apply_apply, e.repr_apply_apply, inner_conj_symm]

/-- The resolution of the identity of the states of the pair `a b` of total charge `c`: for an
orthonormal basis, `∑ᵢ eᵢ eᵢ† = id`. -/
theorem sum_splittingOperator_comp_fusionOperator {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ (T.SplittingSpace a b c)) :
    ∑ i, T.splittingOperator (e i) ∘ₗ T.fusionOperator (e i) = LinearMap.id := by
  ext φ
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, fusionOperator_apply,
    splittingOperator_apply, LinearMap.id_apply]
  exact e.sum_repr' φ

/-- Taking the fusion operator is conjugate linear: `(z ψ)† = conj z • ψ†`. -/
theorem fusionOperator_smul (z : ℂ) (ψ : T.SplittingSpace a b c) :
    T.fusionOperator (z • ψ) = conj z • T.fusionOperator ψ := by
  ext φ
  simp [fusionOperator_apply, inner_smul_left]

/-- Taking the fusion operator is additive. -/
theorem fusionOperator_add (ψ φ : T.SplittingSpace a b c) :
    T.fusionOperator (ψ + φ) = T.fusionOperator ψ + T.fusionOperator φ := by
  ext χ
  simp [fusionOperator_apply, inner_add_left]

/-- `ψ† ψ` is the square of the norm of `ψ`. -/
theorem fusionOperator_self (ψ : T.SplittingSpace a b c) :
    T.fusionOperator ψ ψ = (‖ψ‖ : ℂ) ^ 2 := by
  rw [fusionOperator_apply, inner_self_eq_norm_sq_to_K]
  rfl

/-- Distinct vectors have distinct fusion operators. -/
theorem fusionOperator_injective :
    Function.Injective (T.fusionOperator (a := a) (b := b) (c := c)) := fun ψ φ h => by
  refine ext_inner_right ℂ fun χ => ?_
  rw [← fusionOperator_apply, ← fusionOperator_apply, h]

/-- Every vector of the fusion space, that is every linear map from the splitting space to
`ℂ`, is a fusion operator. -/
theorem fusionOperator_surjective :
    Function.Surjective (T.fusionOperator (a := a) (b := b) (c := c)) := fun f => by
  let e := stdOrthonormalBasis ℂ (T.SplittingSpace a b c)
  refine ⟨∑ i, conj (f (e i)) • e i, ?_⟩
  refine e.toBasis.ext fun j => ?_
  simp only [OrthonormalBasis.coe_toBasis]
  rw [fusionOperator_apply, sum_inner]
  simp [inner_smul_left, orthonormal_iff_ite.1 e.orthonormal]

/-- The adjoint of the fusion operator `ψ†` is the splitting operator of `ψ` again. -/
theorem adjoint_fusionOperator (ψ : T.SplittingSpace a b c) :
    LinearMap.adjoint (T.fusionOperator ψ) = T.splittingOperator ψ :=
  LinearMap.adjoint_adjoint _

/-- Link with Mathlib: the fusion operator of `ψ` is the linear map `innerₛₗ ℂ ψ`. -/
theorem fusionOperator_eq_innerₛₗ (ψ : T.SplittingSpace a b c) :
    T.fusionOperator ψ = innerₛₗ ℂ ψ :=
  LinearMap.ext fun φ => fusionOperator_apply T ψ φ

/-- Link with Mathlib: the fusion operator of `ψ` is the linear map under the continuous
linear map `InnerProductSpace.toDualMap ℂ _ ψ`. -/
theorem fusionOperator_eq_toDualMap (ψ : T.SplittingSpace a b c) :
    T.fusionOperator ψ = (InnerProductSpace.toDualMap ℂ _ ψ : T.SplittingSpace a b c →ₗ[ℂ] ℂ) :=
  LinearMap.ext fun φ => fusionOperator_apply T ψ φ

/-- What fails: taking the fusion operator is not complex linear, `(i ψ)† ≠ i ψ†` for every
vector `ψ` other than zero. -/
theorem fusionOperator_I_smul_ne {ψ : T.SplittingSpace a b c} (hψ : ψ ≠ 0) :
    T.fusionOperator (Complex.I • ψ) ≠ Complex.I • T.fusionOperator ψ := fun h => by
  have h' := congrArg (fun f => f ψ) h
  simp only [fusionOperator_smul, LinearMap.smul_apply, fusionOperator_self, Complex.conj_I,
    smul_eq_mul] at h'
  have hn : (‖ψ‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast norm_ne_zero_iff.2 hψ)
  have h2 : (2 * Complex.I : ℂ) * (‖ψ‖ : ℂ) ^ 2 = 0 := by linear_combination -h'
  rcases mul_eq_zero.1 h2 with h3 | h3
  · simp at h3
  · exact hn h3

end General

/-- Example: a pair of vortices `σ` of the Ising theory of total charge the vacuum. The
splitting space has a vector `e` with `e† e = 1`; the fusion operator of `(3 + 4i) e` takes the
value `3 - 4i` on `e`, and every linear map from the splitting space to `ℂ` is a multiple of
`e†`. -/
theorem exists_fusionOperator_ising :
    ∃ e : ising.SplittingSpace Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.one,
      ising.fusionOperator e e = 1 ∧
      ising.fusionOperator ((3 + 4 * Complex.I) • e) e = 3 - 4 * Complex.I ∧
      ∀ f : ising.SplittingSpace Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.one →ₗ[ℂ] ℂ,
        f = f e • ising.fusionOperator e := by
  let B : OrthonormalBasis (ising.V Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.one) ℂ
      (ising.SplittingSpace Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.one) :=
    EuclideanSpace.basisFun _ ℂ
  let i : ising.V Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.one :=
    (⟨by decide⟩ : PLift (Anyon.Ising.fusion Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.one))
  have hi : ∀ j : ising.V Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.one, j = i := fun j =>
    Subsingleton.elim (α := PLift (Anyon.Ising.fusion Anyon.Ising.σ Anyon.Ising.σ
      Anyon.Ising.one)) j i
  have h1 : ising.fusionOperator (B i) (B i) = 1 := by
    rw [fusionOperator_orthonormalBasis, if_pos rfl]
  refine ⟨B i, h1, ?_, fun f => B.toBasis.ext fun j => ?_⟩
  · rw [fusionOperator_smul, LinearMap.smul_apply, h1, smul_eq_mul, mul_one, map_add, map_mul,
      Complex.conj_I]
    have h3 : conj (3 : ℂ) = 3 := Complex.conj_ofReal 3
    have h4 : conj (4 : ℂ) = 4 := Complex.conj_ofReal 4
    rw [h3, h4]
    ring
  · rw [OrthonormalBasis.coe_toBasis, hi j, LinearMap.smul_apply, h1, smul_eq_mul, mul_one]

/-- A vortex of the Ising theory does not split into two vortices, so the only fusion operator
from two vortices to a vortex is zero. -/
theorem fusionOperator_ising_σ_σ_σ
    (ψ : ising.SplittingSpace Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.σ) :
    ising.fusionOperator ψ = 0 := by
  have : IsEmpty (ising.V Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.σ) :=
    ⟨fun x => absurd (PLift.down (α := Anyon.Ising.fusion Anyon.Ising.σ Anyon.Ising.σ
      Anyon.Ising.σ) x) (by decide)⟩
  let B : OrthonormalBasis (ising.V Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.σ) ℂ
      (ising.SplittingSpace Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.σ) :=
    EuclideanSpace.basisFun _ ℂ
  exact B.toBasis.ext fun j => isEmptyElim j

end FusionTheory.FusionOperatorSanity
