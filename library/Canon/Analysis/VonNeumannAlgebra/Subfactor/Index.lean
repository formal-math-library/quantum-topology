import Canon.Subfactor.Factor
import Canon.Lemmas.VonNeumann.TracialGNS
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The Jones index of an inclusion of factors of type II₁

For factors `N ≤ M` of type II₁ with trace `τ` of `M`, the Hilbert space `L²(M, τ)` is the
completion of `M` for the inner product `⟪x, y⟫ = τ (x⋆ y)`, a left module over `N`. Its
Murray–von Neumann dimension over `N` is obtained from an isometry `u` of `L²(M, τ)` into
`ℓ²(ℕ) ⊗ L²(N, τ)` that commutes with the action of `N`: the projection `p = u u⋆` commutes with
`N`, and the dimension is its value `∑ n, ⟪δₙ ⊗ 1, p (δₙ ⊗ 1)⟫` under the trace of the commutant
of `N`. The index `[M : N]` is this dimension; it is `1` for `N` in itself.

## Main definition

* `VonNeumannAlgebra.subfactorIndex N M`: the index `[M : N]`, with values in `ℝ≥0∞`.

## Helpers

* `VonNeumannAlgebra.IsTrace.tracialData`: a trace of `M` as data for the completion of `M`.
* `VonNeumannAlgebra.IsModuleEmbedding`: the isometries that commute with the action of `N`.
* `VonNeumannAlgebra.rangeTrace`: the trace of the projection onto the range of such an isometry.
-/

open scoped ENNReal InnerProductSpace

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- A trace `τ` of `M` as tracial data on the algebra `M`: the Hilbert space of this data is
`L²(M, τ)`, the completion of `M` for `⟪x, y⟫ = τ (star x * y)`, and its representation is left
multiplication. -/
noncomputable def IsTrace.tracialData (hτ : M.IsTrace τ) : TracialData H where
  alg := M.toStarSubalgebra
  tr :=
    { toFun := fun a => τ (a : H →L[ℂ] H)
      map_add' := fun a b => hτ.map_add a.2 b.2
      map_smul' := fun c a => hτ.map_smul c a.2 }
  tr_one := hτ.map_one
  tr_mul_comm := fun a b => hτ.mul_comm a.2 b.2
  tr_star := fun a => hτ.map_star a.2
  tr_nonneg := fun a => hτ.star_mul_self_nonneg a.2
  tr_bound := fun a b => by
    obtain ⟨Ξ, hΞ, -⟩ := hτ.exists_vecSum
    show (τ (star ((a : H →L[ℂ] H) * (b : H →L[ℂ] H)) * ((a : H →L[ℂ] H) * (b : H →L[ℂ] H)))).re
      ≤ ‖(a : H →L[ℂ] H)‖ ^ 2 * (τ (star (b : H →L[ℂ] H) * (b : H →L[ℂ] H))).re
    have hab : (a : H →L[ℂ] H) * (b : H →L[ℂ] H) ∈ M := mul_mem a.2 b.2
    have hb : (b : H →L[ℂ] H) ∈ M := b.2
    rw [hΞ _ (mul_mem (star_mem hab) hab), hΞ _ (mul_mem (star_mem hb) hb), vecSum_star_mul_self,
      vecSum_star_mul_self, Complex.ofReal_re, Complex.ofReal_re, ← mul_pow]
    have h : ampApply Ξ ((a : H →L[ℂ] H) * (b : H →L[ℂ] H)) =
        ampApply (ampApply Ξ (b : H →L[ℂ] H)) (a : H →L[ℂ] H) := by
      ext i; rfl
    rw [h]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_ampApply_le _ _) 2

/-- An isometry `u` of `L²(M, τ)` into `ℓ²(ℕ) ⊗ L²(N, τ)`, seen as the square-summable sequences
in `L²(N, τ)`, that commutes with left multiplication by the elements of `N`. -/
def IsModuleEmbedding (hτ : M.IsTrace τ) (hNM : N ≤ M)
    (u : hτ.tracialData.Space →ₗᵢ[ℂ] lp (fun _ : ℕ => (hτ.of_le hNM).tracialData.Space) 2) :
    Prop :=
  ∀ (a : H →L[ℂ] H) (ha : a ∈ N) (η : hτ.tracialData.Space) (n : ℕ),
    u (hτ.tracialData.rep ⟨a, hNM ha⟩ η) n = (hτ.of_le hNM).tracialData.rep ⟨a, ha⟩ (u η n)

/-- The value of the trace `Tr ⊗ τ` at the range projection `u * star u` of `u`: the sum over `n`
of the numbers `⟪δₙ ⊗ 1, u (star u (δₙ ⊗ 1))⟫ = ‖star u (δₙ ⊗ 1)‖ ^ 2`. -/
noncomputable def rangeTrace (hτ : M.IsTrace τ) (hNM : N ≤ M)
    (u : hτ.tracialData.Space →ₗᵢ[ℂ] lp (fun _ : ℕ => (hτ.of_le hNM).tracialData.Space) 2) :
    ℝ≥0∞ :=
  ∑' n, ‖ContinuousLinearMap.adjoint u.toContinuousLinearMap
    (lp.single 2 n (hτ.of_le hNM).tracialData.Ω)‖ₑ ^ 2

/-- The *Jones index* `[M : N]` of an inclusion `N ≤ M` of factors of type II₁ on the Hilbert
space `H`, an element of `[1, ∞]`: the Murray–von Neumann dimension over `N` of `L²(M, τ)`, the
completion of `M` for `⟪x, y⟫ = τ (star x * y)` with `τ` the trace of `M`, on which `N` acts by
left multiplication. The dimension is normalised so that `L²(N, τ)` has dimension `1`, and the
value `∞` occurs.

Convention: the dimension is `(Tr ⊗ τ) (u u⋆)` for an `N`-linear isometry `u` of `L²(M, τ)` into `ℓ²(ℕ) ⊗ L²(N, τ)`: an infimum over traces `τ` of `M` and `u`, all one number for factors; `∞` if no `u`. The same formula outside inclusions of type II₁ factors, so `∞` unless `N ≤ M` and `M` has a trace.

See more: standard textbooks -/
noncomputable def subfactorIndex (N M : VonNeumannAlgebra H) : ℝ≥0∞ :=
  ⨅ (τ : (H →L[ℂ] H) → ℂ) (hτ : M.IsTrace τ) (hNM : N ≤ M)
    (u : hτ.tracialData.Space →ₗᵢ[ℂ] lp (fun _ : ℕ => (hτ.of_le hNM).tracialData.Space) 2)
    (_ : IsModuleEmbedding hτ hNM u), rangeTrace hτ hNM u

end VonNeumannAlgebra
