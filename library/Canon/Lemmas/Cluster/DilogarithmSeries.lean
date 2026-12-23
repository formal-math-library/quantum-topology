/-
The quantum mutation as the conjugation by the power series of the quantum dilogarithm.
-/
import Canon.Lemmas.QuantumTorus.LaurentEmbedding
import Canon.Lemmas.QuantumTorus.XMutation

/-!
# The quantum mutation as a conjugation by a power series

Fock and Goncharov define the quantum mutation in the direction `k` as the conjugation by the
power series `Ψ(X k)`, the quantum dilogarithm with the parameter `q_k`; the series is determined
up to a constant by the difference relation `Ψ(q_k ^ 2 x) = (1 + q_k x) Ψ(x)`.  Here the skew field
of the quantum torus is embedded in the division ring of its Laurent series, with `e y` in the
degree given by the `k`-th coordinate of `y`, and `Cluster.IsQuantumXMutation` is shown to be the
conjugation by the value of the series at `X k`.

## Main results

* `Cluster.isQuantumXMutation_iff_conj_series`: the quantum mutation is the conjugation by
  `ψ(X k)`, for every power series `ψ ≠ 0` with the difference relation.
* `Cluster.isQuantumXMutation_iff_conj_dilogSeries`: this holds for the expansion of the quantum
  dilogarithm, over a field in which `q_k` is not a root of unity.
-/

noncomputable section

namespace Cluster

open Skein Skein.QuantumTorus

section Main

attribute [local instance] laurentDivisionRing

variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*} [DecidableEq ι] [Finite ι]
  {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {q qk : Rˣ} {N : ℕ} {d : ι → ℕ} {ε : Matrix ι ι ℤ} {k : ι}

/-- For a basis `b` of the lattice and the mutated basis, an automorphism `μ` of the skew field is
the quantum mutation in the direction `k` exactly when it sends every generator `e y` to
`e y * G (-m)`, where `m` is the integer `d k * ω y (b k) / N` and `G m` is the ratio
`Ψ (q_k ^ (2 m) X k) / Ψ (X k)` of quantum dilogarithms, `Skein.dilogRatio`. -/
theorem isQuantumXMutation_iff_dilogRatio (hN : 0 < N) (hd : ∀ i, 0 < d i)
    (hr : ∀ a b : ℕ, a * N = b * d k → qk ^ a = q ^ b)
    (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) (b : Module.Basis ι ℤ Λ)
    (hb : ∀ i j, ω (b i) (b j) * d j = (N • ε) i j)
    {μ : FractionField R q ω ≃ₐ[R] FractionField R q ω} :
    IsQuantumXMutation N q d ε k qk (fun i => toFractionField q ω (e q ω (b i)))
        (fun i => toFractionField q ω (e q ω (mutatedBasis b ε k i))) μ ↔
      ∀ y, μ (toFractionField q ω (e q ω y)) = toFractionField q ω (e q ω y) *
        dilogRatio qk (toFractionField q ω (e q ω (b k))) (-columnFunctional b ε k y) := by
  have hdir := isDirection_column (R := R) hN hd hr hε b hb
  have hℓ : 0 < (b.coord k).toAddMonoidHom (b k) := by simp
  have hν := mutationEquiv_symm_e (R := R) (b k) hdir _ hℓ (b.ne_zero k)
  obtain ⟨-, -, -, -, -, -, hk, hi⟩ := isQuantumXMutation_of_conj hN hd hr hε b hb hν
  refine ⟨fun h => ?_, isQuantumXMutation_of_conj hN hd hr hε b hb⟩
  obtain ⟨-, -, -, -, -, -, hk', hi'⟩ := h
  have hself (x : Λ) : ω x x = 0 := by
    have := skew_of_seed hd hε b hb x x
    omega
  suffices h : μ = (QuantumTorus.mutationEquiv qk (b k) _ hdir _ hℓ).symm by rwa [h]
  refine FractionField.algEquiv_ext_basis hself (mutatedBasis b ε k) fun i => ?_
  by_cases h : i = k
  · subst h
    exact hk'.trans hk.symm
  · rcases le_total (ε i k) 0 with h0 | h0
    · exact ((hi' i h).1 h0).trans ((hi i h).1 h0).symm
    · exact ((hi' i h).2 h0).trans ((hi i h).2 h0).symm

/-- **The quantum mutation is the conjugation by the quantum dilogarithm power series.**  For a
basis `b` of the lattice and the mutated basis, an automorphism `μ` of the skew field is the
quantum mutation in the direction `k` exactly when `μ x = ψ(X k) x ψ(X k)⁻¹`, where `ψ ≠ 0` is a
power series with the difference relation `ψ(q_k ^ 2 x) = (1 + q_k x) ψ(x)` and `X k` is the
cluster coordinate `e (b k)`. -/
theorem isQuantumXMutation_iff_conj_series (hN : 0 < N) (hd : ∀ i, 0 < d i)
    (hr : ∀ a b : ℕ, a * N = b * d k → qk ^ a = q ^ b)
    (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) (b : Module.Basis ι ℤ Λ)
    (hb : ∀ i j, ω (b i) (b j) * d j = (N • ε) i j) {ψ : PowerSeries R} (hψ0 : ψ ≠ 0)
    (hψ : PowerSeries.rescale ((qk : R) ^ 2) ψ =
      (1 + PowerSeries.C (qk : R) * PowerSeries.X) * ψ)
    {μ : FractionField R q ω ≃ₐ[R] FractionField R q ω} :
    IsQuantumXMutation N q d ε k qk (fun i => toFractionField q ω (e q ω (b i)))
        (fun i => toFractionField q ω (e q ω (mutatedBasis b ε k i))) μ ↔
      ∀ x, laurentEmbed q ω (b.coord k).toAddMonoidHom (μ x) =
        seriesAt ψ (toFractionField q ω (e q ω (b k))) *
          laurentEmbed q ω (b.coord k).toAddMonoidHom x *
            (seriesAt ψ (toFractionField q ω (e q ω (b k))))⁻¹ := by
  have hdir := isDirection_column (R := R) hN hd hr hε b hb
  have hk : (b.coord k).toAddMonoidHom (b k) = 1 := by simp
  have hx : toFractionField (R := R) q ω (e q ω (b k)) ≠ 0 :=
    toFractionField_ne_zero (e_ne_zero _)
  have := FractionField.faithfulSMul (R := R) (q := q) (ω := ω)
  have hne := seriesAt_ne_zero hψ0 hx
  have key : ∀ y, seriesAt ψ (toFractionField q ω (e q ω (b k))) *
      laurentEmbed q ω (b.coord k).toAddMonoidHom (toFractionField q ω (e q ω y)) *
        (seriesAt ψ (toFractionField q ω (e q ω (b k))))⁻¹ =
      laurentEmbed q ω (b.coord k).toAddMonoidHom (toFractionField q ω (e q ω y) *
        dilogRatio qk (toFractionField q ω (e q ω (b k))) (-columnFunctional b ε k y)) :=
    fun y => by rw [seriesAt_mul_laurentEmbed hk hψ hdir, mul_inv_cancel_right₀ hne]
  refine (isQuantumXMutation_iff_dilogRatio hN hd hr hε b hb).trans
    ⟨fun h x => ?_, fun h y => laurentEmbed_injective (ℓ := (b.coord k).toAddMonoidHom) ?_⟩
  · exact eq_conj (g := (laurentEmbed q ω (b.coord k).toAddMonoidHom).comp μ.toAlgHom) hne (fun y =>
      (congrArg _ (h y)).trans (key y).symm) x
  · rw [h, key]

end Main

section Dilogarithm

attribute [local instance] laurentDivisionRing

variable {K : Type*} [Field K]

/-- The expansion of the quantum dilogarithm: the coefficient of `x ^ n` is
`q ^ (-n (n - 1) / 2) / ((q - q⁻¹) (q ^ 2 - q ^ (-2)) ⋯ (q ^ n - q ^ (-n)))`. -/
def dilogSeries (q : Kˣ) : PowerSeries K :=
  PowerSeries.mk fun n => (q : K) ^ (-(n.choose 2 : ℤ)) /
    ∏ i ∈ Finset.range n, ((q : K) ^ (i + 1) - ((q : K) ^ (i + 1))⁻¹)

/-- The quantum dilogarithm satisfies the difference relation, for `q` not a root of unity. -/
theorem rescale_dilogSeries {q : Kˣ} (hq : ∀ n : ℕ, (q : K) ^ (2 * (n + 1)) ≠ 1) :
    PowerSeries.rescale ((q : K) ^ 2) (dilogSeries q) =
      (1 + PowerSeries.C (q : K) * PowerSeries.X) * dilogSeries q := by
  ext n
  rw [PowerSeries.coeff_rescale, add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · simp
  have h0 : (q : K) ≠ 0 := q.ne_zero
  have h1 : (q : K) ^ (n + 1) - ((q : K) ^ (n + 1))⁻¹ ≠ 0 := fun h => hq n (by
    rw [mul_comm 2, pow_mul, pow_two]
    nth_rw 2 [sub_eq_zero.1 h]
    exact mul_inv_cancel₀ (pow_ne_zero _ h0))
  have h2 : (q : K) ^ (-((n + 1).choose 2 : ℤ)) =
      (q : K) ^ (-(n.choose 2 : ℤ)) * ((q : K) ^ n)⁻¹ := by
    rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ h0, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    push_cast
    congr 1
    ring
  rw [PowerSeries.coeff_succ_X_mul, dilogSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    Finset.prod_range_succ, h2, mul_div_mul_comm]
  generalize (q : K) ^ (-(n.choose 2 : ℤ)) / ∏ i ∈ Finset.range n, _ = c
  have h3 : ((q : K) ^ n)⁻¹ = q * ((q : K) ^ (n + 1))⁻¹ := by
    rw [pow_succ', mul_inv, mul_inv_cancel_left₀ h0]
  rw [h3, ← pow_mul, mul_comm 2, pow_mul]
  have h4 := pow_ne_zero (n + 1) h0
  generalize (q : K) ^ (n + 1) = z at h1 h4 ⊢
  rw [← sub_eq_iff_eq_add', ← sub_one_mul, mul_div_assoc', mul_div_assoc', div_eq_iff h1]
  field_simp

/-- **The quantum mutation is the conjugation by the quantum dilogarithm of `X k`**, over a field
in which the parameter `q_k` is not a root of unity. -/
theorem isQuantumXMutation_iff_conj_dilogSeries {ι : Type*} [DecidableEq ι] [Finite ι]
    {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ} {q qk : Kˣ} {N : ℕ}
    {d : ι → ℕ} {ε : Matrix ι ι ℤ} {k : ι} (hN : 0 < N) (hd : ∀ i, 0 < d i)
    (hr : ∀ a b : ℕ, a * N = b * d k → qk ^ a = q ^ b)
    (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) (b : Module.Basis ι ℤ Λ)
    (hb : ∀ i j, ω (b i) (b j) * d j = (N • ε) i j)
    (hq : ∀ n : ℕ, (qk : K) ^ (2 * (n + 1)) ≠ 1)
    {μ : FractionField K q ω ≃ₐ[K] FractionField K q ω} :
    IsQuantumXMutation N q d ε k qk (fun i => toFractionField q ω (e q ω (b i)))
        (fun i => toFractionField q ω (e q ω (mutatedBasis b ε k i))) μ ↔
      ∀ x, laurentEmbed q ω (b.coord k).toAddMonoidHom (μ x) =
        seriesAt (dilogSeries qk) (toFractionField q ω (e q ω (b k))) *
          laurentEmbed q ω (b.coord k).toAddMonoidHom x *
            (seriesAt (dilogSeries qk) (toFractionField q ω (e q ω (b k))))⁻¹ :=
  isQuantumXMutation_iff_conj_series hN hd hr hε b hb
    (fun h => by simpa [dilogSeries] using congrArg (PowerSeries.coeff 0) h)
    (rescale_dilogSeries hq)

end Dilogarithm

end Cluster

end
