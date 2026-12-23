import Canon.Lemmas.Lie.TopScalar
import Canon.Lemmas.Lie.Split.Top
import Canon.Lemmas.LinearAlgebra.JointEigenspace
import Canon.Lemmas.QuantumGroup.UhAdjointVector
import Canon.Lemmas.Lie.Cabling.Series

/-!
# The eigenvalue of `R₂₁ R` on the square of a top vector

Let `g` be a finite-dimensional Lie algebra over a field of characteristic zero, `h_i` elements
of `g` that are simultaneously diagonalisable on `g` with integral weights, and `e` a top
vector of weight `θ`: the weight space of `θ` is the line of `e`, no weight
`θ + (nonzero sum of simple roots)` occurs, and the weight space of `2θ` in `g ⊗ g` is the line
of `e ⊗ e`.  Let `ψ` be an algebra map from the `h`-adic quantum group at `q = e^{-c h}` to
`U(g)[[h]]` that sends each `H_i` to a series with constant term `h_i`, let `R'` be the image in
`(U(g) ⊗ U(g))[[h]]` of the universal R-matrix of a reduced word and `R₁ = F₂₁⁻¹ R' F` a twist of
it with invariant coefficients, where `F` has constant term `1`.  Then every coefficient of
`R₁,₂₁ R₁` multiplies `e ⊗ e` by the coefficient of `exp (κ h)`, where
`κ = 2 c ∑ dᵢ cᵢⱼ dⱼ θᵢ θⱼ` is the scalar by which the Casimir tensor of an invariant form with
`B(hᵢ, hᵢ) c dᵢ = 1` multiplies `e ⊗ e`.

## Main statements

* `QuantumGroup.UhB.adjointSq_coeff_map_swap_mul_tmul_top`: the coefficient of `hⁿ` in `R₁,₂₁ R₁`
  multiplies `e ⊗ e` by `κⁿ / n!`.
* `QuantumGroup.UhB.exists_topScalar_of_top`: for a Lie algebra with Chevalley generators of
  finite type and a nonzero simultaneous eigenvector `e` of the `hⱼ` killed by the `eᵢ`, there is
  `κ ≠ 0` such that the Casimir tensor multiplies `e ⊗ e` by `κ`, every invariant of
  `U(g) ⊗ U(g)` multiplies `e ⊗ e` by a scalar and the coefficient of `hⁿ` in `R₁,₂₁ R₁`
  multiplies `e ⊗ e` by `κⁿ / n!`.
-/

universe u

open PowerSeries
open scoped TensorProduct

namespace QuantumGroup

namespace UhB

open Hadic UniversalEnvelopingAlgebra

variable {K : Type u} [Field K] [CharZero K] {g : Type u} [LieRing g] [LieAlgebra K g]
  {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-! ### Twists and the exchange of the two factors -/

/-- For an involutive ring map `σ` and a unit `F`, the twist `R₁ = σ(F⁻¹) R' F` satisfies
`σ(R₁) R₁ = F⁻¹ σ(R') R' F`. -/
theorem map_twistedAssociator_mul_twistedAssociator
    {A : Type*} [Ring A] (σ : A →+* A) (hσ : ∀ Z, σ (σ Z) = Z)
    (F : Aˣ) (R' : A) :
    σ (σ ((F⁻¹ : Aˣ) : A) * R' * (F : A)) * (σ ((F⁻¹ : Aˣ) : A) * R' * (F : A)) =
      ((F⁻¹ : Aˣ) : A) * σ R' * R' * (F : A) := by
  have h1 : σ (F : A) * σ ((F⁻¹ : Aˣ) : A) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  rw [map_mul, map_mul, hσ]
  calc ((F⁻¹ : Aˣ) : A) * σ R' * σ (F : A) * (σ ((F⁻¹ : Aˣ) : A) * R' * (F : A))
      = ((F⁻¹ : Aˣ) : A) * σ R' * (σ (F : A) * σ ((F⁻¹ : Aˣ) : A)) * R' * (F : A) := by
        simp only [mul_assoc]
    _ = ((F⁻¹ : Aˣ) : A) * σ R' * R' * (F : A) := by rw [h1, mul_one]

/-- If `P` and `Q` multiply a vector `m` by the scalar `s`, then `F⁻¹ P Q F` multiplies
`F⁻¹ m` by `s * s`. -/
theorem twistedAssociator_apply_eq_smul {A : Type*} [Ring A] {S : Type*} [CommRing S] {M : Type*}
    [AddCommGroup M] [Module S M] (act : A →+* Module.End S M) (F : Aˣ) {P Q : A} {m : M}
    {s : S} (hP : act P m = s • m) (hQ : act Q m = s • m) :
    act (((F⁻¹ : Aˣ) : A) * P * Q * (F : A)) (act ((F⁻¹ : Aˣ) : A) m) =
      (s * s) • act ((F⁻¹ : Aˣ) : A) m := by
  have h1 : act (F : A) (act ((F⁻¹ : Aˣ) : A) m) = m := by
    rw [← Module.End.mul_apply, ← map_mul, Units.mul_inv, map_one, Module.End.one_apply]
  rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.mul_apply, h1, hQ, map_smul, hP, map_smul, map_smul, smul_smul]

omit [CharZero K] in
/-- The exchange of the two factors of the tensor square of `U(g)` is an involution of the
series. -/
theorem map_swap_map_swap
    (Z : PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g)) :
    PowerSeries.map (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
        (PowerSeries.map
          (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom Z) = Z := by
  have h : (fun c : Fin 2 => ((![some 1, some 0] : Fin 2 → Option (Fin 2)) c).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2))) = some := by
    funext c
    fin_cases c <;> rfl
  rw [← pull_fin, map_pull_map_pull, h, map_pull_some]

/-- The square of the series `exp(b h)`, written as a substitution into the exponential
series, has the coefficients `(2 b)ⁿ / n!`. -/
theorem coeff_subst_exp_mul_self (b : K) (n : ℕ) :
    coeff n ((PowerSeries.exp K).subst ((X : K⟦X⟧) * PowerSeries.C b) *
        (PowerSeries.exp K).subst ((X : K⟦X⟧) * PowerSeries.C b)) =
      algebraMap ℚ K (1 / n.factorial) * (2 * b) ^ n := by
  have h : (X : K⟦X⟧) * PowerSeries.C b = b • (X : K⟦X⟧) := by
    rw [smul_eq_C_mul, mul_comm]
  rw [h, ← rescale_eq_subst, ← map_mul, ← sq, exp_pow_eq_rescale_exp, rescale_rescale,
    coeff_rescale, coeff_exp]
  push_cast
  ring

/-- **The eigenvalue of `R₁,₂₁ R₁` on the square of a top vector.**  Let `ψ` be
an algebra map from the `h`-adic quantum group at `q = e^{-c h}`, `c ≠ 0`, to `U(g)[[h]]` with
`ψ(H_i) = h_i + O(h)`, and let `e` be a top vector of weight `θ` for the `h_i`.  If
`R₁ = F₂₁⁻¹ R' F` has invariant coefficients, where `R'` is the image of the universal R-matrix
of a reduced word and `F = 1 + O(h)`, then the coefficient of `hⁿ` in `R₁,₂₁ R₁` multiplies
`e ⊗ e` by `κⁿ / n!`, where `κ = 2 c ∑ d_i c_ij d_j θ_i θ_j`. -/
theorem adjointSq_coeff_map_swap_mul_tmul_top [Module.Finite K g] {c : K} (hc : c ≠ 0)
    (ψ : UhB K C (PowerSeries.C (-c)) →ₐ[K⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra K g))
    (hh : I → g)
    (hψ : ∀ i, constantCoeff (FormalSeries.toPowerSeries (ψ (H K C (PowerSeries.C (-c)) i))) =
      ι K (hh i))
    (w : List I) (hw : C.IsReducedWord w) (e : g) (he0 : e ≠ 0) (θ : I → ℤ)
    (hdiag : ⨆ ν : I → ℤ, ⨅ i, Module.End.eigenspace (LieAlgebra.ad K g (hh i)) (ν i : K) = ⊤)
    (he : ∀ i, ⁅hh i, e⁆ = (θ i : K) • e)
    (hline : ∀ v : g, (∀ i, ⁅hh i, v⁆ = (θ i : K) • v) → ∃ a : K, v = a • e)
    (htop : ∀ b : I → ℕ, b ≠ 0 → ∀ v : g,
      (∀ i, ⁅hh i, v⁆ = ((θ i + ∑ j, C.cartan i j * (b j : ℤ) : ℤ) : K) • v) → v = 0)
    (h2line : ∀ z : g ⊗[K] g, (∀ i, ⁅hh i, z⁆ = ((2 * θ i : ℤ) : K) • z) →
      ∃ a : K, z = a • (e ⊗ₜ[K] e))
    (F₁ : (PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g))ˣ)
    (hF₁ : constantCoeff
      (F₁ : PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g)) = 1)
    {R₁ : PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g)}
    (hR₁ : R₁ = PowerSeries.map
          (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          ((F₁⁻¹ : (PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g))ˣ) :
            PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g)) *
        FormalSeries.toPowerSeries (FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g)
          (completedTensorMap K ψ ψ (rMatrix.quasi K C (PowerSeries.C (-c)) w *
            rMatrix.cartan K C (PowerSeries.C (-c)) (-PowerSeries.C (-c))))) *
        (F₁ : PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g)))
    (hinv : ∀ n, coeff n R₁ ∈ invariants K g 2) (n : ℕ) :
    adjointSq K g (coeff n (PowerSeries.map
        (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom R₁ * R₁))
        (e ⊗ₜ[K] e) =
      (algebraMap ℚ K (1 / n.factorial) * rMatrix.topScalar C c θ ^ n) • (e ⊗ₜ[K] e) := by
  classical
  obtain ⟨m, hm0, -, -, -, hR, hσR⟩ := exists_adjoint_topVector C (PowerSeries.C (-c))
    (by rw [constantCoeff_C]; exact neg_ne_zero.2 hc) ψ hh hψ w hw e he0 θ hdiag he hline htop
  -- the action of the series of the tensor square of `U(g)` on `(g ⊗ g)[[h]]`
  let act : PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g) →+*
      Module.End K⟦X⟧ (FormalHom.Series (g ⊗[K] g)) :=
    (FormalHom.Series.endEquiv (k := K) (V := g ⊗[K] g)).toRingHom.comp
      (PowerSeries.map (adjointSq K g).toRingHom)
  have hprod := map_twistedAssociator_mul_twistedAssociator
    (PowerSeries.map (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom)
    (map_swap_map_swap (K := K) (g := g)) F₁
    (FormalSeries.toPowerSeries (FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g)
      (completedTensorMap K ψ ψ (rMatrix.quasi K C (PowerSeries.C (-c)) w *
        rMatrix.cartan K C (PowerSeries.C (-c)) (-PowerSeries.C (-c))))))
  rw [← hR₁] at hprod
  -- the eigenvector `u = F₁⁻¹ (m ⊗ m)` of `R₁,₂₁ R₁`
  have hSu := twistedAssociator_apply_eq_smul act F₁ hσR hR
  rw [← hprod] at hSu
  have hF₁' : constantCoeff
      ((F₁⁻¹ : (PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g))ˣ) :
        PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g)) = 1 := by
    have h := congrArg constantCoeff (Units.mul_inv F₁)
    rwa [map_mul, hF₁, one_mul, map_one] at h
  have hu : (act ((F₁⁻¹ : (PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g))ˣ) :
      PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g))
      (FormalHom.Series.tmul K m m)).coeff 0 = e ⊗ₜ[K] e := by
    have h1 : (FormalHom.Series.tmul K m m).coeff 0 = e ⊗ₜ[K] e := by
      rw [FormalHom.Series.coeff_tmul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hm0]
    have h2 : constantCoeff (PowerSeries.map (adjointSq K g).toRingHom
        ((F₁⁻¹ : (PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g))ˣ) :
          PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g))) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        hF₁', map_one]
    exact (FormalHom.Series.coeff_zero_endEquiv _ _).trans (by rw [h2, h1, Module.End.one_apply])
  -- the diagonal operators
  have hDapply : ∀ i (z : g ⊗[K] g), adjointSq K g (diag K g 2 (hh i)) z = ⁅hh i, z⁆ :=
    fun i z => adjointSq_diag_apply K g (hh i) z
  have hDeq : ∀ i, adjointSq K g (diag K g 2 (hh i)) =
      (LieAlgebra.ad K g (hh i)).rTensor g + (LieAlgebra.ad K g (hh i)).lTensor g := fun i =>
    TensorProduct.ext' fun a b => by
      rw [adjointSq_diag, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        LieAlgebra.ad_apply, LieAlgebra.ad_apply]
  have hdiagD : ⨆ ν : I → ℤ, ⨅ i,
      Module.End.eigenspace (adjointSq K g (diag K g 2 (hh i))) (ν i : K) = ⊤ := by
    have h := FormalHom.iSup_iInf_eigenspace_tensor (fun i => LieAlgebra.ad K g (hh i))
      (fun i => LieAlgebra.ad K g (hh i)) hdiag hdiag
    simp only [← hDeq] at h
    exact h
  have hz : ∀ i, adjointSq K g (diag K g 2 (hh i)) (e ⊗ₜ[K] e) =
      ((2 * θ i : ℤ) : K) • (e ⊗ₜ[K] e) := fun i => by
    rw [adjointSq_diag, he, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← add_smul]
    push_cast
    rw [two_mul]
  have hlineD : ∀ v : g ⊗[K] g,
      (∀ i, adjointSq K g (diag K g 2 (hh i)) v = ((2 * θ i : ℤ) : K) • v) →
      ∃ a : K, v = a • (e ⊗ₜ[K] e) := fun v hv =>
    h2line v fun i => by rw [← hDapply]; exact hv i
  -- the coefficients of `R₁,₂₁ R₁` commute with the diagonal operators
  have hinvσ : ∀ d, coeff d (PowerSeries.map
      (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom R₁) ∈
      invariants K g 2 := fun d =>
    coeff_map_pull_mem_invariantsOn K g (ι := Fin 2) (κ := Fin 2) _ hinv d
  have hinvprod : ∀ d, coeff d (PowerSeries.map
      (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom R₁ * R₁) ∈
      invariants K g 2 := coeff_mul_mem_invariantsOn K g (ι := Fin 2) hinvσ hinv
  have hS : ∀ d i, Commute (coeff d (PowerSeries.map (adjointSq K g).toRingHom (PowerSeries.map
      (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom R₁ * R₁)))
      (adjointSq K g (diag K g 2 (hh i))) := fun d i => by
    have h := hinvprod d
    rw [invariants, Subalgebra.mem_centralizer_iff] at h
    have h' : Commute (coeff d (PowerSeries.map
        (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom R₁ * R₁))
        (diag K g 2 (hh i)) := (h _ ⟨hh i, rfl⟩).symm
    rw [coeff_map]
    exact h'.map (adjointSq K g)
  have key := FormalHom.coeff_apply_eq_of_commute_of_iInf_eigenspace
    (fun i => adjointSq K g (diag K g 2 (hh i))) hdiagD (fun i => 2 * θ i) hz hlineD
    (PowerSeries.map (adjointSq K g).toRingHom (PowerSeries.map
      (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom R₁ * R₁))
    hS hu hSu n
  rw [coeff_map] at key
  refine key.trans ?_
  congr 1
  have hb : (X : K⟦X⟧) * -PowerSeries.C (-c) * PowerSeries.C (algebraMap ℚ K
      (∑ i, ∑ j, C.d i * rMatrix.invPairing C i j * C.d j * θ i * θ j)) =
      (X : K⟦X⟧) * PowerSeries.C (c * algebraMap ℚ K
        (∑ i, ∑ j, C.d i * rMatrix.invPairing C i j * C.d j * θ i * θ j)) := by
    rw [map_neg, neg_neg, mul_assoc, ← map_mul]
  rw [hb, coeff_subst_exp_mul_self, rMatrix.topScalar, mul_assoc]

/-- The eigenvalue of `R₁,₂₁ R₁` and of the Casimir tensor on the square of a top vector, from
the classical properties of the top vector: let `e ≠ 0` be a simultaneous eigenvector of the
`ad hⱼ` with integral eigenvalues `μⱼ`, not all zero, such that the eigenvectors with the same
eigenvalues are the multiples of `e`, no eigenvector has these eigenvalues shifted by a nonzero
nonnegative combination of simple roots, and in `g ⊗ g` the eigenvectors with the eigenvalues
`2 μⱼ` are the multiples of `e ⊗ e`.  Then there is a nonzero scalar `κ` such that the Casimir
tensor of `B` multiplies `e ⊗ e` by `κ`, every invariant of `U(g) ⊗ U(g)` multiplies `e ⊗ e` by a
scalar, and the coefficient of `hⁿ` in `R₁,₂₁ R₁` multiplies `e ⊗ e` by `κⁿ / n!`. -/
theorem exists_topScalar_of_forall_lie_h [Module.Finite K g] (hC : C.IsFiniteType)
    {𝔥 : LieSubalgebra K g} (b : LieAlgebra.Basis I 𝔥) (hb : ∀ i j, b.A i j = C.cartan j i)
    (B : LinearMap.BilinForm K g) (hB : Function.Bijective B) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant g) {c : K} (hBd : ∀ i, B (b.h i) (b.h i) * (c * C.d i) = 1)
    (ψ : UhB K C (PowerSeries.C (-c)) →ₐ[K⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra K g))
    (hψ : ∀ i, constantCoeff (FormalSeries.toPowerSeries (ψ (H K C (PowerSeries.C (-c)) i))) =
      ι K (b.h i))
    (w : List I) (hw : C.IsReducedWord w)
    (F₁ : (PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g))ˣ)
    (hF₁ : constantCoeff
      (F₁ : PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g)) = 1)
    {R₁ : PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g)}
    (hR₁ : R₁ = PowerSeries.map
          (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          ((F₁⁻¹ : (PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g))ˣ) :
            PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g)) *
        FormalSeries.toPowerSeries (FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g)
          (completedTensorMap K ψ ψ (rMatrix.quasi K C (PowerSeries.C (-c)) w *
            rMatrix.cartan K C (PowerSeries.C (-c)) (-PowerSeries.C (-c))))) *
        (F₁ : PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g)))
    (hinvR : ∀ n, coeff n R₁ ∈ invariants K g 2) {e : g} (he0 : e ≠ 0) {μ : I → K}
    (heh : ∀ j, ⁅b.h j, e⁆ = μ j • e)
    (hdiag : ⨆ ν : I → ℤ, ⨅ j, Module.End.eigenspace (LieAlgebra.ad K g (b.h j)) (ν j : K) = ⊤)
    (hzero : ∀ x : g, (∀ j, ⁅b.h j, x⁆ = 0) → x ∈ Submodule.span K (Set.range b.h))
    (hint : ∃ ν : I → ℤ, ν ≠ 0 ∧ ∀ j, μ j = (ν j : K))
    (hline : ∀ x : g, (∀ j, ⁅b.h j, x⁆ = μ j • x) → ∃ a : K, x = a • e)
    (htop : ∀ γ : I → ℤ, 0 ≤ γ → γ ≠ 0 → ∀ x : g,
      (∀ j, ⁅b.h j, x⁆ = (μ j + ((∑ i, γ i * b.A i j : ℤ) : K)) • x) → x = 0)
    (h2line : ∀ u : g ⊗[K] g, (∀ j, ⁅b.h j, u⁆ = (2 * μ j) • u) →
      ∃ a : K, u = a • e ⊗ₜ[K] e) :
    ∃ κ : K, κ ≠ 0 ∧
      adjointSq K g (legPair K g 2 0 1 (LieAlgebra.casimirTensor B)) (e ⊗ₜ[K] e) =
        κ • (e ⊗ₜ[K] e) ∧
      (∀ x ∈ invariants K g 2, ∃ a : K, adjointSq K g x (e ⊗ₜ[K] e) = a • (e ⊗ₜ[K] e)) ∧
      ∀ n, adjointSq K g (coeff n (PowerSeries.map
          (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom R₁ * R₁))
          (e ⊗ₜ[K] e) =
        (algebraMap ℚ K (1 / n.factorial) * κ ^ n) • (e ⊗ₜ[K] e) := by
  obtain ⟨θ, hθ0, hμ⟩ := hint
  have hc : c ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hθ0
    simpa using hBd i
  have he : ∀ i, ⁅b.h i, e⁆ = (θ i : K) • e := fun i => by rw [heh, hμ]
  have hline' : ∀ v : g, (∀ i, ⁅b.h i, v⁆ = (θ i : K) • v) → ∃ a : K, v = a • e :=
    fun v hv => hline v fun j => by rw [hv, hμ]
  have htop' : ∀ b' : I → ℕ, b' ≠ 0 → ∀ v : g,
      (∀ i, ⁅b.h i, v⁆ = ((θ i + ∑ j, C.cartan i j * (b' j : ℤ) : ℤ) : K) • v) → v = 0 := by
    intro b' hb' v hv
    refine htop (fun i => (b' i : ℤ)) (fun i => Int.natCast_nonneg _) (fun h0 => hb' ?_) v
      fun j => ?_
    · funext i
      have := congrFun h0 i
      simpa using this
    · rw [hv, hμ, Int.cast_add]
      congr 3
      exact Finset.sum_congr rfl fun i _ => by rw [hb, mul_comm]
  have h2line' : ∀ z : g ⊗[K] g, (∀ i, ⁅b.h i, z⁆ = ((2 * θ i : ℤ) : K) • z) →
      ∃ a : K, z = a • (e ⊗ₜ[K] e) :=
    fun z hz => h2line z fun j => by rw [hz, hμ]; push_cast; rfl
  refine ⟨rMatrix.topScalar C c θ, rMatrix.topScalar_ne_zero C hC hc hθ0,
    adjointSq_legPair_casimirTensor_tmul_top hC b hb B hB hsymm hinv hBd hdiag hzero he h2line',
    fun x hx => exists_adjointSq_tmul_top he h2line' hx, fun n => ?_⟩
  exact adjointSq_coeff_map_swap_mul_tmul_top hc ψ b.h hψ w hw e he0 θ hdiag he hline' htop'
    h2line' F₁ hF₁ hR₁ hinvR n

/-- **The eigenvalue of `R₁,₂₁ R₁` and of the Casimir tensor on the square of a top vector.**
Let `g` be a finite-dimensional Lie algebra with Chevalley generators of the type of a Cartan
datum of finite type, `B` an invariant symmetric nondegenerate form with `B(hᵢ, hᵢ) c dᵢ = 1`,
`ψ` an algebra map from the `h`-adic quantum group at `q = e^{-c h}` to `U(g)[[h]]` with
`ψ(H_i) = h_i + O(h)`, and `R₁ = F₂₁⁻¹ R' F` a twist with invariant coefficients of the image
`R'` of the universal R-matrix of a reduced word, where `F = 1 + O(h)`.  For every top vector
`e` (nonzero, killed by the `eᵢ`, a simultaneous eigenvector of the `hⱼ`) there is a nonzero
scalar `κ` such that the Casimir tensor of `B` multiplies `e ⊗ e` by `κ`, every invariant of
`U(g) ⊗ U(g)` multiplies `e ⊗ e` by a scalar, and the coefficient of `hⁿ` in `R₁,₂₁ R₁`
multiplies `e ⊗ e` by `κⁿ / n!`. -/
theorem exists_topScalar_of_top [Module.Finite K g] (hC : C.IsFiniteType)
    {𝔥 : LieSubalgebra K g} (b : LieAlgebra.Basis I 𝔥) (hb : ∀ i j, b.A i j = C.cartan j i)
    (B : LinearMap.BilinForm K g) (hB : Function.Bijective B) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant g) {c : K} (hBd : ∀ i, B (b.h i) (b.h i) * (c * C.d i) = 1)
    (ψ : UhB K C (PowerSeries.C (-c)) →ₐ[K⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra K g))
    (hψ : ∀ i, constantCoeff (FormalSeries.toPowerSeries (ψ (H K C (PowerSeries.C (-c)) i))) =
      ι K (b.h i))
    (w : List I) (hw : C.IsReducedWord w)
    (F₁ : (PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g))ˣ)
    (hF₁ : constantCoeff
      (F₁ : PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g)) = 1)
    {R₁ : PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g)}
    (hR₁ : R₁ = PowerSeries.map
          (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          ((F₁⁻¹ : (PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g))ˣ) :
            PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g)) *
        FormalSeries.toPowerSeries (FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g)
          (completedTensorMap K ψ ψ (rMatrix.quasi K C (PowerSeries.C (-c)) w *
            rMatrix.cartan K C (PowerSeries.C (-c)) (-PowerSeries.C (-c))))) *
        (F₁ : PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g)))
    (hinvR : ∀ n, coeff n R₁ ∈ invariants K g 2) {e : g} (he0 : e ≠ 0)
    (hee : ∀ i, ⁅b.e i, e⁆ = 0) {μ : I → K} (heh : ∀ j, ⁅b.h j, e⁆ = μ j • e) :
    ∃ κ : K, κ ≠ 0 ∧
      adjointSq K g (legPair K g 2 0 1 (LieAlgebra.casimirTensor B)) (e ⊗ₜ[K] e) =
        κ • (e ⊗ₜ[K] e) ∧
      (∀ x ∈ invariants K g 2, ∃ a : K, adjointSq K g x (e ⊗ₜ[K] e) = a • (e ⊗ₜ[K] e)) ∧
      ∀ n, adjointSq K g (coeff n (PowerSeries.map
          (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom R₁ * R₁))
          (e ⊗ₜ[K] e) =
        (algebraMap ℚ K (1 / n.factorial) * κ ^ n) • (e ⊗ₜ[K] e) :=
  exists_topScalar_of_forall_lie_h hC b hb B hB hsymm hinv hBd ψ hψ w hw F₁ hF₁ hR₁ hinvR he0 heh
    b.iSup_iInf_eigenspace_ad_h (fun _ hx => b.mem_span_range_h_of_lie_h_eq_zero hx)
    (b.exists_int_eq_of_top C hb hC he0 hee heh)
    (fun _ hx => b.exists_eq_smul_of_lie_h_of_top C hb hC he0 hee heh hx)
    (fun _ hγ hγ0 _ hx => b.eq_zero_of_lie_h_add_of_top C hb hC he0 hee heh hγ hγ0 hx)
    (fun _ hu => b.exists_eq_smul_tmul_of_lie_h_of_top C hb hC he0 hee heh hu)

end UhB

end QuantumGroup
