/-
The symbol of the linearised Kapustin–Witten equations squares to that of the Laplacian.
-/
import Canon.Lemmas.Gauge.NahmPole.EdgeElliptic
import Canon.Lemmas.Gauge.NahmPole.StarFrame
import Canon.Lemmas.Gauge.NahmPole.Covariance.Coordinates
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Coframe

/-!
# The symbol of the linearised equations

The gauge-fixed linearisation of the Kapustin–Witten equations has the symbol `σ` of `d + d*` from
odd to even forms, so `σ† σ` is the symbol of the Laplacian: `σ(ξ)` multiplies the square norm of a
pair `(a, ϕ)` by that of the covector `ξ`, in every chart, metric and background.

## Main results

* `ChecksLaplacianSymbol.sum_sq_symbol`: this in orthonormal coordinates.
* `ChecksLaplacianSymbol.normSq_linearization`: this for the linearisation at any fields.
-/

open Matrix KapustinWitten
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace ChecksLaplacianSymbol

/-- In orthonormal coordinates the symbol multiplies square norms by that of the covector. -/
theorem sum_sq_symbol (ξ a ϕ : Fin 4 → ℝ) :
    (1 / 2) * ∑ μ, ∑ ν, (linearisationSymbol 1 ξ (a, ϕ)).1 μ ν ^ 2 +
        (linearisationSymbol 1 ξ (a, ϕ)).2.1 ^ 2 + (linearisationSymbol 1 ξ (a, ϕ)).2.2 ^ 2 =
      (∑ μ, ξ μ ^ 2) * ∑ μ, (a μ ^ 2 + ϕ μ ^ 2) := by
  set b : Fin 4 → Fin 4 → ℝ := fun κ l => ξ κ * ϕ l - ξ l * ϕ κ with hb
  have hs : ∀ μ ν, (linearisationSymbol 1 ξ (a, ϕ)).1 μ ν =
      ξ μ * a ν - ξ ν * a μ + starTwo 1 b μ ν := fun _ _ => rfl
  have hsw : ∀ μ ν, starTwo 1 b ν μ = -starTwo 1 b μ ν := fun μ ν => by
    simp only [starTwo, leviCivita_swap_first μ ν, neg_mul, neg_smul, Finset.sum_neg_distrib,
      smul_neg]
  have h0 : ∀ μ, starTwo 1 b μ μ = 0 := fun μ => by linarith [hsw μ μ]
  obtain ⟨h03, h13, h23, h12, h20, h01⟩ :=
    starTwo_one_values (show ∀ μ ν, b ν μ = -b μ ν from fun _ _ => by rw [hb]; ring)
  simp only [hs, Fin.sum_univ_four, h0, h03, h13, h23, h12, h20, h01, hsw 0 3, hsw 1 3, hsw 2 3,
    hsw 1 2, hsw 2 0, hsw 0 1]
  simp [hb, linearisationSymbol, Fin.sum_univ_four, Matrix.one_apply]
  ring

/-- The square norm of a two-form moved by `J`, for the metric `J Jᵀ`. -/
theorem sum_inv_mul_inv {J : Matrix (Fin 4) (Fin 4) ℝ} (hJ : IsUnit J.det)
    (Ω : Matrix (Fin 4) (Fin 4) ℝ) :
    ∑ μ, ∑ ν, ∑ κ, ∑ l, (J * Jᵀ)⁻¹ μ κ * (J * Jᵀ)⁻¹ ν l *
        ((J * Ω * Jᵀ) μ ν * (J * Ω * Jᵀ) κ l) = ∑ μ, ∑ ν, Ω μ ν ^ 2 := by
  have hT : IsUnit Jᵀ.det := isUnit_det_transpose _ hJ
  have hsym : ∀ μ ν, (J * Jᵀ)⁻¹ μ ν = (J * Jᵀ)⁻¹ ν μ := fun μ ν => by
    conv_lhs => rw [← transpose_apply (J * Jᵀ)⁻¹, transpose_nonsing_inv, transpose_mul,
      transpose_transpose]
  have h1 : (J * Ω * Jᵀ)ᵀ * ((J * Jᵀ)⁻¹ * (J * Ω * Jᵀ) * (J * Jᵀ)⁻¹) = J * (Ωᵀ * Ω) * J⁻¹ := by
    rw [Matrix.mul_inv_rev, transpose_mul, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hT, Matrix.nonsing_inv_mul_cancel_left _ _ hJ,
      Matrix.mul_nonsing_inv_cancel_left _ _ hT]
  have h2 : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ, (Aᵀ * B).trace = ∑ μ, ∑ ν, A μ ν * B μ ν :=
    fun A B => by
      simp only [Matrix.trace, diag_apply, mul_apply, transpose_apply]
      exact Finset.sum_comm
  have h3 : (J * (Ωᵀ * Ω) * J⁻¹).trace = ∑ μ, ∑ ν, Ω μ ν ^ 2 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hJ, Matrix.one_mul, h2]
    simp only [sq]
  rw [← h3, ← h1, h2]
  generalize J * Ω * Jᵀ = A
  generalize (J * Jᵀ)⁻¹ = γ at hsym ⊢
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [Matrix.mul_apply, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [hsym ν l]
  ring

/-- Over a metric `J Jᵀ` the symbol multiplies square norms by that of the covector. -/
theorem normSq_symbol {J : Matrix (Fin 4) (Fin 4) ℝ} (hJ : 0 < J.det) (ξ a ϕ : Fin 4 → ℝ) :
    (1 / 2) * ∑ μ, ∑ ν, ∑ κ, ∑ l, (J * Jᵀ)⁻¹ μ κ * (J * Jᵀ)⁻¹ ν l *
        ((linearisationSymbol (J * Jᵀ) ξ (a, ϕ)).1 μ ν *
          (linearisationSymbol (J * Jᵀ) ξ (a, ϕ)).1 κ l) +
        (linearisationSymbol (J * Jᵀ) ξ (a, ϕ)).2.1 ^ 2 +
        (linearisationSymbol (J * Jᵀ) ξ (a, ϕ)).2.2 ^ 2 =
      (∑ μ, ∑ ν, (J * Jᵀ)⁻¹ μ ν * (ξ μ * ξ ν)) *
        ∑ μ, ∑ ν, (J * Jᵀ)⁻¹ μ ν * (a μ * a ν + ϕ μ * ϕ ν) := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ.ne'
  have hg : J * Jᵀ = J * 1 * Jᵀ := by rw [Matrix.mul_one]
  have hex : ∀ p : Fin 4 → ℝ, ∃ q : Fin 4 → ℝ, p = pullOne J q := fun p =>
    ⟨J⁻¹ *ᵥ p, by
      have : J *ᵥ (J⁻¹ *ᵥ p) = p := by
        rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]
      funext μ
      conv_lhs => rw [← this]
      simp [pullOne, mulVec, dotProduct]⟩
  obtain ⟨ξ, rfl⟩ := hex ξ
  obtain ⟨a, rfl⟩ := hex a
  obtain ⟨ϕ, rfl⟩ := hex ϕ
  have hin : ∀ p q : Fin 4 → ℝ, ∑ μ, ∑ ν, (J * Jᵀ)⁻¹ μ ν * (pullOne J p μ * pullOne J q ν) =
      ∑ μ, p μ * q μ := fun p q => by
    refine (sum_inverse_pullOne hu hg (LinearMap.mul ℝ ℝ) p q).trans ?_
    simp [Matrix.one_apply]
  have hw : ∀ p q : Fin 4 → ℝ, (fun κ l => pullOne J p κ * pullOne J q l -
      pullOne J p l * pullOne J q κ) = pullTwo J fun κ l => p κ * q l - p l * q κ := fun p q => by
    funext κ l
    simp only [pullOne, pullTwo, smul_eq_mul, Finset.sum_mul_sum, mul_sub, Finset.sum_sub_distrib]
    refine congrArg₂ _ ?_ ?_
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hpull : ∀ (v : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4),
      pullTwo J v μ ν = (J * Matrix.of v * Jᵀ) μ ν := fun v μ ν => by
    simp only [pullTwo, mul_apply, transpose_apply, of_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have htwo : ∀ μ ν, (linearisationSymbol (J * Jᵀ) (pullOne J ξ) (pullOne J a, pullOne J ϕ)).1 μ ν =
      (J * Matrix.of (linearisationSymbol 1 ξ (a, ϕ)).1 * Jᵀ) μ ν := fun μ ν => by
    have h1 : (linearisationSymbol (J * Jᵀ) (pullOne J ξ) (pullOne J a, pullOne J ϕ)).1 μ ν =
        pullTwo J (fun κ l => ξ κ * a l - ξ l * a κ) μ ν +
          starTwo (J * Jᵀ) (pullTwo J fun κ l => ξ κ * ϕ l - ξ l * ϕ κ) μ ν := by
      rw [← hw, ← hw]; rfl
    rw [h1, starTwo_pull hJ hg, ← hpull]
    simp only [pullTwo, ← Finset.sum_add_distrib, ← smul_add]
    rfl
  have hone : ∀ q : Fin 4 → ℝ, ∑ μ, ∑ ν, ((J * Jᵀ)⁻¹ μ ν * pullOne J ξ μ) • pullOne J q ν =
      ∑ μ, ξ μ * q μ := fun q => by
    rw [← hin]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [smul_eq_mul, mul_assoc]
  have hsc : ∀ q : Fin 4 → ℝ, (∑ μ, ∑ ν, ((1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ μ ν * ξ μ) • q ν) =
      ∑ μ, ξ μ * q μ := fun q => by simp [Matrix.one_apply]
  have h := sum_sq_symbol ξ a ϕ
  simp only [htwo, sum_inv_mul_inv hu, mul_add, Finset.sum_add_distrib, hin, of_apply]
  simp only [linearisationSymbol, hone, hsc] at h ⊢
  rw [h]
  simp only [sq, Finset.sum_add_distrib, mul_add]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- On jets of pairs `(a, ϕ)` that vanish at the point, with derivatives along `ξ` only, the
linearisation at any fields is its symbol. -/
theorem linearization_eq_symbol
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P) (i : P.ι) (z : Coord) (ξ : Fin 4 → ℝ) (a ϕ : Fin 4 → 𝔸) :
    linearization g F φ i z ((0, fun μ ν => ξ μ • a ν), (0, fun μ ν => ξ μ • ϕ ν)) =
      linearisationSymbol (gram g φ z) ξ (a, ϕ) := by
  refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_) <;>
    simp [linearization, jetLinearization, linearisationSymbol, divergence, starTwo, smul_smul]

/-- **The symbol of the linearised equations squares to that of the Laplacian.**  In an oriented
chart, at any fields, the symbol at the covector `ξ` multiplies by the square norm of `ξ` the square
norm of `(a, ϕ)`, for each real component `ℓ` of their values; two-forms have the norm in which
`dx⁰ ∧ dx¹` is of length one in orthonormal coordinates. -/
theorem normSq_linearization
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P) (hφ : IsOrientedChart o φ) (i : P.ι) {z : Coord} (hz : z ∈ domain φ)
    (ξ : Fin 4 → ℝ) (a ϕ : Fin 4 → 𝔸) (ℓ : 𝔸 →ₗ[ℝ] ℝ) :
    let v := linearization g F φ i z ((0, fun μ ν => ξ μ • a ν), (0, fun μ ν => ξ μ • ϕ ν))
    let γ := (gram g φ z)⁻¹
    (1 / 2) * ∑ μ, ∑ ν, ∑ κ, ∑ l, γ μ κ * γ ν l * (ℓ (v.1 μ ν) * ℓ (v.1 κ l)) +
        ℓ v.2.1 ^ 2 + ℓ v.2.2 ^ 2 =
      (∑ μ, ∑ ν, γ μ ν * (ξ μ * ξ ν)) *
        ∑ μ, ∑ ν, γ μ ν * (ℓ (a μ) * ℓ (a ν) + ℓ (ϕ μ) * ℓ (ϕ ν)) := by
  obtain ⟨e, -, he⟩ := exists_coframe g hφ
  obtain ⟨hdet, hG⟩ := he z hz
  have h := normSq_symbol (J := (e z)ᵀ) (by rwa [det_transpose]) ξ (ℓ ∘ a) (ℓ ∘ ϕ)
  rw [transpose_transpose, hG] at h
  have hm := map_linearisationSymbol ℓ (gram g φ z) ξ (a, ϕ)
  simp only [linearization_eq_symbol]
  simp only [hm, Function.comp_apply] at h
  exact h

end ChecksLaplacianSymbol

end
