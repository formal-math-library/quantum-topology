import Canon.Analysis.Complex.TopologicalRecursion.Airy
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section

open TopologicalRecursion RandomMatrix

namespace TopologicalRecursion.AirySanity

/-- Characterisation: the Airy curve is exactly the image of its rational parametrization. -/
theorem airyCurve_eq_range : airyCurveLocus = Set.range airyParametrization := by
  ext ⟨a, b⟩
  constructor
  · intro h
    have h' : b ^ 2 - a = 0 := h
    exact ⟨b, Prod.ext (sub_eq_zero.1 h') rfl⟩
  · rintro ⟨p, hp⟩
    simp only [airyParametrization, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    show p ^ 2 - p ^ 2 = 0
    exact sub_self _

/-- Instance and non-instance: `(x, y) = (4, -2)` lies on `y² = x`, while `(-2, 4)` does not. -/
theorem airyCurve_mem_not_mem :
    ((4 : ℂ), (-2 : ℂ)) ∈ airyCurveLocus ∧ ((-2 : ℂ), (4 : ℂ)) ∉ airyCurveLocus := by
  refine ⟨?_, ?_⟩
  · show (-2 : ℂ) ^ 2 - 4 = 0
    norm_num
  · show ¬ ((4 : ℂ) ^ 2 - (-2) = 0)
    norm_num

/-- `x(2) = 4`, `y(2) = 2`. -/
theorem airyParametrization_two : airyParametrization 2 = (4, 2) := by
  norm_num [airyParametrization]

/-- Characterisation: the parametrization is injective (a point of the curve determines `p = y`). -/
theorem airyParametrization_injective : Function.Injective airyParametrization :=
  fun _ _ h => congrArg Prod.snd h

/-- Agreement: the spectral curve's `(x(p), y(p))` is the rational parametrization, its branch
point is `a = 0`, and the conjugate point is `p̄ = -p`. -/
theorem airySpectralCurve_param (p : ℂ) :
    (airySpectralCurve.x p, airySpectralCurve.y p) = airyParametrization p ∧
      airySpectralCurve.branchPoint () = 0 ∧
      (airySpectralCurve.branchChart ()).conj p = -p :=
  ⟨rfl, rfl, rfl⟩

/-- `ω(q) = (y(q) - y(q̄)) dx(q) = 4 q² dq`. -/
theorem airySpectralCurve_vertex (z : ℂ) : airySpectralCurve.vertex () z = 4 * z ^ 2 := by
  show (z - -z) * (2 * z) = 4 * z ^ 2
  ring

/-- The Bergman kernel is that of the sphere, `B(p, q) = dp dq / (p - q)²`, i.e. the
stored coefficient times `x'(p) x'(q) = 2p · 2q` is `1 / (p - q)²` away from the junk values. -/
theorem airySpectralCurve_bergman (p q : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q) :
    airySpectralCurve.bergman p q * (2 * p) * (2 * q) = ((p - q) ^ 2)⁻¹ := by
  have h : p - q ≠ 0 := sub_ne_zero.2 hpq
  show ((p - q) ^ 2 * (2 * p) * (2 * q))⁻¹ * (2 * p) * (2 * q) = ((p - q) ^ 2)⁻¹
  field_simp

end TopologicalRecursion.AirySanity

namespace RandomMatrix.AirySanity

/-- The test matrix `diag(1, 2)`. -/
def lamD : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]

/-- `diag(1, 2)⁻¹ = diag(1, 1/2)`. -/
theorem lamD_inv : lamD⁻¹ = Matrix.diagonal ![1, 1 / 2] := by
  refine Matrix.inv_eq_left_inv ?_
  rw [lamD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> norm_num

/-- For `Λ = diag(1, 2)`, `t_1 = 3/4` and `t_2 = 5/8`. -/
theorem kontsevichTimes_lamD : kontsevichTimes lamD 1 = 3 / 4 ∧ kontsevichTimes lamD 2 = 5 / 8 := by
  simp only [kontsevichTimes, lamD_inv, Matrix.diagonal_pow, Matrix.trace_diagonal,
    Fin.sum_univ_two, Pi.pow_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Degenerate: for `N = 0` every Kontsevich time vanishes. -/
theorem kontsevichTimes_zero_size (Λ : Matrix (Fin 0) (Fin 0) ℂ) (k : ℕ) :
    kontsevichTimes Λ k = 0 := by
  simp [kontsevichTimes]

/-- Agreement: for Hermitian `Λ`, `t_1` is the shift `kontsevichShift Λ` of the Kontsevich
integral. -/
theorem kontsevichTimes_one {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℂ) (hΛ : Λ.IsHermitian) :
    (kontsevichShift Λ : ℂ) = kontsevichTimes Λ 1 := by
  have h : star (Λ⁻¹).trace = (Λ⁻¹).trace := by
    rw [← Matrix.trace_conjTranspose, hΛ.inv.eq]
  have h2 : star ((N : ℂ)⁻¹ * (Λ⁻¹).trace) = (N : ℂ)⁻¹ * (Λ⁻¹).trace := by
    rw [star_mul', h]
    simp
  rw [kontsevichShift, kontsevichTimes, pow_one]
  exact Complex.conj_eq_iff_re.mp h2

/-- Characterisation (constant term): for invertible `Λ`, the value at `0` of the first coordinate
of the rational parametrization (10-72) is the constant term `-½ t_2` of `y(z)` in the times. -/
theorem kontsevichTimesCurve_constantCoeff {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℂ)
    (hΛ : IsUnit Λ.det) :
    (kontsevichParametrization Λ 0).1 =
      PowerSeries.constantCoeff (kontsevichTimesCurve (kontsevichTimes Λ)).2 := by
  have hneg : (-Λ)⁻¹ = -Λ⁻¹ :=
    Matrix.inv_eq_left_inv (by rw [neg_mul_neg, Matrix.nonsing_inv_mul _ hΛ])
  have hmk : ∀ f : ℕ → ℂ, PowerSeries.constantCoeff (PowerSeries.mk f) = f 0 := fun f => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
  simp only [kontsevichParametrization, kontsevichTimesCurve, kontsevichTimes, zero_smul,
    zero_sub, hneg, map_sub, map_mul, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
    hmk, zero_add, neg_mul, Matrix.trace_neg, sq]
  ring

open scoped Matrix.Norms.Operator in
/-- `Tr((z - Λ)⁻¹ Λ⁻¹) = -Σ_k Tr(Λ⁻ᵏ⁻²) zᵏ` for small `z`. -/
theorem hasSum_trace_resolvent {N : ℕ} {Λ : Matrix (Fin N) (Fin N) ℂ} (hΛ : IsUnit Λ.det) :
    ∀ᶠ z in nhds (0 : ℂ), HasSum (fun k : ℕ => -((Λ⁻¹ ^ (k + 2)).trace * z ^ k))
      ((z • (1 : Matrix (Fin N) (Fin N) ℂ) - Λ)⁻¹ * Λ⁻¹).trace := by
  have hc : Continuous fun z : ℂ => ‖z • Λ⁻¹‖ := by fun_prop
  filter_upwards [hc.continuousAt.eventually_lt_const (u := 1) (by simp)] with z hz
  obtain ⟨S, hs, hS⟩ : ∃ S, HasSum (fun k : ℕ => (z • Λ⁻¹) ^ k) S ∧ (1 - z • Λ⁻¹) * S = 1 :=
    ⟨_, (summable_geometric_of_norm_lt_one hz).hasSum, mul_neg_geom_series _ hz⟩
  have hinv : (z • (1 : Matrix (Fin N) (Fin N) ℂ) - Λ)⁻¹ = -(S * Λ⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    have h1 : z • (1 : Matrix (Fin N) (Fin N) ℂ) - Λ = -(Λ * (1 - z • Λ⁻¹)) := by
      rw [mul_sub, mul_one, mul_smul_comm, Matrix.mul_nonsing_inv _ hΛ, neg_sub]
    rw [h1, neg_mul_neg, mul_assoc, ← mul_assoc (1 - z • Λ⁻¹), hS, one_mul,
      Matrix.mul_nonsing_inv _ hΛ]
  have h : HasSum (fun k : ℕ => -((z • Λ⁻¹) ^ k * Λ⁻¹ ^ 2).trace) (-(S * Λ⁻¹ ^ 2).trace) :=
    ((hs.mul_right (Λ⁻¹ ^ 2)).map (Matrix.traceAddMonoidHom (Fin N) ℂ)
      continuous_id.matrix_trace).neg
  rw [hinv, neg_mul, Matrix.trace_neg, mul_assoc, ← sq]
  simpa only [smul_pow, smul_mul_assoc, ← pow_add, Matrix.trace_smul, smul_eq_mul,
    mul_comm (z ^ _)] using h

/-- Agreement: the Kontsevich curve in the times is the expansion at `z = 0` of the rational
parametrization `kontsevichParametrization Λ`, with the two coordinates exchanged.
Catalogue: qt-def-kontsevich-times. -/
theorem hasSum_kontsevichTimesCurve {N : ℕ} {Λ : Matrix (Fin N) (Fin N) ℂ} (hΛ : Λ.IsHermitian)
    (hdet : IsUnit Λ.det) :
    ∀ᶠ z in nhds (0 : ℂ),
      HasSum (fun k => PowerSeries.coeff k (kontsevichTimesCurve (kontsevichTimes Λ)).2 * z ^ k)
        (kontsevichParametrization Λ z).1 ∧
      HasSum (fun k => PowerSeries.coeff k (kontsevichTimesCurve (kontsevichTimes Λ)).1 * z ^ k)
        (kontsevichParametrization Λ z).2 := by
  filter_upwards [hasSum_trace_resolvent hdet] with z hz
  constructor
  · have h : HasSum _ (kontsevichParametrization Λ z).1 :=
      (hasSum_ite_eq (1 : ℕ) z).add (hz.mul_left (2 * N : ℂ)⁻¹)
    convert h using 2 with k
    simp only [kontsevichTimesCurve, kontsevichTimes, map_sub, PowerSeries.coeff_X,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, mul_inv]
    split_ifs with hk
    · subst hk; ring
    · ring
  · have h : HasSum _ (kontsevichParametrization Λ z).2 :=
      (hasSum_ite_eq (2 : ℕ) (z ^ 2)).add (hasSum_ite_eq (0 : ℕ) (kontsevichShift Λ : ℂ))
    convert h using 2 with k
    rw [kontsevichTimes_one Λ hΛ]
    simp only [kontsevichTimesCurve, map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_C]
    split_ifs with h1 h2 h2
    · omega
    · subst h1; ring
    · subst h2; ring
    · ring

/-- The linear coefficient of `y(z)` is `1 - t_3/2`. -/
theorem kontsevichTimesCurve_coeff_one (t : ℕ → ℂ) :
    PowerSeries.coeff 1 (kontsevichTimesCurve t).2 = 1 - t 3 / 2 := by
  simp only [kontsevichTimesCurve, map_sub, PowerSeries.coeff_one_X, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk]
  ring

/-- Degenerate: with all times zero the curve is `x(z) = z²`, `y(z) = z`. -/
theorem kontsevichTimesCurve_zero :
    kontsevichTimesCurve 0 = (PowerSeries.X ^ 2, PowerSeries.X) := by
  refine Prod.ext ?_ (PowerSeries.ext fun n => ?_)
  · simp [kontsevichTimesCurve]
  · simp [kontsevichTimesCurve]

/-- With all times zero the Kontsevich curve is the Airy curve.
Catalogue: qt-def-kontsevich-times. -/
theorem kontsevichTimesCurve_zero_airy (z : ℂ) :
    HasSum (fun k => PowerSeries.coeff k (kontsevichTimesCurve 0).1 * z ^ k)
        (airyParametrization z).1 ∧
      HasSum (fun k => PowerSeries.coeff k (kontsevichTimesCurve 0).2 * z ^ k)
        (airyParametrization z).2 := by
  rw [kontsevichTimesCurve_zero]
  have h1 : HasSum _ (airyParametrization z).1 := hasSum_ite_eq (2 : ℕ) (z ^ 2)
  have h2 : HasSum _ (airyParametrization z).2 := hasSum_ite_eq (1 : ℕ) z
  constructor
  · convert h1 using 2 with k
    rw [PowerSeries.coeff_X_pow]
    split_ifs with hk
    · simp [hk]
    · simp
  · convert h2 using 2 with k
    rw [PowerSeries.coeff_X]
    split_ifs with hk
    · simp [hk]
    · simp

/-- On genuine times `t_k = k`: the linear coefficient of `y(z) = z - ½ Σ t_{k+2} zᵏ` is
`1 - t_3/2 = -1/2`. Catches a series built from the wrong times (`t_{k+1}` gives `0`, a flipped
sign gives `5/2`); constant times such as `t = 0` cannot tell the index apart.
Catalogue: qt-def-kontsevich-times. -/
theorem kontsevichTimesCurve_coeff_one_natTimes :
    PowerSeries.coeff 1 (kontsevichTimesCurve (fun k => (k : ℂ))).2 = -1 / 2 := by
  rw [kontsevichTimesCurve_coeff_one]
  norm_num

end RandomMatrix.AirySanity

end

attribute [local simp] RandomMatrix.kontsevichTimesCurve
