/-
Tests of the non-perturbative kernels.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel
import Canon.Lemmas.FurtherTheory.FigureEightCurve.Root
import Canon.Lemmas.FurtherTheory.FinitePart.Series
import Canon.Lemmas.FurtherTheory.RamifiedRoot.ThetaArgument
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.ArctanFamily
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.KernelSeries
import Canon.Lemmas.FurtherNotions.ArctanSegment.Pair
import Canon.Lemmas.FurtherNotions.ArctanSemicircle.Kernel
import Canon.Lemmas.FurtherNotions.FigureEightComplete
import Canon.Lemmas.FurtherNotions.InversionForms
import Canon.Lemmas.FurtherNotions.ThetaCell
import Canon.Lemmas.FurtherNotions.ThetaModular
import Canon.Lemmas.FurtherNotions.TorusSegment
import Canon.Lemmas.FurtherNotions.TrefoilCurve.Kernel
import Canon.Lemmas.FurtherNotions.FigureEightInversion
import Mathlib.Analysis.Complex.CoveringMap
import Canon.Lemmas.AdditionalLemmas.TopologicalRecursion.EvalNeg
import Canon.Lemmas.AdditionalLemmas.AiryCorrection

/-!
# The non-perturbative kernels and the involution

The curves of the figure-eight knot and of the trefoil knot have their involutions.  The argument of
the theta functions is characterised, and it is the one that the sum over the filling fractions and
the modular transformations ask for.  The square root is unique up to a sign, and it exists on the
curve of the figure-eight knot.  On the curve of the trefoil knot all kernels are computed, on a
ramified curve of genus zero the first coefficients of the kernel and of its square root; near the
ramification point that of the kernel is the one of Airy's equation.  On a curve of genus one the
number of the kernel is made of theta functions, where the prime form is the odd one, and the first
coefficient of its series is that of Borot and Eynard.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold ContDiff Real

namespace TopologicalRecursion.NonperturbativeKernelSanity

section FigureEight

open FurtherTheory.FigureEightCurve FurtherNotions.FigureEightInversion

/-- On the curve of the figure-eight knot the product of the two symmetries is the involution. -/
theorem isInversion_figureEight : IsInversion meridianSq longitude inversion :=
  isInversion

/-- The curve has a point over `m² = 2`. -/
theorem exists_sq_eq_poly_two : ∃ w : ℂ, w ^ 2 = poly 2 ∧ w ^ 2 = -7 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-7 : ℂ) two_pos
  exact ⟨w, hw.trans (by norm_num [poly]), hw⟩

/-- The exchange of the sheets, which inverts `ℓ` and keeps `m²`, is not the involution. -/
theorem not_isInversion_sheetSwap : ¬IsInversion meridianSq longitude sheetSwap := fun h => by
  obtain ⟨w, hw, -⟩ := exists_sq_eq_poly_two
  have h1 := h.map_x (point (2, w) hw)
  rw [meridianSq_sheetSwap, meridianSq_point] at h1
  norm_num at h1

/-- The exchange of the pieces, which inverts `m²` and keeps `ℓ`, is not the involution. -/
theorem not_isInversion_flip : ¬IsInversion meridianSq longitude flip := fun h => by
  obtain ⟨w, hw, hw'⟩ := exists_sq_eq_poly_two
  have h1 := h.map_ℓ (point (2, w) hw)
  rw [longitude_flip, longitude_point, ← eq_inv_of_mul_eq_one_right
    (longitudeValue_mul_neg two_ne_zero hw)] at h1
  have h2 : w = 0 := by
    simp only [longitudeValue] at h1
    linear_combination 4 / 3 * h1
  norm_num [h2] at hw'

end FigureEight

/-- The quarter turn of the plane inverts `(s² - 1) / (s² + 1)`, but it is no involution. -/
theorem not_isInversion_quarterTurn :
    let f : ℂ → ℂ := fun s => (s ^ 2 - 1) / (s ^ 2 + 1)
    (∀ s, f (Complex.I * s) = (f s)⁻¹) ∧ ¬IsInversion f f (Complex.I * ·) := by
  refine ⟨fun s => ?_, fun h => ?_⟩
  · simp only [inv_div, mul_pow, Complex.I_sq]
    rw [← neg_div_neg_eq]
    congr 1 <;> ring
  · have h1 := congrArg Complex.re (h.involutive 1)
    norm_num at h1

/-- The branches of `log ℓ` along a path differ by the integral multiples of `2πi`. -/
theorem isLogBranch_iff {X : Type*} {ℓ : X → ℂ} {γ : ℝ → X} {v v' : ℝ → ℂ}
    (hv : IsLogBranch ℓ γ v) : IsLogBranch ℓ γ v' ↔
      ∃ n : ℤ, ∀ t ∈ Icc (0 : ℝ) 1, v' t = v t + n * (2 * π * Complex.I) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((h.2 0 h0).trans (hv.2 0 h0).symm)
    refine ⟨n, Complex.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc h.1
      (hv.1.add continuousOn_const) (fun t ht => Subtype.ext ?_) h0 hn⟩
    exact (h.2 t ht).trans ((hv.2 t ht).symm.trans (Complex.exp_eq_exp_iff_exists_int.2
      ⟨-n, by push_cast; ring⟩))
  · rintro ⟨n, h⟩
    exact ⟨(hv.1.add continuousOn_const).congr h, fun t ht => by
      rw [h t ht, ← hv.2 t ht]
      exact Complex.exp_eq_exp_iff_exists_int.2 ⟨n, rfl⟩⟩

section Inversion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X} {σ σ' : X → X}

/-- A spectral curve has at most one such involution. -/
theorem eq_of_isInversion (S : EynardOrantin.SpectralCurve x ℓ A B) (h : IsInversion x ℓ σ)
    (h' : IsInversion x ℓ σ') : σ' = σ :=
  FurtherNotions.InversionForms.eq_of_isInversion S.exists_finite_injOn h h'

/-- As `u` and `v` change their signs, `v du` has the same integral along the image of a path that
avoids the zeros and poles of `m²`. -/
theorem integral_action_comp (S : EynardOrantin.SpectralCurve x ℓ A B) (h : IsInversion x ℓ σ)
    {γ : ℝ → X} (v : ℝ → ℂ) (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hx : ∀ t, x (γ t) ≠ 0 ∧
      AnalyticAt ℂ (x ∘ (chartAt ℂ (γ t)).symm) (chartAt ℂ (γ t) (γ t))) :
    ∫ t in (0 : ℝ)..1, -v t * formAlong S.du (σ ∘ γ) t =
      ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t := by
  have h1 : ∀ (δ : ℝ → X) t, formAlong S.du δ t = formAlong (dlog x) δ t / 2 := fun δ t =>
    div_mul_eq_mul_div _ _ _
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h2 := FurtherNotions.InversionForms.formAlong_dlog_comp h (hx t).2.differentiableAt (hx t).1
    hγ.continuous.continuousAt (((contMDiffAt_iff.1 (hγ t)).2.contDiffAt (by simp)).differentiableAt
      (by simp))
  simp only [h1, h2]
  ring

end Inversion

section Argument

open FurtherNotions.ThetaCell

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsUnit (τ.map Complex.im).det)
include hτ

/-- If `(b - τ a) / (2πiħ)` is `r - τ s` with real `r` and `s`, the argument of the theta functions
has their fractional parts instead. -/
theorem thetaArgument_eq_fract {a b : Fin g → ℂ} {ħ : ℂ} {r s : Fin g → ℝ}
    (h : (2 * π * Complex.I * ħ)⁻¹ • (b - τ.mulVec a) =
      (fun i => (r i : ℂ)) - τ.mulVec fun i => (s i : ℂ)) :
    thetaArgument τ a b ħ = (fun i => ((Int.fract (r i) : ℝ) : ℂ)) -
      τ.mulVec fun i => ((Int.fract (s i) : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := coordinates_cell hτ r s
  have h3 := congrFun h2
  rw [cell] at h1 h3
  simp only [thetaArgument, h, h1, h3]

/-- For real vectors `α = a / (2πiħ)` and `β = b / (2πiħ)` the argument is
`frac β - τ frac α`. -/
theorem thetaArgument_real {ħ : ℂ} (hħ : ħ ≠ 0) (α β : Fin g → ℝ) :
    thetaArgument τ (fun i => 2 * π * Complex.I * ħ * α i)
      (fun i => 2 * π * Complex.I * ħ * β i) ħ =
        (fun i => ((Int.fract (β i) : ℝ) : ℂ)) -
          τ.mulVec fun i => ((Int.fract (α i) : ℝ) : ℂ) := by
  refine thetaArgument_eq_fract hτ (r := β) (s := α) ?_
  rw [inv_smul_eq_iff₀ (mul_ne_zero Complex.two_pi_I_ne_zero hħ), smul_sub, ← Matrix.mulVec_smul]
  rfl

/-- If the integrals are multiples of `2π² / ς`, then at `ħ = iπ / k` the real vectors are
`-k n / ς` and `-k m / ς`. -/
theorem thetaArgument_of_quantised {ς k : ℤ} (hς : ς ≠ 0) (hk : k ≠ 0) (m n : Fin g → ℤ) :
    thetaArgument τ (fun i => 2 * π ^ 2 / ς * m i) (fun i => 2 * π ^ 2 / ς * n i)
        (π * Complex.I / k) =
      (fun i => ((Int.fract (-(k * n i : ℝ) / ς) : ℝ) : ℂ)) -
        τ.mulVec fun i => ((Int.fract (-(k * m i : ℝ) / ς) : ℝ) : ℂ) := by
  have h : ∀ c : ℤ, (2 * π ^ 2 / ς * c : ℂ) =
      2 * π * Complex.I * (π * Complex.I / k) * (-(k * c : ℝ) / ς : ℝ) := fun c => by
    have h1 : (ς : ℂ) ≠ 0 := by exact_mod_cast hς
    have h2 : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    push_cast
    field_simp
    linear_combination (c : ℂ) * Complex.I_sq
  simp only [h]
  refine thetaArgument_real hτ (div_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero) ?_) _ _
  · exact_mod_cast Real.pi_ne_zero
  · exact_mod_cast hk

/-- So the argument depends on `k` modulo `ς` only. -/
theorem thetaArgument_eq_of_modEq {ς k k' : ℤ} (hς : ς ≠ 0) (hk : k ≠ 0) (hk' : k' ≠ 0)
    (h : k ≡ k' [ZMOD ς]) (m n : Fin g → ℤ) :
    thetaArgument τ (fun i => 2 * π ^ 2 / ς * m i) (fun i => 2 * π ^ 2 / ς * n i)
        (π * Complex.I / k') =
      thetaArgument τ (fun i => 2 * π ^ 2 / ς * m i) (fun i => 2 * π ^ 2 / ς * n i)
        (π * Complex.I / k) := by
  obtain ⟨l, hl⟩ := h.dvd
  have h1 : ∀ c : ℤ, Int.fract (-(k' * c : ℝ) / ς) = Int.fract (-(k * c : ℝ) / ς) := fun c => by
    refine Int.fract_eq_fract.2 ⟨-(l * c), ?_⟩
    have h2 : (ς : ℝ) ≠ 0 := by exact_mod_cast hς
    have h3 : (k' : ℝ) - k = ς * l := by exact_mod_cast hl
    field_simp
    push_cast
    linear_combination (-c : ℝ) * h3
  simp only [thetaArgument_of_quantised hτ hς hk, thetaArgument_of_quantised hτ hς hk', h1]

/-- The argument is the vector of the cell that is congruent to `(b - τ a) / (2πiħ)` modulo the
periods. -/
theorem eq_thetaArgument_iff {a b z : Fin g → ℂ} {ħ : ℂ} : z = thetaArgument τ a b ħ ↔
    (∃ r s : Fin g → ℝ, (∀ i, r i ∈ Ico 0 1 ∧ s i ∈ Ico 0 1) ∧
      z = (fun i => (r i : ℂ)) - τ.mulVec fun i => (s i : ℂ)) ∧
      ∃ m n : Fin g → ℤ, z = (2 * π * Complex.I * ħ)⁻¹ • (b - τ.mulVec a) +
        ((fun i => (m i : ℂ)) - τ.mulVec fun i => (n i : ℂ)) := by
  obtain ⟨r, s, h⟩ := exists_eq_cell hτ ((2 * π * Complex.I * ħ)⁻¹ • (b - τ.mulVec a))
  have h0 : ∀ m n : Fin g → ℤ, (fun i => (m i : ℂ)) - τ.mulVec (fun i => (n i : ℂ)) =
      cell τ (fun i => m i) fun i => n i := fun m n => by simp [cell]
  have h1 : thetaArgument τ a b ħ = cell τ (fun i => Int.fract (r i)) fun i => Int.fract (s i) :=
    thetaArgument_eq_fract hτ h
  simp only [h1, h, h0, cell_add]
  constructor
  · rintro rfl
    refine ⟨⟨_, _, fun i => ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, Int.fract_nonneg _,
      Int.fract_lt_one _⟩, rfl⟩, fun i => -⌊r i⌋, fun i => -⌊s i⌋, ?_⟩
    congr 1 <;> funext i <;> simp [Int.fract, sub_eq_add_neg]
  · rintro ⟨⟨r', s', h2, rfl⟩, m, n, h3⟩
    obtain ⟨rfl, rfl⟩ := cell_injective hτ h3
    refine congrArg₂ (cell τ) (funext fun i => ?_) (funext fun i => ?_)
    · exact (Int.fract_eq_iff.2 ⟨(h2 i).1.1, (h2 i).1.2, -m i, by simp⟩).symm
    · exact (Int.fract_eq_iff.2 ⟨(h2 i).2.1, (h2 i).2.2, -n i, by simp⟩).symm

open Matrix in
/-- The theta function at this argument comes from the sum of `exp (ħ⁻² F₀)` over the filling
fractions in `ħ ℤ^g`, for a quadratic function `F₀` with second derivatives `2πi τ` and with the
gradient `b + 2πiħ c` at the filling fraction `a / (2πi)`: up to the exponential of a linear
function of `c` this sum is the theta function at `ζ + c`. -/
theorem exists_sum_fillingFractions_add (hs : τ.transpose = τ) (a b : Fin g → ℂ) {ħ : ℂ}
    (hħ : ħ ≠ 0) : ∃ (C : ℂ) (l : Fin g → ℂ), C ≠ 0 ∧ ∀ c : Fin g → ℂ, ∑' n : Fin g → ℤ,
      (let x : Fin g → ℂ := fun i => ħ * n i - a i / (2 * π * Complex.I)
      Complex.exp (((b + (2 * π * Complex.I * ħ) • c) ⬝ᵥ x +
        2 * π * Complex.I * (x ⬝ᵥ τ *ᵥ x) / 2) / ħ ^ 2)) =
        C * Complex.exp (l ⬝ᵥ c) *
          RiemannSurface.thetaWithCharacteristic τ 0 0 (thetaArgument τ a b ħ + c) := by
  obtain ⟨-, m, k, h⟩ := (eq_thetaArgument_iff hτ (a := a) (b := b) (ħ := ħ)).1 rfl
  set ζ := thetaArgument τ a b ħ
  have hc : 2 * π * Complex.I ≠ 0 := Complex.two_pi_I_ne_zero
  have hsymm : ∀ x y : Fin g → ℂ, x ⬝ᵥ τ *ᵥ y = y ⬝ᵥ τ *ᵥ x := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  obtain ⟨α, rfl⟩ : ∃ α : Fin g → ℂ, a = (2 * π * Complex.I * ħ) • α :=
    ⟨(2 * π * Complex.I * ħ)⁻¹ • a, (smul_inv_smul₀ (mul_ne_zero hc hħ) a).symm⟩
  obtain ⟨w, rfl⟩ : ∃ w : Fin g → ℂ, b = (2 * π * Complex.I * ħ) • (w + τ *ᵥ α) :=
    ⟨(2 * π * Complex.I * ħ)⁻¹ • b - τ *ᵥ α, by
      rw [sub_add_cancel, smul_inv_smul₀ (mul_ne_zero hc hħ)]⟩
  rw [mulVec_smul, ← smul_sub, inv_smul_smul₀ (mul_ne_zero hc hħ), add_sub_cancel_right] at h
  set K : Fin g → ℂ := fun i => k i
  set M : Fin g → ℂ := fun i => m i
  have hw : w = ζ - M + τ *ᵥ K := by
    rw [h]
    abel
  refine ⟨Complex.exp (-(π * Complex.I * (K ⬝ᵥ τ *ᵥ K)) - 2 * π * Complex.I * (ζ ⬝ᵥ K) -
    2 * π * Complex.I * (w ⬝ᵥ α) - π * Complex.I * (α ⬝ᵥ τ *ᵥ α)),
    -(2 * π * Complex.I) • (K + α), Complex.exp_ne_zero _, fun c => ?_⟩
  rw [RiemannSurface.thetaWithCharacteristic,
    ← (Equiv.addRight k).tsum_eq (RiemannSurface.thetaTerm τ 0 0 (ζ + c)), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  set N : Fin g → ℂ := fun i => n i
  have hx : (fun i => ħ * (n i : ℂ) - ((2 * π * Complex.I * ħ) • α) i / (2 * π * Complex.I)) =
      ħ • (N - α) := by
    funext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, N]
    field_simp
  have hNK : (fun i => (((Equiv.addRight k) n i : ℤ) : ℂ) + (0 : Fin g → ℂ) i) = N + K := by
    funext i
    simp [N, K]
  have hMN : M ⬝ᵥ N = ((∑ i, m i * n i : ℤ) : ℂ) := by
    simp [dotProduct, M, N]
  simp only [hx, RiemannSurface.thetaTerm, hNK, add_zero]
  rw [← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-∑ i, m i * n i, ?_⟩
  rw [Int.cast_neg, ← hMN, hw]
  simp only [smul_dotProduct, dotProduct_smul, mulVec_smul, mulVec_sub, mulVec_add, add_dotProduct,
    dotProduct_add, sub_dotProduct, dotProduct_sub, smul_eq_mul, neg_smul, neg_dotProduct]
  rw [dotProduct_comm (τ *ᵥ α), dotProduct_comm (τ *ᵥ K), dotProduct_comm (τ *ᵥ α),
    dotProduct_comm (τ *ᵥ K), hsymm α N, hsymm K N, dotProduct_comm K c, dotProduct_comm α c]
  field_simp
  ring

open Matrix in
/-- The theta function at this argument is a multiple of the sum of `exp (ħ⁻² F₀)` over the filling
fractions in `ħ ℤ^g`, for a quadratic function `F₀` with gradient `b` and second derivatives `2πi τ`
at the filling fraction `a / (2πi)`. -/
theorem exists_sum_fillingFractions (hs : τ.transpose = τ) (a b : Fin g → ℂ) {ħ : ℂ} (hħ : ħ ≠ 0) :
    ∃ C : ℂ, C ≠ 0 ∧ ∑' n : Fin g → ℤ,
      (let x : Fin g → ℂ := fun i => ħ * n i - a i / (2 * π * Complex.I)
      Complex.exp ((b ⬝ᵥ x + 2 * π * Complex.I * (x ⬝ᵥ τ *ᵥ x) / 2) / ħ ^ 2)) =
        C * RiemannSurface.thetaWithCharacteristic τ 0 0 (thetaArgument τ a b ħ) := by
  obtain ⟨C, l, hC, h⟩ := exists_sum_fillingFractions_add hτ hs a b hħ
  exact ⟨C, hC, by simpa using h 0⟩

omit hτ in
open Matrix in
/-- With the cycles `A` and `B` interchanged, as we read the argument on p. 25 of the source, this
fails in Lean: for `a = 0` and `b = πiħ` the sum vanishes where the theta function is taken at `0`. -/
theorem not_exists_sum_fillingFractions_interchanged {ħ : ℂ} (hħ : ħ ≠ 0) :
    ¬∀ a b : Fin 1 → ℂ, ∃ (C : ℂ) (l : Fin 1 → ℂ), C ≠ 0 ∧ ∀ c : Fin 1 → ℂ, ∑' n : Fin 1 → ℤ,
      (let x : Fin 1 → ℂ := fun i => ħ * n i - a i / (2 * π * Complex.I)
      Complex.exp (((b + (2 * π * Complex.I * ħ) • c) ⬝ᵥ x +
        2 * π * Complex.I * (x ⬝ᵥ !![Complex.I] *ᵥ x) / 2) / ħ ^ 2)) =
        C * Complex.exp (l ⬝ᵥ c) * RiemannSurface.thetaWithCharacteristic !![Complex.I] 0 0
          (thetaArgument !![Complex.I] b a ħ + c) := by
  intro h
  have hI : IsUnit ((!![Complex.I] : Matrix (Fin 1) (Fin 1) ℂ).map Complex.im).det := by simp
  have hs : (!![Complex.I] : Matrix (Fin 1) (Fin 1) ℂ).transpose = !![Complex.I] := by
    ext i j
    fin_cases i; fin_cases j; rfl
  have h2 : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.2 (by norm_num)
  obtain ⟨C, l, hC, h⟩ := h (fun _ => 2 * π * Complex.I * ħ * (0 : ℝ))
    fun _ => 2 * π * Complex.I * ħ * (1 / 2 : ℝ)
  obtain ⟨C', l', -, h'⟩ := exists_sum_fillingFractions_add hI hs
    (fun _ => 2 * π * Complex.I * ħ * (0 : ℝ)) (fun _ => 2 * π * Complex.I * ħ * (1 / 2 : ℝ)) hħ
  have h3 := (h fun _ => Complex.I / 2).symm.trans (h' fun _ => Complex.I / 2)
  rw [thetaArgument_real hI hħ (fun _ => 1 / 2) fun _ => 0,
    thetaArgument_real hI hħ (fun _ => 0) fun _ => 1 / 2, SquareLatticeTheta.eq_jacobiTheta₂,
    SquareLatticeTheta.eq_jacobiTheta₂] at h3
  have h4 : jacobiTheta₂ 0 Complex.I ≠ 0 := by
    simpa using FurtherTheory.jacobiTheta₂_ofReal_ne_zero 0
  simp only [h2, Int.fract_zero, Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct,
    Finset.univ_unique, Finset.sum_singleton, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Pi.zero_apply, add_zero, Complex.ofReal_zero, mul_zero, sub_zero] at h3
  rw [show (0 : ℂ) - Complex.I * (1 / 2 : ℝ) + Complex.I / 2 = 0 by push_cast; ring,
    show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl, SquareLatticeTheta.jacobiTheta₂_half_periods,
    mul_zero] at h3
  exact mul_ne_zero (mul_ne_zero hC (Complex.exp_ne_zero _)) h4 h3

end Argument

section Modular

open Matrix SymplecticGroup

/-- In another symplectic basis of cycles the argument is multiplied by the factor of the Abel map,
up to periods.  So the kernel has modular properties. -/
theorem thetaArgument_changeOfCycles {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (M : symplecticGroup (Fin g) ℤ) (hτ : τ.IsSymm) (hp : (τ.map Complex.im).PosDef)
    (a b : Fin g → ℂ) (ħ : ℂ) :
    ∃ m n : Fin g → ℤ, thetaArgument (modularPeriodMatrix τ M)
        (fun i => changeOfCycles M (Sum.elim a b) (Sum.inl i))
        (fun i => changeOfCycles M (Sum.elim a b) (Sum.inr i)) ħ =
      abelFactor τ M *ᵥ thetaArgument τ a b ħ +
        ((fun i => (m i : ℂ)) - modularPeriodMatrix τ M *ᵥ fun i => (n i : ℂ)) := by
  obtain ⟨m, n, h⟩ := exists_thetaArgument_changeOfCycles M hτ hp a b ħ
  exact ⟨m, n, h.trans (by simp [FurtherNotions.ThetaCell.cell])⟩

end Modular

section PartitionFunction

open FurtherTheory RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}
  (S : EynardOrantin.SpectralCurve x ℓ A B) {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
  {vA vB : Fin g → ℝ → ℂ} {N : ℕ} {γ : Fin N → ℝ → X} {v : Fin N → ℝ → ℂ}

/-- The forms and the matrix that the kernels are made of are the period data of the curve. -/
theorem isPeriodData_iff :
    IsPeriodData A B η τ ↔ η = normalisedForm S ∧ τ = periodMatrix A B (normalisedForm S) := by
  have key {η τ} (h : IsPeriodData A B η τ) :
      η = normalisedForm S ∧ τ = periodMatrix A B (normalisedForm S) := by
    rw [normalisedForm_eq S h, Marking.periodMatrix_eq h]
    exact ⟨rfl, rfl⟩
  refine ⟨key, ?_⟩
  obtain ⟨η', τ', h⟩ := Marking.exists_isPeriodData S.isMarking
  rintro ⟨rfl, rfl⟩
  rwa [← (key h).2, ← (key h).1]

variable (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i))
  (hv : ∀ k, IsLogBranch ℓ (γ k) (v k)) (μ ν : Fin g → ℂ) (ħ : ℂ)

/-- Whatever the free energies of the curve are, the kernel is the quotient of the partition
functions of the changed curve and of the curve. -/
theorem kernel_eq_quotient (F : ℕ → ℂ) :
    nonperturbativeKernel S h hv μ ν ħ = partitionFunction S vA vB μ ν F ħ γ v *
      (partitionFunction S vA vB μ ν F ħ ![] ![])⁻¹ :=
  nonperturbativeKernel_eq_partitionFunction S μ ν F ħ h hv

variable (hη : IsPeriodData A B η τ)
include hη

/-- The formula of Borot and Eynard for the kernel: no free energies are left. -/
theorem kernel_eq_formula :
    nonperturbativeKernel S h hv μ ν ħ =
      let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
      let ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
      let a : Fin g → ℂ := fun i => ∑ k, integralAlong (η i) (γ k)
      (Complex.exp ((∑ k, action (γ k) (v k)) / ħ) * primeFactor S γ *
          (thetaWithCharacteristic τ μ ν (ζ + a) / thetaWithCharacteristic τ μ ν ζ),
        thetaMean τ μ ν (ζ + a) (fun p => chainSeries S (Sum.elim (fun _ => 1) p) (Sum.elim γ B)) *
          (thetaMean τ μ ν ζ fun p => chainSeries S p B)⁻¹) :=
  nonperturbativeKernel_eq S μ ν ħ h hv hη

/-- **The formula of p. 27 for the series of the kernels**, theta functions included: it is made of
the forms `(-1)^n S.form h n`, in powers of `ħ` itself, and there is no other sign in it. -/
theorem kernel_snd_eq_formula :
    let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
    let ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
    let a : Fin g → ℂ := fun i => ∑ k, integralAlong (η i) (γ k)
    let form (k n : ℕ) : (Fin n → X) → ℂ := (-1 : ℂ) ^ n • S.form k n
    let series {ι : Type} [Fintype ι] (w : ι → ℂ) (γ : ι → ℝ → X) : PowerSeries ℂ :=
      (PowerSeries.exp ℂ).subst (PowerSeries.mk fun χ => if χ = 0 then 0 else
        ∑ k ∈ Finset.range (χ + 2), ((χ + 2 - 2 * k).factorial : ℂ)⁻¹ *
          ∑ e : Fin (χ + 2 - 2 * k) → ι, (∏ i, w (e i)) *
            iteratedIntegral (χ + 2 - 2 * k) (γ ∘ e) (form k (χ + 2 - 2 * k)))
    let mean (z : Fin g → ℂ) (F : (Fin g → ℂ) → PowerSeries ℂ) : PowerSeries ℂ :=
      PowerSeries.mk fun χ => (∑' p : Fin g → ℤ, thetaTerm τ μ ν z p *
        PowerSeries.coeff χ (F fun i => p i + μ i)) / thetaWithCharacteristic τ μ ν z
    (nonperturbativeKernel S h hv μ ν ħ).2 =
      mean (ζ + a) (fun p => series (Sum.elim (fun _ => 1) p) (Sum.elim γ B)) *
        (mean ζ fun p => series p B)⁻¹ :=
  RefinedNotions.TopologicalRecursion.nonperturbativeKernel_snd_eq S hη h hv μ ν ħ

/-- The series of the kernel starts with `1`, unless a theta function vanishes. -/
theorem constantCoeff_kernel :
    let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
    let ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
    thetaWithCharacteristic τ μ ν ζ ≠ 0 →
      thetaWithCharacteristic τ μ ν (ζ + fun i => ∑ k, integralAlong (η i) (γ k)) ≠ 0 →
        PowerSeries.constantCoeff (nonperturbativeKernel S h hv μ ν ħ).2 = 1 := by
  intro action ζ h0 h1
  rw [nonperturbativeKernel_eq S μ ν ħ h hv hη]
  refine (map_mul PowerSeries.constantCoeff _ _).trans ?_
  rw [PowerSeries.constantCoeff_inv,
    constantCoeff_thetaMean _ _ _ _ fun p => constantCoeff_chainSeries S _ _,
    constantCoeff_thetaMean _ _ _ _ fun p => constantCoeff_chainSeries S _ _]
  rw [div_self h0, div_self h1, inv_one, mul_one]

end PartitionFunction

section SpecialGeometry

open RefinedNotions.TopologicalRecursion

/-- **Special geometry**, p. 22, by which the kernels are computed, holds for the forms
`(-1)^n S.form h n`; this is its first case.  The functions `u` and `v` of a curve change with `t`,
and at the ramification points `v̇ du - u̇ dv` is the integral of the Bergman kernel over the paths
`γ k`, as it is if `∑ dS_(o_k, p_k)` is added to `v du`.  Then the Bergman kernel, the form with
`n = 2`, changes by the integral of the form with `n = 3` over these paths.  Here `u` is fixed at
the two points, which move along the flows `φ` and `ψ`. -/
theorem specialGeometry {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [CompactSpace X] [ConnectedSpace X] {x ℓ : ℂ → X → ℂ} {g N : ℕ} {A B : Fin g → ℝ → X}
    {γ : Fin N → ℝ → X} (S : EynardOrantin.SpectralCurve (x 0) (ℓ 0) A B)
    (hv : ∀ a ∈ S.ramification, S.dv a ≠ 0)
    (hu : ∀ a ∈ S.ramification, AnalyticAt ℂ (x 0 ∘ (extChartAt 𝓘(ℂ) a).symm)
      (extChartAt 𝓘(ℂ) a a) ∧ x 0 a ≠ 0)
    (hx : IsFamily x) (h : ∀ r ∉ S.ramification, ∃ φ, IsFlow x r φ)
    (hγ : ∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ k))
    (hγ' : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, γ k t ∉ S.ramification)
    (hΩ : ∀ a ∈ S.ramification, logDeriv (fun t => ℓ t a) 0 * S.du a -
      logDeriv (fun t => x t a) 0 / 2 * S.dv a = ∑ k, integralAlong (S.bergman a) (γ k))
    {p q : X} (hpq : p ≠ q) (hp : p ∉ S.ramification) (hq : q ∉ S.ramification)
    {φ ψ : ℂ × ℂ → ℂ} (hφ : IsFlow x p φ) (hψ : IsFlow x q ψ) :
    let form (h n : ℕ) : (Fin n → X) → ℂ := (-1 : ℂ) ^ n • S.form h n
    HasDerivAt (fun t => chartCoeff (fun r => chartCoeff (fun s => form 0 2 ![r, s]) q
        (ψ (t, extChartAt 𝓘(ℂ) q q))) p (φ (t, extChartAt 𝓘(ℂ) p p)) *
        deriv (fun z => φ (t, z)) (extChartAt 𝓘(ℂ) p p) *
        deriv (fun z => ψ (t, z)) (extChartAt 𝓘(ℂ) q q))
      (∑ k, integralAlong (fun r => form 0 3 ![r, p, q]) (γ k)) 0 := by
  intro form
  have h2 (r s : X) : form 0 2 ![r, s] = S.bergman r s := by
    simp [form, EynardOrantin.SpectralCurve.form]
  have h3 (k : Fin N) : integralAlong (fun r => form 0 3 ![r, p, q]) (γ k) =
      -integralAlong (fun r => S.form 0 3 ![r, p, q]) (γ k) := by
    refine Eq.trans ?_ intervalIntegral.integral_neg
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [form, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [h2, h3, Finset.sum_neg_distrib]
  exact hasDerivAt_bergman S hv hu hx h hγ hγ' (by simpa using hΩ) hpq hp hq hφ hψ

end SpecialGeometry

section Root

open FurtherTheory RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X} {σ : X → X}
  {S : EynardOrantin.SpectralCurve x ℓ A B} {hσ : IsInversion x ℓ σ} {vA vB : Fin g → ℝ → ℂ}
  {μ ν : Fin g → ℂ} {γ : ℝ → X} {v : ℝ → ℂ} {ħ ħ' r r' : ℂ} {T T' : PowerSeries ℂ}

/-- There is a square root exactly where the number of the kernel is not zero. -/
theorem exists_isNonperturbativeRoot_iff
    (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i)) (hv : IsLogBranch ℓ γ v) :
    (∃ r T, IsNonperturbativeRoot S hσ vA vB μ ν γ v ħ r T) ↔
      (nonperturbativeKernel S (γ := ![γ, σ ∘ γ]) (v := ![v, -v]) h
        (Fin.forall_fin_two.2 ⟨hv, hv.neg hσ⟩) μ ν ħ).1 ≠ 0 := by
  have hγ : ∀ k, IsLogBranch ℓ (![γ, σ ∘ γ] k) (![v, -v] k) :=
    Fin.forall_fin_two.2 ⟨hv, hv.neg hσ⟩
  constructor
  · rintro ⟨r, T, _, _, hr, hr2, -⟩
    exact hr2 ▸ pow_ne_zero 2 hr
  · intro h0
    have h1 := h0
    have hη := (isPeriodData_iff S).2 ⟨rfl, rfl⟩
    rw [nonperturbativeKernel_eq _ _ _ _ _ _ hη] at h1
    have h2 := div_ne_zero_iff.1 (right_ne_zero_of_mul h1)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (nonperturbativeKernel S (γ := ![γ, σ ∘ γ])
      (v := ![v, -v]) h hγ μ ν ħ).1 two_pos
    obtain ⟨T, hT, hT0⟩ := exists_sq_eq_of_constantCoeff (constantCoeff_kernel S
      (γ := ![γ, σ ∘ γ]) (v := ![v, -v]) h hγ μ ν ħ hη h2.2 h2.1)
    exact ⟨r, T, h, hv, fun hr0 => h0 (by rw [← hr, hr0, zero_pow two_ne_zero]), hr, hT, hT0⟩

/-- It is unique up to the sign of its number. -/
theorem eq_of_isNonperturbativeRoot (h : IsNonperturbativeRoot S hσ vA vB μ ν γ v ħ r T)
    (h' : IsNonperturbativeRoot S hσ vA vB μ ν γ v ħ r' T') : (r' = r ∨ r' = -r) ∧ T' = T := by
  obtain ⟨_, _, _, hr, hT, h0⟩ := h
  obtain ⟨_, _, _, hr', hT', h0'⟩ := h'
  exact ⟨sq_eq_sq_iff_eq_or_eq_neg.1 (hr'.trans hr.symm), eq_of_sq_eq_sq (hT'.trans hT.symm) h0 h0'⟩

/-- If `v du` has no periods, as on a curve where the involution acts as `-1` on the cycles, its
series does not depend on `ħ`. -/
theorem series_eq_of_no_periods (h : IsNonperturbativeRoot S hσ vA vB μ ν γ v ħ r T)
    (h' : IsNonperturbativeRoot S hσ vA vB μ ν γ v ħ' r' T')
    (hA : ∀ i, ∫ t in (0 : ℝ)..1, vA i t * formAlong S.du (A i) t = 0)
    (hB : ∀ i, ∫ t in (0 : ℝ)..1, vB i t * formAlong S.du (B i) t = 0) : T' = T := by
  obtain ⟨_, _, _, hr, hT, h0⟩ := h
  obtain ⟨_, _, _, hr', hT', h0'⟩ := h'
  refine eq_of_sq_eq_sq (hT'.trans (Eq.trans ?_ hT.symm)) h0 h0'
  have hη := (isPeriodData_iff S).2 ⟨rfl, rfl⟩
  rw [nonperturbativeKernel_eq _ _ _ _ _ _ hη, nonperturbativeKernel_eq _ _ _ _ _ _ hη]
  simp only [hA, hB]
  have h1 : ∀ ħ, thetaArgument (periodMatrix A B (normalisedForm S)) (fun _ => 0) (fun _ => 0)
      ħ = 0 := thetaArgument_zero _
  rw [h1, h1]

end Root

section FigureEightRoot

open FurtherTheory FigureEightCurve

/-- **The figure-eight knot**: the geometric component of its A-polynomial has ramification points,
and each point near one of these is the end of a path with a square root. -/
theorem exists_isNonperturbativeRoot_figureEight :
    Knot.IsGeometricCurve Knot.figureEight.toSphere meridianSq longitude complete ∧
      ∃ (A B : Fin 1 → ℝ → Surface) (S : EynardOrantin.SpectralCurve meridianSq longitude A B)
        (vA vB : Fin 1 → ℝ → ℂ), S.ramification.Nonempty ∧
          ∀ a ∈ S.ramification, ∀ᶠ p in 𝓝[≠] a, ∀ (μ : Fin 1 → ℂ) (ħ : ℂ),
            ∃ (γ : ℝ → Surface) (v : ℝ → ℂ) (ν : Fin 1 → ℂ) (r : ℂ) (T : PowerSeries ℂ), γ 1 = p ∧
              IsNonperturbativeRoot S isInversion_figureEight vA vB μ ν γ v ħ r T := by
  obtain ⟨A, B, S, η, τ, hη, vA, vB, h⟩ := FigureEightCurve.exists_isRamifiedRoot
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = -3 := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have hc : ((-1 + s) / 2, (0 : ℂ)).2 ^ 2 = poly ((-1 + s) / 2, (0 : ℂ)).1 := by
    simp only [poly]
    linear_combination -(((-1 + s) / 2) ^ 2 - 3 * ((-1 + s) / 2) + 1) / 4 * hs
  refine ⟨FurtherNotions.FigureEightComplete.isGeometricCurve, A, B, S, vA, vB,
    ⟨_, (mem_ramification S hc).2 rfl⟩, fun a ha => ?_⟩
  filter_upwards [h a ha] with p hp μ ħ
  obtain ⟨γ, v, z, h0, rfl, hp⟩ := hp
  obtain ⟨ν, r, T, hT⟩ := hp μ ħ
  obtain ⟨hAB, hv, w, -, -, -, -, -, hlim, hr, hw, -⟩ := hT
  have hw0 : w.1 ≠ 0 := by
    rw [← hw]
    exact (pow_ne_zero 2 hr : r ^ 2 ≠ 0)
  obtain ⟨s, hs⟩ := ((hlim (by rwa [h0])).1.eventually_ne hw0).exists
  obtain ⟨r', T', hT'⟩ := (exists_isNonperturbativeRoot_iff hAB (isLogBranch_cut hv s)).2
    (right_ne_zero_of_mul hs)
  exact ⟨cut s γ, cut s v, ν, r', T', congrArg γ (min_eq_left (le_max_right s 1)), hT'⟩

end FigureEightRoot

section Trefoil

open Canon.Models.RiemannSphereOnePoint FurtherTheory FurtherNotions.TrefoilCurve
open ArctanCurve (noCycles isPeriodData contMDiff_sphereInv)

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- On the curve `ℓ m⁶ = -1` of the trefoil knot it is the inversion of the sphere. -/
theorem isInversion_trefoil : IsInversion x ℓ sphereInv :=
  ⟨contMDiff_sphereInv, sphereInv_sphereInv, x_sphereInv, ℓ_sphereInv⟩

/-- On this curve let `u` run from `a k` to `b k` on the `k`-th path.  Without ramification there
are no corrections, and without cycles no theta functions: the kernel is the exponential of the
integrals of `v du` times the factor made of prime forms, which are hyperbolic sines in the
coordinate `u`. -/
theorem kernel_trefoil {N : ℕ} {a b : Fin N → ℝ} (hab : ∀ k, a k ≠ b k)
    (h : Pairwise fun k l => Disjoint (uIcc (a k) (b k)) (uIcc (a l) (b l))) (ħ : ℂ) :
    ∃ hv, nonperturbativeKernel curve (vA := ![]) (vB := ![]) (γ := fun k => path (a k) (b k))
      (v := fun k => branch (a k) (b k)) (fun i => i.elim0) hv 0 0 ħ =
        (Complex.exp ((∑ k, (π * Complex.I * (b k - a k) - 3 * (b k ^ 2 - a k ^ 2))) / ħ) *
          ((∏ k, ∏ l ∈ Finset.Ioi k, Real.sinh (b k - b l) * Real.sinh (a k - a l) /
            (Real.sinh (a k - b l) * Real.sinh (b k - a l))) /
              ∏ k, Real.sinh (b k - a k) : ℝ), 1) := by
  refine ⟨fun k => isLogBranch_path _ _, Prod.ext ?_ ?_⟩
  · rw [nonperturbativeKernel_fst_of_genus_zero, primeFactor_eq hab h]
    exact congrArg (fun c => Complex.exp (c / ħ) * _) (Finset.sum_congr rfl fun k _ =>
      integral_action _ _)
  · rw [nonperturbativeKernel_eq _ _ _ _ _ _ (isPeriodData ![] 0)]
    simp only [thetaMean_of_genus_zero, chainSeries_eq_one]
    simp

/-- The partition function of this curve is the exponential of `∑ ħ^(2h-2) F_h`. -/
theorem partitionFunction_trefoil (F : ℕ → ℂ) (ħ : ℂ) :
    let Z := partitionFunction curve ![] ![] 0 0 F ħ ![] ![]
    Z.1 = Complex.exp (F 0 / ħ ^ 2 + F 1) ∧ PowerSeries.coeff 0 Z.2 = 1 ∧
      PowerSeries.coeff 1 Z.2 = 0 ∧ PowerSeries.coeff 2 Z.2 = F 2 ∧ PowerSeries.coeff 3 Z.2 = 0 ∧
        PowerSeries.coeff 4 Z.2 = F 3 + F 2 ^ 2 / 2 := by
  set f : PowerSeries ℂ := PowerSeries.mk fun χ => if χ = 0 ∨ Odd χ then 0 else F (χ / 2 + 1)
    with hf
  have hf0 : PowerSeries.constantCoeff f = 0 := by simp [hf]
  have h1 : (partitionFunction curve ![] ![] 0 0 F ħ ![] ![]).2 =
      (PowerSeries.exp ℂ).subst f := by
    simp only [partitionFunction, thetaMean_of_genus_zero, chainSeries_eq_one, map_one, mul_one]
    rfl
  have h2 := PowerSeries.derivative_subst (f := PowerSeries.exp ℂ)
    (PowerSeries.HasSubst.of_constantCoeff_zero' hf0)
  rw [PowerSeries.derivative_exp] at h2
  have h3 : PowerSeries.coeff 0 ((PowerSeries.exp ℂ).subst f) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_exp_subst hf0]
  have e0 := congrArg (PowerSeries.coeff 0) h2
  have e1 := congrArg (PowerSeries.coeff 1) h2
  have e2 := congrArg (PowerSeries.coeff 2) h2
  have e3 := congrArg (PowerSeries.coeff 3) h2
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_zero,
    hf, PowerSeries.coeff_mk] at e0 e1 e2 e3
  rw [← hf] at e0 e1 e2 e3
  norm_num [h3, Nat.odd_iff] at e0 e1 e2 e3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [partitionFunction, primeFactor, thetaWithCharacteristic_of_genus_zero]
  all_goals rw [h1]
  · exact h3
  · exact e0
  · exact e1
  · rw [e0] at e2
    linear_combination e2 / 3
  · rw [e1] at e3
    linear_combination e3 / 4

/-- For a path in the half where `u > 0` and its image the square root is this number, up to its
sign, with the trivial series. -/
theorem isNonperturbativeRoot_trefoil {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (ħ : ℂ) :
    ∃ hσ : IsInversion x ℓ sphereInv, ∀ r T,
      IsNonperturbativeRoot curve hσ ![] ![] 0 0 (path a b) (branch a b) ħ
        r T ↔ r ^ 2 = -(Complex.exp (2 * (π * Complex.I * (b - a) - 3 * (b ^ 2 - a ^ 2)) / ħ) *
          (Real.sinh (2 * a) * Real.sinh (2 * b) /
            (Real.sinh (a + b) * Real.sinh (b - a)) ^ 2 : ℝ)) ∧ T = 1 := by
  refine ⟨isInversion_trefoil, fun r T => ?_⟩
  have h1 : ∀ hv, nonperturbativeKernel curve (vA := ![]) (vB := ![])
      (γ := ![path a b, sphereInv ∘ path a b]) (v := ![branch a b, -branch a b])
      (fun i => i.elim0) hv 0 0 ħ = (-(Complex.exp (2 * (π * Complex.I *
        (b - a) - 3 * (b ^ 2 - a ^ 2)) / ħ) * (Real.sinh (2 * a) * Real.sinh (2 * b) /
          (Real.sinh (a + b) * Real.sinh (b - a)) ^ 2 : ℝ)), 1) := fun hv => by
    refine Prod.ext ?_ ?_
    · rw [nonperturbativeKernel_fst_of_genus_zero, primeFactor_pair ha hb hab, Fin.sum_univ_two,
        Complex.ofReal_neg, mul_neg, two_mul (_ - _)]
      exact congrArg₂ (fun c c' => -(Complex.exp ((c + c') / ħ) * _)) (integral_action a b)
        (integral_action_inv a b)
    · rw [nonperturbativeKernel_eq _ _ _ _ _ _ (isPeriodData ![] 0)]
      simp only [thetaMean_of_genus_zero, chainSeries_eq_one]
      simp
  constructor
  · rintro ⟨_, _, -, hr, hT, hT0⟩
    rw [h1] at hr hT
    exact ⟨hr, eq_of_sq_eq_sq (hT.trans (one_pow 2).symm) (by simp) hT0⟩
  · rintro ⟨hr, rfl⟩
    refine ⟨fun i => i.elim0, isLogBranch_path a b, fun h0 => ?_, ?_⟩
    · have h2 : ∀ c, c ≠ 0 → Real.sinh c ≠ 0 := fun c hc h =>
        hc (Real.sinh_injective (h.trans Real.sinh_zero.symm))
      rw [h0, zero_pow two_ne_zero, eq_comm, neg_eq_zero] at hr
      refine mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.2 (div_ne_zero (mul_ne_zero
        (h2 _ ?_) (h2 _ ?_)) (pow_ne_zero 2 (mul_ne_zero (h2 _ ?_) (h2 _ ?_))))) hr
      · exact (mul_pos two_pos ha).ne'
      · exact (mul_pos two_pos hb).ne'
      · exact (add_pos ha hb).ne'
      · exact sub_ne_zero.2 hab.symm
    · rw [h1]
      exact ⟨hr, one_pow 2, by simp⟩

end Trefoil

section ChainSeries

/-- **The disconnected terms:** at `ħ²` stand the integrals of `ω^0_4 / 4!` and `ω^1_2 / 2!` and
half of the square of the coefficient at `ħ`. -/
theorem coeff_two_chainSeries {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ}
    {A B : Fin g → ℝ → X} (S : EynardOrantin.SpectralCurve x ℓ A B) {ι : Type} [Fintype ι]
    (w : ι → ℂ) (γ : ι → ℝ → X) :
    PowerSeries.coeff 2 (chainSeries S w γ) =
      (∑ e : Fin 4 → ι, (∏ i, w (e i)) * iteratedIntegral 4 (γ ∘ e) (S.form 0 4)) / 24 +
        (∑ e : Fin 2 → ι, (∏ i, w (e i)) * iteratedIntegral 2 (γ ∘ e) (S.form 1 2)) / 2 +
          PowerSeries.coeff 1 (chainSeries S w γ) ^ 2 / 2 := by
  unfold chainSeries
  set F : PowerSeries ℂ := PowerSeries.mk _ with hF
  have h0 : PowerSeries.constantCoeff F = 0 := by simp [hF]
  have h1 := FurtherTheory.coeff_one_exp_subst h0
  have h2 := congrArg (PowerSeries.coeff 1) (PowerSeries.derivative_subst (f := PowerSeries.exp ℂ)
    (PowerSeries.HasSubst.of_constantCoeff_zero' h0))
  rw [PowerSeries.derivative_exp, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_one] at h2
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_exp_subst h0, h1] at h2
  have h3 : PowerSeries.coeff 2 F =
      (∑ e : Fin 4 → ι, (∏ i, w (e i)) * iteratedIntegral 4 (γ ∘ e) (S.form 0 4)) / 24 +
        (∑ e : Fin 2 → ι, (∏ i, w (e i)) * iteratedIntegral 2 (γ ∘ e) (S.form 1 2)) / 2 := by
    rw [hF, PowerSeries.coeff_mk, if_neg two_ne_zero, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h4 : ((Nat.factorial 4 : ℕ) : ℂ)⁻¹ * (∑ e : Fin 4 → ι, (∏ i, w (e i)) *
        iteratedIntegral 4 (γ ∘ e) (S.form 0 4)) +
      ((Nat.factorial 2 : ℕ) : ℂ)⁻¹ * (∑ e : Fin 2 → ι, (∏ i, w (e i)) *
        iteratedIntegral 2 (γ ∘ e) (S.form 1 2)) +
      ((Nat.factorial 0 : ℕ) : ℂ)⁻¹ * (∑ e : Fin 0 → ι, (∏ i, w (e i)) *
        iteratedIntegral 0 (γ ∘ e) (S.form 2 0)) +
      ((Nat.factorial 0 : ℕ) : ℂ)⁻¹ * (∑ e : Fin 0 → ι, (∏ i, w (e i)) *
        iteratedIntegral 0 (γ ∘ e) (S.form 3 0)) = _ := rfl
    refine h4.symm.trans ?_
    simp only [iteratedIntegral, EynardOrantin.SpectralCurve.form]
    norm_num [Nat.factorial]
    ring
  rw [h1, ← h3]
  norm_num at h2 ⊢
  linear_combination h2 / 2

end ChainSeries

section Arctan

open Canon.Models.RiemannSphereOnePoint FurtherTheory FurtherNotions.ArctanSegment
open AdditionalLemmas.TopologicalRecursion
open ArctanCurve (curve isPeriodData)

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The curve with `u = i arctan s²` and `v = -2i arctan s` has two ramification points.  For a path
on which `s` runs from `a` to `b` the first coefficient of the series is the sum of the integrals of
`ω^0_3 / 3!` and of `ω^1_1`. -/
theorem coeff_one_chainSeries_arctan {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    PowerSeries.coeff 1 (chainSeries curve (fun _ : Fin 1 => 1) ![segment a b]) =
      (((a⁻¹ - b⁻¹) ^ 3 - (b - a) ^ 3) / 24 +
        (a⁻¹ ^ 3 - b⁻¹ ^ 3 + (a⁻¹ - b⁻¹) - (b ^ 3 - a ^ 3) - (b - a)) / 96 : ℝ) :=
  coeff_one_chainSeries_eq ha hb

/-- In genus zero this is minus the first coefficient of the kernel, as the recursion kernel of the
forms is minus the one that belongs to `v du`. -/
theorem coeff_one_kernel_arctan {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ħ : ℂ) :
    ∃ hv, PowerSeries.coeff 1 (nonperturbativeKernel curve (vA := ![]) (vB := ![])
      (γ := ![segment a b]) (v := ![branch a b]) (fun i => i.elim0)
        hv 0 0 ħ).2 = -(((a⁻¹ - b⁻¹) ^ 3 - (b - a) ^ 3) / 24 +
          (a⁻¹ ^ 3 - b⁻¹ ^ 3 + (a⁻¹ - b⁻¹) - (b ^ 3 - a ^ 3) - (b - a)) / 96 : ℝ) := by
  refine ⟨fun k => by rw [Subsingleton.elim k 0]; exact isLogBranch_segment a b, ?_⟩
  rw [nonperturbativeKernel_eq _ _ _ _ _ _ (isPeriodData ![] 0)]
  simp only [thetaMean_of_genus_zero, chainSeries_sumElim, chainSeries_of_isEmpty]
  rw [map_one, inv_one, mul_one, coeff_evalNegHom, pow_one, neg_one_mul]
  exact congrArg _ (coeff_one_chainSeries_arctan ha hb)

/-- Special geometry on this curve, with a derivative that is not zero.  If `m²` is multiplied by
`e^(kt)`, then `v du` changes at the ramification points by the integral of the Bergman kernel from
`a` to `1/a`.  At the points where the function keeps its values the Bergman kernel changes by minus
the integral of `ω^0_3` over this path. -/
theorem specialGeometry_arctan {a : ℝ} (ha : 0 < a) {s s' : ℂ} (hs : s ≠ 0) (hs' : s' ≠ 0)
    (h : s ≠ s') :
    let k : ℂ := (a - a⁻¹ : ℝ) * Complex.I
    let φ := RefinedNotions.ArctanFamily.flow k
    let c : ℂ := (a⁻¹ - a) * (((s * s') ^ 2)⁻¹ - 1) / 4
    (∀ z : ℂ, z ≠ 0 → ∀ᶠ t in 𝓝 0, Complex.exp (k * t) * ArctanCurve.x (φ (t, z) : ℂ) =
      ArctanCurve.x (z : ℂ)) ∧
    HasDerivAt (fun t => 1 / (φ (t, s) - φ (t, s')) ^ 2 * deriv (fun z => φ (t, z)) s *
      deriv (fun z => φ (t, z)) s') (-c) 0 ∧
    integralAlong (fun r => curve.form 0 3 ![r, (s : OnePoint ℂ), (s' : OnePoint ℂ)])
      (segment a a⁻¹) = c := by
  intro k φ c
  have h1 := RefinedNotions.ArctanFamily.integralAlong_form_zero_three ha hs hs'
  refine ⟨fun z hz => ?_, ?_, h1⟩
  · filter_upwards [RefinedNotions.ArctanFamily.turn_flow k hz] with t ht
    rwa [RefinedNotions.ArctanFamily.turn_zero] at ht
  · have h2 := RefinedNotions.ArctanFamily.hasDerivAt_bergman_flow ha hs hs' h
    rwa [h1] at h2

/-- In Airy's equation `ħ² ψ'' = x ψ` the first correction to `x^(-1/4) exp (S / ħ)`, where `S` is
`2/3 x^(3/2)`, is `5/72 ħ / S`. -/
theorem airy_first_correction {c x : ℝ} (hx : 0 < x) :
    let S : ℝ → ℝ := fun x => 2 / 3 * x ^ (3 / 2 : ℝ)
    let ψ : ℝ → ℝ → ℝ := fun ħ x => x ^ (-1 / 4 : ℝ) * Real.exp (S x / ħ) * (1 + c * ħ / S x)
    (fun ħ => (ħ ^ 2 * deriv (deriv (ψ ħ)) x - x * ψ ħ x) / Real.exp (S x / ħ)) =O[𝓝[>] 0]
      (fun ħ => ħ ^ 3) ↔ c = 5 / 72 :=
  AdditionalLemmas.AiryCorrection.isBigO_defect_iff hx

/-- The kernel has the same first correction where its end point `b` comes near the ramification
point `0`, and there the integral of `(v - v(0)) du` from `0` to `b` takes the place of `S`. -/
theorem tendsto_coeff_one_kernel_arctan {a : ℝ} (ha : 0 < a) (ħ : ℂ) :
    ∃ hv : ∀ b k, IsLogBranch ArctanCurve.ℓ (![segment a b] k) (![branch a b] k),
      Tendsto (fun b : ℝ => PowerSeries.coeff 1 (nonperturbativeKernel curve (vA := ![]) (vB := ![])
        (γ := ![segment a b]) (v := ![branch a b]) (fun i => i.elim0)
          (hv b) 0 0 ħ).2 * ∫ t in (0 : ℝ)..1, (ArctanCurve.branch b t - ArctanCurve.branch b 0) *
            formAlong curve.du (ArctanCurve.path b) t) (𝓝[>] 0) (𝓝 (5 / 72)) := by
  refine ⟨fun b k => by rw [Subsingleton.elim k 0]; exact isLogBranch_segment a b, ?_⟩
  have h : Tendsto (fun b : ℝ => -(((a⁻¹ - b⁻¹) ^ 3 - (b - a) ^ 3) / 24 +
      (a⁻¹ ^ 3 - b⁻¹ ^ 3 + (a⁻¹ - b⁻¹) - (b ^ 3 - a ^ 3) - (b - a)) / 96) * b ^ 3) (𝓝[>] 0)
        (𝓝 (5 / 96)) := by
    refine ((Continuous.tendsto' (f := fun b : ℝ => -(((a⁻¹ * b - 1) ^ 3 -
      ((b - a) * b) ^ 3) / 24 + (a⁻¹ ^ 3 * b ^ 3 - 1 + (a⁻¹ * b ^ 3 - b ^ 2) -
        (b ^ 3 - a ^ 3) * b ^ 3 - (b - a) * b ^ 3) / 96)) (by fun_prop) 0 (5 / 96)
          (by norm_num)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    field_simp
  have h1 := AdditionalLemmas.AiryCorrection.tendsto_mul_integral h
  rw [show ((5 / 96 * (4 / 3) : ℝ) : ℂ) = 5 / 72 by norm_num] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
  obtain ⟨hv, h2⟩ := coeff_one_kernel_arctan ha hb ħ
  rw [h2, Complex.ofReal_neg]

/-- For the path and its image under `s ↦ 1 / s` the integrals of `ω^0_3` over both count too. -/
theorem coeff_one_chainSeries_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    PowerSeries.coeff 1 (chainSeries curve (fun _ => 1) ![segment a b, sphereInv ∘ segment a b]) =
      ((a⁻¹ - b⁻¹ - (b - a)) ^ 3 / 12 +
        (a⁻¹ ^ 3 - b⁻¹ ^ 3 + (a⁻¹ - b⁻¹) - (b ^ 3 - a ^ 3) - (b - a)) / 48 : ℝ) :=
  FurtherNotions.ArctanSegment.coeff_one_chainSeries_pair ha hb

/-- The map `s ↦ 1 / s` inverts both functions.  The square root for a path and its image exists,
and the first coefficient of its series is half of this one with the other sign. -/
theorem coeff_one_root_arctan {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (ħ : ℂ) :
    ∃ hσ : IsInversion ArctanCurve.x ArctanCurve.ℓ sphereInv,
      (∃ r T, IsNonperturbativeRoot curve hσ ![] ![] 0 0 (segment a b)
        (branch a b) ħ r T) ∧
      ∀ r T, IsNonperturbativeRoot curve hσ ![] ![] 0 0 (segment a b)
        (branch a b) ħ r T → PowerSeries.coeff 1 T = -((a⁻¹ - b⁻¹ - (b - a)) ^ 3 / 24 +
          (a⁻¹ ^ 3 - b⁻¹ ^ 3 + (a⁻¹ - b⁻¹) - (b ^ 3 - a ^ 3) - (b - a)) / 96 : ℝ) := by
  have hσ : IsInversion ArctanCurve.x ArctanCurve.ℓ sphereInv :=
    ⟨ArctanCurve.contMDiff_sphereInv, sphereInv_sphereInv, ArctanCurve.x_sphereInv,
      ArctanCurve.ℓ_sphereInv⟩
  have hK (hv) : (nonperturbativeKernel curve (vA := ![]) (vB := ![]) (γ := pair a b)
      (v := ![branch a b, -branch a b]) (fun i => i.elim0) hv 0 0 ħ).2 =
        PowerSeries.evalNegHom (chainSeries curve (fun _ => 1) (pair a b)) := by
    rw [nonperturbativeKernel_eq _ _ _ _ _ _ (isPeriodData ![] 0)]
    simp only [thetaMean_of_genus_zero, chainSeries_sumElim, chainSeries_of_isEmpty]
    rw [map_one, inv_one, mul_one]
  refine ⟨hσ, ?_, ?_⟩
  · have hv := isLogBranch_segment a b
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (nonperturbativeKernel curve (vA := ![])
      (vB := ![]) (γ := pair a b) (v := ![branch a b, -branch a b]) (fun i => i.elim0)
        (Fin.forall_fin_two.2 ⟨hv, hv.neg hσ⟩) 0 0 ħ).1 two_pos
    obtain ⟨T, hT, hT0, -⟩ := exists_sq_eq_evalNegHom
      (constantCoeff_chainSeries curve (fun _ => 1) (pair a b))
    refine ⟨r, T, fun i => i.elim0, hv, fun h0 => ?_, hr, hT.trans (hK _).symm, hT0⟩
    rw [h0, zero_pow two_ne_zero, nonperturbativeKernel_fst_of_genus_zero] at hr
    exact mul_ne_zero (Complex.exp_ne_zero _) (primeFactor_pair_ne_zero ha hb hab) hr.symm
  · rintro r T ⟨_, _, -, -, hT, hT0⟩
    rw [hK] at hT
    have h := (congrArg (PowerSeries.coeff 1) hT).trans ((coeff_evalNegHom _ 1).trans
      (congrArg _ (FurtherNotions.ArctanSegment.coeff_one_chainSeries_pair ha hb)))
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hT0] at h
    push_cast at h ⊢
    linear_combination h / 2

/-- At the points `a` and `-a` of this curve `u` has the same value.  The kernel of the semicircle
between them is not zero: in the coordinate `s` the prime form is `-2a`. -/
theorem kernel_semicircle {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (ħ : ℂ) :
    integralAlong curve.du (FurtherNotions.ArctanSemicircle.path a) = 0 ∧
    ∃ hv, (nonperturbativeKernel curve (vA := ![]) (vB := ![])
      (γ := ![FurtherNotions.ArctanSemicircle.path a]) (v := ![FurtherNotions.ArctanSemicircle.branch a])
        (fun i => i.elim0) hv 0 0 ħ).1 =
          Complex.exp ((∫ t in (0 : ℝ)..1, FurtherNotions.ArctanSemicircle.branch a t *
            formAlong curve.du (FurtherNotions.ArctanSemicircle.path a) t) / ħ) *
              ((1 + a ^ 4) / (4 * a ^ 2) : ℝ) := by
  refine ⟨FurtherNotions.ArctanSemicircle.integral_du ha ha1, fun k => ?_, ?_⟩
  · rw [Subsingleton.elim k 0]
    exact ⟨(FurtherNotions.ArctanSemicircle.continuous_branch ha ha1).continuousOn,
      fun t _ => FurtherNotions.ArctanSemicircle.exp_branch ha ha1 t⟩
  · have h0 : Finset.Ioi (0 : Fin 1) = ∅ := by decide
    rw [nonperturbativeKernel_fst_of_genus_zero, Fin.sum_univ_one, primeFactor, Fin.prod_univ_one,
      Fin.prod_univ_one, h0, Finset.prod_empty, one_mul]
    exact congrArg (_ * ·) (FurtherNotions.ArctanSemicircle.tendsto_inversePrimeForm ha ha1).limUnder_eq

end Arctan

section Theta

open RiemannSurface

/-- The mean of a `d`-th power is the action of `d` derivatives `∇ / 2πi` on the theta function. -/
theorem coeff_thetaMean_pow {τ : ℂ} (hτ : 0 < τ.im) (μ ν : Fin 1 → ℂ) (d : ℕ) (z : ℂ) :
    PowerSeries.coeff 0 (thetaMean !![τ] μ ν (fun _ => z) fun q => PowerSeries.C (q 0 ^ d)) =
      iteratedDeriv d (fun w => thetaWithCharacteristic !![τ] μ ν fun _ => w) z /
        ((2 * π * Complex.I) ^ d * thetaWithCharacteristic !![τ] μ ν fun _ => z) := by
  have h := FurtherNotions.FirstCoefficient.coeff_thetaMean hτ μ ν z (n := d + 1) (χ := 0)
    (F := fun q => PowerSeries.C (q 0 ^ d)) (f := fun i => if i = Fin.last d then 1 else 0)
    fun q => by simp
  refine h.trans ?_
  simp only [pow_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Fin.val_last]

/-- The `d`-th derivative of a theta function in genus one, divided by the function: `T_d`. -/
def thetaQuotient (τ : ℂ) (μ ν : Fin 1 → ℂ) (d : ℕ) (z : ℂ) : ℂ :=
  iteratedDeriv d (fun w => thetaWithCharacteristic !![τ] μ ν fun _ => w) z /
    thetaWithCharacteristic !![τ] μ ν fun _ => z

end Theta

section Torus

open TopologicalRecursion.SquareTorusCurve Manifold Manifold.SquareTorus EynardOrantin.Torus
open FurtherTheory.SquareTorus FurtherTheory.TorusRoot FurtherNotions.TorusSegment RiemannSurface

attribute [local instance] riemannSurface

/-- The functions `vA` and `vB` are branches of `v` along the cycles of a curve on the torus
`ℂ / (ℤ + iℤ)`. -/
def IsBranch (vA vB : Fin 1 → ℝ → ℂ) : Prop :=
  ∀ i, IsLogBranch ℓ (cycleA (3 / 4) i) (vA i) ∧ IsLogBranch ℓ (cycleB (1 / 4) i) (vB i)

/-- The integral of `v du` along a path. -/
def action (γ : ℝ → SquareTorus) (v : ℝ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, v t * formAlong curve.du γ t

/-- The argument `ζ` of the theta functions of this curve. -/
def argument (vA vB : Fin 1 → ℝ → ℂ) (ħ : ℂ) : Fin 1 → ℂ :=
  thetaArgument !![Complex.I] (fun i => action (cycleA (3 / 4) i) (vA i))
    (fun i => action (cycleB (1 / 4) i) (vB i)) ħ

/-- Let the `k`-th path lead from `i / 2 + p k` to `i / 2 + 2 p k`.  For branches of `v` with
`ζ = κ` the number of the kernel is, up to a constant, the quotient of the theta function at
`κ + ∑ p k + ν` and at `κ + ν`. -/
theorem kernel_squareTorus {N : ℕ} {p : Fin N → ℝ} {κ : ℝ} (hp : ∀ k, p k ∈ Ioo (0 : ℝ) (1 / 4))
    (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    ∃ (ħ C : ℂ) (vA vB : Fin 1 → ℝ → ℂ) (v : Fin N → ℝ → ℂ) (h : IsBranch vA vB)
      (hv : ∀ k, IsLogBranch ℓ (loop (Complex.I / 2 + p k) (p k)) (v k)), C ≠ 0 ∧
        argument vA vB ħ = (fun _ => (κ : ℂ)) ∧
        ∀ ν : Fin 1 → ℂ, (nonperturbativeKernel curve h hv 0 ν ħ).1 =
          C * (jacobiTheta₂ (κ + ∑ k, p k + ν 0) Complex.I / jacobiTheta₂ (κ + ν 0) Complex.I) :=
  exists_kernel hp hκ

/-- In genus one the characteristic `μ` shifts the argument by `μ τ` and adds a factor. -/
theorem thetaWithCharacteristic_eq_exp_mul (μ ν w : Fin 1 → ℂ) :
    thetaWithCharacteristic !![Complex.I] μ ν w =
      Complex.exp (2 * π * Complex.I * μ 0 * (w 0 + ν 0) - π * μ 0 ^ 2) *
        jacobiTheta₂ (w 0 + ν 0 + μ 0 * Complex.I) Complex.I := by
  rw [thetaWithCharacteristic, jacobiTheta₂, ← tsum_mul_left,
    ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [thetaTerm, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Equiv.funUnique_symm_apply, uniqueElim_const, Pi.add_apply]
  linear_combination (π * (n + μ 0) ^ 2 - π * n ^ 2 - 2 * π * n * μ 0) * Complex.I_sq

/-- The number of this kernel for all characteristics: `μ` shifts the arguments by `μ i`. -/
theorem kernel_squareTorus_characteristic {N : ℕ} {p : Fin N → ℝ} {κ : ℝ}
    (hp : ∀ k, p k ∈ Ioo (0 : ℝ) (1 / 4)) (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    ∃ (ħ C : ℂ) (vA vB : Fin 1 → ℝ → ℂ) (v : Fin N → ℝ → ℂ) (h : IsBranch vA vB)
      (hv : ∀ k, IsLogBranch ℓ (loop (Complex.I / 2 + p k) (p k)) (v k)), C ≠ 0 ∧
        ∀ μ ν : Fin 1 → ℂ, (nonperturbativeKernel curve h hv μ ν ħ).1 =
          C * Complex.exp (2 * π * Complex.I * μ 0 * ∑ k, p k) *
            (jacobiTheta₂ (κ + ∑ k, p k + ν 0 + μ 0 * Complex.I) Complex.I /
              jacobiTheta₂ (κ + ν 0 + μ 0 * Complex.I) Complex.I) := by
  obtain ⟨ħ, C, vA, vB, v, h, hv, hC, hζ, h1⟩ := kernel_squareTorus hp hκ
  refine ⟨ħ, C, vA, vB, v, h, hv, hC, fun μ ν => ?_⟩
  simp only [argument, action] at hζ
  have h2 := fun μ ν => congrArg Prod.fst
    (FurtherTheory.nonperturbativeKernel_eq curve μ ν ħ h hv (isPeriodData _ _))
  simp only [hζ, integralAlong_loop, ← Complex.ofReal_sum] at h2
  generalize Complex.exp _ * primeFactor curve _ = P at h2
  obtain rfl : C = P := by
    refine mul_right_cancel₀ (div_ne_zero
      (FurtherTheory.jacobiTheta₂_ofReal_ne_zero (κ + ∑ k, p k))
      (FurtherTheory.jacobiTheta₂_ofReal_ne_zero κ)) ?_
    simpa [TopologicalRecursion.SquareLatticeTheta.eq_jacobiTheta₂] using (h1 0).symm.trans (h2 0 0)
  rw [h2, thetaWithCharacteristic_eq_exp_mul, thetaWithCharacteristic_eq_exp_mul, mul_div_mul_comm,
    ← Complex.exp_sub, mul_assoc C]
  simp only [Pi.add_apply]
  congr 4
  ring

/-- The path from `i / 2 + a` to `i / 2 + b`. -/
def path (a b : ℝ) : ℝ → SquareTorus := loop (Complex.I / 2 + a) (b - a : ℝ)

/-- The prime form in the coordinate `z`, for two points with the difference `z`: the odd theta
function, with the derivative `1` at `0`. -/
def primeForm (z : ℂ) : ℂ := thetaWithCharacteristic !![Complex.I] ![1 / 2] ![1 / 2] ![z] /
  deriv (fun w => thetaWithCharacteristic !![Complex.I] ![1 / 2] ![1 / 2] ![w]) 0

/-- The number `√(du(p) du(o))` for a path from `o` to `p` along which `du` is real: a root of `du`
is continued along the path. -/
def sqrtDu (γ : ℝ → SquareTorus) : ℂ :=
  curve.du (γ 0) * (curve.du (γ 1) / curve.du (γ 0)) ^ (1 / 2 : ℂ)

/-- Let the `k`-th path lead from `i / 2 + a k` to `i / 2 + b k`, and let no two of them meet.  Then
the number of the kernel is that of Borot and Eynard, with prime forms and theta functions. -/
theorem kernel_squareTorus_eq {N : ℕ} {a b : Fin N → ℝ}
    (hab : ∀ k, 0 < a k ∧ a k < b k ∧ b k < 1 / 2)
    (hd : Pairwise fun k l => Disjoint (Icc (a k) (b k)) (Icc (a l) (b l)))
    {vA vB : Fin 1 → ℝ → ℂ} {v : Fin N → ℝ → ℂ} (h : IsBranch vA vB)
    (hv : ∀ k, IsLogBranch ℓ (path (a k) (b k)) (v k)) (μ ν : Fin 1 → ℂ) (ħ : ℂ) :
    (nonperturbativeKernel curve h hv μ ν ħ).1 =
      Complex.exp ((∑ k, action (path (a k) (b k)) (v k)) / ħ) *
        ((∏ k, ∏ l ∈ Finset.Ioi k, primeForm (b k - b l) * primeForm (a k - a l) /
          (primeForm (a k - b l) * primeForm (b k - a l))) /
            ∏ k, primeForm (b k - a k) * sqrtDu (path (a k) (b k))) *
        (thetaWithCharacteristic !![Complex.I] μ ν
            (argument vA vB ħ + fun _ => ∑ k, (b k - a k : ℂ)) /
          thetaWithCharacteristic !![Complex.I] μ ν (argument vA vB ħ)) := by
  have h1 (k) : integralAlong (fun _ => 1) (path (a k) (b k)) = (b k - a k : ℂ) :=
    (integralAlong_loop _ _).trans (Complex.ofReal_sub _ _)
  have h2 := FurtherNotions.TorusPrimeForm.primeFactor_eq hab hd
  simp only [FurtherNotions.OddTheta.normalised_eq] at h2
  refine (congrArg Prod.fst
    (FurtherTheory.nonperturbativeKernel_eq curve μ ν ħ h hv (isPeriodData _ _))).trans ?_
  simp only [h1]
  exact congrArg (fun c => Complex.exp _ * c * _) h2

/-- The integrals `G^{h,(d)}_n` of the forms over a path and the vertical cycle. -/
def periodTensor (γ : ℝ → SquareTorus) (h n d : ℕ) : ℂ :=
  iteratedIntegral (n + d) (Fin.append (fun _ : Fin n => γ) fun _ : Fin d => cycleB (1 / 4) 0)
    (curve.form h (n + d)) / (n.factorial * ((2 * π * Complex.I) ^ d * d.factorial))

/-- The first coefficient of Borot and Eynard on p.36 for theta functions at `w` and at `z`, with
the last term, which is missing there. -/
def firstCoefficient (T : ℕ → ℂ → ℂ) (G : ℕ → ℕ → ℕ → ℂ) (z w : ℂ) : ℂ :=
  G 1 1 0 + G 0 3 0 + T 1 w * G 0 2 1 + T 2 w * G 0 1 2 + (T 3 w - T 3 z) * G 0 0 3 +
    (T 1 w - T 1 z) * G 1 0 1

/-- It is minus the first coefficient of the series: on p.20 stands the recursion kernel of `-v du`,
and for its forms the formula of p.36 is the coefficient at `-ħ`. -/
theorem coeff_one_kernel_squareTorus {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1 / 2)
    {vA vB : Fin 1 → ℝ → ℂ} {v : ℝ → ℂ} (h : IsBranch vA vB)
    (hv : ∀ k, IsLogBranch ℓ (![path a b] k) (![v] k)) {μ ν : Fin 1 → ℂ} {ħ z w : ℂ}
    (hz : argument vA vB ħ = fun _ => z) (hw : w = z + (b - a))
    (h0 : thetaWithCharacteristic !![Complex.I] μ ν (fun _ => z) ≠ 0)
    (h1 : thetaWithCharacteristic !![Complex.I] μ ν (fun _ => w) ≠ 0) :
    PowerSeries.coeff 1 (nonperturbativeKernel curve h hv μ ν ħ).2 =
      -firstCoefficient (thetaQuotient Complex.I μ ν) (periodTensor (path a b)) z w := by
  obtain ⟨h2, h3⟩ := avoids (c := Complex.I / 2 + a) (v := (b - a : ℝ)) fun t ht hm => by
    have h2 := mul_nonneg ht.1 (sub_pos.2 hab).le
    rw [show Complex.I / 2 + a + t * (b - a : ℝ) = Complex.I / 2 + (a + t * (b - a) : ℝ) by
      push_cast; ring, line_add_self_mem (by linarith) (by nlinarith [ht.2])] at hm
    linarith
  obtain ⟨h4, h5⟩ := avoids fun t _ => notMem_cycleB t
  refine Eq.trans ?_ (FurtherNotions.FirstCoefficient.coeff_one_kernel (S := curve)
    (fun a => dv_ne_zero) (γ := path a b) (Fin.forall_fin_two.2 ⟨h2, h4⟩)
    (Fin.forall_fin_two.2 ⟨h3, h5⟩) (τ := Complex.I) (by simp) (T := thetaQuotient Complex.I μ ν)
    (fun _ _ => rfl) (G := periodTensor (path a b)) (fun _ _ _ => rfl) h0 h1)
  rw [FurtherTheory.nonperturbativeKernel_eq curve μ ν ħ h hv (isPeriodData _ _)]
  simp only [argument, action] at hz
  simp only [hz, hw, Fin.sum_univ_one]
  exact congrArg (fun c => PowerSeries.coeff 1 (thetaMean !![Complex.I] μ ν (fun _ => z + c) _ * _))
    ((integralAlong_loop _ _).trans (Complex.ofReal_sub b a))

end Torus

end TopologicalRecursion.NonperturbativeKernelSanity

end
