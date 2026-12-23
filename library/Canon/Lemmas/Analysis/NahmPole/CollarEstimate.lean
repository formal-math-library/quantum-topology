/-
The a priori inequality of a first order system in a collar of a simple pole.
-/
import Canon.Lemmas.Analysis.NahmPole.DerivativeEstimate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The collar inequality at a pole

The coefficients of a system `∂ₑ + t⁻¹ A + ∑ i, a i ∂ᵢ` with skew `a i` that anticommute with the
symmetric `A` and satisfy the Clifford relations with a positive form satisfy the hypotheses of
the weighted inequality and of the weighted bound on derivatives.  Close to `t = 0` the system
bounds the weighted norm of first order, also after a perturbation that is small against `t⁻¹`.

## Main definitions

* `NahmPole.PoleData`: the relations between the coefficients.

## Main results

* `NahmPole.PoleData.exists_collar_estimate`: the inequality for compact supports in `t > 0`.
* `NahmPole.PoleData.neg`: the data of the formal adjoint.
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι]

/-- The relations between the coefficients of a system with a simple pole: `t` is the normal
coordinate, `A` the symmetric pole with `m ‖p‖ ≤ ‖A p‖`, and the tangential symbol is skew,
anticommutes with `A` and satisfies the Clifford relations with the form `G`. -/
structure PoleData (t : E →L[ℝ] ℝ) (e : E) (v : ι → E) (A : F →L[ℝ] F)
    (a : ι → E → F →L[ℝ] F) (G : ι → ι → E → ℝ) (m : ℝ) : Prop where
  normal : t e = 1
  tangential : ∀ i, t (v i) = 0
  symm : ∀ p q, ⟪A p, q⟫ = ⟪p, A q⟫
  le_pole : ∀ p, m * ‖p‖ ≤ ‖A p‖
  contDiff_symbol : ∀ i, ContDiff ℝ 1 (a i)
  contDiff_form : ∀ i j, ContDiff ℝ 1 (G i j)
  skew : ∀ i x p q, ⟪a i x p, q⟫ = -⟪p, a i x q⟫
  anticomm : ∀ i x p, A (a i x p) = -a i x (A p)
  clifford : ∀ i j x p, a i x (a j x p) + a j x (a i x p) = (-2 * G i j x) • p

namespace PoleData

variable {t : E →L[ℝ] ℝ} {e : E} {v : ι → E} {A : F →L[ℝ] F} {a : ι → E → F →L[ℝ] F}
  {G : ι → ι → E → ℝ} {m : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
/-- The product of the pole and the symbol is symmetric. -/
theorem symm_comp (h : PoleData t e v A a G m) (i : ι) (x : E) (p q : F) :
    ⟪A (a i x p), q⟫ = ⟪p, A (a i x q)⟫ := by
  rw [h.symm, h.skew, h.anticomm i x q, inner_neg_right]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
/-- The formal adjoint, with its sign changed, satisfies the same relations. -/
theorem neg (h : PoleData t e v A a G m) :
    PoleData t e v (-A) (fun i x => -a i x) G m where
  normal := h.normal
  tangential := h.tangential
  symm p q := by simp [h.symm]
  le_pole p := by simpa using h.le_pole p
  contDiff_symbol i := (h.contDiff_symbol i).neg
  contDiff_form := h.contDiff_form
  skew i x p q := by simp [h.skew]
  anticomm i x p := by simp [h.anticomm]
  clifford i j x p := by simpa using h.clifford i j x p

/-- **The collar inequality.**  For `|lam| < m`, on functions supported in a compact set close to
`t = 0`, a perturbation `f` of the system that is small against `t⁻¹` bounds the weighted square
norms of the function and of all its first derivatives. -/
theorem exists_collar_estimate (h : PoleData t e v A a G m) {K : Set E} (hK : IsCompact K)
    {c : ℝ} (hc : 0 < c)
    (hpos : ∀ x ∈ K, ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    {lam : ℝ} (hlam : |lam| < m) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E → F, ContDiff ℝ 2 u → tsupport u ⊆ K →
      (∀ x ∈ tsupport u, 0 < t x) → (∀ x ∈ tsupport u, t x ≤ δ) → ∀ f : E → F,
      (∀ x, 0 < t x → ContinuousAt f x) → (∀ x ∉ tsupport u, f x = 0) →
      (∀ x ∈ tsupport u, ‖f x - poleSystem t e v A a u x‖ ≤ η * (t x)⁻¹ * ‖u x‖) →
        (∫ x, t x ^ (-2 * lam - 1) * ‖u x‖ ^ 2 ∂μ) +
            (∫ x, t x ^ (-2 * lam + 1) * ‖fderiv ℝ u x e‖ ^ 2 ∂μ) +
            ∑ i, (∫ x, t x ^ (-2 * lam + 1) * ‖fderiv ℝ u x (v i)‖ ^ 2 ∂μ) ≤
          C * ∫ x, t x ^ (-2 * lam + 1) * ‖f x‖ ^ 2 ∂μ := by
  set vO : Option ι → E := fun o => o.elim e v
  set aO : Option ι → E → F →L[ℝ] F := fun o => o.elim (fun _ => ContinuousLinearMap.id ℝ F) a
    with haO
  set BO : Option ι → Option ι → E → F →L[ℝ] F := fun o o' =>
    match o, o' with
    | none, none => fun _ => ContinuousLinearMap.id ℝ F
    | none, some j => a j
    | some i, none => fun x => -a i x
    | some i, some j => fun x => -(a i x ∘L a j x)
  set GO : Option ι → Option ι → E → ℝ := fun o o' =>
    match o, o' with
    | none, none => fun _ => 1
    | none, some _ => fun _ => 0
    | some _, none => fun _ => 0
    | some i, some j => G i j
  have hab : ∀ o o' x p q, ⟪aO o x p, aO o' x q⟫ = ⟪p, BO o o' x q⟫ := by
    rintro (_ | i) (_ | j) x p q <;> simp [aO, BO, h.skew]
  have hB : ∀ o o', ContDiff ℝ 1 (BO o o') := by
    rintro (_ | i) (_ | j)
    · exact contDiff_const
    · exact h.contDiff_symbol j
    · exact (h.contDiff_symbol i).neg
    · exact ((h.contDiff_symbol i).clm_comp (h.contDiff_symbol j)).neg
  have hG : ∀ o o', ContDiff ℝ 1 (GO o o') := by
    rintro (_ | i) (_ | j)
    exacts [contDiff_const, contDiff_const, contDiff_const, h.contDiff_form i j]
  have hBG : ∀ o o' x, BO o o' x + BO o' o x =
      (2 * GO o o' x) • ContinuousLinearMap.id ℝ F := by
    rintro (_ | i) (_ | j) x <;> ext p <;> simp [BO, GO]
    · rw [two_smul]
    · linear_combination (norm := module) -(h.clifford i j x p)
  have haC : ∀ o, Continuous (aO o) := by
    rintro (_ | i)
    exacts [continuous_const, (h.contDiff_symbol i).continuous]
  have hposO : ∀ x ∈ K, ∀ p : Option ι → F,
      min c 1 * ∑ o, ‖p o‖ ^ 2 ≤ ∑ o, ∑ o', GO o o' x * ⟪p o, p o'⟫ := by
    intro x hx p
    simp only [Fintype.sum_option, GO, one_mul, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, real_inner_self_eq_norm_sq]
    have h1 := hpos x hx fun i => p (some i)
    have h2 : 0 ≤ ∑ i, ‖p (some i)‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) (min_le_right _ _))
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) h2).trans h1)
  obtain ⟨C₁, hC₁, hd⟩ := exists_sum_integral_weight_fderiv_le (μ := μ) t hK vO haC hab hB hG
    hBG (lt_min hc one_pos) hposO (1 / 2 - lam)
  have cM : Continuous fun x => ∑ i, ‖fderiv ℝ (a i) x (v i)‖ := continuous_finsetSum _ fun i _ =>
    (((h.contDiff_symbol i).continuous_fderiv one_ne_zero).clm_apply continuous_const).norm
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn cM.continuousOn
  set M := max M₀ 0
  set g := m * (m - |lam|)
  have hg : 0 < g := mul_pos ((abs_nonneg lam).trans_lt hlam) (sub_pos.2 hlam)
  set L := ‖A‖ + 1
  have hL : 0 < L := by positivity
  set δ := g / (4 * L * (M + 1))
  set η := min 1 (g / (4 * L))
  have hM : 0 ≤ M := le_max_right _ _
  have hδ : 0 < δ := by positivity
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hsmall : ‖A‖ * (M * δ + η) < g := by
    have e1 : M * δ ≤ g / (4 * L) := by
      have e : (M + 1) * δ = g / (4 * L) := by simp only [δ]; field_simp
      nlinarith
    have e2 : ‖A‖ * (M * δ + η) ≤ L * (g / (4 * L) + g / (4 * L)) := by
      refine mul_le_mul ?_ (add_le_add e1 (min_le_right _ _)) (by positivity) hL.le
      simp [L]
    have e3 : L * (g / (4 * L) + g / (4 * L)) = g / 2 := by field_simp; ring
    linarith
  set κ := (‖A‖ / (g - ‖A‖ * (M * δ + η))) ^ 2
  have hκ : 0 ≤ κ := sq_nonneg _
  refine ⟨δ, hδ, η, hη, κ + C₁ * (2 + (2 * L ^ 2 + 1) * κ), by positivity,
    fun u hu hsK ht htδ f hf hf0 hfu => ?_⟩
  have hs : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact hK
    ((subset_tsupport u).trans hsK)
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  set N : E → ℝ := fun x => t x ^ (-2 * lam - 1) * ‖u x‖ ^ 2
  set Q : E → ℝ := fun x => t x ^ (-2 * lam + 1) * ‖f x‖ ^ 2
  have k1 : ∫ x, N x ∂μ ≤ κ * ∫ x, Q x ∂μ :=
    integral_weight_norm_sq_le h.normal h.tangential h.symm h.contDiff_symbol h.symm_comp hu1 hs
      ht h.le_pole hlam.le hM htδ
      (fun x hx => ((le_abs_self _).trans (hM₀ x (hsK hx))).trans (le_max_left _ _)) hsmall
      hf hf0 hfu
  have k2 := hd u hu hsK ht
  have e2s : 2 * (1 / 2 - lam) = -2 * lam + 1 := by ring
  have e2s' : -2 * lam + 1 - 2 = -2 * lam - 1 := by ring
  simp only [e2s, e2s', Fintype.sum_option, vO, haO, Option.elim,
    ContinuousLinearMap.id_apply] at k2
  set R : E → ℝ := fun x => t x ^ (-2 * lam + 1) *
    ‖fderiv ℝ u x e + ∑ i, a i x (fderiv ℝ u x (v i))‖ ^ 2
  have cw : ∀ r : ℝ, ∀ x, 0 < t x → ContinuousAt (fun y => t y ^ r) x := fun r x hx =>
    (hasFDerivAt_weight t r hx).continuousAt
  have iN : Integrable N μ := integrable_of_support hs ht
    (fun x hx => (cw _ x hx).mul (hu.continuous.norm.pow 2).continuousAt)
    fun x hx => by simp [N, image_eq_zero_of_notMem_tsupport hx]
  have iQ : Integrable Q μ := integrable_of_support hs ht
    (fun x hx => (cw _ x hx).mul ((hf x hx).norm.pow 2)) fun x hx => by simp [Q, hf0 x hx]
  have iR : Integrable R μ := integrable_of_support hs ht
    (fun x hx => (cw _ x hx).mul ((((hu1.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).add (continuous_finsetSum _ fun i _ =>
        (h.contDiff_symbol i).continuous.clm_apply ((hu1.continuous_fderiv one_ne_zero).clm_apply
          continuous_const))).norm.pow 2).continuousAt)
    fun x hx => by simp [R, fderiv_of_notMem_tsupport ℝ hx]
  have hpt : ∀ x, R x ≤ 2 * Q x + 2 * L ^ 2 * N x := by
    intro x
    by_cases hx : x ∈ tsupport u
    · have hT := ht x hx
      have eq1 : fderiv ℝ u x e + ∑ i, a i x (fderiv ℝ u x (v i)) =
          f x - (f x - poleSystem t e v A a u x) - (t x)⁻¹ • A (u x) := by
        simp [poleSystem]; abel
      have hb : ‖fderiv ℝ u x e + ∑ i, a i x (fderiv ℝ u x (v i))‖ ≤
          ‖f x‖ + L * (t x)⁻¹ * ‖u x‖ := by
        rw [eq1]
        refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
        have e1 : ‖(t x)⁻¹ • A (u x)‖ ≤ (t x)⁻¹ * (‖A‖ * ‖u x‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hT)]
          exact mul_le_mul_of_nonneg_left (A.le_opNorm _) (inv_pos.2 hT).le
        have e2 : η * (t x)⁻¹ * ‖u x‖ ≤ 1 * (t x)⁻¹ * ‖u x‖ := by
          gcongr; exact min_le_left _ _
        have := hfu x hx
        simp only [L]
        nlinarith
      have w : t x ^ (-2 * lam - 1) = t x ^ (-2 * lam + 1) * (t x)⁻¹ ^ 2 := by
        rw [inv_pow, ← Real.rpow_natCast (t x) 2, ← div_eq_mul_inv, ← Real.rpow_sub hT]
        norm_num
        ring_nf
      simp only [R, Q, N, w]
      calc t x ^ (-2 * lam + 1) * ‖fderiv ℝ u x e + ∑ i, a i x (fderiv ℝ u x (v i))‖ ^ 2
          ≤ t x ^ (-2 * lam + 1) * (2 * ‖f x‖ ^ 2 + 2 * (L * (t x)⁻¹ * ‖u x‖) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_)
              (Real.rpow_pos_of_pos hT _).le
            nlinarith [sq_nonneg (‖f x‖ - L * (t x)⁻¹ * ‖u x‖)]
        _ = _ := by ring
    · simp [R, Q, N, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx,
        hf0 x hx]
  have k3 : ∫ x, R x ∂μ ≤ 2 * (∫ x, Q x ∂μ) + 2 * L ^ 2 * ∫ x, N x ∂μ := by
    have := integral_mono iR ((iQ.const_mul 2).add (iN.const_mul (2 * L ^ 2))) hpt
    simp only [Pi.add_apply] at this
    rwa [integral_add (iQ.const_mul 2) (iN.const_mul _), integral_const_mul,
      integral_const_mul] at this
  have k4 := mul_le_mul_of_nonneg_left k3 hC₁
  have k5 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ C₁ * (2 * L ^ 2 + 1) by positivity)
  simp only [N, Q, R] at k1 k4 k5 ⊢
  linarith

end PoleData

end NahmPole
