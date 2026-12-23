/-
Bounded inverses of completed linearisations, completed by a form or perturbed.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.LinearisationClose
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyGlueColumn

/-!
# Changes of bounded inverses

A linearisation completed by normalisations whose values lie on one line is completed by every
form that is nonzero on the vector with that normalisation, with a bound of the inverse that
depends only on the first bound, on the form and on that value.  A completed linearisation with a
bounded inverse keeps one under small changes of the coefficients and of the section.

## Main results

* `FarFloer.Signs.exists_equiv_of_line`: completion by a form.
* `FarFloer.Signs.exists_equiv_deriv_of_close`: small changes.
-/

open MeasureTheory Set Metric Filter
open FloerAnalysis
open GLUB (Jets Coefficients)
open scoped ENNReal

noncomputable section

namespace FarFloer.Signs

/-- **Completion by a form.**  Where `E` extends `L` by values that all lie on the line of `f₁`,
the extension by a form that is at least `a` on the vector over `f₁` has an inverse with a bound
made of those of `E` and of the form. -/
theorem exists_equiv_of_line {W Y K : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {L : W →L[ℝ] Y} {F : W →L[ℝ] K} (E : W ≃L[ℝ] Y × K) (hE : ∀ u, E u = (L u, F u)) {M : ℝ}
    (hM : ‖(E.symm : Y × K →L[ℝ] W)‖ ≤ M) {f₁ : K} (hline : ∀ u, ∃ t : ℝ, F u = t • f₁)
    (g : W →L[ℝ] ℝ) {N a : ℝ} (hg : ‖g‖ ≤ N) (ha : 0 < a) (hpos : a ≤ |g (E.symm (0, f₁))|) :
    ∃ E' : W ≃L[ℝ] Y × ℝ, (∀ u, E' u = (L u, g u)) ∧
      ‖(E'.symm : Y × ℝ →L[ℝ] W)‖ ≤ M + M * ‖f₁‖ * (1 + N * M) / a := by
  set w₁ := E.symm (0, f₁) with hw₁
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have hN₀ : 0 ≤ N := (norm_nonneg _).trans hg
  have hne : g w₁ ≠ 0 := fun h => by
    rw [h, abs_zero] at hpos
    linarith
  let i : Y →L[ℝ] W := (E.symm : Y × K →L[ℝ] W).comp (ContinuousLinearMap.inl ℝ Y K)
  have hi : ∀ y, L (i y) = y ∧ F (i y) = 0 := fun y => by
    have h := (hE (i y)).symm.trans (E.apply_symm_apply (y, 0))
    exact Prod.mk.inj h
  have hw : L w₁ = 0 ∧ F w₁ = f₁ :=
    Prod.mk.inj ((hE w₁).symm.trans (E.apply_symm_apply (0, f₁)))
  let G : Y × ℝ →L[ℝ] W := i.comp (ContinuousLinearMap.fst ℝ Y ℝ) +
    ((g w₁)⁻¹ • (ContinuousLinearMap.snd ℝ Y ℝ -
      (g.comp i).comp (ContinuousLinearMap.fst ℝ Y ℝ))).smulRight w₁
  have hG : ∀ z : Y × ℝ, G z = i z.1 + ((g w₁)⁻¹ * (z.2 - g (i z.1))) • w₁ := fun z => rfl
  have hleft : ∀ u, G ((L.prod g) u) = u := fun u => by
    obtain ⟨t, ht⟩ := hline u
    have hu : u = i (L u) + t • w₁ := E.injective (by
      rw [hE, hE, map_add, map_add, map_smul, map_smul, (hi _).1, (hi _).2, hw.1, hw.2, smul_zero,
        add_zero, zero_add, ht])
    have hgu : g u = g (i (L u)) + t * g w₁ := by
      conv_lhs => rw [hu]
      simp
    rw [hG, ContinuousLinearMap.prod_apply, hgu, add_sub_cancel_left, ← mul_assoc,
      mul_comm (g w₁)⁻¹ t, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    exact hu.symm
  have hright : ∀ z, (L.prod g) (G z) = z := fun z => by
    rw [ContinuousLinearMap.prod_apply, hG, map_add, map_add, map_smul, map_smul, (hi _).1, hw.1,
      smul_zero, add_zero, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ hne, one_mul,
      add_sub_cancel]
  refine ⟨ContinuousLinearEquiv.equivOfInverse (L.prod g) G hleft hright, fun u => rfl,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_⟩
  show ‖G z‖ ≤ _
  have hin : ‖i z.1‖ ≤ M * ‖z.1‖ := by
    refine ((E.symm : Y × K →L[ℝ] W).le_of_opNorm_le hM _).trans_eq ?_
    simp [Prod.norm_def]
  have hw₁n : ‖w₁‖ ≤ M * ‖f₁‖ := by
    refine ((E.symm : Y × K →L[ℝ] W).le_of_opNorm_le hM _).trans_eq ?_
    simp [Prod.norm_def]
  have hnum : |z.2 - g (i z.1)| ≤ (1 + N * M) * ‖z‖ := by
    rw [← Real.norm_eq_abs, add_mul, one_mul, mul_assoc]
    exact norm_sub_le_of_le (norm_snd_le z) ((g.le_of_opNorm_le hg _).trans
      (mul_le_mul_of_nonneg_left (hin.trans (mul_le_mul_of_nonneg_left (norm_fst_le z) hM₀)) hN₀))
  rw [hG, add_mul]
  refine norm_add_le_of_le (hin.trans (mul_le_mul_of_nonneg_left (norm_fst_le z) hM₀)) ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv]
  calc |g w₁|⁻¹ * |z.2 - g (i z.1)| * ‖w₁‖ ≤ a⁻¹ * ((1 + N * M) * ‖z‖) * (M * ‖f₁‖) := by
        gcongr
    _ = M * ‖f₁‖ * (1 + N * M) / a * ‖z‖ := by ring

/-- The completion by a form that is `a` on a vector near the one over the line. -/
theorem exists_equiv_of_line_near {W Y K : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {L : W →L[ℝ] Y} {F : W →L[ℝ] K} (E : W ≃L[ℝ] Y × K) (hE : ∀ u, E u = (L u, F u)) {M : ℝ}
    (hM : ‖(E.symm : Y × K →L[ℝ] W)‖ ≤ M) {f₁ : K} {n : ℝ} (hf : ‖f₁‖ ≤ n)
    (hline : ∀ u, ∃ t : ℝ, F u = t • f₁) (g : W →L[ℝ] ℝ) {N a e : ℝ} (hg : ‖g‖ ≤ N) (ha : 0 < a)
    {i : W} (hi : g i = a) (hnear : ‖E.symm (0, f₁) - i‖ ≤ e) (hsmall : N * e ≤ a / 2) :
    ∃ E' : W ≃L[ℝ] Y × ℝ, (∀ u, E' u = (L u, g u)) ∧
      ‖(E'.symm : Y × ℝ →L[ℝ] W)‖ ≤ M + M * n * (1 + N * M) / (a / 2) := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have hN₀ : 0 ≤ N := (norm_nonneg _).trans hg
  have h₁ : |g (E.symm (0, f₁)) - a| ≤ a / 2 := by
    rw [← hi, ← map_sub, ← Real.norm_eq_abs]
    exact ((g.le_of_opNorm_le hg _).trans (mul_le_mul_of_nonneg_left hnear hN₀)).trans
      (hsmall.trans_eq (by rw [hi]))
  obtain ⟨E', hE', hn⟩ := exists_equiv_of_line E hE hM hline g hg (half_pos ha)
    (by linarith [(abs_le.1 h₁).1, le_abs_self (g (E.symm (0, f₁)))])
  refine ⟨E', hE', hn.trans ?_⟩
  gcongr

/-- A completed map read through isomorphisms of the source and the target has a bounded
inverse. -/
theorem exists_equiv_conj {W W' Y Y' K : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (S : W ≃L[ℝ] W') (Z : Y ≃L[ℝ] Y') (E : W ≃L[ℝ] Y × K) {s q M : ℝ}
    (hS : ‖(S : W →L[ℝ] W')‖ ≤ s) (hq : 1 ≤ q) (hZ : ‖(Z.symm : Y' →L[ℝ] Y)‖ ≤ q)
    (hM : ‖(E.symm : Y × K →L[ℝ] W)‖ ≤ M) :
    ∃ E' : W' ≃L[ℝ] Y' × K, (∀ v, E' (S v) = (Z (E v).1, (E v).2)) ∧
      ‖(E'.symm : Y' × K →L[ℝ] W')‖ ≤ s * (M * q) := by
  have hs₀ : 0 ≤ s := (norm_nonneg _).trans hS
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  refine ⟨S.symm.trans (E.trans (Z.prodCongr (ContinuousLinearEquiv.refl ℝ K))),
    fun v => by simp, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_⟩
  show ‖S (E.symm (Z.symm z.1, z.2))‖ ≤ _
  have hz : ‖(Z.symm z.1, z.2)‖ ≤ q * ‖z‖ := max_le
    (((Z.symm : Y' →L[ℝ] Y).le_of_opNorm_le hZ _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le z) (zero_le_one.trans hq)))
    ((norm_snd_le z).trans (le_mul_of_one_le_left (norm_nonneg z) hq))
  calc ‖S (E.symm (Z.symm z.1, z.2))‖ ≤ s * (M * ‖(Z.symm z.1, z.2)‖) :=
        ((S : W →L[ℝ] W').le_of_opNorm_le hS _).trans (mul_le_mul_of_nonneg_left
          ((E.symm : Y × K →L[ℝ] W).le_of_opNorm_le hM _) hs₀)
    _ ≤ s * (M * (q * ‖z‖)) := by gcongr
    _ = s * (M * q) * ‖z‖ := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Linearisations of close coefficients at one section are close. -/
theorem norm_deriv_sub_deriv_le_of_close {J : Jets μ p V W} {c c' : Coefficients μ p V} {x : W}
    (hx : c.InBall J x) (hx' : c'.InBall J x) {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ᵐ ω ∂μ, ∀ z ∈ closedBall (0 : V) c.radius, ‖c.a ω z - c'.a ω z‖ ≤ δ ∧
      ‖c.Da ω z - c'.Da ω z‖ ≤ δ ∧ ‖c.Db ω z - c'.Db ω z‖ ≤ δ) (w : W) :
    ‖c.deriv J hx w - c'.deriv J hx' w‖ ≤
      δ * (‖J.dt‖ + J.supConst * ‖J.dt x‖ + ‖J.val‖) * ‖w‖ := by
  have hK := J.supConst_nonneg
  refine (GLUB.Lp_norm_le_sum_of_ae_le (c := ![δ, δ * (J.supConst * ‖w‖), δ])
    (g := ![J.dt w, J.dt x, J.val w]) ?_ ?_).trans ?_
  · intro i
    fin_cases i <;> simp <;> positivity
  · filter_upwards [Lp.coeFn_sub (c.deriv J hx w) (c'.deriv J hx' w), c.coeFn_deriv J hx w,
      c'.coeFn_deriv J hx' w, hx, hclose, J.ae_norm_val_le w] with ω h₀ h₁ h₂ hm hcl hv
    obtain ⟨e₁, e₂, e₃⟩ := hcl _ hm
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    rw [h₀, Pi.sub_apply, h₁, h₂]
    simp only [GLUB.Coefficients.derivFun, GLUB.quasilinearDeriv]
    rw [add_sub_add_comm, add_sub_add_comm, add_sub_add_left_eq_sub, ← sub_apply, ← sub_apply,
      ← sub_apply, ← sub_apply]
    refine norm_add₃_le.trans (add_le_add (add_le_add ?_ ?_) ?_)
    · exact ((c.a ω (J.val x ω) - c'.a ω (J.val x ω)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right e₁ (norm_nonneg _))
    · refine (((c.Da ω (J.val x ω) - c'.Da ω (J.val x ω)) (J.val w ω)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact ((c.Da ω (J.val x ω) - c'.Da ω (J.val x ω)).le_opNorm _).trans
        (mul_le_mul e₂ hv (norm_nonneg _) hδ)
    · exact ((c.Db ω (J.val x ω) - c'.Db ω (J.val x ω)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right e₃ (norm_nonneg _))
  · simp only [Fin.sum_univ_three, Matrix.cons_val]
    have h₁ := mul_le_mul_of_nonneg_left (J.dt.le_opNorm w) hδ
    have h₂ := mul_le_mul_of_nonneg_left (J.val.le_opNorm w) hδ
    linear_combination h₁ + h₂

/-- Linearisations at sections near in norm are close. -/
theorem norm_deriv_sub_deriv_le_of_near {J : Jets μ p V W} {c : Coefficients μ p V} {x y : W}
    (hx : c.InBall J x) (hy : c.InBall J y) (w : W) :
    ‖c.deriv J hx w - c.deriv J hy w‖ ≤ c.bound * J.supConst *
      (2 * ‖J.dt‖ + J.supConst * ‖J.dt x‖ + ‖J.val‖) * ‖y - x‖ * ‖w‖ := by
  have hK := J.supConst_nonneg
  refine (GLUA.norm_deriv_sub_deriv_le (c := c) (c' := c) (J := J) hx hy le_rfl (A := univ)
    (Eventually.of_forall fun _ _ => ⟨rfl, rfl, rfl⟩) (mul_nonneg hK (norm_nonneg (y - x))) ?_
    (e := J.dt (y - x)) ?_ w ?_).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
  · filter_upwards [(J.val.map_sub y x) ▸ Lp.coeFn_sub (J.val y) (J.val x),
      J.ae_norm_val_le (y - x)] with ω hω hb _
    rw [norm_sub_rev, ← Pi.sub_apply, ← hω]
    exact hb
  · filter_upwards [(J.dt.map_sub y x) ▸ Lp.coeFn_sub (J.dt y) (J.dt x)] with ω hω _
    rw [norm_sub_rev, ← Pi.sub_apply, ← hω]
  · filter_upwards [Lp.coeFn_sub (c.deriv J hx w) (c.deriv J hy w)] with ω hω
    rw [indicator_of_mem (mem_univ ω), hω, Pi.sub_apply]
  · have h := mul_le_mul_of_nonneg_left (J.dt.le_opNorm (y - x))
      (mul_nonneg c.bound_nonneg hK)
    linear_combination h

/-- **Small changes keep a bounded inverse.**  Where the coefficients are changed by at most `δ`
and the section by at most `ε`, both small against the bound of the inverse, that bound at most
doubles. -/
theorem exists_equiv_deriv_of_close [CompleteSpace V] [CompleteSpace W] {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    {J : Jets μ p V W} {c c' : Coefficients μ p V} {x y : W} {f : W →L[ℝ] K}
    (hx : c.InBall J x) (hy : c.InBall J y) (hy' : c'.InBall J y) {B S A M δ ε : ℝ}
    (hB : c.bound ≤ B) (hS : J.supConst ≤ S ∧ ‖J.dt‖ ≤ S ∧ ‖J.val‖ ≤ S) (hA : ‖J.dt x‖ ≤ A)
    (hδ : 0 ≤ δ) (hclose : ∀ᵐ ω ∂μ, ∀ z ∈ closedBall (0 : V) c.radius,
      ‖c.a ω z - c'.a ω z‖ ≤ δ ∧ ‖c.Da ω z - c'.Da ω z‖ ≤ δ ∧ ‖c.Db ω z - c'.Db ω z‖ ≤ δ)
    (hε : ‖y - x‖ ≤ ε) (E : W ≃L[ℝ] Lp V p μ × K) (hE : ∀ w, E w = (c.deriv J hx w, f w))
    (hM : ‖(E.symm : Lp V p μ × K →L[ℝ] W)‖ ≤ M)
    (hsmall : M * (S * (3 + A + S * ε) * δ + B * S * S * (3 + A) * ε) ≤ 1 / 2) :
    ∃ E' : W ≃L[ℝ] Lp V p μ × K, (∀ w, E' w = (c'.deriv J hy' w, f w)) ∧
      ‖(E'.symm : Lp V p μ × K →L[ℝ] W)‖ ≤ 2 * M := by
  obtain ⟨hS₁, hS₂, hS₃⟩ := hS
  have hM₀ : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans hM
  have hS₀ : 0 ≤ S := J.supConst_nonneg.trans hS₁
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans hA
  have hB₀ : 0 ≤ B := c.bound_nonneg.trans hB
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans hε
  set k := S * (3 + A + S * ε) * δ + B * S * S * (3 + A) * ε with hk
  have hk₀ : 0 ≤ k := by positivity
  have hAy : ‖J.dt y‖ ≤ A + S * ε := by
    refine (norm_le_norm_add_norm_sub' _ (J.dt x)).trans (add_le_add hA ?_)
    rw [← map_sub]
    exact ((J.dt.le_opNorm _).trans (mul_le_mul hS₂ hε (norm_nonneg _) hS₀))
  let D : W →L[ℝ] Lp V p μ × K := (c'.deriv J hy' - c.deriv J hx).prod 0
  have hD : ‖D‖ ≤ k := ContinuousLinearMap.opNorm_le_bound _ hk₀ fun w => by
    have h₁ := norm_deriv_sub_deriv_le_of_close hy hy' hδ hclose w
    have h₂ := norm_deriv_sub_deriv_le_of_near hx hy w
    have b₁ : δ * (‖J.dt‖ + J.supConst * ‖J.dt y‖ + ‖J.val‖) ≤ S * (3 + A + S * ε) * δ := by
      calc δ * (‖J.dt‖ + J.supConst * ‖J.dt y‖ + ‖J.val‖) ≤ δ * (S + S * (A + S * ε) + S) := by
            gcongr
        _ ≤ S * (3 + A + S * ε) * δ := by nlinarith [mul_nonneg hδ hS₀]
    have b₂ : c.bound * J.supConst * (2 * ‖J.dt‖ + J.supConst * ‖J.dt x‖ + ‖J.val‖) * ‖y - x‖ ≤
        B * S * S * (3 + A) * ε := by
      calc _ ≤ B * S * (2 * S + S * A + S) * ε := by
            have := J.supConst_nonneg
            gcongr
        _ = B * S * S * (3 + A) * ε := by ring
    calc ‖D w‖ = ‖c'.deriv J hy' w - c.deriv J hx w‖ := by simp [D, Prod.norm_def]
      _ ≤ ‖c.deriv J hy w - c'.deriv J hy' w‖ + ‖c.deriv J hx w - c.deriv J hy w‖ := by
          rw [norm_sub_rev (c.deriv J hy w) (c'.deriv J hy' w),
            norm_sub_rev (c.deriv J hx w) (c.deriv J hy w)]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (S * (3 + A + S * ε) * δ) * ‖w‖ + (B * S * S * (3 + A) * ε) * ‖w‖ :=
          add_le_add (h₁.trans (mul_le_mul_of_nonneg_right b₁ (norm_nonneg w)))
            (h₂.trans (mul_le_mul_of_nonneg_right b₂ (norm_nonneg w)))
      _ = k * ‖w‖ := by ring
  obtain ⟨E', hE', hn⟩ := Punctured.exists_equiv_of_norm_mul_le E D
    ((mul_le_mul hD hM (ContinuousLinearMap.opNorm_nonneg _) hk₀).trans (by linarith))
  refine ⟨E', fun w => ?_, hn.trans (mul_le_mul_of_nonneg_left hM zero_le_two)⟩
  rw [hE', hE]
  simp [D]

end FarFloer.Signs
