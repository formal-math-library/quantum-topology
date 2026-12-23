/-
The normal form of a family of plane curves that unfolds a cusp versally.
-/
import Canon.Lemmas.Analysis.EvenFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.ParametricMorse

/-!
# The versal deformation of a semi-cubical cusp

A family of plane curves has a semi-cubical cusp at one time if the first derivative vanishes and
the next two are linearly independent.  It is versal if the velocity leaves zero in a direction
which is not that of the cusp.  Then, up to changes of the parameter of the curves and of the
coordinates of the plane, it is the family `(x², x (x² + s))`, where `s` is a change of time.

## Main results

* `VersalCusp.exists_normal_form`: the normal form.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace VersalCusp

/-- The derivative of a member of a family. -/
theorem hasDerivAt_slice {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (t x : ℝ) :
    HasDerivAt (fun x => F (t, x)) (fderiv ℝ F (t, x) (0, 1)) x :=
  (hF.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

/-- The derivative of a family in the variable is smooth. -/
theorem contDiff_slice {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ fun q => fderiv ℝ F q (0, 1) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

/-- The derivative of a function of the square. -/
theorem hasDerivAt_comp_sq {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (x : ℝ) :
    HasDerivAt (fun x => A (x ^ 2)) (2 * x * deriv A (x ^ 2)) x :=
  ((hA.differentiable (by simp) (x ^ 2)).hasDerivAt.comp x (hasDerivAt_pow 2 x)).congr_deriv
    (by simp [mul_comm])

/-- The third derivative of an even function plus an odd one. -/
theorem iterate_deriv_even_add_odd {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    deriv^[3] (fun x => A (x ^ 2) + x * B (x ^ 2)) 0 = 6 * deriv B 0 := by
  have hA' : ContDiff ℝ ∞ (deriv A) := (contDiff_infty_iff_deriv.1 hA).2
  have hB' : ContDiff ℝ ∞ (deriv B) := (contDiff_infty_iff_deriv.1 hB).2
  have hmul {K : ℝ → ℝ} (hK : ContDiff ℝ ∞ K) (x : ℝ) :
      HasDerivAt (fun x => x * K x) (K x + x * deriv K x) x := by
    simpa using (hasDerivAt_id' x).fun_mul (hK.differentiable (by simp) x).hasDerivAt
  set K : ℝ → ℝ := fun x => 2 * deriv A (x ^ 2) + x * (2 * deriv B (x ^ 2)) with hK
  have hB2 : ContDiff ℝ ∞ fun x => 2 * deriv B (x ^ 2) :=
    contDiff_const.mul (hB'.comp (contDiff_id.pow 2))
  have hKs : ContDiff ℝ ∞ K :=
    (contDiff_const.mul (hA'.comp (contDiff_id.pow 2))).add (contDiff_id.mul hB2)
  have h1 : deriv (fun x => A (x ^ 2) + x * B (x ^ 2)) = fun x => B (x ^ 2) + x * K x :=
    funext fun x => (((hasDerivAt_comp_sq hA x).add
      (hmul (hB.comp (contDiff_id.pow 2)) x)).congr_deriv (by
        rw [show deriv (B ∘ fun x => id x ^ 2) x = _ from (hasDerivAt_comp_sq hB x).deriv]
        simp only [hK, Function.comp_apply, id_eq]
        ring)).deriv
  have h2 : deriv (fun x => B (x ^ 2) + x * K x) =
      fun x => K x + x * (2 * deriv B (x ^ 2) + deriv K x) :=
    funext fun x => (((hasDerivAt_comp_sq hB x).add (hmul hKs x)).congr_deriv (by ring)).deriv
  have h3 : deriv K 0 = 2 * deriv B 0 :=
    (((hasDerivAt_comp_sq hA' 0).const_mul 2).add (hmul hB2 0)).congr_deriv (by simp) |>.deriv
  show deriv (deriv (deriv _)) 0 = _
  rw [h1, h2]
  have hK' : ContDiff ℝ ∞ (deriv K) := (contDiff_infty_iff_deriv.1 hKs).2
  refine (((hKs.differentiable (by simp) 0).hasDerivAt.add (hmul (hB2.add hK') 0)).congr_deriv
    ?_).deriv
  rw [h3]
  simp
  ring

/-- The third derivative of a composition at a double zero of the derivative. -/
theorem iterate_deriv_comp {f γ : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hγ : ContDiff ℝ ∞ γ) {x : ℝ}
    (h1 : deriv f (γ x) = 0) (h2 : deriv^[2] f (γ x) = 0) :
    deriv^[3] (fun x => f (γ x)) x = deriv^[3] f (γ x) * deriv γ x ^ 3 := by
  have hd {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
    (contDiff_infty_iff_deriv.1 hf).2
  have hc {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
      HasDerivAt (fun x => f (γ x)) (deriv f (γ x) * deriv γ x) x :=
    (hf.differentiable (by simp) _).hasDerivAt.comp x (hγ.differentiable (by simp) x).hasDerivAt
  have hγ' (x : ℝ) : HasDerivAt (deriv γ) (deriv (deriv γ) x) x :=
    ((hd hγ).differentiable (by simp) x).hasDerivAt
  have hγ'' : HasDerivAt (deriv (deriv γ)) (deriv (deriv (deriv γ)) x) x :=
    ((hd (hd hγ)).differentiable (by simp) x).hasDerivAt
  have e1 : deriv (fun x => f (γ x)) = fun x => deriv f (γ x) * deriv γ x :=
    funext fun x => (hc hf x).deriv
  have e2 : deriv (fun x => deriv f (γ x) * deriv γ x) =
      fun x => deriv (deriv f) (γ x) * deriv γ x * deriv γ x + deriv f (γ x) * deriv (deriv γ) x :=
    funext fun x => ((hc (hd hf) x).mul (hγ' x)).deriv
  show deriv (deriv (deriv _)) x = deriv (deriv (deriv f)) (γ x) * _
  rw [e1, e2]
  refine (((((hc (hd (hd hf)) x).fun_mul (hγ' x)).fun_mul (hγ' x)).add
    ((hc (hd hf) x).fun_mul hγ'')).congr_deriv ?_).deriv
  rw [h1, show deriv (deriv f) (γ x) = 0 from h2]
  ring

/-- **The normal form of a versal cusp.**  Let `(F, G)` be a smooth family of plane curves, whose
member at the time `t₀` has a semi-cubical cusp at `x₀` in the direction of the first axis, and let
the velocity leave this direction as the time passes.  In a new parameter `y` of the curves, which
depends smoothly on the time, the first coordinate is `y²` and the second `y (y² + g)` up to changes
of the coordinates of the plane, for a function `g` of the time with a simple zero at `t₀`. -/
theorem exists_normal_form {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    {t₀ x₀ : ℝ} (hF1 : deriv (fun x => F (t₀, x)) x₀ = 0)
    (hF2 : deriv^[2] (fun x => F (t₀, x)) x₀ ≠ 0) (hG1 : deriv (fun x => G (t₀, x)) x₀ = 0)
    (hG2 : deriv^[2] (fun x => G (t₀, x)) x₀ = 0) (hG3 : deriv^[3] (fun x => G (t₀, x)) x₀ ≠ 0)
    (hGt : deriv (fun t => deriv (fun x => G (t, x)) x₀) t₀ ≠ 0) :
    ∃ (k : ℝ) (m g : ℝ → ℝ) (A C Y : ℝ × ℝ → ℝ), |k| = 1 ∧ ContDiff ℝ ∞ m ∧ ContDiff ℝ ∞ g ∧
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ C ∧ ContDiff ℝ ∞ Y ∧ g t₀ = 0 ∧ deriv g t₀ ≠ 0 ∧
      C (t₀, 0) ≠ 0 ∧ Y (t₀, 0) = x₀ ∧ 0 < fderiv ℝ Y (t₀, 0) (0, 1) ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 (t₀, 0), F (q.1, Y q) = m q.1 + k * q.2 ^ 2 / 2 ∧
        G (q.1, Y q) = A (q.1, q.2 ^ 2) + q.2 * (q.2 ^ 2 + g q.1) * C (q.1, q.2 ^ 2) := by
  have e1 {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (t : ℝ) :
      deriv (fun x => F (t, x)) = fun x => fderiv ℝ F (t, x) (0, 1) :=
    funext fun x => (hasDerivAt_slice hF t x).deriv
  have e2 {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (t x : ℝ) : deriv^[2] (fun x => F (t, x)) x =
      fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) (t, x) (0, 1) := by
    show deriv (deriv _) x = _
    rw [e1 hF, e1 (contDiff_slice hF)]
  -- the new parameter
  obtain ⟨k, Y, hk, hY, hY0, hY1, -, hFY⟩ := ParametricMorse.exists_square hF
    (by rwa [e1 hF] at hF1) (by rwa [e2 hF] at hF2)
  have hYt : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, Y q) := contDiff_fst.prodMk hY
  have hY' : ContDiff ℝ ∞ fun t : ℝ => (t, Y (t, 0)) :=
    hYt.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨A, B, hA, hB, hAB⟩ := EvenFamily.exists_contDiff_eq_add_smul (hG.comp hYt)
  have hG' : ContDiff ℝ ∞ fun q => fderiv ℝ G q (0, 1) := contDiff_slice hG
  have hmul {K : ℝ → ℝ} (hK : ContDiff ℝ ∞ K) : HasDerivAt (fun y => y * K y) (K 0) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).fun_mul (hK.differentiable (by simp) 0).hasDerivAt
  have hsec {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ ∞ K) (t : ℝ) : ContDiff ℝ ∞ fun u => K (t, u) :=
    hK.comp (contDiff_const.prodMk contDiff_id)
  -- the odd part at the origin is the velocity
  have hB0 (t : ℝ) : B (t, 0) = fderiv ℝ G (t, Y (t, 0)) (0, 1) * fderiv ℝ Y (t, 0) (0, 1) := by
    have h1 : HasDerivAt (fun y => G (t, Y (t, y))) (B (t, 0)) 0 := by
      rw [show (fun y => G (t, Y (t, y))) = fun y => A (t, y ^ 2) + y * B (t, y ^ 2) from
        funext fun y => hAB t y]
      simpa using (hasDerivAt_comp_sq (hsec hA t) 0).fun_add
        (hmul ((hsec hB t).comp (contDiff_id.pow 2)))
    exact h1.unique ((hasDerivAt_slice hG t _).comp 0 (hasDerivAt_slice hY t 0))
  have hB00 : B (t₀, 0) = 0 := by
    rw [hB0, hY0, ← congrFun (e1 hG t₀) x₀, hG1, zero_mul]
  have htime {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ ∞ K) {γ : ℝ → ℝ} {c t : ℝ} (hγ : HasDerivAt γ c t) :
      HasDerivAt (fun t => K (t, γ t)) (fderiv ℝ K (t, γ t) (1, 0) + c * fderiv ℝ K (t, γ t) (0, 1))
        t := by
    refine ((hK.differentiable (by simp) (t, γ t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk hγ)).congr_deriv ?_
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  have hBt : deriv (fun t => B (t, 0)) t₀ ≠ 0 := by
    have h1 := htime hG' (htime hY (hasDerivAt_const t₀ 0))
    have h2 := h1.fun_mul (htime (contDiff_slice hY) (hasDerivAt_const t₀ 0))
    have h3 := (htime hG' (hasDerivAt_const t₀ x₀)).deriv
    simp only [hY0, ← e2 hG, hG2, ← congrFun (e1 hG t₀) x₀, hG1, mul_zero, zero_mul, add_zero]
      at h2 h3
    rw [funext hB0, h2.deriv, ← h3]
    simp only [e1 hG] at hGt
    exact mul_ne_zero hGt hY1.ne'
  have hBu : deriv (fun u => B (t₀, u)) 0 ≠ 0 := by
    have h1 := iterate_deriv_even_add_odd (hsec hA t₀) (hsec hB t₀)
    have h2 := iterate_deriv_comp (hsec hG t₀) (hsec hY t₀) (x := 0) (by rwa [hY0]) (by rwa [hY0])
    have h3 : (fun y => G (t₀, Y (t₀, y))) = fun y => A (t₀, y ^ 2) + y * B (t₀, y ^ 2) :=
      funext fun y => hAB t₀ y
    rw [h3, h1, hY0] at h2
    refine fun h0 => mul_ne_zero hG3 (pow_ne_zero 3 hY1.ne') ?_
    rw [← congrFun (e1 hY t₀) 0, ← h2, h0, mul_zero]
  -- the zero of the odd part
  obtain ⟨ψ, ε, _, hε, _, _, hψ, hψ0, hBψ⟩ :=
    ParametricMorse.exists_contDiff_implicit hB hB00 hBu one_pos
  obtain ⟨H, hH, hKH, -⟩ := QuantisationTheory.BVBFV.exists_eq_smul_of_zero_at_zero
    (F := fun q : ℝ × ℝ => B (q.1, ψ q.1 + q.2) - B (q.1, ψ q.1))
    ((hB.comp (contDiff_fst.prodMk ((hψ.comp contDiff_fst).add contDiff_snd))).sub
      (hB.comp (contDiff_fst.prodMk (hψ.comp contDiff_fst)))) fun t => by simp
  refine ⟨k, fun t => F (t, Y (t, 0)), fun t => -ψ t, A, fun q => H (q.1, q.2 - ψ q.1), Y, hk,
    hF.comp hY', hψ.neg, hA,
    hH.comp (contDiff_fst.prodMk (contDiff_snd.sub (hψ.comp contDiff_fst))), hY, by simp [hψ0],
    fun h0 => hBt ?_, fun h0 => hBu ?_, hY0, hY1, ?_⟩
  · have h1 : HasDerivAt ψ 0 t₀ := by
      have h1 := (hψ.differentiable (by simp) t₀).hasDerivAt
      rwa [← neg_neg (deriv ψ t₀), ← deriv.fun_neg, h0, neg_zero] at h1
    have h2 : (fun t => B (t, ψ t)) =ᶠ[𝓝 t₀] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht using (hBψ t ht).2.1
    have h3 := (htime hB h1).unique ((hasDerivAt_const t₀ 0).congr_of_eventuallyEq h2)
    rwa [hψ0, ← (htime hB (hasDerivAt_const t₀ 0)).deriv] at h3
  · have h1 : (fun u => B (t₀, u)) = fun u => u * H (t₀, u) := funext fun u => by
      simpa [hψ0, hB00] using hKH (t₀, u)
    rw [h1, (hmul (hsec hH t₀)).deriv]
    simpa [hψ0] using h0
  · filter_upwards [hFY, continuousAt_fst.eventually (Metric.ball_mem_nhds t₀ hε)] with q hq hq1
    have h1 := hKH (q.1, q.2 ^ 2 - ψ q.1)
    rw [(hBψ q.1 hq1).2.1, sub_zero, add_sub_cancel] at h1
    exact ⟨hq, (hAB q.1 q.2).trans (by rw [h1, smul_eq_mul, smul_eq_mul]; ring)⟩

end VersalCusp
