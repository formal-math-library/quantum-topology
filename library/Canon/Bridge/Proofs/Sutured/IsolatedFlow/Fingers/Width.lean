/-
Small widths stay transversal along a family of suture functions.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FingerFamily
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width

/-!
# Cuts along a moving suture function

Let the suture function of a piece move, transversal to the edge, while the sheet stays.  The
suture functions of all cuts of small width stay transversal as soon as, wherever a suture passes
the rim, some direction along the edge increases both the moving function and `Im φ`: a suture
may become tangent to the rim, with the side `R₊` on the positive side of the sheet.  At a point
of a cut with suture value zero the two differentials combine to
`dh + (2 S / Re φ) d Im φ` and `dS + c d Im φ` with `0 < c`, so no smallness enters.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_width_signFamily`
* `Canon.Sutured.Piece.IsFingerFamily.exists_width`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- In coordinates: near a point of the edge or the sheet the cuts by the moving sign are
transversal. -/
private theorem eventually_surjective_cut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Set E} (hT : IsOpen T) {H U V : E → ℝ}
    {S : ℝ × E → ℝ} (hH : ContDiffOn ℝ ∞ H T) (hU : ContDiffOn ℝ ∞ U T)
    (hV : ContDiffOn ℝ ∞ V T) (hS : ContDiffOn ℝ ∞ S (univ ×ˢ T))
    (hnorm : ∀ z ∈ T, 0 ≤ H z → U z ^ 2 + V z ^ 2 = 1) {z₀ : ℝ × E} (hz₀ : z₀.2 ∈ T)
    (hH₀ : 0 ≤ H z₀.2) (h0 : H z₀.2 = 0 ∨ U z₀.2 = 1)
    (hes : H z₀.2 = 0 → S z₀ = 0 →
      Surjective ((fderiv ℝ H z₀.2).prod (fderiv ℝ (fun w => S (z₀.1, w)) z₀.2)))
    (her : H z₀.2 = 0 → U z₀.2 = 1 →
      Surjective ((fderiv ℝ H z₀.2).prod (fderiv ℝ V z₀.2)))
    (hr : H z₀.2 = 0 → U z₀.2 = 1 → S z₀ = 0 → ∃ p : E, fderiv ℝ H z₀.2 p = 0 ∧
      0 < fderiv ℝ (fun w => S (z₀.1, w)) z₀.2 p ∧ 0 < fderiv ℝ V z₀.2 p) :
    ∀ᶠ z in 𝓝 z₀, 0 < H z.2 → 0 < (U z.2 - 1) ^ 2 + V z.2 ^ 2 →
      ((U z.2 - 1) ^ 2 + V z.2 ^ 2) * S z - H z.2 * V z.2 = 0 →
      Surjective ((fderiv ℝ (fun w => ((U w - 1) ^ 2 + V w ^ 2) * H w) z.2).prod
        (fderiv ℝ (fun w => ((U w - 1) ^ 2 + V w ^ 2) * S (z.1, w) - H w * V w) z.2)) := by
  set G : E → ℝ := fun w => (U w - 1) ^ 2 + V w ^ 2 with hGdef
  set DS : ℝ × E → E →L[ℝ] ℝ := fun z => fderiv ℝ (fun w => S (z.1, w)) z.2 with hDS
  have hG : ContDiffOn ℝ ∞ G T := ((hU.sub contDiffOn_const).pow 2).add (hV.pow 2)
  have hd : ∀ {f : E → ℝ}, ContDiffOn ℝ ∞ f T → ∀ w ∈ T, HasFDerivAt f (fderiv ℝ f w) w :=
    fun hf w hw => ((hf.contDiffAt (hT.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  have hSat : ∀ z : ℝ × E, z.2 ∈ T → DifferentiableAt ℝ S z := fun z hz =>
    (hS.contDiffAt ((isOpen_univ.prod hT).mem_nhds ⟨trivial, hz⟩)).differentiableAt (by simp)
  have dS : ∀ z : ℝ × E, z.2 ∈ T → HasFDerivAt (fun w => S (z.1, w)) (DS z) z.2 := fun z hz =>
    ((hSat z hz).comp z.2
      ((differentiableAt_const z.1).prodMk differentiableAt_id)).hasFDerivAt
  have hTmem : ∀ᶠ z in 𝓝 z₀, z.2 ∈ T := continuousAt_snd.eventually (hT.mem_nhds hz₀)
  have hct : ∀ {f : E → ℝ}, ContDiffOn ℝ ∞ f T → ContinuousAt f z₀.2 ∧
      ContinuousAt (fun z : ℝ × E => f z.2) z₀ ∧
      ContinuousAt (fun z : ℝ × E => fderiv ℝ f z.2) z₀ := fun hf =>
    ⟨hf.continuousOn.continuousAt (hT.mem_nhds hz₀),
      (hf.continuousOn.continuousAt (hT.mem_nhds hz₀)).comp continuousAt_snd,
      ((hf.continuousOn_fderiv_of_isOpen hT (by simp)).continuousAt (hT.mem_nhds hz₀)).comp
        continuousAt_snd⟩
  obtain ⟨-, cH, cDH⟩ := hct hH
  obtain ⟨-, cU, cDU⟩ := hct hU
  obtain ⟨-, cV, cDV⟩ := hct hV
  obtain ⟨-, cG, cDG⟩ := hct hG
  have cS : ContinuousAt S z₀ :=
    hS.continuousOn.continuousAt ((isOpen_univ.prod hT).mem_nhds ⟨trivial, hz₀⟩)
  have cDS : ContinuousAt DS z₀ := by
    refine ((((hS.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hT) (by simp)).continuousAt
      ((isOpen_univ.prod hT).mem_nhds ⟨trivial, hz₀⟩)).clm_comp
        (continuousAt_const (y := ContinuousLinearMap.inr ℝ ℝ E))).congr ?_)
    filter_upwards [hTmem] with z hz
    exact ((hSat z hz).hasFDerivAt.comp z.2
      ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv.symm
  have fC : ∀ w ∈ T, fderiv ℝ (fun y => G y * H y) w =
      G w • fderiv ℝ H w + H w • fderiv ℝ G w := fun w hw => ((hd hG w hw).mul (hd hH w hw)).fderiv
  have fR : ∀ z : ℝ × E, z.2 ∈ T → fderiv ℝ (fun y => G y * S (z.1, y) - H y * V y) z.2 =
      (G z.2 • DS z + S z • fderiv ℝ G z.2) - (H z.2 • fderiv ℝ V z.2 + V z.2 • fderiv ℝ H z.2) :=
    fun z hz => (((hd hG _ hz).mul (dS z hz)).sub ((hd hH _ hz).mul (hd hV _ hz))).fderiv
  -- two directions with a triangular matrix suffice
  have hminor : ∀ {A B : E →L[ℝ] ℝ} {p q : E}, A p = 0 → B p ≠ 0 → A q ≠ 0 →
      Surjective (A.prod B) := by
    rintro A B p q hp hbp hq ⟨a, b⟩
    refine ⟨(a / A q) • q + ((b - a / A q * B q) / B p) • p, ?_⟩
    simp only [ContinuousLinearMap.prod_apply, map_add, map_smul, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul, hp, mul_zero, add_zero, Prod.mk.injEq]
    exact ⟨div_mul_cancel₀ a hq, by rw [div_mul_cancel₀ _ hbp]; ring⟩
  by_cases hU₀ : U z₀.2 = 1
  swap
  · -- near the edge, off the sheet
    have hH0 : H z₀.2 = 0 := h0.resolve_right hU₀
    have hG0 : G z₀.2 ≠ 0 := fun h => hU₀ (by
      nlinarith [sq_nonneg (U z₀.2 - 1), sq_nonneg (V z₀.2), h])
    by_cases hS0 : S z₀ = 0
    · obtain ⟨p, hp⟩ := hes hH0 hS0 (0, 1)
      obtain ⟨q, hq⟩ := hes hH0 hS0 (1, 0)
      simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hp hq
      set A : ℝ × E → E →L[ℝ] ℝ := fun z => G z.2 • fderiv ℝ H z.2 + H z.2 • fderiv ℝ G z.2
      set B : ℝ × E → E →L[ℝ] ℝ := fun z => (G z.2 • DS z + S z • fderiv ℝ G z.2) -
        (H z.2 • fderiv ℝ V z.2 + V z.2 • fderiv ℝ H z.2)
      have cA : ContinuousAt A z₀ := (cG.smul cDH).add (cH.smul cDG)
      have cB : ContinuousAt B z₀ :=
        ((cG.smul cDS).add (cS.smul cDG)).sub ((cH.smul cDV).add (cV.smul cDH))
      have hne : ∀ᶠ z in 𝓝 z₀, A z p * B z q - A z q * B z p ≠ 0 :=
        (((cA.clm_apply continuousAt_const).mul (cB.clm_apply continuousAt_const)).sub
          ((cA.clm_apply continuousAt_const).mul (cB.clm_apply continuousAt_const))).eventually_ne
          (by simp [A, B, hH0, hS0, DS, hp.1, hp.2, hq.1, hq.2, hG0])
      filter_upwards [hne, hTmem] with z hz hzT _ _ _
      rintro ⟨a, b⟩
      refine ⟨((a * B z q - b * A z q) / (A z p * B z q - A z q * B z p)) • p +
        ((b * A z p - a * B z p) / (A z p * B z q - A z q * B z p)) • q, ?_⟩
      rw [fC _ hzT, fR z hzT]
      simp only [ContinuousLinearMap.prod_apply, map_add, map_smul]
      change (_ * A z p + _ * A z q, _ * B z p + _ * B z q) = (a, b)
      rw [Prod.mk.injEq, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hz,
        div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hz]
      constructor <;> ring
    · filter_upwards [((cG.mul cS).sub (cH.mul cV)).eventually_ne
        (show G z₀.2 * S z₀ - H z₀.2 * V z₀.2 ≠ 0 by simp [hH0, hG0, hS0])] with z hz _ _ h
      exact absurd h hz
  have hV₀ : V z₀.2 = 0 := by nlinarith [hnorm z₀.2 hz₀ hH₀, hU₀]
  have hUpos : ∀ᶠ z in 𝓝 z₀, 0 < U z.2 :=
    cU.eventually (lt_mem_nhds (show (0 : ℝ) < U z₀.2 by rw [hU₀]; exact one_pos))
  -- where the height is positive the differential of `G` is a multiple of that of `V`
  have hkey : ∀ᶠ z in 𝓝 z₀, 0 < H z.2 → 0 < G z.2 → 0 < U z.2 ∧ V z.2 ≠ 0 ∧
      (1 + U z.2) * G z.2 = 2 * V z.2 ^ 2 ∧
        fderiv ℝ G z.2 = (2 * V z.2 / U z.2) • fderiv ℝ V z.2 := by
    filter_upwards [hUpos, hTmem] with z hu hz hh hg
    have hn := hnorm z.2 hz hh.le
    have hev : (fun w => U w ^ 2 + V w ^ 2) =ᶠ[𝓝 z.2] fun _ => (1 : ℝ) := by
      filter_upwards [hT.mem_nhds hz,
        (hH.continuousOn.continuousAt (hT.mem_nhds hz)).eventually (lt_mem_nhds hh)] with w hw hw'
      exact hnorm w hw hw'.le
    have hzero := (((hd hU _ hz).pow 2).add ((hd hV _ hz).pow 2)).fderiv.symm.trans
      (hev.fderiv_eq.trans (fderiv_const_apply 1))
    have hG' := (((hd hU _ hz).sub_const 1).pow 2).add ((hd hV _ hz).pow 2)
    refine ⟨hu, fun hv => ?_, by simp only [hGdef]; nlinarith [hn],
      ContinuousLinearMap.ext fun p => ?_⟩
    · have hu1 : U z.2 = 1 := by nlinarith [hn, hv, hu]
      simp [hGdef, hv, hu1] at hg
    · have h' := DFunLike.congr_fun hzero p
      simp only [Nat.add_one_sub_one, pow_one, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        _root_.zero_apply] at h'
      rw [show fderiv ℝ G z.2 = _ from hG'.fderiv]
      simp only [Nat.add_one_sub_one, pow_one, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      field_simp
      linear_combination (U z.2 - 1) * h'
  -- a zero of the suture function has the height `2 V S / (1 + U)`
  have hheight : ∀ z : ℝ × E, V z.2 ≠ 0 → (1 + U z.2) * G z.2 = 2 * V z.2 ^ 2 →
      G z.2 * S z - H z.2 * V z.2 = 0 → (1 + U z.2) * H z.2 = 2 * V z.2 * S z :=
    fun z hv hGe hz => mul_left_cancel₀ hv (by linear_combination -(1 + U z.2) * hz + S z * hGe)
  by_cases hH0 : H z₀.2 = 0
  swap
  · -- inside the sheet there is no suture
    have hne : ∀ᶠ z in 𝓝 z₀, (1 + U z.2) * H z.2 ≠ 2 * V z.2 * S z := by
      have := (((continuousAt_const (y := (1 : ℝ))).add cU).mul cH).sub
        (((continuousAt_const (y := (2 : ℝ))).mul cV).mul cS)
      exact (this.eventually_ne (show (1 + U z₀.2) * H z₀.2 - 2 * V z₀.2 * S z₀ ≠ 0 by
        rw [hU₀, hV₀]; simpa using hH0)).mono fun z hz h => hz (sub_eq_zero.2 h)
    filter_upwards [hne, hkey] with z hz hk hh hg h
    obtain ⟨-, hv, hGe, -⟩ := hk hh hg
    exact absurd (hheight z hv hGe h) hz
  -- at the rim
  set L₁ : ℝ × E → E →L[ℝ] ℝ := fun z =>
    fderiv ℝ H z.2 + (2 * S z / U z.2) • fderiv ℝ V z.2 with hL₁
  have cL₁ : ContinuousAt L₁ z₀ :=
    cDH.add (((continuousAt_const.mul cS).div cU (by simp [hU₀])).smul cDV)
  obtain ⟨q, hq⟩ := her hH0 hU₀ (1, 0)
  simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hq
  obtain ⟨p₀, hp₀, hpV, hpS⟩ : ∃ p₀ : E, L₁ z₀ p₀ = 0 ∧ 0 < fderiv ℝ V z₀.2 p₀ ∧
      (S z₀ = 0 → 0 < DS z₀ p₀) := by
    by_cases hS0 : S z₀ = 0
    · obtain ⟨p, hpH, hpS, hpV⟩ := hr hH0 hU₀ hS0
      exact ⟨p, by simp [hL₁, hS0, hpH], hpV, fun _ => hpS⟩
    · obtain ⟨p, hp⟩ := her hH0 hU₀ (-(2 * S z₀), 1)
      simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hp
      exact ⟨p, by simp [hL₁, hU₀, hp.1, hp.2], by rw [hp.2]; exact one_pos, fun h => absurd h hS0⟩
  have hq₁ : L₁ z₀ q = 1 := by simp [hL₁, hq.1, hq.2]
  set P : ℝ × E → E := fun z => p₀ - (L₁ z p₀ / L₁ z q) • q with hP
  have cP : ContinuousAt P z₀ := continuousAt_const.sub
    (((cL₁.clm_apply continuousAt_const).div (cL₁.clm_apply continuousAt_const)
      (by simp [hq₁])).smul continuousAt_const)
  have hP₀ : P z₀ = p₀ := by simp [hP, hp₀]
  have hpos : ∀ᶠ z in 𝓝 z₀, 0 < fderiv ℝ V z.2 (P z) ∧
      (0 < DS z (P z) ∨ |DS z (P z)| * |V z.2| < |S z| * fderiv ℝ V z.2 (P z)) := by
    have c1 : ContinuousAt (fun z => fderiv ℝ V z.2 (P z)) z₀ := cDV.clm_apply cP
    have c2 : ContinuousAt (fun z => DS z (P z)) z₀ := cDS.clm_apply cP
    refine (c1.eventually (lt_mem_nhds (show 0 < fderiv ℝ V z₀.2 (P z₀) by rwa [hP₀]))).and ?_
    by_cases hS0 : S z₀ = 0
    · exact (c2.eventually (lt_mem_nhds (show 0 < DS z₀ (P z₀) by rw [hP₀]; exact hpS hS0))).mono
        fun z hz => .inl hz
    · refine ((c2.abs.mul cV.abs).eventually_lt (cS.abs.mul c1) ?_).mono fun z hz => .inr hz
      simp only [Pi.mul_apply, hV₀, abs_zero, mul_zero, hP₀]
      exact mul_pos (abs_pos.2 hS0) hpV
  filter_upwards [hpos, hkey, hTmem,
    (cL₁.clm_apply continuousAt_const).eventually_ne
      (show L₁ z₀ q ≠ 0 by rw [hq₁]; exact one_ne_zero)] with z hz hk hzT hzq hh hg hzero
  obtain ⟨hu, hv, hGe, hdG⟩ := hk hh hg
  obtain ⟨hVp, hSp⟩ := hz
  have hu' : (0 : ℝ) < 1 + U z.2 := by linarith
  have hHe := hheight z hv hGe hzero
  have hsum : 0 < DS z (P z) + H z.2 / G z.2 * ((2 + U z.2) / U z.2) * fderiv ℝ V z.2 (P z) := by
    have hc : 0 < H z.2 / G z.2 * ((2 + U z.2) / U z.2) := by positivity
    rcases hSp with h | h
    · positivity
    · have hHG : H z.2 / G z.2 = |S z| / |V z.2| := by
        rw [← abs_of_pos (div_pos hh hg), ← abs_div, show H z.2 / G z.2 = S z / V z.2 by
          rw [div_eq_div_iff hg.ne' hv]; linarith]
      have h1 : (1 : ℝ) ≤ (2 + U z.2) / U z.2 := by rw [le_div_iff₀ hu]; linarith
      have h2 : |DS z (P z)| < |S z| / |V z.2| * fderiv ℝ V z.2 (P z) := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ (abs_pos.2 hv)]
        exact h
      rw [← hHG] at h2
      nlinarith [neg_abs_le (DS z (P z)),
        mul_nonneg (sub_nonneg.2 h1) (mul_nonneg (div_pos hh hg).le hVp.le)]
  have hA : ∀ r, fderiv ℝ (fun w => G w * H w) z.2 r = G z.2 * L₁ z r := fun r => by
    rw [fC _ hzT, hdG]
    simp only [hL₁, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    field_simp
    linear_combination (-2 * fderiv ℝ V z.2 r) * hzero
  have hB : ∀ r, fderiv ℝ (fun w => G w * S (z.1, w) - H w * V w) z.2 r = G z.2 *
      (DS z r + H z.2 / G z.2 * ((2 + U z.2) / U z.2) * fderiv ℝ V z.2 r) - V z.2 * L₁ z r :=
    fun r => by
    rw [fR z hzT, hdG]
    simp only [hL₁, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    have key : ∀ g h u v s ds dh dv : ℝ, 0 < g → 0 < u → (1 + u) * h = 2 * v * s →
        g * ds + s * (2 * v / u * dv) - (h * dv + v * dh) =
          g * (ds + h / g * ((2 + u) / u) * dv) - v * (dh + 2 * s / u * dv) := by
      intro g h u v s ds dh dv hg0 hu0 he
      field_simp
      linear_combination (-2 * dv) * he
    exact key _ _ _ _ _ _ _ _ hg hu hHe
  have hLP : L₁ z (P z) = 0 := by
    simp [hP, map_sub, map_smul, div_mul_cancel₀ _ hzq]
  refine hminor (p := P z) (q := q) (by rw [hA, hLP, mul_zero]) ?_ ?_
  · rw [hB, hLP, mul_zero, sub_zero]
    exact (mul_pos hg hsum).ne'
  · rw [hA]
    exact mul_ne_zero hg.ne' hzq

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- Near a point of the edge or the sheet the cuts by the moving sign are transversal. -/
private theorem eventually_signFamily (hφ : P.IsSheet φ) {S : ℝ → N → ℝ}
    (hS : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => S p.1 p.2) {t₀ : ℝ} {x : N}
    (hx : 0 ≤ P.height x) (h0 : P.height x = 0 ∨ φ x = 1)
    (ht : P.height x = 0 → S t₀ x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, S t₀ y)) x))
    (hr : x ∈ P.rim φ → S t₀ x = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
      mvfderiv (𝓡 3) P.height x v = 0 ∧
        0 < mvfderiv (𝓡 3) (S t₀) x v ∧
        0 < mvfderiv (𝓡 3) (fun y => (φ y).im) x v) :
    ∀ᶠ p in 𝓝 (t₀, x), 0 < P.height p.2 → 0 < cutGauge φ p.2 →
      cutGauge φ p.2 * S p.1 p.2 - P.height p.2 * (φ p.2).im = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (cutGauge φ y * P.height y,
        cutGauge φ y * S p.1 y - P.height y * (φ y).im)) p.2) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x with hedef
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hex : e.symm (e x) = x := e.left_inv hxe
  have hinv : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
  have hsm : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
    fun hf => contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hinv)
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).re :=
    Complex.reCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hSt : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S t) := fun t =>
    hS.comp (contMDiff_const.prodMk contMDiff_id)
  have hS' : ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => S z.1 (e.symm z.2))
      (univ ×ˢ e.target) :=
    contMDiffOn_iff_contDiffOn.1 (hS.comp_contMDiffOn
      (contDiff_fst.contMDiff.contMDiffOn.prodMk (hinv.comp contDiff_snd.contMDiff.contMDiffOn
        fun z hz => hz.2)))
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ z ∈ e.target,
      DifferentiableAt ℝ (f ∘ e.symm) z := fun hf z hz =>
    ((hsm hf).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hmd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ v : TangentSpace (𝓡 3) x,
      mvfderiv (𝓡 3) f x v = fderiv ℝ (f ∘ e.symm) (e x) v := fun {f} hf v => by
    show (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v : ℝ) = _
    rw [((hf x).mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, PartialEquiv.coe_trans,
      PartialEquiv.coe_trans_symm, OpenPartialHomeomorph.toFun_eq_coe,
      OpenPartialHomeomorph.coe_toPartialEquiv_symm, ModelWithCorners.toPartialEquiv_coe,
      ModelWithCorners.toPartialEquiv_coe_symm, chartAt_self_eq,
      OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_coe, Function.comp_def, id,
      range_id, fderivWithin_univ, ← hedef]
    rfl
  have key := eventually_surjective_cut (S := fun z : ℝ × _ => S z.1 (e.symm z.2))
    e.open_target (hsm P.isCompactSide.contMDiff) (hsm hre) (hsm hφ.contMDiff_im) hS'
    (fun z _ hz => by
      have hn := hφ.norm_eq_one _ hz
      show (φ (e.symm z)).re ^ 2 + (φ (e.symm z)).im ^ 2 = 1
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow])
    (z₀ := (t₀, e x)) (e.map_source hxe) (by simpa [hex] using hx)
    (by simpa [hex] using h0.imp_right fun h => by rw [h, Complex.one_re])
    (fun hh hs0 => ?_) (fun hh hu => ?_) (fun hh hu hs0 => ?_)
  · have hc : ContinuousAt (fun p : ℝ × N => (p.1, e p.2)) (t₀, x) :=
      continuousAt_fst.prodMk ((e.continuousAt hxe).comp_of_eq continuousAt_snd rfl)
    filter_upwards [hc.eventually key, continuousAt_snd.eventually (e.open_source.mem_nhds hxe)]
      with ⟨t, y⟩ hy hye hh hg hzero
    have hey : e y ∈ e.target := e.map_source hye
    have hyy : e.symm (e y) = y := e.left_inv hye
    have hC : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun w => cutGauge φ w * P.height w :=
      (contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff
    have hR : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
        fun w => cutGauge φ w * S t w - P.height w * (φ w).im :=
      ((contMDiff_cutGauge hφ.contMDiff).mul (hSt t)).sub
        (P.isCompactSide.contMDiff.mul hφ.contMDiff_im)
    refine (surjective_mfderiv_iff x hye ((hC.prodMk_space hR y).mdifferentiableAt (by simp))).2 ?_
    rw [show (fun w => (cutGauge φ w * P.height w,
        cutGauge φ w * S t w - P.height w * (φ w).im)) ∘ e.symm =
      fun w => (((fun w => cutGauge φ w * P.height w) ∘ e.symm) w,
        ((fun w => cutGauge φ w * S t w - P.height w * (φ w).im) ∘ e.symm) w) from rfl,
      (hd hC _ hey).fderiv_prodMk (hd hR _ hey)]
    have hgauge : ∀ w, cutGauge φ w = ((φ w).re - 1) ^ 2 + (φ w).im ^ 2 := fun w => by
      simp [cutGauge, Complex.normSq_apply, sq]
    simp only [hgauge, Function.comp_def] at hg hzero ⊢
    exact hy (by simpa [hyy] using hh) (by simpa [hyy] using hg) (by simpa [hyy] using hzero)
  · have hh' : P.height x = 0 := by simpa [hex] using hh
    show Surjective ((fderiv ℝ (P.height ∘ e.symm) (e x)).prod
      (fderiv ℝ (S t₀ ∘ e.symm) (e x)))
    rw [← (hd P.isCompactSide.contMDiff _ (e.map_source hxe)).fderiv_prodMk
      (hd (hSt t₀) _ (e.map_source hxe))]
    exact (surjective_mfderiv_iff x hxe
      ((P.isCompactSide.contMDiff.prodMk_space (hSt t₀) x).mdifferentiableAt (by simp))).1
        (ht hh' (by simpa [hex] using hs0))
  · have hh' : P.height x = 0 := by simpa [hex] using hh
    have hu' : (φ x).re = 1 := by simpa [hex] using hu
    have hn := hφ.norm_eq_one x hx
    have hone : φ x = 1 := Complex.ext hu' (by
      have h2 : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
      rw [hu', one_mul, add_eq_left, mul_self_eq_zero] at h2
      simpa using h2)
    rw [← (hd P.isCompactSide.contMDiff _ (e.map_source hxe)).fderiv_prodMk
      (hd hφ.contMDiff_im _ (e.map_source hxe))]
    exact (surjective_mfderiv_iff x hxe
      ((P.isCompactSide.contMDiff.prodMk_space hφ.contMDiff_im x).mdifferentiableAt (by simp))).1
        (hφ.transverse x hh' hone)
  · have hh' : P.height x = 0 := by simpa [hex] using hh
    have hone : φ x = 1 := by
      refine Complex.ext (by simpa [hex] using hu) ?_
      have hn := hφ.norm_eq_one x hx
      have hu' : (φ x).re = 1 := by simpa [hex] using hu
      have h2 : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
      rw [hu', one_mul, add_eq_left, mul_self_eq_zero] at h2
      simpa using h2
    obtain ⟨v, h1, h2, h3⟩ := hr ⟨hh', hone⟩ (by simpa [hex] using hs0)
    exact ⟨v, (hmd P.isCompactSide.contMDiff v).symm.trans h1, h2.trans_eq (hmd (hSt t₀) v),
      h3.trans_eq (hmd hφ.contMDiff_im v)⟩

/-- **Small widths stay transversal along a family of suture functions.**  If the functions
`S t` are transversal to the edge and, where one of them vanishes on the rim, some direction
along the edge increases it and `Im φ`, then the suture functions of the cuts of every small
width are transversal for all of them. -/
theorem IsSheet.exists_width_signFamily (hφ : P.IsSheet φ) {S : ℝ → N → ℝ}
    (hS : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => S p.1 p.2)
    (ht : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, P.height x = 0 → S t x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, S t y)) x))
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.rim φ, S t x = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
      mvfderiv (𝓡 3) P.height x v = 0 ∧
        0 < mvfderiv (𝓡 3) (S t) x v ∧
        0 < mvfderiv (𝓡 3) (fun y => (φ y).im) x v) :
    ∃ e > 0, ∀ δ ∈ Ioc 0 e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, P.cutHeight φ δ x = 0 →
      cutGauge φ x * S t x - P.height x * (φ x).im = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.cutHeight φ δ y,
        cutGauge φ y * S t y - P.height y * (φ y).im)) x) := by
  set W : Set (ℝ × N) := interior {p | 0 < P.height p.2 → 0 < cutGauge φ p.2 →
    cutGauge φ p.2 * S p.1 p.2 - P.height p.2 * (φ p.2).im = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (cutGauge φ y * P.height y,
        cutGauge φ y * S p.1 y - P.height y * (φ y).im)) p.2)}
  set K := Icc (0 : ℝ) 1 ×ˢ P.side
  have hu : Continuous fun p : ℝ × N => cutGauge φ p.2 * P.height p.2 :=
    ((contMDiff_cutGauge hφ.contMDiff).continuous.mul P.continuous_height).comp continuous_snd
  have hzero : ∀ p ∈ K \ W, 0 < cutGauge φ p.2 * P.height p.2 := fun p hp => by
    refine (mul_nonneg (Complex.normSq_nonneg _) hp.1.2).lt_of_ne' fun h0 => hp.2 ?_
    refine mem_interior_iff_mem_nhds.2 (eventually_signFamily hφ hS hp.1.2 ?_
      (ht p.1 hp.1.1 p.2) (hr p.1 hp.1.1 p.2))
    rcases mul_eq_zero.1 h0 with h | h
    exacts [.inr (sub_eq_zero.1 (Complex.normSq_eq_zero.1 h)), .inl h]
  obtain ⟨m, hm, hmin⟩ : ∃ m > (0 : ℝ), ∀ p ∈ K \ W, m ≤ cutGauge φ p.2 * P.height p.2 := by
    rcases (K \ W).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp => absurd (he ▸ hp) (notMem_empty p)⟩
    obtain ⟨p, hp, hle⟩ := ((isCompact_Icc.prod P.isCompact_side).diff
      isOpen_interior).exists_isMinOn hne hu.continuousOn
    exact ⟨_, hzero p hp, fun q hq => hle hq⟩
  refine ⟨m / 2, half_pos hm, fun δ hδ t hti x hx hx' => ?_⟩
  have he : cutGauge φ x * P.height x = δ := sub_eq_zero.1 hx
  have hh : 0 < P.height x := by
    by_contra! hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg (φ x - 1)) hle, hδ.1,
      (show cutGauge φ x = Complex.normSq (φ x - 1) from rfl) ▸ he]
  have hg : 0 < cutGauge φ x := pos_of_mul_pos_left (he ▸ hδ.1) hh.le
  have hW : (t, x) ∈ W := by_contra fun hW => by
    have := hmin (t, x) ⟨⟨hti, hh.le⟩, hW⟩
    simp only [he] at this
    linarith [hδ.2]
  have h := interior_subset hW hh hg hx'
  have hfun : (fun y => (P.cutHeight φ δ y, cutGauge φ y * S t y - P.height y * (φ y).im)) =
      (fun z : ℝ × ℝ => (z.1 - δ, z.2)) ∘ fun y => (cutGauge φ y * P.height y,
        cutGauge φ y * S t y - P.height y * (φ y).im) := funext fun y => rfl
  have hC : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (cutGauge φ y * P.height y,
      cutGauge φ y * S t y - P.height y * (φ y).im) :=
    ((contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff).prodMk_space
      (((contMDiff_cutGauge hφ.contMDiff).mul (hS.comp (contMDiff_const.prodMk contMDiff_id))).sub
        (P.isCompactSide.contMDiff.mul hφ.contMDiff_im))
  intro w
  obtain ⟨v, hv⟩ := h w
  refine ⟨v, ?_⟩
  rw [hfun, mfderiv_comp x ((((hasFDerivAt_fst.sub_const δ).prodMk
    hasFDerivAt_snd).differentiableAt).mdifferentiableAt) ((hC x).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, ((hasFDerivAt_fst.sub_const δ).prodMk hasFDerivAt_snd).fderiv]
  exact hv

/-- Along a finger family the suture functions of the cuts of every small width stay
transversal. -/
theorem IsFingerFamily.exists_width {S : ℝ → N → ℝ} (hS : P.IsFingerFamily φ S)
    (hφ : P.IsSheet φ) :
    ∃ e > 0, ∀ δ ∈ Ioc 0 e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, P.cutHeight φ δ x = 0 →
      cutGauge φ x * S t x - P.height x * (φ x).im = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.cutHeight φ δ y,
        cutGauge φ y * S t y - P.height y * (φ y).im)) x) :=
  hφ.exists_width_signFamily hS.contMDiff (fun t _ => hS.transverse t) fun t _ x hx h0 =>
    let ⟨v, hh, hI, hs⟩ := hS.allowed t x hx h0
    ⟨v, hh, hs, hI⟩

end Piece

end Canon.Sutured
