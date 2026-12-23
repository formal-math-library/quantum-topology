/-
A strip between two lines on which a function with these zeros is linear near the lines.
-/
import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Straight levels on a strip

A function that vanishes in an open set of the plane exactly on two parallel lines, regularly at
the points of the lines over zero, becomes, in new coordinates on a strip about the segment
between the points, a multiple of the distance to the nearer line, with multiples of one absolute
value, near each line.

## Main results

* `Canon.exists_straightStrip`
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The vertical line over a length. -/
private theorem hasDerivAt_line (x y : ℝ) :
    HasDerivAt (fun t : ℝ => (!₂[x, t] : E2)) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) y := by
  have h := ((hasDerivAt_id y).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : E2)
    ).const_add (x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  rw [one_smul] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  ext i
  fin_cases i <;> simp

private theorem line_eta (v : E2) : (!₂[v 0, v 1] : E2) = v := by
  ext i
  fin_cases i <;> rfl

/-- Near a regular zero on the axis a small multiple of the function takes the place of the
height, so that the height stays increasing. -/
private theorem exists_endTerm {V : Set E2} (hV : IsOpen V) {L : E2 → ℝ}
    (hL : ContDiffOn ℝ ∞ L V) (h0 : (0 : E2) ∈ V)
    (hzero : ∀ v ∈ V, v 1 = 0 → L v = 0) (hreg : fderiv ℝ L 0 ≠ 0) :
    ∃ (r s : ℝ), 0 < r ∧ |s| = 1 ∧ ∀ η : ℝ, 0 < η → 4 * η ≤ r →
      ∃ T : E2 → ℝ, (∀ v : E2, |v 0| < r → -r < v 1 → ContDiffAt ℝ ∞ T v) ∧
        (∀ v : E2, 2 * η ≤ v 1 → T v = 0) ∧
        (∀ v : E2, |v 0| < r → -r < v 1 → v 1 ≤ η → v ∈ V ∧ v 1 + T v = η / 2 * (s * L v)) ∧
        ∀ v : E2, |v 0| < r → -r < v 1 → ∃ T' : ℝ,
          HasDerivAt (fun t => T !₂[v 0, t]) T' (v 1) ∧ 0 < 1 + T' ∧ (2 * η < v 1 → T' = 0) := by
  set e1 : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hd : ∀ v ∈ V, HasFDerivAt L (fderiv ℝ L v) v := fun v hv =>
    ((hL.contDiffAt (hV.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
  -- the derivative across the axis does not vanish
  have hy : fderiv ℝ L 0 e1 ≠ 0 := fun hy => hreg <| ContinuousLinearMap.ext fun u => by
    have hx : fderiv ℝ L 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := by
      have h := ((hd 0 h0).comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) (by simp))
      rw [one_smul] at h
      refine h.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [((by fun_prop : Continuous fun t : ℝ =>
        t • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2)).tendsto' 0 0 (zero_smul ℝ _)
          ).eventually (hV.mem_nhds h0)] with t ht
      exact hzero _ ht (by simp)
    rw [show u = u 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + u 1 • e1 from by
      ext i; fin_cases i <;> simp [e1]]
    simp [map_add, map_smul, hx, hy]
  obtain ⟨s, hs, hpos⟩ : ∃ s : ℝ, |s| = 1 ∧ 0 < s * fderiv ℝ L 0 e1 := by
    rcases hy.lt_or_gt with h | h
    · exact ⟨-1, by simp, by linarith⟩
    · exact ⟨1, by simp, by linarith⟩
  have hN : {v ∈ V | |L v| < 1 ∧ 0 < s * fderiv ℝ L v e1} ∈ 𝓝 (0 : E2) := by
    refine inter_mem (hV.mem_nhds h0) (inter_mem ?_ ?_)
    · refine ((hL.continuousOn.continuousAt (hV.mem_nhds h0)).abs.eventually
        (eventually_lt_nhds ?_))
      show |L 0| < 1
      rw [hzero 0 h0 rfl, abs_zero]
      exact one_pos
    · exact (continuousAt_const.mul ((hL.continuousOn_fderiv_of_isOpen hV (by simp)
        ).continuousAt (hV.mem_nhds h0) |>.clm_apply continuousAt_const)).eventually
          (eventually_gt_nhds hpos)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN
  have hsq : ∀ v : E2, |v 0| < r / 2 → |v 1| < r / 2 →
      v ∈ V ∧ |L v| < 1 ∧ 0 < s * fderiv ℝ L v e1 := fun v h h' => hball <| by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.sqrt_lt' hr, sq_abs, sq_abs]
    nlinarith [abs_lt.1 h, abs_lt.1 h']
  refine ⟨r / 2, s, half_pos hr, hs, fun η hη hη' => ?_⟩
  let ρ : ℝ → ℝ := fun t => 1 - Real.smoothTransition ((t - η) / η)
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const η))
  have hρ1 : ∀ t ≤ η, ρ t = 1 := fun t ht => by
    simp only [ρ]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), sub_zero]
  have hρ0 : ∀ t, 2 * η ≤ t → ρ t = 0 := fun t ht => by
    simp only [ρ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith)), sub_self]
  have hρI : ∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1 := fun t =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hρd : ∀ t, deriv ρ t ≤ 0 := fun t => Antitone.deriv_nonpos (fun a b hab =>
    sub_le_sub_left (Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) hη.le)) _)
  let T : E2 → ℝ := fun v => ρ (v 1) * (η / 2 * (s * L v) - v 1)
  have hT0 : ∀ v : E2, 2 * η ≤ v 1 → T v = 0 := fun v hv => by simp [T, hρ0 _ hv]
  have hnhd : ∀ v : E2, 2 * η < v 1 → T =ᶠ[𝓝 v] 0 := fun v hv => by
    filter_upwards [(by fun_prop : Continuous fun w : E2 => w 1).continuousAt.eventually
      (eventually_gt_nhds hv)] with w hw using hT0 w hw.le
  have hc : ∀ i : Fin 2, ContDiff ℝ ∞ fun w : E2 => w i := fun i =>
    contDiff_piLp_apply 2 (i := i)
  refine ⟨T, fun v hv hv' => ?_, hT0, fun v hv hv' hvη => ?_, fun v hv hv' => ?_⟩
  · rcases lt_or_ge (2 * η) (v 1) with h | h
    · exact contDiffAt_const.congr_of_eventuallyEq (hnhd v h)
    · exact (hρ.contDiffAt.comp v (hc 1).contDiffAt).mul
        ((contDiffAt_const.mul (contDiffAt_const.mul
          (hL.contDiffAt (hV.mem_nhds (hsq v hv (abs_lt.2 ⟨hv', by linarith⟩)).1)))).sub
          (hc 1).contDiffAt)
  · refine ⟨(hsq v hv (abs_lt.2 ⟨hv', by linarith⟩)).1, ?_⟩
    simp [T, hρ1 _ hvη]
  · rcases lt_or_ge (2 * η) (v 1) with h | h
    · refine ⟨0, (hasDerivAt_const (v 1) (0 : ℝ)).congr_of_eventuallyEq ?_,
        by norm_num, fun _ => rfl⟩
      filter_upwards [eventually_gt_nhds h] with t ht using hT0 _ (by simpa using ht.le)
    · obtain ⟨hvV, hvL, hvy⟩ := hsq v hv (abs_lt.2 ⟨hv', by linarith⟩)
      have hl := (hd v hvV).comp_hasDerivAt_of_eq (v 1) (hasDerivAt_line (v 0) (v 1))
        (line_eta v).symm
      have hD := ((hρ.differentiable (by simp)) (v 1)).hasDerivAt.fun_mul
        (((hl.const_mul s).const_mul (η / 2)).fun_sub (hasDerivAt_id (v 1)))
      refine ⟨_, hD.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_), ?_,
        fun h' => absurd h' (not_lt.2 h)⟩
      · simp [T]
      · simp only [comp_apply, line_eta, id_eq]
        have h1 : 0 < η / 2 * (s * fderiv ℝ L v e1) := by positivity
        have hρ' := hρI (v 1)
        have h3 : 0 ≤ deriv ρ (v 1) * (η / 2 * (s * L v) - v 1) := by
          rcases lt_or_ge η (v 1) with hη1 | hη1
          · refine mul_nonneg_of_nonpos_of_nonpos (hρd _) ?_
            have hsL : s * L v ≤ 1 := (le_abs_self _).trans
              (by rw [abs_mul, hs, one_mul]; exact hvL.le)
            nlinarith
          · rcases hη1.lt_or_eq with hη2 | hη2
            · rw [((hasDerivAt_const (v 1) (1 : ℝ)).congr_of_eventuallyEq
                (eventually_of_mem (Iio_mem_nhds hη2) fun t ht => hρ1 t (le_of_lt ht))).deriv,
                zero_mul]
            · refine mul_nonneg_of_nonpos_of_nonpos (hρd _) ?_
              have hsL : s * L v ≤ 1 :=
                (le_abs_self _).trans (by rw [abs_mul, hs, one_mul]; exact hvL.le)
              nlinarith
        rcases hρ'.1.lt_or_eq with hp | hp
        · nlinarith [mul_pos hp h1]
        · rw [← hp]
          linarith

/-- **A straight strip.** Near each line the function is a multiple of the distance to it, the
multiples of one absolute value; the segment between the lines is the segment over width zero. -/
theorem exists_straightStrip {V : Set E2} (hV : IsOpen V) {L : E2 → ℝ}
    (hL : ContDiffOn ℝ ∞ L V) (h0 : !₂[(0 : ℝ), 0] ∈ V) (h1 : !₂[(0 : ℝ), 1] ∈ V)
    (hzero : ∀ v ∈ V, L v = 0 ↔ v 1 = 0 ∨ v 1 = 1)
    (hreg : fderiv ℝ L !₂[(0 : ℝ), 0] ≠ 0 ∧ fderiv ℝ L !₂[(0 : ℝ), 1] ≠ 0) :
    ∃ (Ψ : OpenPartialHomeomorph E2 E2) (m κ₀ κ₁ : ℝ), 0 < m ∧ m < 1 / 2 ∧ κ₀ ≠ 0 ∧
      |κ₁| = |κ₀| ∧ ContDiffOn ℝ ∞ Ψ Ψ.source ∧ ContDiffOn ℝ ∞ Ψ.symm Ψ.target ∧
      Ψ.target = {p | p 0 ∈ Ioo (-m) (1 + m) ∧ p 1 ∈ Ioo (-1 : ℝ) 1} ∧
      (∀ p ∈ Ψ.target, (Ψ.symm p 1 = 0 ↔ p 0 = 0) ∧ (Ψ.symm p 1 = 1 ↔ p 0 = 1)) ∧
      (∀ p ∈ Ψ.target, |p 0| < m → Ψ.symm p ∈ V ∧ L (Ψ.symm p) = κ₀ * p 0) ∧
      (∀ p ∈ Ψ.target, |1 - p 0| < m → Ψ.symm p ∈ V ∧ L (Ψ.symm p) = κ₁ * (1 - p 0)) ∧
      ∀ p ∈ Ψ.target, p 1 = 0 → Ψ.symm p 0 = 0 := by
  let σ : E2 → E2 := fun v => !₂[v 0, 1 - v 1]
  have hσ : ContDiff ℝ ∞ σ := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiff_piLp_apply 2 (i := (0 : Fin 2))
    · exact contDiff_const.sub (contDiff_piLp_apply 2 (i := (1 : Fin 2)))
  have hσσ : ∀ v, σ (σ v) = v := fun v => by ext i; fin_cases i <;> simp [σ]
  have e0 : !₂[(0 : ℝ), 0] = (0 : E2) := by ext i; fin_cases i <;> simp
  have e1 : σ 0 = !₂[(0 : ℝ), 1] := by ext i; fin_cases i <;> simp [σ]
  rw [e0] at h0
  rw [e0] at hreg
  obtain ⟨r, s, hr, hs, hend⟩ := exists_endTerm hV hL h0
    (fun v hv h => (hzero v hv).2 (.inl h)) hreg.1
  obtain ⟨r', s', hr', hs', hend'⟩ := exists_endTerm (V := σ ⁻¹' V)
    (hV.preimage hσ.continuous) (L := L ∘ σ) (hL.comp hσ.contDiffOn fun v hv => hv)
    (show σ 0 ∈ V by rwa [e1])
    (fun v hv h => (hzero _ hv).2 (.inr (by simp [σ, h]))) (by
      intro hd
      refine hreg.2 ?_
      have hdL : DifferentiableAt ℝ L (σ 0) := by
        rw [e1]
        exact (hL.contDiffAt (hV.mem_nhds h1)).differentiableAt (by simp)
      have hinv : L = (L ∘ σ) ∘ σ := funext fun v => by simp [hσσ]
      rw [hinv, ← e1, fderiv_comp _ (by
        rw [hσσ]; exact hdL.comp 0 (hσ.differentiable (by simp) _))
        (hσ.differentiable (by simp) _), hσσ, hd, ContinuousLinearMap.zero_comp])
  obtain ⟨η, hη, hη1, hηr, hηr'⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 / 8 ∧ 4 * η ≤ r ∧ 4 * η ≤ r' :=
    ⟨min (1 / 9) (min (r / 4) (r' / 4)), by positivity,
      (min_le_left _ _).trans_lt (by norm_num),
      by linarith [(min_le_right (1 / 9) (min (r / 4) (r' / 4))).trans (min_le_left _ _)],
      by linarith [(min_le_right (1 / 9) (min (r / 4) (r' / 4))).trans (min_le_right _ _)]⟩
  obtain ⟨T, hTs, hT0, hTe, hTd⟩ := hend η hη hηr
  obtain ⟨T', hTs', hT0', hTe', hTd'⟩ := hend' η hη hηr'
  let G : E2 → ℝ := fun v => v 1 + T v - T' (σ v)
  let W : Set E2 := {v | |v 0| < min r r' ∧ v 1 ∈ Ioo (-(2 * η)) (1 + 2 * η)}
  have hWmem : ∀ v ∈ W, (|v 0| < r ∧ -r < v 1) ∧ (|σ v 0| < r' ∧ -r' < σ v 1) := fun v hv =>
    ⟨⟨hv.1.trans_le (min_le_left _ _), by linarith [hv.2.1]⟩,
      by simpa [σ] using hv.1.trans_le (min_le_right _ _),
      by simp [σ]; linarith [hv.2.2]⟩
  have hWo : IsOpen W :=
    (isOpen_lt (by fun_prop : Continuous fun v : E2 => |v 0|) continuous_const).inter
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun v : E2 => v 1))
  have hGs : ∀ v ∈ W, ContDiffAt ℝ ∞ G v := fun v hv =>
    ((contDiff_piLp_apply 2 (i := (1 : Fin 2))).contDiffAt.add
      (hTs v (hWmem v hv).1.1 (hWmem v hv).1.2)).sub
      ((hTs' _ (hWmem v hv).2.1 (hWmem v hv).2.2).comp v hσ.contDiffAt)
  have hGd : ∀ v ∈ W, ∃ G' : ℝ, HasDerivAt (fun t => G !₂[v 0, t]) G' (v 1) ∧ 0 < G' := by
    intro v hv
    obtain ⟨d, hd, hdp, hdz⟩ := hTd v (hWmem v hv).1.1 (hWmem v hv).1.2
    obtain ⟨d', hd', hdp', hdz'⟩ := hTd' (σ v) (hWmem v hv).2.1 (hWmem v hv).2.2
    refine ⟨1 + d + d', ?_, ?_⟩
    · have h2 : HasDerivAt (fun t => T' (σ !₂[v 0, t])) (-d') (v 1) := by
        have h := HasDerivAt.comp (v 1) (h₂ := fun u => T' !₂[σ v 0, u])
          (h := fun t => 1 - t) (by simpa [σ] using hd') ((hasDerivAt_id (v 1)).const_sub 1)
        simpa [σ, comp_def] using h
      simpa [G, sub_eq_add_neg] using ((hasDerivAt_id' (v 1)).fun_add hd).fun_sub h2
    · rcases lt_or_ge (2 * η) (v 1) with h | h
      · rw [hdz h]
        linarith
      · rw [hdz' (show 2 * η < σ v 1 by simp [σ]; linarith)]
        linarith
  have hmono : ∀ {x a b : ℝ}, |x| < min r r' → -(2 * η) < a → b < 1 + 2 * η → a < b →
      G !₂[x, a] < G !₂[x, b] := by
    intro x a b hx ha hb hab
    have key : ∀ t ∈ Icc a b, (!₂[x, t] : E2) ∈ W := fun t ht =>
      ⟨by simpa using hx, by simp; constructor <;> linarith [ht.1, ht.2]⟩
    refine strictMonoOn_of_deriv_pos (f := fun t => G !₂[x, t]) (convex_Icc a b)
      (fun t ht => ?_) (fun t ht => ?_)
      (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
    · obtain ⟨d, hd, -⟩ := hGd _ (key t ht)
      simpa using (show ContinuousAt (fun u => G !₂[x, u]) t by simpa using hd.continuousAt
        ).continuousWithinAt
    · obtain ⟨d, hd, hpos⟩ := hGd _ (key t (interior_subset ht))
      rw [show deriv (fun u => G !₂[x, u]) t = d by simpa using hd.deriv]
      exact hpos
  -- the values near the lines
  have hlow : ∀ v ∈ W, v 1 ≤ η → v ∈ V ∧ G v = η / 2 * (s * L v) := fun v hv hvη => by
    obtain ⟨hvV, he⟩ := hTe v (hWmem v hv).1.1 (hWmem v hv).1.2 hvη
    refine ⟨hvV, ?_⟩
    simp only [G]
    rw [hT0' _ (show 2 * η ≤ σ v 1 by simp [σ]; linarith), sub_zero]
    exact he
  have hhigh : ∀ v ∈ W, 1 - η ≤ v 1 → v ∈ V ∧ 1 - G v = η / 2 * (s' * L v) := fun v hv hvη => by
    obtain ⟨hvV, he⟩ := hTe' _ (hWmem v hv).2.1 (hWmem v hv).2.2
      (show σ v 1 ≤ η by simp [σ]; linarith)
    rw [mem_preimage, hσσ] at hvV
    refine ⟨hvV, ?_⟩
    simp only [comp_apply, hσσ] at he
    rw [← he]
    simp only [G]
    rw [hT0 v (by linarith)]
    simp [σ]
    ring
  have hG0 : ∀ x : ℝ, |x| < min r r' → G !₂[x, 0] = 0 ∧ G !₂[x, 1] = 1 := fun x hx => by
    have m0 : (!₂[x, 0] : E2) ∈ W := ⟨by simpa using hx, by simp; constructor <;> linarith⟩
    have m1 : (!₂[x, 1] : E2) ∈ W := ⟨by simpa using hx, by simp; constructor <;> linarith⟩
    obtain ⟨hV0, he0⟩ := hlow _ m0 (by simp; linarith)
    obtain ⟨hV1, he1⟩ := hhigh _ m1 (by simp; linarith)
    rw [(hzero _ hV0).2 (.inl rfl), mul_zero, mul_zero] at he0
    rw [(hzero _ hV1).2 (.inr rfl), mul_zero, mul_zero] at he1
    exact ⟨he0, by linarith⟩
  have hrr : 0 < min r r' := lt_min hr hr'
  have hzr : |(0 : ℝ)| < min r r' := by rwa [abs_zero]
  have hat : ∀ t ∈ Ioo (-(2 * η)) (1 + 2 * η), ContinuousAt (fun x : ℝ => G !₂[x, t]) 0 :=
    fun t ht => ContinuousAt.comp (g := G) (f := fun x : ℝ => (!₂[x, t] : E2))
      (hGs _ ⟨by simpa using hzr, by simpa using ht⟩).continuousAt (by fun_prop)
  obtain ⟨hG00, hG01⟩ := hG0 0 hzr
  have a1 : G !₂[0, -η] < 0 :=
    (hmono hzr (by linarith) (by linarith) (by linarith)).trans_eq hG00
  have a2 : 0 < G !₂[0, η] :=
    hG00.symm.trans_lt (hmono hzr (by linarith) (by linarith) hη)
  have a3 : G !₂[0, 1 - η] < 1 :=
    (hmono hzr (by linarith) (by linarith) (by linarith)).trans_eq hG01
  have a4 : 1 < G !₂[0, 1 + η] :=
    hG01.symm.trans_lt (hmono hzr (by linarith) (by linarith) (by linarith))
  obtain ⟨m, hm0, hm2, b1, b2, b3, b4⟩ : ∃ m : ℝ, 0 < m ∧ m < 1 / 2 ∧ G !₂[0, -η] < -m ∧
      m < G !₂[0, η] ∧ G !₂[0, 1 - η] < 1 - m ∧ 1 + m < G !₂[0, 1 + η] := by
    set c := min (min (-G !₂[0, -η]) (G !₂[0, η]))
      (min (1 - G !₂[0, 1 - η]) (G !₂[0, 1 + η] - 1))
    have hc : 0 < c := lt_min (lt_min (by linarith) a2) (lt_min (by linarith) (by linarith))
    refine ⟨min (c / 2) (1 / 3), by positivity, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    have := min_le_left (c / 2) (1 / 3)
    have c1 : c ≤ -G !₂[0, -η] := (min_le_left _ _).trans (min_le_left _ _)
    have c2 : c ≤ G !₂[0, η] := (min_le_left _ _).trans (min_le_right _ _)
    have c3 : c ≤ 1 - G !₂[0, 1 - η] := (min_le_right _ _).trans (min_le_left _ _)
    have c4 : c ≤ G !₂[0, 1 + η] - 1 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨ε', hε', hε⟩ := Metric.eventually_nhds_iff.1
    (((hat (-η) ⟨by linarith, by linarith⟩).eventually (eventually_lt_nhds b1)).and
      (((hat η ⟨by linarith, by linarith⟩).eventually (eventually_gt_nhds b2)).and
        (((hat (1 - η) ⟨by linarith, by linarith⟩).eventually (eventually_lt_nhds b3)).and
          ((hat (1 + η) ⟨by linarith, by linarith⟩).eventually (eventually_gt_nhds b4)))))
  set ε := min ε' (min r r')
  have hεp : 0 < ε := lt_min hε' hrr
  have hεv : ∀ x : ℝ, |x| < ε → |x| < min r r' ∧ G !₂[x, -η] < -m ∧ m < G !₂[x, η] ∧
      G !₂[x, 1 - η] < 1 - m ∧ 1 + m < G !₂[x, 1 + η] := fun x hx =>
    ⟨hx.trans_le (min_le_right _ _),
      hε (by simpa [Real.dist_eq] using hx.trans_le (min_le_left _ _))⟩
  let U : Set E2 := {v | |v 0| < ε ∧ v 1 ∈ Ioo (-η) (1 + η) ∧ G v ∈ Ioo (-m) (1 + m)}
  have hUW : U ⊆ W := fun v hv => ⟨(hεv _ hv.1).1, by linarith [hv.2.1.1], by linarith [hv.2.1.2]⟩
  have hUo : IsOpen U := by
    have h : IsOpen ({v : E2 | |v 0| < ε} ∩ {v : E2 | v 1 ∈ Ioo (-η) (1 + η)}) :=
      (isOpen_lt (by fun_prop : Continuous fun v : E2 => |v 0|) continuous_const).inter
        (isOpen_Ioo.preimage (by fun_prop : Continuous fun v : E2 => v 1))
    have hsub : {v : E2 | |v 0| < ε} ∩ {v : E2 | v 1 ∈ Ioo (-η) (1 + η)} ⊆ W := fun v hv =>
      ⟨(hεv _ hv.1).1, by linarith [hv.2.1], by linarith [hv.2.2]⟩
    rw [show U = ({v : E2 | |v 0| < ε} ∩ {v : E2 | v 1 ∈ Ioo (-η) (1 + η)}) ∩
      G ⁻¹' Ioo (-m) (1 + m) from (Set.ext fun v => ⟨fun hv => ⟨⟨hv.1, hv.2.1⟩, hv.2.2⟩,
        fun hv => ⟨hv.1.1, hv.1.2, hv.2⟩⟩)]
    exact ContinuousOn.isOpen_inter_preimage
      (fun v hv => (hGs v (hsub hv)).continuousAt.continuousWithinAt) h isOpen_Ioo
  let f : E2 → E2 := fun v => !₂[G v, v 0 / ε]
  have hfs : ContDiffOn ℝ ∞ f U := contDiffOn_euclidean.2 fun i => by
    fin_cases i
    · exact fun v hv => (hGs v (hUW hv)).contDiffWithinAt
    · exact ((contDiff_piLp_apply 2 (i := (0 : Fin 2))).div_const ε).contDiffOn
  have hinj : InjOn f U := by
    intro v hv w hw he
    have e0' := congrArg (fun u : E2 => u 0) he
    have e1' := congrArg (fun u : E2 => u 1) he
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one] at e0' e1'
    have hx : v 0 = w 0 := by
      field_simp at e1'
      exact e1'
    have hy : v 1 = w 1 := by
      by_contra hne
      rw [← line_eta v, ← line_eta w, hx] at e0'
      rcases lt_or_gt_of_ne hne with h | h
      · exact (hmono (hx ▸ (hεv _ hv.1).1) (by linarith [hv.2.1.1])
          (by linarith [hw.2.1.2]) h).ne e0'
      · exact (hmono (hx ▸ (hεv _ hv.1).1) (by linarith [hw.2.1.1])
          (by linarith [hv.2.1.2]) h).ne e0'.symm
    rw [← line_eta v, ← line_eta w, hx, hy]
  have hbij : ∀ v ∈ U, Bijective (fderiv ℝ f v) := fun v hv => by
    obtain ⟨d, hd, hdp⟩ := hGd v (hUW hv)
    have hfd := ((hfs.contDiffAt (hUo.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
    have hk : ∀ u, fderiv ℝ f v u 1 = u 0 / ε := fun u => by
      have h1 := (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt.comp v hfd
      have h2 : HasFDerivAt (fun w : E2 => w 0 / ε)
          (ε⁻¹ • (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ)) v :=
        (ε⁻¹ • (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ)).hasFDerivAt.congr_of_eventuallyEq
          (Eventually.of_forall fun w => by simp [div_eq_inv_mul])
      have h := DFunLike.congr_fun ((h1.congr_of_eventuallyEq
        (Eventually.of_forall fun w => by simp [f])).unique h2) u
      simpa [div_eq_inv_mul] using h
    have hg : fderiv ℝ f v (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = d := by
      have h1 : HasFDerivAt G ((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).comp
          (fderiv ℝ f v)) v :=
        ((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt.comp v hfd
          ).congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [f])
      exact (h1.comp_hasDerivAt_of_eq (v 1) (hasDerivAt_line (v 0) (v 1)) (line_eta v).symm
        ).unique hd
    have hinj' : Injective (fderiv ℝ f v) := (injective_iff_map_eq_zero _).2 fun u hu => by
      have hu0 : u 0 = 0 := by
        have := hk u
        rw [hu] at this
        simpa [hεp.ne'] using this.symm
      have hu' : u = u 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [hu0]
      have h := congrArg (fun w : E2 => w 0) hu
      rw [hu', map_smul] at h
      simp only [PiLp.smul_apply, hg, smul_eq_mul, PiLp.zero_apply, mul_eq_zero] at h
      rw [hu', h.resolve_right hdp.ne', zero_smul]
    exact ⟨hinj', LinearMap.surjective_of_injective (f := (fderiv ℝ f v).toLinearMap) hinj'⟩
  obtain ⟨Ψ, hsrc, htgt, hΨ, hsymm⟩ := Canon.exists_smoothChart_of_injOn hUo hfs hinj hbij
  have htarget : Ψ.target = {p | p 0 ∈ Ioo (-m) (1 + m) ∧ p 1 ∈ Ioo (-1 : ℝ) 1} := by
    rw [htgt]
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      have := abs_lt.1 hv.1
      refine ⟨by simpa [f] using hv.2.2, ?_⟩
      show v 0 / ε ∈ Ioo (-1 : ℝ) 1
      rw [mem_Ioo]
      rw [lt_div_iff₀ hεp, div_lt_iff₀ hεp]
      constructor <;> linarith
    · rintro ⟨hp0, hp1⟩
      have hx : |ε * p 1| < ε := by
        rw [abs_mul, abs_of_pos hεp]
        exact mul_lt_of_lt_one_right hεp (abs_lt.2 hp1)
      obtain ⟨hxr, k1, -, -, k4⟩ := hεv _ hx
      have hcont : ContinuousOn (fun t => G !₂[ε * p 1, t]) (Icc (-η) (1 + η)) := fun t ht =>
        (ContinuousAt.comp (g := G) (f := fun t : ℝ => (!₂[ε * p 1, t] : E2))
          (hGs _ ⟨by simpa using hxr, by simp; constructor <;> linarith [ht.1, ht.2]⟩
            ).continuousAt (by fun_prop)).continuousWithinAt
      obtain ⟨t, ht, hGt⟩ := intermediate_value_Ioo (show -η ≤ 1 + η by linarith) hcont
        (show p 0 ∈ Ioo _ _ from ⟨k1.trans hp0.1, hp0.2.trans k4⟩)
      refine ⟨!₂[ε * p 1, t], ⟨by simpa using hx, by simpa using ht,
        by simp only at hGt; rw [hGt]; exact hp0⟩, ?_⟩
      ext i
      fin_cases i
      · simpa [f] using hGt
      · simp [f, hεp.ne']
  have hback : ∀ p ∈ Ψ.target, Ψ.symm p ∈ U ∧ G (Ψ.symm p) = p 0 ∧ Ψ.symm p 0 / ε = p 1 :=
    fun p hp => by
      refine ⟨hsrc ▸ Ψ.map_target hp, ?_, ?_⟩ <;>
        conv_rhs => rw [← Ψ.right_inv hp, hΨ]
      · simp [f]
      · simp [f]
  refine ⟨Ψ, m, 2 / η * s, 2 / η * s', hm0, hm2, ?_, ?_, ?_, hsymm, htarget, fun p hp => ?_,
    fun p hp hpm => ?_, fun p hp hpm => ?_, fun p hp hp1 => ?_⟩
  · exact mul_ne_zero (by positivity) fun h => by simp [h] at hs
  · simp [abs_mul, hs, hs']
  · rw [hsrc]
    exact hfs.congr fun v _ => hΨ v
  · obtain ⟨hv, hG, -⟩ := hback p hp
    set v := Ψ.symm p
    obtain ⟨hx, -⟩ := hεv _ hv.1
    obtain ⟨g0, g1⟩ := hG0 _ hx
    have key : ∀ c, -(2 * η) < c → c < 1 + 2 * η → (v 1 = c ↔ G v = G !₂[v 0, c]) := by
      intro c hc1 hc2
      refine ⟨fun h => by rw [← h, line_eta], fun h => ?_⟩
      by_contra hne
      conv_lhs at h => rw [← line_eta v]
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact (hmono hx (by linarith [hv.2.1.1]) hc2 h').ne h
      · exact (hmono hx hc1 (by linarith [hv.2.1.2]) h').ne h.symm
    constructor
    · rw [key 0 (by linarith) (by linarith), hG, g0]
    · rw [key 1 (by linarith) (by linarith), hG, g1]
  · obtain ⟨hv, hG, -⟩ := hback p hp
    obtain ⟨hx, -, k2, -, -⟩ := hεv _ hv.1
    have hle : Ψ.symm p 1 ≤ η := not_lt.1 fun hlt => by
      have := hmono hx (show -(2 * η) < η by linarith)
        (show Ψ.symm p 1 < 1 + 2 * η by linarith [hv.2.1.2]) hlt
      rw [line_eta, hG] at this
      linarith [(abs_lt.1 hpm).2]
    obtain ⟨hV', he⟩ := hlow _ (hUW hv) hle
    refine ⟨hV', ?_⟩
    rw [← hG, he]
    field_simp
    rcases abs_eq (zero_le_one' ℝ) |>.1 hs with h | h <;> rw [h] <;> ring
  · obtain ⟨hv, hG, -⟩ := hback p hp
    obtain ⟨hx, -, -, k3, -⟩ := hεv _ hv.1
    have hle : 1 - η ≤ Ψ.symm p 1 := not_lt.1 fun hlt => by
      have := hmono hx (show -(2 * η) < Ψ.symm p 1 by linarith [hv.2.1.1])
        (show 1 - η < 1 + 2 * η by linarith) hlt
      rw [line_eta, hG] at this
      linarith [(abs_lt.1 hpm).2]
    obtain ⟨hV', he⟩ := hhigh _ (hUW hv) hle
    refine ⟨hV', ?_⟩
    rw [← hG, he]
    field_simp
    rcases abs_eq (zero_le_one' ℝ) |>.1 hs' with h | h <;> rw [h] <;> ring
  · obtain ⟨-, -, h⟩ := hback p hp
    rw [hp1] at h
    simpa [hεp.ne'] using h

end Canon

end
