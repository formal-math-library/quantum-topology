/-
The turning of a germ along a line is counted by the pushed square.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.GermLines
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineTurn
import Canon.Lemmas.Topology.CircleDegree

/-!
# The turning of a germ along a line

A germ at the straight lines carries a line pushed sideways and closed far away to a loop off the
line.  Close to the line this loop turns round it as the conformal factor turns along the line.
So when the loop does not turn, the factor has a logarithm which vanishes at both ends.

## Main results

* `FiniteTypeFoundations.Slots.IsLineGerm.exists_log_of_degree_eq_zero`.
* `FiniteTypeFoundations.Slots.IsLineGerm.exists_homeomorph_of_turns`: a germ which turns the
  direction from no line is near the lines a homeomorphism of space.
-/

open Set Filter Metric Topology TopManifold FiniteTypeFoundations.LocalDegree
open FiniteTypeFoundations.LineGerms
open Canon.SlabTangle (straight)
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {m : ℕ} {ψ : Space → Space} {U : Set Space}

/-- The pushed square in the coordinates round its line. -/
theorem lineAxisChart_pushedSquare (i : Fin m) (R δ : ℝ) (z : Circle) :
    lineAxisChart i (pushedSquare R δ i z) =
      (Complex.I * (max δ (min R (δ + 4 * R * (z : ℂ).re)) : ℝ),
        max (-R) (min R (4 * R * (z : ℂ).im))) := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [lineAxisChart, lineCoord, pushedSquare]

/-- **A logarithm from the turns of the pushed square.**  For small pushes and large squares the
image of a pushed line keeps off the line, and if it does not turn round it then the conformal
factor along the line has a logarithm which vanishes at both ends. -/
theorem IsLineGerm.exists_log_of_degree_eq_zero (hψ : IsLineGerm (straight m 0) ψ U) (i : Fin m) :
    ∃ R₀ ε : ℝ, 0 < ε ∧ ∀ R, R₀ ≤ R → ∀ δ ∈ Ioc 0 ε,
      (∀ z, pushedSquare R δ i z ∈ U ∧ lineCoord i (ψ (pushedSquare R δ i z)) ≠ 0) ∧
      ∀ φ : C(Circle, Circle), (∀ z, (φ z : ℂ) = lineCoord i (ψ (pushedSquare R δ i z)) /
          (‖lineCoord i (ψ (pushedSquare R δ i z))‖ : ℂ)) → Circle.degree φ = 0 →
        ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ (∀ t, Complex.exp (ℓ t) = lineFactor i ψ t) ∧
          ∃ T, ∀ t, T ≤ |t| → ℓ t = 0 := by
  classical
  obtain ⟨C, hC, hCU, hid⟩ := hψ.eventually_id
  obtain ⟨T, hT0, hTC⟩ := exists_height_bound i hC
  obtain ⟨L₀, hL₀⟩ := (hC.image (lineAxisChart i).continuous).isBounded.exists_norm_le
  set κ := lineAxisChart i
  set a : ℂ × ℝ → ℂ := fun q => (axisRead i ψ q).1 with ha
  set V : Set (ℂ × ℝ) := κ.symm ⁻¹' U
  have hV : IsOpen V := hψ.isOpen.preimage κ.symm.continuous
  obtain ⟨hv, hlV, h0, hspec⟩ := hψ.axisRead_spec i
  have hac : ContDiffOn ℝ 1 a V := contDiff_fst.comp_contDiffOn hv
  have hout : ∀ q : ℂ × ℝ, T ≤ |q.2| → a q = q.1 := fun q hq => by
    show (κ (ψ (κ.symm q))).1 = q.1
    rw [hid _ (hTC q hq), κ.apply_symm_apply]
  -- the factor
  set α := lineFactor i ψ with hα
  have hDc : ContinuousOn (crossDeriv a) V :=
    (hac.continuousOn_fderiv_of_isOpen hV le_rfl).clm_comp continuousOn_const
  have hαc : Continuous α := by
    have h := hDc.comp_continuous (by fun_prop : Continuous fun t : ℝ => ((0 : ℂ), t)) hlV
    show Continuous fun t => confPart (crossDeriv a (0, t))
    unfold confPart
    fun_prop
  have hpos : ∀ t, ‖antiPart (crossDeriv a (0, t))‖ < ‖α t‖ := fun t => (hspec t).2
  have hαT : ∀ t, T < |t| → α t = 1 := fun t ht => by
    have e : a =ᶠ[𝓝 ((0 : ℂ), t)] Prod.fst := by
      have ho : IsOpen {q : ℂ × ℝ | T < |q.2|} :=
        isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
      filter_upwards [ho.mem_nhds (show T < |((0 : ℂ), t).2| from ht)] with q hq
      exact hout q (le_of_lt hq)
    show confPart (crossDeriv a (0, t)) = 1
    rw [crossDeriv, e.fderiv_eq, fderiv_fst]
    simp [confPart]
  have hα0 : ∀ t, α t ≠ 0 := fun t h => by
    have := hpos t
    rw [h, norm_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))
  -- how far the discs are read linearly
  let G : ℂ × ℝ → ℝ := fun q =>
    ‖crossDeriv a q - ContinuousLinearMap.mul ℝ ℂ (α q.2)‖ - ‖α q.2‖
  have hGc : ContinuousOn G V := by
    have h : Continuous fun q : ℂ × ℝ => ContinuousLinearMap.mul ℝ ℂ (α q.2) := by fun_prop
    exact ((hDc.sub h.continuousOn).norm).sub (hαc.comp continuous_snd).norm.continuousOn
  have hG0 : ∀ t, G (0, t) < 0 := fun t => by
    refine sub_neg.2 (lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      fun x => le_of_eq ?_) (hpos t))
    rw [show (crossDeriv a (0, t) - ContinuousLinearMap.mul ℝ ℂ (α t)) x =
      crossDeriv a (0, t) x - α t * x from rfl, apply_eq_confPart_add,
      show confPart (crossDeriv a (0, t)) = α t from rfl, add_sub_cancel_left, norm_mul,
      Complex.norm_conj]
  obtain ⟨s, hs, hsV⟩ := exists_tube (hGc.isOpen_inter_preimage hV isOpen_Iio) (T := T + 1)
    (fun t _ => ⟨hlV t, hG0 t⟩ : ∀ t ∈ Icc (-(T + 1)) (T + 1), ((0 : ℂ), t) ∈ V ∩ G ⁻¹' Iio 0)
  refine ⟨max (T + 1) (L₀ + 1), min s (1 / 2), lt_min hs (by norm_num), fun R hR δ hδ => ?_⟩
  have hR1 : T + 1 ≤ R := (le_max_left _ _).trans hR
  have hR2 : L₀ + 1 ≤ R := (le_max_right _ _).trans hR
  have hRne : R ≠ 0 := by linarith
  -- where the square is not pushed it is fixed
  let y : Circle → ℝ := fun z => max δ (min R (δ + 4 * R * (z : ℂ).re))
  let t : Circle → ℝ := fun z => max (-R) (min R (4 * R * (z : ℂ).im))
  have hp : ∀ z, pushedSquare R δ i z = κ.symm (Complex.I * (y z : ℝ), t z) := fun z => by
    rw [← lineAxisChart_pushedSquare, κ.symm_apply_apply]
  have hy : ∀ z, 0 < y z := fun z => hδ.1.trans_le (le_max_left _ _)
  have hfix : ∀ z, T + 1 ≤ |t z| ∨ R ≤ y z → pushedSquare R δ i z ∉ C := by
    rintro z (h | h) hm
    · exact hTC (Complex.I * (y z : ℝ), t z) (by show T ≤ |t z|; linarith) (hp z ▸ hm)
    · have hb := hL₀ _ ⟨_, hm, lineAxisChart_pushedSquare i R δ z⟩
      have := (norm_fst_le _).trans hb
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
      linarith [le_abs_self (y z), (show R ≤ y z from h)]
  have hcases : ∀ z : Circle, 0 < (z : ℂ).re → T + 1 ≤ |t z| ∨ R ≤ y z := fun z hz => by
    have hz1 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have h := Circle.norm_coe z
      rw [Complex.norm_eq_sqrt_sq_add_sq] at h
      exact (Real.sqrt_eq_one).1 h
    rcases lt_or_ge |(z : ℂ).im| (1 / 4) with h | h
    · right
      have : 1 / 2 ≤ (z : ℂ).re := by nlinarith [abs_nonneg (z : ℂ).im, sq_abs (z : ℂ).im]
      exact le_max_of_le_right (le_min le_rfl (by nlinarith [hδ.1]))
    · left
      refine hR1.trans ?_
      rcases le_abs.1 h with h | h
      · exact le_abs.2 (Or.inl (le_max_of_le_right (le_min le_rfl (by nlinarith))))
      · refine le_abs.2 (Or.inr (le_neg.2 (max_le le_rfl ((min_le_right _ _).trans ?_))))
        nlinarith
  have hlow : ∀ z : Circle, (z : ℂ).re ≤ 0 → y z = δ := fun z hz =>
    max_eq_left ((min_le_right _ _).trans (by nlinarith))
  let c : Circle → ℂ := fun z => if (z : ℂ).re ≤ 0 then α (t z) else 1
  have hcc : Continuous c := by
    refine Continuous.if_le (hαc.comp (by fun_prop)) continuous_const (by fun_prop)
      continuous_const fun z hz => hαT _ ?_
    have hz1 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have h := Circle.norm_coe z
      rw [Complex.norm_eq_sqrt_sq_add_sq] at h
      exact (Real.sqrt_eq_one).1 h
    rw [hz] at hz1
    have : |(z : ℂ).im| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; linarith
    rcases abs_eq (zero_le_one' ℝ) |>.1 this with h | h <;> simp only [t, h]
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_pos (by linarith)]
      linarith
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_neg,
        abs_of_pos (by linarith)]
      linarith
  set W : Circle → ℂ := fun z => lineCoord i (ψ (pushedSquare R δ i z)) with hW
  -- the image is near the factor times the push, or is the push
  have hnear : ∀ z, (pushedSquare R δ i z ∈ U) ∧
      ((W z = Complex.I * (y z : ℝ) ∧ c z = 1) ∨
        ‖W z - Complex.I * (δ : ℂ) * c z‖ < ‖Complex.I * (δ : ℂ) * c z‖) := fun z => by
    by_cases hz : T + 1 ≤ |t z| ∨ R ≤ y z
    · refine ⟨hCU (hfix z hz), Or.inl ⟨?_, ?_⟩⟩
      · rw [hW]
        show lineCoord i (ψ (pushedSquare R δ i z)) = _
        rw [hid _ (hfix z hz)]
        exact congrArg Prod.fst (lineAxisChart_pushedSquare i R δ z)
      · simp only [c]
        split_ifs with h
        · refine hαT _ ?_
          rcases hz with hz | hz
          · linarith
          · rw [hlow z h] at hz
            linarith [hδ.2.trans (min_le_right s (1 / 2))]
        · rfl
    rw [not_or, not_le, not_le] at hz
    have hre : (z : ℂ).re ≤ 0 := not_lt.1 fun h => (hcases z h).elim (not_le.2 hz.1) (not_le.2 hz.2)
    have htI : t z ∈ Icc (-(T + 1)) (T + 1) := abs_le.1 hz.1.le
    have hmem : ∀ x : ℂ, ‖x‖ ≤ s → (x, t z) ∈ V ∩ G ⁻¹' Iio 0 := fun x hx => hsV (x, t z) hx htI
    have hn : ‖Complex.I * (δ : ℂ)‖ ≤ s := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hδ.1]
      exact hδ.2.trans (min_le_left _ _)
    refine ⟨by rw [hp, hlow z hre]; exact (hmem _ hn).1, Or.inr ?_⟩
    obtain ⟨M, hM, hMα⟩ : ∃ M, (∀ x : ℂ, ‖x‖ ≤ ‖Complex.I * (δ : ℂ)‖ →
        ‖crossDeriv a (x, t z) - ContinuousLinearMap.mul ℝ ℂ (α (t z))‖ ≤ M) ∧ M < ‖α (t z)‖ := by
      obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) ‖Complex.I * (δ : ℂ)‖).exists_isMaxOn
        (nonempty_closedBall.2 (norm_nonneg _)) (hGc.comp (by fun_prop :
          Continuous fun x : ℂ => (x, t z)).continuousOn fun x hx =>
            (hmem x ((mem_closedBall_zero_iff.1 hx).trans hn)).1)
      refine ⟨G (x₀, t z) + ‖α (t z)‖, fun x hx => ?_, ?_⟩
      · have : G (x, t z) ≤ G (x₀, t z) := hmax (mem_closedBall_zero_iff.2 hx)
        simp only [G] at this ⊢
        linarith
      · have := (hmem x₀ ((mem_closedBall_zero_iff.1 hx₀).trans hn)).2
        rw [mem_preimage, mem_Iio] at this
        linarith
    have hb := (convex_closedBall (0 : ℂ) ‖Complex.I * (δ : ℂ)‖)
      |>.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun x : ℂ => a (x, t z) - α (t z) * x)
      (f' := fun x => crossDeriv a (x, t z) - ContinuousLinearMap.mul ℝ ℂ (α (t z)))
      (fun x hx => ((HasFDerivAt.comp (g := a) (f := fun e : ℂ => (e, t z)) x
        ((hac.contDiffAt (hV.mem_nhds (hmem x ((mem_closedBall_zero_iff.1 hx).trans
          hn)).1)).differentiableAt one_ne_zero).hasFDerivAt
        (hasFDerivAt_prodMk_left x (t z))).sub
          (ContinuousLinearMap.mul ℝ ℂ (α (t z))).hasFDerivAt).hasFDerivWithinAt)
      (fun x hx => hM x (mem_closedBall_zero_iff.1 hx))
      (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.2 le_rfl)
    simp only [show a (0, t z) = 0 from h0 _, mul_zero, sub_zero] at hb
    have hWz : W z = a (Complex.I * (δ : ℂ), t z) := by
      show lineCoord i (ψ (pushedSquare R δ i z)) = _
      rw [hp, hlow z hre]
      rfl
    rw [hWz, show c z = α (t z) from if_pos hre]
    rw [mul_comm (α (t z)) _] at hb
    refine hb.trans_lt ?_
    rw [norm_mul (Complex.I * (δ : ℂ)), mul_comm ‖_‖ ‖α (t z)‖]
    refine mul_lt_mul_of_pos_right hMα (norm_pos_iff.2 (mul_ne_zero Complex.I_ne_zero ?_))
    exact_mod_cast hδ.1.ne'
  have hseg : ∀ (u : ℝ), u ∈ Icc (0 : ℝ) 1 → ∀ z,
      (1 - u : ℂ) * W z + (u : ℂ) * (Complex.I * (δ : ℂ) * c z) ≠ 0 := by
    intro u hu z h
    rcases (hnear z).2 with ⟨h1, h2⟩ | h1
    · rw [h1, h2] at h
      have := congrArg Complex.im h
      simp at this
      rcases hu.2.eq_or_lt with rfl | hu1
      · linarith [hδ.1]
      · nlinarith [mul_pos (sub_pos.2 hu1) (hy z), mul_nonneg hu.1 hδ.1.le]
    · have e : Complex.I * (δ : ℂ) * c z = -((1 - u : ℂ) * (W z - Complex.I * (δ : ℂ) * c z)) := by
        linear_combination h
      have h2 := congrArg norm e
      rw [norm_neg, norm_mul (1 - (u : ℂ)), ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hu.2)] at h2
      nlinarith [norm_nonneg (W z - Complex.I * (δ : ℂ) * c z), hu.1]
  refine ⟨fun z => ⟨(hnear z).1, by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩ z⟩,
    fun φ hφ hdeg => ?_⟩
  -- the turns are those of the factor
  let φc : C(Circle, Circle) := ⟨fun z => Circle.exp ((Complex.I * c z).arg), by
    have hc0 : ∀ z, Complex.I * c z ≠ 0 := fun z => mul_ne_zero Complex.I_ne_zero (by
      simp only [c]; split_ifs <;> simp [hα0])
    refine Continuous.congr (f := fun z => (⟨Complex.I * c z / (‖Complex.I * c z‖ : ℂ), by
      simp [Submonoid.unitSphere, right_ne_zero_of_mul (hc0 z)]⟩ : Circle)) ?_
      fun z => Subtype.ext ?_
    · refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun z => ?_) _
      exact_mod_cast norm_ne_zero_iff.2 (hc0 z)
    · show _ = ((Circle.exp (Complex.I * c z).arg : Circle) : ℂ)
      rw [Circle.coe_exp, div_eq_iff (by exact_mod_cast norm_ne_zero_iff.2 (hc0 z)), mul_comm _
        (‖Complex.I * c z‖ : ℂ), Complex.norm_mul_exp_arg_mul_I]⟩
  have hWc : Continuous W := (continuous_lineCoord i).comp
    (hψ.contDiffOn.continuousOn.comp_continuous ((continuous_pushedSquare R i).comp
      (by fun_prop : Continuous fun z : Circle => (δ, z))) fun z => (hnear z).1)
  let N : unitInterval × Circle → ℂ := fun q => (1 - (q.1 : ℝ) : ℂ) * W q.2 +
    ((q.1 : ℝ) : ℂ) * (Complex.I * (δ : ℂ) * c q.2)
  have hN : ∀ q, N q ≠ 0 := fun q => hseg q.1 q.1.2 q.2
  have hNc : Continuous N := by
    fun_prop
  have hhom : φ.Homotopic φc := by
    refine ⟨⟨⟨fun q => ⟨N q / (‖N q‖ : ℂ), by simp [Submonoid.unitSphere, hN q]⟩, ?_⟩,
      fun z => ?_, fun z => ?_⟩⟩
    · exact Continuous.subtype_mk (hNc.div (by fun_prop)
        fun q => by exact_mod_cast norm_ne_zero_iff.2 (hN q)) _
    · exact Subtype.ext (by simp [N, hφ z, W])
    · refine Subtype.ext ?_
      show N (1, z) / (‖N (1, z)‖ : ℂ) = ((Circle.exp (Complex.I * c z).arg : Circle) : ℂ)
      rw [Circle.coe_exp, div_eq_iff (by exact_mod_cast norm_ne_zero_iff.2 (hN (1, z)))]
      have e : N (1, z) = (δ : ℂ) * (Complex.I * c z) := by simp [N]; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ.1]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (Complex.I * c z)]
      push_cast
      ring
  obtain ⟨F, hF⟩ := Circle.exists_lift φc
  have hper := Circle.lift_add_two_pi F.continuous hF
  rw [← Circle.degree_eq_of_homotopic hhom, hdeg] at hper
  -- the height as a point of the circle
  let u : ℝ → ℝ := fun x => Real.pi - Real.arcsin (max (-R) (min R x) / (4 * R))
  have huc : Continuous u := by fun_prop
  have hcu : ∀ x, c (Circle.exp (u x)) = α x := fun x => by
    have hR0 : (0 : ℝ) < 4 * R := by linarith
    set v := max (-R) (min R x) with hv
    have hvR : |v| ≤ R := abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hb : |v / (4 * R)| ≤ 1 := by
      rw [abs_div, abs_of_pos hR0, div_le_one hR0]
      linarith
    have hre : (Circle.exp (u x) : ℂ).re ≤ 0 := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      simp only [u, Real.cos_pi_sub, neg_nonpos, Real.cos_arcsin, Real.sqrt_nonneg]
    have him : (Circle.exp (u x) : ℂ).im = v / (4 * R) := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      simp only [u, Real.sin_pi_sub]
      exact Real.sin_arcsin (abs_le.1 hb).1 (abs_le.1 hb).2
    simp only [c, t, if_pos hre, him, mul_div_cancel₀ _ hR0.ne']
    rw [min_eq_right (abs_le.1 hvR).2, max_eq_right (abs_le.1 hvR).1]
    rcases le_or_gt |x| R with h | h
    · rw [hv, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]
    · rw [hαT x (by linarith), hαT v ?_]
      rcases lt_abs.1 h with h | h
      · rw [hv, min_eq_left h.le, max_eq_right (by linarith), abs_of_pos (by linarith)]
        linarith
      · rw [hv, min_eq_right (by linarith), max_eq_left (by linarith), abs_neg,
          abs_of_pos (by linarith)]
        linarith
  set o := Real.arcsin (1 / 4) with ho
  have hu : ∀ x, T < |x| → F (u x) = F (Real.pi - o) := by
    have hR0 : (0 : ℝ) < 4 * R := by linarith
    have hone : ∀ v ∈ Icc (Real.pi + o) (3 * Real.pi - o), c (Circle.exp v) = 1 := by
      intro v hv
      simp only [c]
      split_ifs with h
      · refine hαT _ ?_
        have hcos : Real.cos (v - 2 * Real.pi) ≤ 0 := by
          rw [Real.cos_sub_two_pi]
          simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using h
        have habs : |v - 2 * Real.pi| ≤ Real.pi - o :=
          abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
        have ho0 : 0 ≤ o := Real.arcsin_nonneg.2 (by norm_num)
        have hge : Real.pi / 2 ≤ |v - 2 * Real.pi| := by
          by_contra hn
          rw [not_le, abs_lt] at hn
          linarith [Real.cos_pos_of_mem_Ioo (x := v - 2 * Real.pi) ⟨hn.1, hn.2⟩]
        have hsin : 1 / 4 ≤ |Real.sin v| := by
          rw [← Real.sin_sub_two_pi v, Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith),
            ← Real.sin_pi_sub, ← Real.sin_arcsin (by norm_num : (-1 : ℝ) ≤ 1 / 4) (by norm_num)]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by rw [← ho]; linarith [Real.pi_pos])
            (by linarith) (by rw [← ho]; linarith)
        have hsim : (Circle.exp v : ℂ).im = Real.sin v := by
          simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
        refine lt_of_lt_of_le (lt_add_one T) (hR1.trans ?_)
        simp only [t, hsim]
        rcases le_abs.1 hsin with hs' | hs'
        · exact le_abs.2 (Or.inl (le_max_of_le_right (le_min le_rfl (by nlinarith))))
        · refine le_abs.2 (Or.inr (le_neg.2 (max_le le_rfl ((min_le_right _ _).trans ?_))))
          nlinarith
      · rfl
    have hπ : Real.pi + o ≤ 3 * Real.pi - o := by
      linarith [Real.arcsin_le_pi_div_two (1 / 4), Real.pi_pos]
    -- on the far side the lift is constant
    have hconst : ∀ v ∈ Icc (Real.pi + o) (3 * Real.pi - o), F v = F (3 * Real.pi - o) := by
      intro v hv
      have : PreconnectedSpace (Icc (Real.pi + o) (3 * Real.pi - o)) :=
        Subtype.preconnectedSpace isPreconnected_Icc
      exact congrFun (Circle.eq_of_exp_eq
        (F := fun w : Icc (Real.pi + o) (3 * Real.pi - o) => F w)
        (G := fun _ => F (3 * Real.pi - o)) (by fun_prop) continuous_const (fun w => by
          rw [hF, hF]
          show Circle.exp _ = Circle.exp _
          rw [hone _ w.2, hone _ ⟨hπ, le_rfl⟩]) ⟨_, hπ, le_rfl⟩ rfl) ⟨v, hv⟩
    intro x hx
    have hend : F (3 * Real.pi - o) = F (Real.pi - o) := by
      have := hper (Real.pi - o)
      rw [Int.cast_zero, zero_mul, add_zero,
        show Real.pi - o + 2 * Real.pi = 3 * Real.pi - o by ring] at this
      exact this
    rw [← hend]
    rcases le_or_gt R |x| with hxR | hxR
    · rcases le_abs.1 hxR with h | h
      · rw [hend]
        simp only [u, min_eq_left h, max_eq_right (by linarith : -R ≤ R)]
        rw [show R / (4 * R) = 1 / 4 by field_simp [hRne]]
      · simp only [u, min_eq_right (by linarith : x ≤ R), max_eq_left (by linarith : x ≤ -R)]
        rw [show -R / (4 * R) = -(1 / 4) by field_simp [hRne], Real.arcsin_neg, sub_neg_eq_add]
        exact hconst _ ⟨le_rfl, hπ⟩
    -- between the height of the support and the side of the square the factor is one
    have key : ∀ S : Set ℝ, IsPreconnected S → (∀ w ∈ S, T < |w|) → ∀ w ∈ S, ∀ w' ∈ S,
        F (u w) = F (u w') := by
      intro S hS hST w hw w' hw'
      have : PreconnectedSpace S := Subtype.preconnectedSpace hS
      refine congrFun (Circle.eq_of_exp_eq (F := fun w : S => F (u w))
        (G := fun _ => F (u w')) (by fun_prop) continuous_const (fun w => ?_) ⟨w', hw'⟩ rfl)
        ⟨w, hw⟩
      have h1 : ∀ w : ℝ, T < |w| → c (Circle.exp (u w)) = 1 := fun w hw => by
        rw [hcu, hαT w hw]
      rw [hF, hF]
      show Circle.exp _ = Circle.exp _
      rw [h1 _ (hST _ w.2), h1 _ (hST _ hw')]
    rcases lt_abs.1 hx with h | h
    · rw [hend, key (Ioi T) isPreconnected_Ioi (fun w hw => lt_abs.2 (Or.inl hw)) x h R
        (by simp only [mem_Ioi]; linarith)]
      simp only [u, min_self, max_eq_right (by linarith : -R ≤ R)]
      rw [show R / (4 * R) = 1 / 4 by field_simp [hRne]]
    · rw [key (Iio (-T)) isPreconnected_Iio (fun w hw => lt_abs.2 (Or.inr (lt_neg.1 hw))) x
        (by simp only [mem_Iio]; linarith) (-R) (by simp only [mem_Iio]; linarith)]
      simp only [u, min_eq_right (by linarith : -R ≤ R), max_self]
      rw [show -R / (4 * R) = -(1 / 4) by field_simp [hRne], Real.arcsin_neg, sub_neg_eq_add]
      exact hconst _ ⟨le_rfl, hπ⟩
  refine ⟨fun x => (Real.log ‖α x‖ : ℂ) + ((F (u x) - F (Real.pi - o) : ℝ) : ℂ) * Complex.I, ?_,
    fun x => ?_, T + 1, fun x hx => ?_⟩
  · exact (Complex.continuous_ofReal.comp (hαc.norm.log fun x => norm_ne_zero_iff.2 (hα0 x))).add
      (by fun_prop)
  · have ho1 : c (Circle.exp (Real.pi - o)) = 1 := by
      have h := hcu R
      rw [hαT R (by rw [abs_of_pos (by linarith)]; linarith)] at h
      rwa [show u R = Real.pi - o by
        simp only [u, ho, min_self, max_eq_right (show -R ≤ R by linarith),
          show R / (4 * R) = 1 / 4 by field_simp [hRne]]] at h
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (hα0 x)),
      ← Circle.coe_exp, Circle.exp_sub, hF, hF, Circle.coe_div]
    show (‖α x‖ : ℂ) * (((Circle.exp _ : Circle) : ℂ) / ((Circle.exp _ : Circle) : ℂ)) = α x
    rw [hcu, ho1, mul_one, Circle.coe_exp, Circle.coe_exp, Complex.arg_I]
    have h := Complex.norm_mul_exp_arg_mul_I (Complex.I * α x)
    rw [norm_mul, Complex.norm_I, one_mul] at h
    rw [mul_div_assoc', h, show ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 by push_cast; rfl,
      Complex.exp_pi_div_two_mul_I]
    exact mul_div_cancel_left₀ _ Complex.I_ne_zero
  · show (Real.log ‖α x‖ : ℂ) + ((F (u x) - F (Real.pi - o) : ℝ) : ℂ) * Complex.I = 0
    rw [hαT x (by linarith), hu x (by linarith)]
    simp

/-- A germ which does not turn the direction from a line along it has a logarithm of its factor
there which vanishes at both ends. -/
theorem IsLineGerm.exists_log_of_turns (hψ : IsLineGerm (straight m 0) ψ U) {i : Fin m}
    (h : Turns (lineDir i ∘ ψ) i 0) :
    ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ (∀ t, Complex.exp (ℓ t) = lineFactor i ψ t) ∧
      ∃ T, ∀ t, T ≤ |t| → ℓ t = 0 := by
  obtain ⟨R₀, ε, hε, hlog⟩ := hψ.exists_log_of_degree_eq_zero i
  obtain ⟨R, hR, hR₀⟩ := (h.and (eventually_ge_atTop R₀)).exists
  obtain ⟨δ, ⟨φ, hφ, hdeg⟩, hδ⟩ := (hR.and (Ioc_mem_nhdsGT hε)).exists
  obtain ⟨hne, hl⟩ := hlog R hR₀ δ hδ
  exact hl φ (fun z => by rw [hφ, Function.comp_apply, lineDir, Jordan.coe_dir (hne z).2]) hdeg

/-- **A germ which turns no line.**  A germ which turns the direction from no line along it is
near the lines a homeomorphism of space, supported off a given closed set away from them. -/
theorem IsLineGerm.exists_homeomorph_of_turns (hψ : IsLineGerm (straight m 0) ψ U)
    (h : ∀ i : Fin m, Turns (lineDir i ∘ ψ) i 0) {F : Set Space} (hF : IsClosed F)
    (hFl : Disjoint F (lineTubes m 0)) :
    ∃ H : Space ≃ₜ Space, (∀ x, Carries spaceClass spaceClass H x) ∧
      (∃ C, IsCompact C ∧ Disjoint C F ∧ ∀ x ∉ C, H x = x) ∧
      ∃ U' ⊆ U, IsOpen U' ∧ lineTubes m 0 ⊆ U' ∧ IsCompact U'ᶜ ∧ EqOn H ψ U' :=
  hψ.exists_homeomorph (fun i => hψ.exists_log_of_turns (h i)) hF hFl

end FiniteTypeFoundations.Slots

end
