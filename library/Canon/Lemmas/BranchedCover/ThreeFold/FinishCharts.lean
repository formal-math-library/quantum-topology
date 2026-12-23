/-
Cylinder charts along a tube, and smooth square roots.
-/
import Canon.Lemmas.BranchedCover.Meridian
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeSlab
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Topology.BranchedCover.BranchingIndex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Cylinder charts along a tube, and smooth square roots

A tube around a link gives charts onto the cylinder `D × (-1, 1)` that straighten the link and
differ from one another, in the disc coordinate, by a positive factor.  A continuous square root
of a smooth function is smooth where it does not vanish, and a continuous square root of the
square of a coordinate is that coordinate up to sign.  These make the lift of a smooth structure
to a double branched covering unambiguous.

## Main definitions

* `BranchedCover.IsTubeChart T f`: `f` is a cylinder chart cut out of the tube `T`.

## Main results

* `BranchedCover.exists_isTubeChart`: such charts are found around every point of the link.
* `BranchedCover.contDiffAt_of_sq`, `BranchedCover.contDiffAt_of_sq_eq_mul_fst`.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace BranchedCover

/-- A continuous square root of a smooth function is smooth where it does not vanish. -/
theorem contDiffAt_of_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℂ} {u : E}
    (hc : ContinuousAt h u) (h0 : h u ≠ 0) (hw : ContDiffAt ℝ ∞ (fun v => h v ^ 2) u) :
    ContDiffAt ℝ ∞ h u := by
  have hlog : ContDiffAt ℝ ∞ (fun v => Complex.log (h v ^ 2 / h u ^ 2)) u := by
    refine ContDiffAt.comp u (g := Complex.log) ?_ (hw.div_const _)
    rw [div_self (pow_ne_zero 2 h0)]
    exact (Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ
  have hexp : ContDiffAt ℝ ∞
      (fun v => h u * Complex.exp (Complex.log (h v ^ 2 / h u ^ 2) / 2)) u :=
    contDiffAt_const.mul (hlog.div_const 2).cexp
  refine hexp.congr_of_eventuallyEq ?_
  have hre : ∀ᶠ v in 𝓝 u, 0 < (h v / h u).re :=
    (Complex.continuous_re.continuousAt.comp (hc.div_const (h u))).eventually
      (lt_mem_nhds (by simp [div_self h0]))
  filter_upwards [hre] with v hv
  have hk0 : h v / h u ≠ 0 := fun hk => by simp [hk] at hv
  have him : |(Complex.log (h v / h u)).im| < Real.pi / 2 := by
    rw [Complex.log_im, Complex.abs_arg_lt_pi_div_two_iff]
    exact Or.inl hv
  have h2 : Complex.log (h v ^ 2 / h u ^ 2) = 2 * Complex.log (h v / h u) := by
    rw [← div_pow]
    nth_rewrite 1 [← Complex.exp_log hk0]
    rw [← Complex.exp_nat_mul]
    push_cast
    obtain ⟨hl, hr⟩ := abs_lt.1 him
    rw [Complex.log_exp (by simp; linarith) (by simp; linarith)]
  rw [h2, mul_div_cancel_left₀ _ two_ne_zero, Complex.exp_log hk0, mul_div_cancel₀ _ h0]

/-- A continuous square root of the square of a multiple of the first coordinate is smooth. -/
theorem contDiffAt_of_sq_eq_mul_fst {h : ℂ × ℝ → ℂ} {a : ℂ} (ha : a ≠ 0) {q₀ : ℂ × ℝ}
    (hh : ∀ᶠ q in 𝓝 q₀, ContinuousAt h q ∧ h q ^ 2 = (a * q.1) ^ 2) :
    ContDiffAt ℝ ∞ h q₀ := by
  have hlin : ContDiff ℝ ∞ fun q : ℂ × ℝ => a * q.1 := contDiff_const.mul contDiff_fst
  rcases ne_or_eq q₀.1 0 with h0 | h0
  · have hne : h q₀ ≠ 0 := fun hz => by
      have := hh.self_of_nhds.2
      rw [hz, zero_pow two_ne_zero, eq_comm] at this
      exact mul_ne_zero ha h0 (pow_eq_zero_iff two_ne_zero |>.1 this)
    exact contDiffAt_of_sq hh.self_of_nhds.1 hne
      ((hlin.pow 2).contDiffAt.congr_of_eventuallyEq (hh.mono fun q hq => hq.2))
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hh
    have hq₀ : q₀ = ((0 : ℂ), q₀.2) := Prod.ext h0 rfl
    rw [hq₀] at hball
    set B := Metric.ball ((0 : ℂ), q₀.2) ε
    have hne : ∀ q ∈ B \ {x : ℂ × ℝ | x.1 = 0}, a * q.1 ≠ 0 := fun q hq => mul_ne_zero ha hq.2
    have hcont : ContinuousOn h (B \ {x : ℂ × ℝ | x.1 = 0}) :=
      fun q hq => (hball q hq.1).1.continuousWithinAt
    have hzero : ∀ q ∈ B, q.1 = 0 → h q = 0 := fun q hq hq0 => by
      have := (hball q hq).2
      rw [hq0, mul_zero, zero_pow two_ne_zero] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rcases (isPreconnected_ball_diff_axis q₀.2 ε).eq_or_eq_neg_of_sq_eq hcont
        hlin.continuous.continuousOn (fun q hq => (hball q hq.1).2) (fun {q} => hne q)
      with heq | heq
    · refine hlin.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds q₀ hε] with q hq
      rw [hq₀] at hq
      by_cases hq0 : q.1 = 0
      · rw [hzero q hq hq0, hq0, mul_zero]
      · exact heq ⟨hq, hq0⟩
    · refine hlin.neg.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds q₀ hε] with q hq
      rw [hq₀] at hq
      by_cases hq0 : q.1 = 0
      · simp [hzero q hq hq0, hq0]
      · exact heq ⟨hq, hq0⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The chart `f` maps onto the cylinder `D × (-1, 1)` and its inverse is the tube `T`, cut to a
short piece and scaled. -/
def IsTubeChart (T : Knot.Tube L) (f : PartialDiffeomorph (𝓡 3) 𝓘(ℝ, ℂ × ℝ) M (ℂ × ℝ) ∞) :
    Prop :=
  f.target = branchingCylinder ∧ ∃ (i : Fin n) (t₀ δ : ℝ), 0 < δ ∧
    ∀ q ∈ branchingCylinder, f.toPartialEquiv.symm q = T i (t₀ + δ * q.2, δ • q.1)

/-- **A tube gives straightening cylinder charts** at every point of the link, inside any
neighbourhood. -/
theorem exists_isTubeChart (T : Knot.Tube L) {y : M} (hy : y ∈ L.carrier) {V : Set M}
    (hV : IsOpen V) (hyV : y ∈ V) :
    ∃ f, IsTubeChart T f ∧ f.source ⊆ V ∧ y ∈ f.source ∧ f y = (0, 0) ∧
      ∀ z ∈ f.source, z ∈ L.carrier ↔ (f z).1 = 0 := by
  obtain ⟨i, t₀, rfl⟩ : ∃ i t, L i t = y := by simpa [Knot.Link.carrier] using hy
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 (hV.preimage (T.continuous i)) (t₀, 0)
    (by rw [mem_preimage, T.core]; exact hyV)
  set δ := min ε Real.pi / 2 with hδdef
  have hδ : 0 < δ := half_pos (lt_min hε Real.pi_pos)
  have hδε : δ < ε := (half_lt_self (lt_min hε Real.pi_pos)).trans_le (min_le_left _ _)
  have hδπ : δ < Real.pi := (half_lt_self (lt_min hε Real.pi_pos)).trans_le (min_le_right _ _)
  let A : ℂ × ℝ → ℝ × ℂ := fun q => (t₀ + δ * q.2, δ • q.1)
  let B : ℝ × ℂ → ℂ × ℝ := fun x => (δ⁻¹ • x.2, δ⁻¹ * (x.1 - t₀))
  have hBA : ∀ q, B (A q) = q := fun q => by
    simp [A, B, hδ.ne']
  have hAB : ∀ x, A (B x) = x := fun x => by
    simp [A, B, hδ.ne']
  have hA : ContDiff ℝ ∞ A :=
    (contDiff_const.add (contDiff_const.mul contDiff_snd)).prodMk (contDiff_fst.const_smul δ)
  have hB : ContDiff ℝ ∞ B :=
    (contDiff_snd.const_smul δ⁻¹).prodMk (contDiff_const.mul (contDiff_fst.sub contDiff_const))
  let P : ℂ × ℝ → M := fun q => T i (A q)
  have hPmem : ∀ q ∈ branchingCylinder, A q ∈ Ioo (t₀ - δ) (t₀ + δ) ×ˢ (univ : Set ℂ) ∧
      P q ∈ V := fun q hq => by
    obtain ⟨h1, h2⟩ := mem_branchingCylinder.1 hq
    have h3 : |δ * q.2| < δ := by
      rw [abs_mul, abs_of_pos hδ]
      exact mul_lt_of_lt_one_right hδ h2
    obtain ⟨h3l, h3r⟩ := abs_lt.1 h3
    refine ⟨⟨⟨by linarith, by linarith⟩, trivial⟩, hεV ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq, add_sub_cancel_left]
      exact h3.trans hδε
    · rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hδ.le]
      exact (mul_lt_of_lt_one_right hδ h1).trans hδε
  have hslab := T.injOn_Ioo_prod i (a := t₀ - δ) (b := t₀ + δ) (by linarith)
  have hinj : InjOn P branchingCylinder := fun q hq q' hq' h => by
    rw [← hBA q, ← hBA q', hslab (hPmem q hq).1 (hPmem q' hq').1 h]
  have hopen : IsOpen (P '' branchingCylinder) := by
    rw [show P '' branchingCylinder = T i '' (B ⁻¹' branchingCylinder) from ?_]
    · exact T.isOpenMap i _ (isOpen_branchingCylinder.preimage hB.continuous)
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨A q, by rw [mem_preimage, hBA]; exact hq, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨B x, hx, by simp only [P, hAB]⟩
  have hPsm : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ P := (T.contMDiff_self i).comp hA.contMDiff
  let f : PartialDiffeomorph (𝓡 3) 𝓘(ℝ, ℂ × ℝ) M (ℂ × ℝ) ∞ :=
    { toPartialEquiv := (hinj.toPartialEquiv P branchingCylinder).symm
      open_source := hopen
      open_target := isOpen_branchingCylinder
      contMDiffOn_toFun := by
        rintro _ ⟨q, hq, rfl⟩
        obtain ⟨g, hg0, hg, hTg⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
          ((T.contMDiff_self i) (A q)) (T.mfderiv_self_bijective i (A q))
        refine ((hB.contMDiff.contMDiffAt.comp (P q) hg).congr_of_eventuallyEq
          ?_).contMDiffWithinAt
        have hin : ∀ᶠ z in 𝓝 (P q), B (g z) ∈ branchingCylinder := by
          refine (hB.continuous.continuousAt.comp hg.continuousAt).eventually_mem
            (isOpen_branchingCylinder.mem_nhds ?_)
          show B (g (T i (A q))) ∈ branchingCylinder
          rw [hg0, hBA]
          exact hq
        filter_upwards [hTg, hin] with z hz hzC
        have hPz : P (B (g z)) = z := by simp only [P, hAB, hz]
        show (hinj.toPartialEquiv P branchingCylinder).symm z = B (g z)
        conv_lhs => rw [← hPz]
        exact (hinj.toPartialEquiv P branchingCylinder).left_inv hzC
      contMDiffOn_invFun := hPsm.contMDiffOn }
  have hcore : P 0 = L i t₀ := by simp [P, A, T.core]
  have hy' : L i t₀ ∈ f.source := ⟨0, zero_mem_branchingCylinder, hcore⟩
  refine ⟨f, ⟨rfl, i, t₀, δ, hδ, fun q _ => rfl⟩, ?_, hy', ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (hPmem q hq).2
  · rw [← hcore]
    exact (hinj.toPartialEquiv P branchingCylinder).left_inv zero_mem_branchingCylinder
  · rintro _ ⟨q, hq, rfl⟩
    rw [show f (P q) = q from (hinj.toPartialEquiv P branchingCylinder).left_inv hq]
    constructor
    · intro h
      obtain ⟨j, s, hs⟩ : ∃ j s, L j s = P q := by simpa [Knot.Link.carrier] using h
      rw [← T.core] at hs
      have h1 : (0 : ℂ) = δ • q.1 := (T.injective hs).2.1
      exact (smul_eq_zero.1 h1.symm).resolve_left hδ.ne'
    · intro h
      refine mem_iUnion.2 ⟨i, t₀ + δ * q.2, ?_⟩
      rw [← T.core]
      simp [P, A, h]

/-- Two charts cut out of a tube differ in the disc coordinate by a positive factor. -/
theorem IsTubeChart.exists_fst_eq_smul {T : Knot.Tube L}
    {f f' : PartialDiffeomorph (𝓡 3) 𝓘(ℝ, ℂ × ℝ) M (ℂ × ℝ) ∞} (hf : IsTubeChart T f)
    (hf' : IsTubeChart T f') :
    ∃ c > (0 : ℝ), ∀ z ∈ f.source ∩ f'.source, (f' z).1 = c • (f z).1 := by
  obtain ⟨ht, i, t₀, δ, hδ, hi⟩ := hf
  obtain ⟨ht', i', t₀', δ', hδ', hi'⟩ := hf'
  refine ⟨δ / δ', by positivity, fun z ⟨hz, hz'⟩ => ?_⟩
  have h1 := hi (f z) (ht ▸ f.map_source hz)
  have h2 := hi' (f' z) (ht' ▸ f'.map_source hz')
  rw [show f.toPartialEquiv.symm (f z) = z from f.left_inv hz] at h1
  rw [show f'.toPartialEquiv.symm (f' z) = z from f'.left_inv hz'] at h2
  have h3 : δ • (f z).1 = δ' • (f' z).1 := (T.injective (h1.symm.trans h2)).2.1
  rw [div_eq_inv_mul, mul_smul, h3, smul_smul, inv_mul_cancel₀ hδ'.ne', one_smul]

end BranchedCover
