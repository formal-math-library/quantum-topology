/-
Closing up a smooth curve of an annulus outside the annulus.
-/
import Canon.Lemmas.AnnularIsotopy.LocalEquation
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Submersive
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Closing up the curves of an annulus

A smooth curve that crosses the boundary of the annulus `A_{j,k}` exactly in the marked points can
be changed outside the annulus into a compact smooth curve that does not meet the boundary in other
points: inside the hole the marked points on the lower edge are joined to those on the upper edge,
and outside the outer rectangle this is done by nested curves that pass on its right.

## Main results

* `ComparisonTheorems.AnnularIsotopy.exists_isCompact_extension`.
-/

open Set Filter PlanarAlgebra HigherBord
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- A smooth function with a zero agrees near the zero with a small smooth function that vanishes
outside a given neighbourhood. -/
theorem exists_contDiff_germ {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {y δ : ℝ} (h0 : f y = 0)
    (hδ : 0 < δ) {U : Set ℝ} (hU : U ∈ 𝓝 y) :
    ∃ e : ℝ → ℝ, ContDiff ℝ ∞ e ∧ (∀ x, |e x| < δ) ∧ (∀ᶠ x in 𝓝 y, e x = f x) ∧
      ∀ x ∉ U, e x = 0 := by
  have h1 : ∀ᶠ x in 𝓝 y, |f x| < δ := by
    have h2 : Tendsto (fun x => |f x|) (𝓝 y) (𝓝 0) := by
      simpa [h0] using (hf.continuous.abs.tendsto y)
    exact h2.eventually (gt_mem_nhds hδ)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU h1)
  let χ : ContDiffBump y := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hχ : ∀ x ∉ Metric.ball y r, χ x = 0 := fun x hx =>
    χ.zero_of_le_dist (not_lt.1 hx)
  refine ⟨fun x => χ x * f x, χ.contDiff.mul hf, fun x => ?_, ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ Metric.ball y r
    · rw [abs_mul, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans_lt (hball hx).2
    · simpa [hχ x hx] using hδ
  · filter_upwards [χ.eventuallyEq_one] with x hx
    rw [hx, Pi.one_apply, one_mul]
  · simp [hχ x fun h => hx (hball h).1]

/-- Smooth functions with zeros at finitely many given points agree near these points with one small
smooth function. -/
theorem exists_contDiff_germs (S : Finset ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ∀ y ∈ S, ContDiff ℝ ∞ (f y) ∧ f y y = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : ℝ → ℝ, ContDiff ℝ ∞ e ∧ (∀ x, |e x| < δ) ∧ (∀ y ∈ S, ∀ᶠ x in 𝓝 y, e x = f y x) ∧
      ∀ x, (∀ y ∈ S, δ ≤ |x - y|) → e x = 0 := by
  obtain ⟨U, hU, hdis⟩ := S.finite_toSet.t2_separation
  have h1 : ∀ y ∈ S, ∃ e : ℝ → ℝ, ContDiff ℝ ∞ e ∧ (∀ x, |e x| < δ) ∧ (∀ᶠ x in 𝓝 y, e x = f y x) ∧
      ∀ x ∉ U y ∩ Metric.ball y δ, e x = 0 := fun y hy =>
    exists_contDiff_germ (hf y hy).1 (hf y hy).2 hδ
      (inter_mem ((hU y).2.mem_nhds (hU y).1) (Metric.ball_mem_nhds y hδ))
  choose! e he hlt hgerm hzero using h1
  have hsum : ∀ y ∈ S, ∀ x ∈ U y, ∑ y ∈ S, e y x = e y x := fun y hy x hx =>
    Finset.sum_eq_single_of_mem y hy fun y' hy' hne => hzero y' hy' x fun h =>
      disjoint_left.1 (hdis hy' hy hne) h.1 hx
  refine ⟨fun x => ∑ y ∈ S, e y x, ContDiff.sum he, fun x => ?_, fun y hy => ?_, fun x hx => ?_⟩
  · show |∑ y ∈ S, e y x| < δ
    by_cases h : ∃ y ∈ S, x ∈ U y
    · obtain ⟨y, hy, hx⟩ := h
      rw [hsum y hy x hx]
      exact hlt y hy x
    · rwa [Finset.sum_eq_zero fun y hy => hzero y hy x fun h' => h ⟨y, hy, h'.1⟩, abs_zero]
  · filter_upwards [(hU y).2.mem_nhds (hU y).1, hgerm y hy] with x hx hx'
    rw [hsum y hy x hx, hx']
  · refine Finset.sum_eq_zero fun y hy => hzero y hy x fun h => (hx y hy).not_gt ?_
    simpa [Real.dist_eq] using h.2

/-- Near a point where its derivative does not vanish on horizontal vectors, a smooth function takes
different values at different points of one height. -/
theorem eventually_eq_iff_of_fderiv {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) {p : ℂ}
    (hd : fderiv ℝ h p 1 ≠ 0) {g : ℝ → ℝ} (hg : ContinuousAt g p.im) (hp : g p.im = p.re) :
    ∀ᶠ z in 𝓝 p, h z = h ⟨g z.im, z.im⟩ ↔ z.re = g z.im := by
  have h1 : Tendsto (fun z : ℂ => (z, (⟨g z.im, z.im⟩ : ℂ))) (𝓝 p) (𝓝 (p, p)) := by
    have h2 : Tendsto (fun z : ℂ => (⟨g z.im, z.im⟩ : ℂ)) (𝓝 p) (𝓝 p) := by
      have h3 : Tendsto (fun z : ℂ => (g z.im, z.im)) (𝓝 p) (𝓝 (p.re, p.im)) :=
        (hp ▸ hg.tendsto.comp Complex.continuous_im.continuousAt).prodMk_nhds
          Complex.continuous_im.continuousAt
      exact (Complex.equivRealProdCLM.symm.continuous.tendsto (p.re, p.im)).comp h3
    exact tendsto_id.prodMk_nhds h2
  have h4 := (hh.contDiffAt (x := p)).hasStrictFDerivAt (by simp)
  have h5 := h1.eventually (h4.isLittleO.def (half_pos (abs_pos.2 hd)))
  filter_upwards [h5] with z hz
  refine ⟨fun hz' => ?_, fun hz' => by rw [← hz']⟩
  have h6 : z - ⟨g z.im, z.im⟩ = (z.re - g z.im) • (1 : ℂ) := by apply Complex.ext <;> simp
  rw [hz', sub_self, zero_sub, norm_neg, h6, map_smul, norm_smul, norm_smul, norm_one, mul_one,
    Real.norm_eq_abs (fderiv ℝ h p 1)] at hz
  have h7 : ‖z.re - g z.im‖ = 0 := by
    by_contra hne
    have h8 : 0 < ‖z.re - g z.im‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have h9 := mul_pos h8 (abs_pos.2 hd)
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 h7)

/-- Let `h` be a smooth function in the plane, and let a smooth curve `M` pass through points of two
heights in which `h` takes the values `c n`.  Then there is a closed smooth curve that agrees with
`M` near these points and is close to the levels `c n` of `h`. -/
theorem exists_levels {M : Set ℂ} {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) {I : Finset ℕ} {c x : ℕ → ℝ}
    {δ : ℝ} (hδ : 0 < δ) {S : Finset ℝ}
    (hc : ∀ m ∈ I, ∀ n ∈ I, m ≠ n → 2 * δ ≤ |c m - c n|)
    (hM : ∀ n ∈ I, ∀ y ∈ S, IsSubmersiveOnAt 1 M Complex.imLm ⊤ ⟨x n, y⟩ ∧ h ⟨x n, y⟩ = c n)
    (hreg : ∀ z, ∀ n ∈ I, |h z - c n| < δ →
      fderiv ℝ h z 1 ≠ 0 ∨ fderiv ℝ h z ≠ 0 ∧ ∀ y ∈ S, δ < |z.im - y|) :
    ∃ Z, IsClosed Z ∧ IsSubmanifold 1 Z ∧
      (∀ z ∈ Z, ∃ n ∈ I, |h z - c n| < δ ∧ (z.im ∈ S → h z = c n)) ∧
      ∀ n ∈ I, ∀ y ∈ S, ∀ᶠ z in 𝓝 (⟨x n, y⟩ : ℂ), z ∈ Z ↔ z ∈ M := by
  have hgraph : ∀ n ∈ I, ∀ y ∈ S, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g y = x n ∧
      ∀ᶠ z in 𝓝 (⟨x n, y⟩ : ℂ), z ∈ M ↔ z.re = g z.im := fun n hn y hy =>
    exists_contDiff_graph (hM n hn y hy).1
  choose! g hg hgx hgM using hgraph
  have hpert : ∀ n ∈ I, ∃ e : ℝ → ℝ, ContDiff ℝ ∞ e ∧ (∀ t, |e t| < δ) ∧
      (∀ y ∈ S, ∀ᶠ t in 𝓝 y, e t = h ⟨g n y t, t⟩ - c n) ∧
      ∀ t, (∀ y ∈ S, δ ≤ |t - y|) → e t = 0 := fun n hn =>
    exists_contDiff_germs S (f := fun y t => h ⟨g n y t, t⟩ - c n) (fun y hy =>
      ⟨(hh.comp (Complex.equivRealProdCLM.symm.contDiff.comp
        ((hg n hn y hy).prodMk contDiff_id))).sub contDiff_const,
        by rw [hgx n hn y hy, (hM n hn y hy).2, sub_self]⟩) hδ
  choose! e he hlt hgerm hzero using hpert
  have hnear : ∀ n ∈ I, ∀ z, |h z - c n| < δ →
      ((∃ m ∈ I, h z = c m + e m z.im) ↔ h z = c n + e n z.im) := fun n hn z hz => by
    refine ⟨?_, fun h => ⟨n, hn, h⟩⟩
    rintro ⟨m, hm, hmz⟩
    by_cases hmn : m = n
    · rwa [← hmn]
    · have h1 := hc m hm n hn hmn
      have h2 := hlt m hm z.im
      have h3 : |c m - c n| ≤ |h z - c n| + |e m z.im| := by
        have h4 : c m - c n = h z - c n - e m z.im := by rw [hmz]; ring
        rw [h4]
        exact abs_sub _ _
      linarith
  have hnhds : ∀ n z, |h z - c n| < δ → ∀ᶠ z in 𝓝 z, |h z - c n| < δ := fun n z hz =>
    (hh.continuous.sub continuous_const).abs.continuousAt.eventually (gt_mem_nhds hz)
  refine ⟨{z | ∃ n ∈ I, h z = c n + e n z.im}, ?_, isSubmanifold_of_scalar ?_, ?_, ?_⟩
  · have h1 : {z | ∃ n ∈ I, h z = c n + e n z.im} = ⋃ n ∈ I, {z | h z = c n + e n z.im} := by
      ext z
      simp
    rw [h1]
    exact I.finite_toSet.isClosed_biUnion fun n hn => isClosed_eq hh.continuous
      (continuous_const.add ((he n hn).continuous.comp Complex.continuous_im))
  · rintro p ⟨n, hn, hp⟩
    have hpn : |h p - c n| < δ := by
      rw [hp, add_sub_cancel_left]
      exact hlt n hn _
    have hF : ContDiff ℝ ∞ fun z : ℂ => h z - (c n + e n z.im) :=
      hh.sub (contDiff_const.add ((he n hn).comp Complex.imCLM.contDiff))
    refine ⟨fun z => h z - (c n + e n z.im), hF, ?_, ?_⟩
    · have hd : HasFDerivAt (fun z : ℂ => h z - (c n + e n z.im))
          (fderiv ℝ h p - deriv (e n) p.im • Complex.imCLM) p := by
        have h1 := (hh.differentiable (by simp) p).hasFDerivAt
        have h2 := ((he n hn).differentiable (by simp) p.im).hasDerivAt.comp_hasFDerivAt p
          Complex.imCLM.hasFDerivAt
        exact h1.sub (h2.const_add (c n))
      rw [hd.fderiv]
      intro h0
      rcases hreg p n hn hpn with h1 | ⟨h1, h2⟩
      · refine h1 ?_
        simpa using congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h0
      · have h3 : e n =ᶠ[𝓝 p.im] fun _ => 0 := by
          have h4 : ∀ᶠ t in 𝓝 p.im, ∀ y ∈ S, δ < |t - y| := S.eventually_all.2 fun y hy =>
            (continuous_id.sub continuous_const).abs.continuousAt.eventually
              (lt_mem_nhds (h2 y hy))
          filter_upwards [h4] with t ht using hzero n hn t fun y hy => (ht y hy).le
        rw [h3.deriv_eq, deriv_const, zero_smul, sub_zero] at h0
        exact h1 h0
    · filter_upwards [hnhds n p hpn] with z hz
      rw [← hnear n hn z hz |>.trans sub_eq_zero.symm]
  · rintro z ⟨n, hn, hz⟩
    refine ⟨n, hn, by rw [hz, add_sub_cancel_left]; exact hlt n hn _, fun hzS => ?_⟩
    rw [hz, (hgerm n hn _ hzS).self_of_nhds, hgx n hn _ hzS, (hM n hn _ hzS).2, sub_self, add_zero]
  · intro n hn y hy
    have hp : |h ⟨x n, y⟩ - c n| < δ := by rwa [(hM n hn y hy).2, sub_self, abs_zero]
    have hd : fderiv ℝ h ⟨x n, y⟩ 1 ≠ 0 := (hreg _ n hn hp).resolve_right fun h1 => by
      have := h1.2 y hy
      simp only [sub_self, abs_zero] at this
      linarith
    have h1 : ∀ᶠ z in 𝓝 (⟨x n, y⟩ : ℂ), e n z.im = h ⟨g n y z.im, z.im⟩ - c n :=
      (Complex.continuous_im.continuousAt (x := (⟨x n, y⟩ : ℂ))).eventually (hgerm n hn y hy)
    filter_upwards [hnhds n _ hp, h1, hgM n hn y hy, eventually_eq_iff_of_fderiv hh hd
      (hg n hn y hy).continuous.continuousAt (hgx n hn y hy)] with z h2 h3 h4 h5
    rw [h4, ← h5]
    refine (hnear n hn z h2).trans ?_
    rw [h3, add_sub_cancel]

/-- Let `M` be a smooth curve and `Z` a set that outside the closed set `A` is a smooth curve, and
that agrees there with `M` near the points of `M` on the boundary of `A`.  Then the part of `M` in
`A` and `Z` together are a smooth curve. -/
theorem isSubmanifold_inter_union {M A Z : Set ℂ} (hA : IsClosed A) (hM : IsSubmanifold 1 M)
    (hZ : ∀ p ∈ Z \ A, ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p ≠ 0 ∧
      ∀ᶠ z in 𝓝 p, z ∈ Z ↔ g z = 0)
    (hZA : Z ∩ A ⊆ M) (hfr : ∀ p ∈ M ∩ frontier A, ∀ᶠ z in 𝓝 p, z ∉ A → (z ∈ Z ↔ z ∈ M)) :
    IsSubmanifold 1 (M ∩ A ∪ Z) := by
  have hin : ∀ z ∈ A, z ∈ M ∩ A ∪ Z ↔ z ∈ M := fun z hz =>
    ⟨fun h => h.elim (fun h => h.1) fun h => hZA ⟨h, hz⟩, fun h => Or.inl ⟨h, hz⟩⟩
  have hout : ∀ z ∉ A, z ∈ M ∩ A ∪ Z ↔ z ∈ Z := fun z hz =>
    ⟨fun h => h.resolve_left fun h => hz h.2, Or.inr⟩
  refine isSubmanifold_of_scalar fun p hp => ?_
  by_cases hpA : p ∈ A
  · have hpM : p ∈ M := (hin p hpA).1 hp
    obtain ⟨g, hg, hd, hMg⟩ := exists_scalar_of_isSubmanifold hM hpM
    refine ⟨g, hg, hd, ?_⟩
    have h1 : ∀ᶠ z in 𝓝 p, z ∉ A → (z ∈ Z ↔ z ∈ M) := by
      by_cases hpi : p ∈ interior A
      · filter_upwards [isOpen_interior.mem_nhds hpi] with z hz hzA using
          absurd (interior_subset hz) hzA
      · exact hfr p ⟨hpM, subset_closure hpA, hpi⟩
    filter_upwards [hMg, h1] with z hz hz'
    rw [← hz]
    by_cases hzA : z ∈ A
    exacts [hin z hzA, (hout z hzA).trans (hz' hzA)]
  · obtain ⟨g, hg, hd, hZg⟩ := hZ p ⟨(hout p hpA).1 hp, hpA⟩
    refine ⟨g, hg, hd, ?_⟩
    filter_upwards [hZg, hA.isOpen_compl.mem_nhds hpA] with z hz hzA
    rw [hout z hzA, hz]

/-! ### The curves outside the annulus -/

/-- The derivative of the square of the distance from a point. -/
theorem hasFDerivAt_sq_add_sq (a c : ℝ) (z : ℂ) :
    HasFDerivAt (fun z : ℂ => (z.re - a) ^ 2 + (z.im - c) ^ 2)
      ((2 * (z.re - a)) • Complex.reCLM + (2 * (z.im - c)) • Complex.imCLM) z := by
  have h1 := ((Complex.reCLM.hasFDerivAt (x := z)).sub_const a).pow 2
  have h2 := ((Complex.imCLM.hasFDerivAt (x := z)).sub_const c).pow 2
  refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp

variable {j k : ℕ} {M : Set ℂ}

/-- Curves in the hole of the annulus that join the marked points on its lower edge to those on its
upper edge. -/
theorem exists_inner_curves
    (hs : ∀ p ∈ annulusMarks j k, IsSubmersiveOnAt 1 M Complex.imLm ⊤ p) :
    ∃ Z, IsClosed Z ∧ IsSubmanifold 1 Z ∧ (∀ z ∈ Z, z.re ∈ Ioo (0 : ℝ) (j + 1) ∧
      (z.im = 0 ∨ z.im = 1 → z ∈ annulusMarks j k)) ∧
      ∀ p ∈ annulusMarks j k, p.im = 0 ∨ p.im = 1 → ∀ᶠ z in 𝓝 p, z ∈ Z ↔ z ∈ M := by
  obtain ⟨Z, hZc, hZs, hZ, hZM⟩ := exists_levels (M := M) (h := Complex.re) (I := Finset.Icc 1 j)
    (c := fun n => n) (x := fun n => n) (δ := 1 / 2) (S := {0, 1}) Complex.reCLM.contDiff
    (by norm_num) (fun m _ n _ hmn => by simpa [Nat.dist_eq] using Nat.pairwise_one_le_dist hmn)
    (fun n hn y hy => ⟨hs _ (mem_annulusMarks.2 (Or.inl ⟨⟨n, (Finset.mem_Icc.1 hn).1,
      (Finset.mem_Icc.1 hn).2, rfl⟩, by simpa using hy⟩)), rfl⟩)
    (fun z n _ _ => Or.inl (by
      rw [show Complex.re = Complex.reCLM from rfl, ContinuousLinearMap.fderiv]
      simp))
  refine ⟨Z, hZc, hZs, fun z hz => ?_, fun p hp him => ?_⟩
  · obtain ⟨n, hn, hlt, him⟩ := hZ z hz
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
    have h2 : (n : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hn).2
    have h3 := abs_lt.1 hlt
    exact ⟨⟨by linarith, by linarith⟩, fun h => mem_annulusMarks.2 (Or.inl
      ⟨⟨n, (Finset.mem_Icc.1 hn).1, (Finset.mem_Icc.1 hn).2, him (by simpa using h)⟩, h⟩)⟩
  · rcases mem_annulusMarks.1 hp with ⟨⟨n, h1, h2, h3⟩, h4⟩ | ⟨-, h4⟩
    · have h5 := hZM n (Finset.mem_Icc.2 ⟨h1, h2⟩) p.im (by simpa using h4)
      rwa [← h3] at h5
    · have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      rcases h4 with h4 | h4 <;> rcases him with him | him <;> linarith

/-- Curves outside the outer rectangle of the annulus that join the marked points on its lower edge
to those on its upper edge. -/
theorem exists_outer_curves {a b : ℝ} (ha : a = ((j : ℝ) + 2) * ((k : ℝ) + 1) - 1 / 2)
    (hb : b = (j : ℝ) + 3 / 2)
    (hs : ∀ p ∈ annulusMarks j k, IsSubmersiveOnAt 1 M Complex.imLm ⊤ p) :
    ∃ Y, IsCompact Y ∧ IsSubmanifold 1 Y ∧ (∀ z ∈ Y, z.re ∈ Icc (-(1 / 2)) a →
      z.im ∈ Icc (-(1 / 2)) b → ¬(z.re ∈ Ioo (-(1 / 2)) a ∧ z.im ∈ Ioo (-(1 / 2)) b) →
        z ∈ annulusMarks j k) ∧
      ∀ p ∈ annulusMarks j k, p.im = -(1 / 2) ∨ p.im = b → ∀ᶠ z in 𝓝 p, z ∈ Y ↔ z ∈ M := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (j : ℝ) + 2 := ⟨_, rfl⟩
  have hI : ∀ n ∈ Finset.Icc 1 k, (1 : ℝ) ≤ k + 1 - n ∧ (k : ℝ) + 1 - n ≤ k := fun n hn => by
    have h1 : (n : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.1 hn).2
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
    constructor <;> linarith
  have hw2 : 2 ≤ w := by linarith
  rw [← hw] at ha
  have hsq : ∀ n ∈ Finset.Icc 1 k, w ^ 2 ≤ (w * (k + 1 - n)) ^ 2 ∧
      (w * (k + 1 - n)) ^ 2 ≤ (w * k) ^ 2 := fun n hn => by
    have h1 := hI n hn
    constructor <;> refine pow_le_pow_left₀ (by nlinarith) (by nlinarith) 2
  obtain ⟨Y, hYc, hYs, hY, hYM⟩ := exists_levels (M := M)
    (h := fun z => (z.re - a) ^ 2 + (z.im - (w - 1) / 2) ^ 2) (I := Finset.Icc 1 k)
    (c := fun n => (w * (k + 1 - n)) ^ 2 + (w / 2) ^ 2)
    (x := fun n => w * n - 1 / 2) (δ := 1) (S := {-(1 / 2), b})
    (((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
      ((Complex.imCLM.contDiff.sub contDiff_const).pow 2))
    one_pos (fun m hm n hn hmn => by
      have h1 : 1 ≤ |(n : ℝ) - m| := Nat.dist_eq n m ▸ Nat.pairwise_one_le_dist hmn.symm
      have h2 : (w * (k + 1 - m)) ^ 2 + (w / 2) ^ 2 - ((w * (k + 1 - n)) ^ 2 + (w / 2) ^ 2) =
          w ^ 2 * ((k + 1 - m) + (k + 1 - n)) * (n - m) := by ring
      have h3 := (hI m hm).1
      have h4 := (hI n hn).1
      have h5 : 2 ≤ w ^ 2 * ((k + 1 - m) + (k + 1 - n)) := by nlinarith
      rw [h2, abs_mul, abs_of_nonneg (by linarith)]
      nlinarith)
    (fun n hn y hy => ⟨hs _ (mem_annulusMarks.2 (Or.inr ⟨⟨n, (Finset.mem_Icc.1 hn).1,
      (Finset.mem_Icc.1 hn).2, by rw [hw]⟩, by simpa [hb] using hy⟩)), by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        simp only
        rcases hy with rfl | rfl <;> rw [ha] <;> try rw [hb, hw]
        all_goals ring⟩) (fun z n hn hz => by
        rw [(hasFDerivAt_sq_add_sq a ((w - 1) / 2) z).fderiv]
        by_cases hza : z.re = a
        · right
          obtain ⟨t, ht⟩ : ∃ t : ℝ, t = z.im - (w - 1) / 2 := ⟨_, rfl⟩
          have h2 : (w / 2 + 1) ^ 2 < t ^ 2 := by
            rw [hza, ← ht] at hz
            nlinarith [(abs_lt.1 hz).1, (hsq n hn).1]
          have h3 : w / 2 + 1 < |t| := by
            rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ w / 2 + 1)]
            exact sq_lt_sq.1 h2
          refine ⟨fun h0 => ?_, fun y hy => ?_⟩
          · have h4 := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) h0
            have h5 : t = 0 := by simpa [← ht] using h4
            rw [h5, abs_zero] at h3
            linarith
          · simp only [Finset.mem_insert, Finset.mem_singleton, hb] at hy
            rcases lt_abs.1 h3 with h4 | h4 <;> rcases hy with rfl | rfl <;> rw [lt_abs]
            · left; linarith
            · left; linarith
            · right; linarith
            · right; linarith
        · left
          simpa [sub_eq_zero] using hza)
  refine ⟨Y, ?_, hYs, fun z hz hre him hzB => ?_, fun p hp him => ?_⟩
  · refine Metric.isCompact_of_isClosed_isBounded hYc
      ((Metric.isBounded_closedBall (x := (⟨a, (w - 1) / 2⟩ : ℂ))
        (r := (w * k) ^ 2 + (w / 2) ^ 2 + 2)).subset fun z hz => ?_)
    obtain ⟨n, hn, hlt, -⟩ := hY z hz
    have h1 : ‖z - ⟨a, (w - 1) / 2⟩‖ ^ 2 = (z.re - a) ^ 2 + (z.im - (w - 1) / 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      ring
    rw [Metric.mem_closedBall, dist_eq_norm]
    nlinarith [(abs_lt.1 hlt).2, sq_nonneg (‖z - ⟨a, (w - 1) / 2⟩‖ - 1 / 2), (hsq n hn).2]
  · obtain ⟨n, hn, hlt, hlev⟩ := hY z hz
    have h2 := hsq n hn
    have h3 : (z.im - (w - 1) / 2) ^ 2 ≤ (w / 2) ^ 2 :=
      sq_le_sq' (by linarith [him.1]) (by linarith [him.2])
    have h6 : z.re ≠ a := fun h => by
      rw [h, sub_self] at hlt
      nlinarith [(abs_lt.1 hlt).1]
    have h7 : z.re ≠ -(1 / 2) := fun h => by
      rw [h, ha] at hlt
      nlinarith [(abs_lt.1 hlt).2, sq_nonneg (z.im - (w - 1) / 2)]
    have h8 : z.im = -(1 / 2) ∨ z.im = b := by
      by_contra h
      push Not at h
      exact hzB ⟨⟨lt_of_le_of_ne hre.1 h7.symm, lt_of_le_of_ne hre.2 h6⟩,
        lt_of_le_of_ne him.1 h.1.symm, lt_of_le_of_ne him.2 h.2⟩
    have h9 : (a - z.re) ^ 2 = (w * (k + 1 - n)) ^ 2 := by
      have h10 := hlev (by simpa using h8)
      have h11 : (z.im - (w - 1) / 2) ^ 2 = (w / 2) ^ 2 := by
        rcases h8 with h | h <;> rw [h] <;> try rw [hb, hw]
        all_goals ring
      linarith
    have h12 : a - z.re = w * (k + 1 - n) :=
      (pow_left_inj₀ (by linarith [hre.2]) (by nlinarith [(hI n hn).1]) two_ne_zero).1 h9
    exact mem_annulusMarks.2 (Or.inr ⟨⟨n, (Finset.mem_Icc.1 hn).1, (Finset.mem_Icc.1 hn).2, by
      rw [← hw]
      linarith⟩, hb ▸ h8⟩)
  · rcases mem_annulusMarks.1 hp with ⟨-, h4⟩ | ⟨⟨n, h1, h2, h3⟩, h4⟩
    · rcases h4 with h4 | h4 <;> rcases him with him | him <;> linarith
    · have h5 := hYM n (Finset.mem_Icc.2 ⟨h1, h2⟩) p.im (by simpa using him)
      rwa [hw, ← h3] at h5

/-- **Closing up.**  Let a smooth curve cross the boundary of the annulus `A_{j,k}` exactly in the
marked points.  If its part in the annulus is compact, this is also the part in the annulus of a
compact smooth curve that crosses the boundary in this way. -/
theorem exists_isCompact_extension (hM : IsSubmanifold 1 M)
    (hc : IsCompact (M ∩ annulus j k)) (hfr : M ∩ frontier (annulus j k) = annulusMarks j k)
    (hs : ∀ p ∈ annulusMarks j k, IsSubmersiveOnAt 1 M Complex.imLm ⊤ p) :
    ∃ X, IsCompact X ∧ IsSubmanifold 1 X ∧ X ∩ annulus j k = M ∩ annulus j k ∧
      ∀ p ∈ annulusMarks j k, IsSubmersiveOnAt 1 X Complex.imLm ⊤ p := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((j : ℝ) + 2) * ((k : ℝ) + 1) - 1 / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (j : ℝ) + 3 / 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (j : ℝ) + 1 := ⟨_, rfl⟩
  have hA : ∀ z : ℂ, z ∈ annulus j k ↔ _ := fun z => mem_annulus' ha hb hd
  have hda : d < a := by nlinarith
  obtain ⟨Z, hZc, hZs, hZ, hZM⟩ := exists_inner_curves hs
  obtain ⟨Y, hYc, hYs, hY, hYM⟩ := exists_outer_curves ha hb hs
  rw [← hd] at hZ
  -- the two regions outside the annulus
  set H : Set ℂ := Ioo 0 d ×ℂ Ioo 0 1
  set O : Set ℂ := (Icc (-(1 / 2)) a ×ℂ Icc (-(1 / 2)) b)ᶜ
  have hH : IsOpen H := isOpen_Ioo.reProdIm isOpen_Ioo
  have hO : IsOpen O := (isClosed_Icc.reProdIm isClosed_Icc).isOpen_compl
  have hAc : ∀ z ∉ annulus j k, z ∈ H ∨ z ∈ O := fun z hz => by
    rw [hA, not_and_not_right] at hz
    by_cases h : z ∈ O
    exacts [Or.inr h, Or.inl (hz (not_not.1 h))]
  set W : Set ℂ := Z ∩ (Icc 0 d ×ℂ Icc 0 1) ∪ Y ∩ (Ioo (-(1 / 2)) a ×ℂ Ioo (-(1 / 2)) b)ᶜ
  have hWH : ∀ z ∈ H, z ∈ W ↔ z ∈ Z := fun z hz => by
    refine ⟨fun h => h.elim (fun h => h.1) fun h => absurd ?_ h.2, fun h => Or.inl ⟨h, ?_⟩⟩
    · exact ⟨⟨by linarith [hz.1.1], hz.1.2.trans hda⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    · exact ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hWO : ∀ z ∈ O, z ∈ W ↔ z ∈ Y := fun z hz => by
    refine ⟨fun h => h.elim (fun h => absurd ?_ hz) fun h => h.1,
      fun h => Or.inr ⟨h, fun h' => hz ?_⟩⟩
    · exact ⟨⟨by linarith [h.2.1.1], h.2.1.2.trans hda.le⟩, by linarith [h.2.2.1],
        by linarith [h.2.2.2]⟩
    · exact ⟨Ioo_subset_Icc_self h'.1, Ioo_subset_Icc_self h'.2⟩
  have hWA : W ∩ annulus j k ⊆ annulusMarks j k := by
    rintro z ⟨⟨hzZ, hzB⟩ | ⟨hzY, hzB⟩, hzA⟩ <;> rw [hA] at hzA
    · refine (hZ z hzZ).2 ?_
      by_contra h
      push Not at h
      exact hzA.2 ⟨(hZ z hzZ).1, lt_of_le_of_ne hzB.2.1 (Ne.symm h.1), lt_of_le_of_ne hzB.2.2 h.2⟩
    · exact hY z hzY hzA.1.1 hzA.1.2 hzB
  have hmM : annulusMarks j k ⊆ M := fun p hp => (hfr.ge hp).1
  have hWM : ∀ p ∈ annulusMarks j k, ∀ᶠ z in 𝓝 p, z ∉ annulus j k → (z ∈ W ↔ z ∈ M) := by
    intro p hp
    rcases mem_annulusMarks.1 hp with ⟨⟨n, h1, h2, h3⟩, h4⟩ | ⟨-, h4⟩
    · have hpO : (Icc (-(1 / 2)) a ×ℂ Icc (-(1 / 2)) b) ∈ 𝓝 p := by
        have h5 : (1 : ℝ) ≤ n := by exact_mod_cast h1
        have h6 : (n : ℝ) ≤ j := by exact_mod_cast h2
        refine mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds ⟨?_, ?_⟩)
          fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
        · exact ⟨by linarith, by linarith⟩
        · rcases h4 with h | h <;> exact ⟨by linarith, by linarith⟩
      filter_upwards [hZM p hp h4, hpO] with z hz hzO hzA
      exact (hWH z ((hAc z hzA).resolve_right fun h => h hzO)).trans hz
    · have hpH : Hᶜ ∈ 𝓝 p := by
        refine mem_of_superset (((isClosed_Icc (a := (0 : ℝ)) (b := 1)).preimage
          Complex.continuous_im).isOpen_compl.mem_nhds fun h => ?_) fun z hz hzH =>
          hz (Ioo_subset_Icc_self hzH.2)
        rcases h4 with h' | h' <;> linarith [h.1, h.2]
      filter_upwards [hYM p hp (hb ▸ h4), hpH] with z hz hzH hzA
      exact (hWO z ((hAc z hzA).resolve_left hzH)).trans hz
  have hXA : (M ∩ annulus j k ∪ W) ∩ annulus j k = M ∩ annulus j k := by
    rw [union_inter_distrib_right, inter_assoc, inter_self]
    exact union_eq_left.2 fun z hz => ⟨hmM (hWA hz), hz.2⟩
  have hWc : IsCompact W := ((isCompact_Icc.reProdIm isCompact_Icc).inter_left hZc).union
    (hYc.inter_right (isOpen_Ioo.reProdIm isOpen_Ioo).isClosed_compl)
  refine ⟨M ∩ annulus j k ∪ W, hc.union hWc, isSubmanifold_inter_union (isClosed_annulus j k) hM ?_
    (hWA.trans hmM) fun p hp => hWM p (hfr.le hp), hXA, fun p hp => ?_⟩
  · rintro p ⟨hpW, hpA⟩
    rcases hAc p hpA with h | h
    · obtain ⟨g, hg, hd, hZg⟩ := exists_scalar_of_isSubmanifold hZs ((hWH p h).1 hpW)
      refine ⟨g, hg, hd, ?_⟩
      filter_upwards [hZg, hH.mem_nhds h] with z hz hzH using (hWH z hzH).trans hz
    · obtain ⟨g, hg, hd, hYg⟩ := exists_scalar_of_isSubmanifold hYs ((hWO p h).1 hpW)
      refine ⟨g, hg, hd, ?_⟩
      filter_upwards [hYg, hO.mem_nhds h] with z hz hzO using (hWO z hzO).trans hz
  · obtain ⟨g, hg, hd, hMg⟩ := exists_scalar_of_isSubmersiveOnAt (hs p hp)
    have hpA : p ∈ M ∩ annulus j k := ⟨hmM hp, (isClosed_annulus j k).frontier_subset (hfr.ge hp).2⟩
    refine isSubmersiveOnAt_im_of_scalar (Or.inl hpA) hg hd ?_
    filter_upwards [hWM p hp, hMg] with z hz hz'
    rw [← hz']
    by_cases hzA : z ∈ annulus j k
    · have h1 := Set.ext_iff.1 hXA z
      simpa [hzA] using h1
    · rw [← hz hzA]
      exact or_iff_right fun h => hzA h.2

end ComparisonTheorems.AnnularIsotopy
