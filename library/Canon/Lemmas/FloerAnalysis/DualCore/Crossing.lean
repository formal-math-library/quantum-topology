/-
Curves on a torus that cross a meridian once.
-/
import Canon.Lemmas.BranchedCover.CrossingLift
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Curves on a torus that cross a meridian once

In the solid torus of the points `(x, u)` of `ℂ × S¹` with `‖x‖ ≤ 1` let an annulus end in a curve
on the boundary that meets the meridian of the level `c` in one point and crosses it there.  Then
the annulus runs once along the solid torus.  A parallel crosses each meridian so.

## Main results

* `FloerAnalysis.DualCore.frequently_neg_of_isCrossingChart`: a curve that crosses a level has
  points on each side of it.
* `FloerAnalysis.DualCore.natAbs_degree_eq_one`: the degree of a map that crosses a value once.
* `FloerAnalysis.DualCore.surjective_of_degree_ne_zero`: a map of other degree than zero.
* `FloerAnalysis.DualCore.natAbs_degree_annulus`: the degree of the annulus.
* `FloerAnalysis.DualCore.exists_isCrossingChart`: a parallel and a meridian cross.
-/

open Set Filter Topology Metric Manifold3
open scoped Real

noncomputable section

namespace FloerAnalysis.DualCore

/-- **A curve that crosses a level runs to its negative side.** -/
theorem frequently_neg_of_isCrossingChart {M : Type*} [TopologicalSpace M] {S A B : Set M} {p : M}
    {c : OpenPartialHomeomorph S ℂ} (hc : IsCrossingChart S A B p c) {σ : M → ℝ}
    (hσ : Continuous σ) (hA : ∀ᶠ x in 𝓝 p, x ∈ S → (x ∈ A ↔ σ x = 0))
    (hS : ∃ᶠ x in 𝓝[S] p, σ x < 0) : ∃ᶠ x in 𝓝 p, x ∈ B ∧ σ x < 0 := by
  intro hB
  have h0 : (0 : ℂ) ∈ c.target := hc.1 ▸ mem_ball_self one_pos
  -- a small disc of the chart
  have ht : Tendsto (fun z => ((c.symm z : S) : M)) (𝓝 0) (𝓝 p) := by
    have hq : ContinuousAt (fun z => ((c.symm z : S) : M)) 0 :=
      continuous_subtype_val.continuousAt.comp (c.continuousAt_symm h0)
    rw [← hc.2.1]
    exact hq
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) 1 ∧
      (((c.symm z : S) : M) ∈ A ↔ σ (c.symm z : S) = 0) ∧
        (((c.symm z : S) : M) ∈ B → 0 ≤ σ (c.symm z : S)) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, ht.eventually hA, ht.eventually hB]
      with z h1 h2 h3
    exact ⟨h1, h2 (c.symm z).2, fun h => not_lt.1 fun h' => h3 ⟨h, h'⟩⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hcont : ContinuousOn (fun z => σ (c.symm z : S)) (ball (0 : ℂ) ε) :=
    (hσ.comp continuous_subtype_val).comp_continuousOn (c.symm.continuousOn.mono fun z hz => by
      rw [c.symm_source, hc.1]
      exact (hball z hz).1)
  -- the function is not negative on its two halves
  have key : ∀ s : ℝ, |s| = 1 → ∀ z ∈ ball (0 : ℂ) ε, 0 < s * z.im → 0 ≤ σ (c.symm z : S) := by
    intro s hs z hz hsz
    by_contra! hneg
    have hconv : IsPreconnected (ball (0 : ℂ) ε ∩ {z | 0 < s * z.im}) :=
      ((convex_ball _ _).inter (convex_halfSpace_gt (𝕜 := ℝ)
        (s • Complex.imCLM.toLinearMap).isLinear 0)).isPreconnected
    have hw : (⟨0, s * (ε / 2)⟩ : ℂ) ∈ ball (0 : ℂ) ε ∩ {z | 0 < s * z.im} := by
      refine ⟨?_, ?_⟩
      · have : (⟨0, s * (ε / 2)⟩ : ℂ) = ((s * (ε / 2) : ℝ) : ℂ) * Complex.I :=
          Complex.ext (by simp) (by simp)
        rw [mem_ball_zero_iff, this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, hs, abs_of_pos (by positivity)]
        linarith
      · show 0 < s * (s * (ε / 2))
        rw [← mul_assoc, ← abs_mul_abs_self, hs]
        linarith
    have hw0 : 0 ≤ σ (c.symm ⟨0, s * (ε / 2)⟩ : S) :=
      (hball _ hw.1).2.2 (((hc.2.2 _ (hball _ hw.1).1).2).2 rfl)
    obtain ⟨y, ⟨hy, hys⟩, hy0⟩ := hconv.intermediate_value (f := fun z => σ (c.symm z : S))
      ⟨hz, hsz⟩ hw (hcont.mono inter_subset_left) ⟨hneg.le, hw0⟩
    have := (hc.2.2 y (hball y hy).1).1.1 ((hball y hy).2.1.2 hy0)
    rw [mem_ofPred_eq, this, mul_zero] at hys
    exact lt_irrefl _ hys
  -- so it is not negative near the point
  refine hS (eventually_nhdsWithin_iff.2 ?_)
  have hp : p ∈ S := hc.2.1 ▸ (c.symm 0).2
  have hU : IsOpen (c.symm '' ball (0 : ℂ) ε) := by
    refine c.symm.isOpen_image_of_subset_source isOpen_ball fun z hz => ?_
    rw [c.symm_source, hc.1]
    exact (hball z hz).1
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 hU
  filter_upwards [hV.mem_nhds (show p ∈ V from by
    have : (⟨p, hp⟩ : S) ∈ Subtype.val ⁻¹' V := by
      rw [hVU]
      exact ⟨0, mem_ball_self hε, Subtype.ext hc.2.1⟩
    exact this)] with x hx hxS
  obtain ⟨z, hz, hzx⟩ : (⟨x, hxS⟩ : S) ∈ c.symm '' ball (0 : ℂ) ε := hVU ▸ hx
  obtain rfl : ((c.symm z : S) : M) = x := congrArg Subtype.val hzx
  rw [not_lt]
  rcases lt_trichotomy z.im 0 with h | h | h
  · exact key (-1) (by simp) z hz (by linarith)
  · exact ((hball z hz).2.1.1 ((hc.2.2 z (hball z hz).1).1.2 h)).ge
  · exact key 1 (by simp) z hz (by linarith)

/-- **The degree of a map that crosses a value once** is one or minus one. -/
theorem natAbs_degree_eq_one {h : C(Circle, Circle)} {v c : Circle} (hv : ∀ u, h u = c ↔ u = v)
    (hneg : ∃ᶠ u in 𝓝 v, ((h u / c : Circle) : ℂ).im < 0)
    (hpos : ∃ᶠ u in 𝓝 v, 0 < ((h u / c : Circle) : ℂ).im) : (Circle.degree h).natAbs = 1 := by
  obtain ⟨F, hF⟩ := Circle.exists_lift h
  obtain ⟨t₀, rfl⟩ := Circle.exp_surjective v
  obtain ⟨n, hn⟩ : ∃ n, Circle.degree h = n := ⟨_, rfl⟩
  have hper : ∀ t, F (t + 2 * π) = F t + n * (2 * π) := fun t => by
    rw [← hn]
    exact Circle.lift_add_two_pi F.continuous hF t
  -- the lift meets the lifts of the value at the lifts of the point only
  have hmem : ∀ t, ∀ k : ℤ, F t = F t₀ + k * (2 * π) → ∃ m : ℤ, t = t₀ + m * (2 * π) :=
    fun t k hk => Circle.exp_eq_exp.1 ((hv _).1 (by
      rw [← hF, ← (hv _).2 rfl, ← hF]
      exact Circle.exp_eq_exp.2 ⟨k, hk⟩))
  have hoff : ∀ t ∈ Ioo t₀ (t₀ + 2 * π), ∀ k : ℤ, F t ≠ F t₀ + k * (2 * π) := fun t ht k hk => by
    obtain ⟨m, rfl⟩ := hmem t k hk
    have hπ := Real.pi_pos
    have h1 : (0 : ℝ) < m := by
      by_contra! hm
      nlinarith [ht.1]
    have h2 : (m : ℝ) < 1 := by
      by_contra! hm
      nlinarith [ht.2]
    have h1' : (0 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < 1 := by exact_mod_cast h2
    omega
  have hvalue : ∀ t, ((h (Circle.exp t) / c : Circle) : ℂ).im = Real.sin (F t - F t₀) := fun t => by
    rw [← hF, ← (hv _).2 rfl, ← hF, ← Circle.exp_sub, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hnhds : 𝓝 (Circle.exp t₀) = map Circle.exp (𝓝 t₀) :=
    (Circle.isCoveringMap_exp.isLocalHomeomorph.map_nhds_eq t₀).symm
  rw [hnhds, frequently_map] at hneg hpos
  simp only [hvalue] at hneg hpos
  have hπ := Real.pi_pos
  have h0 : F (t₀ + 2 * π) = F t₀ + n * (2 * π) := hper t₀
  rw [hn]
  rcases lt_trichotomy n 0 with hn0 | rfl | hn0
  · by_contra hne
    have hn2 : (n : ℝ) ≤ -2 := by exact_mod_cast (show n ≤ -2 by omega)
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Ioo' (by linarith) F.continuous.continuousOn
      (show F t₀ + ((-1 : ℤ) : ℝ) * (2 * π) ∈ Ioo (F (t₀ + 2 * π)) (F t₀) from
        ⟨by rw [h0]; push_cast; nlinarith, by push_cast; linarith⟩)
    exact hoff t ht _ ht'
  · have side : (∀ t ∈ Ioo t₀ (t₀ + 2 * π), F t₀ < F t) ∨
        ∀ t ∈ Ioo t₀ (t₀ + 2 * π), F t < F t₀ := by
      by_contra! hs
      obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hs
      obtain ⟨t, ht, ht'⟩ := isPreconnected_Ioo.intermediate_value ha hb
        F.continuous.continuousOn ⟨ha', hb'⟩
      exact hoff t ht 0 (by simpa using ht')
    have hnear : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (t₀ - 2 * π) (t₀ + 2 * π) ∧ |F t - F t₀| < π :=
      (show ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (t₀ - 2 * π) (t₀ + 2 * π) from
        Ioo_mem_nhds (by linarith) (by linarith)).and
          ((F.continuous.sub continuous_const).abs.continuousAt.eventually_lt_const (by simpa))
    have hside : ∀ p : ℝ → ℝ → Prop, (∀ x, p x x) → (∀ t ∈ Ioo t₀ (t₀ + 2 * π), p (F t₀) (F t)) →
        ∀ t ∈ Ioo (t₀ - 2 * π) (t₀ + 2 * π), p (F t₀) (F t) := fun p hp h t ht => by
      rcases lt_trichotomy t t₀ with h' | rfl | h'
      · have := h (t + 2 * π) ⟨by linarith [ht.1], by linarith⟩
        rwa [hper, Int.cast_zero, zero_mul, add_zero] at this
      · exact hp _
      · exact h t ⟨h', ht.2⟩
    rcases side with hs | hs
    · refine absurd hneg (not_frequently.2 (hnear.mono fun t ht => not_lt.2 ?_))
      exact Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2
        (hside (· ≤ ·) le_refl (fun t ht => (hs t ht).le) t ht.1)) (abs_lt.1 ht.2).2.le
    · refine absurd hpos (not_frequently.2 (hnear.mono fun t ht => not_lt.2 ?_))
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.2
        (hside (· ≥ ·) le_refl (fun t ht => (hs t ht).le) t ht.1)) (abs_lt.1 ht.2).1.le
  · by_contra hne
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Ioo (by linarith) F.continuous.continuousOn
      (show F t₀ + ((1 : ℤ) : ℝ) * (2 * π) ∈ Ioo (F t₀) (F (t₀ + 2 * π)) from
        ⟨by push_cast; linarith, by rw [h0]; push_cast; nlinarith⟩)
    exact hoff t ht _ ht'

/-- A map of degree other than zero is surjective. -/
theorem surjective_of_degree_ne_zero {f : C(Circle, Circle)} (h : Circle.degree f ≠ 0) :
    Function.Surjective f := by
  intro e
  obtain ⟨F, hF⟩ := Circle.exists_lift f
  obtain ⟨s, rfl⟩ := Circle.exp_surjective e
  have hval : ∀ m : ℤ, F (0 + (m * Circle.degree f : ℤ) * (2 * π)) =
      F 0 + m * (Circle.degree f : ℝ) ^ 2 * (2 * π) := fun m => by
    rw [Circle.lift_add_int_mul F.continuous hF]
    push_cast
    ring
  have h1 : (1 : ℝ) ≤ (Circle.degree f : ℝ) ^ 2 := by
    exact_mod_cast (show 0 < Circle.degree f ^ 2 by positivity)
  obtain ⟨n, hn⟩ := exists_nat_ge |s - F 0|
  obtain ⟨h2, h3⟩ := abs_le.1 hn
  have h4 := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n)
    (show 1 ≤ (Circle.degree f : ℝ) ^ 2 * (2 * π) by nlinarith [Real.two_le_pi])
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge F.continuous (c := s)
    ⟨_, (hval (-n)).trans_le (by push_cast; linarith)⟩
    ⟨_, (show s ≤ _ by push_cast; linarith).trans (hval n).ge⟩
  exact ⟨Circle.exp t, by rw [← hF, ht]⟩

/-- **An annulus that ends in a curve which crosses a meridian once** runs once along the solid
torus. -/
theorem natAbs_degree_annulus {S B : Set (ℂ × Circle)} {A : unitInterval × Circle → ℂ × Circle}
    {v c : Circle} {ch : OpenPartialHomeomorph S ℂ} (hA : IsEmbedding A)
    (hc : IsCrossingChart S B (range fun u => A (1, u)) (A (1, v)) ch)
    (hB : ∀ x ∈ S, x ∈ B ↔ x.2 = c) (hS : ∀ x : ℂ × Circle, x.2 = c → x ∈ S → ‖x.1‖ = 1)
    (hS' : ∀ x : ℂ × Circle, 0 < ((x.2 / c : Circle) : ℂ).re → ‖x.1‖ = 1 → x ∈ S)
    (hAS : ∀ u, A (1, u) ∈ S) (hv : ∀ u, A (1, u) ∈ B → u = v) (r : unitInterval) :
    (Circle.degree ⟨fun u => (A (r, u)).2, hA.continuous.snd.comp (by fun_prop)⟩).natAbs = 1 := by
  have hAc := hA.continuous
  have hp : A (1, v) ∈ B := by
    have := (hc.2.2 0 (mem_ball_self one_pos)).1.2 rfl
    rwa [hc.2.1] at this
  have hpc : (A (1, v)).2 = c := (hB _ (hAS v)).1 hp
  have hr : (⟨fun u => (A (r, u)).2, hAc.snd.comp (by fun_prop)⟩ : C(Circle, Circle)).Homotopic
      ⟨fun u => (A (1, u)).2, hAc.snd.comp (by fun_prop)⟩ :=
    ⟨{ toFun := fun p => (A (max r p.1, p.2)).2
       continuous_toFun := hAc.snd.comp (by fun_prop)
       map_zero_left := fun u => by simp
       map_one_left := fun u => by simp [max_eq_right unitInterval.le_one'] }⟩
  rw [Circle.degree_eq_of_homotopic hr]
  have side : ∀ s : ℝ, |s| = 1 → ∃ᶠ u in 𝓝 v, s * (((A (1, u)).2 / c : Circle) : ℂ).im < 0 := by
    intro s hs
    have he : IsEmbedding fun u => A (1, u) := hA.comp (isEmbedding_prodMkRight 1)
    have hσ : Continuous fun x : ℂ × Circle => s * ((x.2 / c : Circle) : ℂ).im := by fun_prop
    have hre : ∀ᶠ x in 𝓝 (A (1, v)), 0 < ((x.2 / c : Circle) : ℂ).re :=
      (show Continuous fun x : ℂ × Circle => ((x.2 / c : Circle) : ℂ).re by
        fun_prop).continuousAt.eventually_const_lt (by simp [hpc])
    have key := frequently_neg_of_isCrossingChart hc hσ (hre.mono fun x hx hxS => ?_) ?_
    · rw [he.nhds_eq_comap, frequently_comap]
      exact key.mono fun x hx => hx.1.imp fun u hu => ⟨hu, hu ▸ hx.2⟩
    · rw [hB x hxS]
      refine ⟨fun h => by simp [h], fun h => ?_⟩
      have him : ((x.2 / c : Circle) : ℂ).im = 0 :=
        (mul_eq_zero.1 h).resolve_left fun h => by simp [h] at hs
      exact div_eq_one.1 (Circle.ext ((Complex.eq_coe_norm_of_nonneg
        (Complex.nonneg_iff.2 ⟨hx.le, him.symm⟩)).trans (by
          rw [Circle.norm_coe, Complex.ofReal_one, Circle.coe_one])))
    · have h1 : ‖(A (1, v)).1‖ = 1 := hS _ hpc (hAS v)
      let q : ℝ → ℂ × Circle := fun t => ((A (1, v)).1, c * Circle.exp (-s * t))
      have hq : Tendsto q (𝓝 0) (𝓝 (A (1, v))) := by
        have : Continuous q := by fun_prop
        convert this.tendsto 0 using 2
        exact Prod.ext rfl (by simp [q, hpc])
      have hqv : ∀ t, ((q t).2 / c : Circle) = Circle.exp (-s * t) := fun t => by
        simp [q]
      have ht : Tendsto q (𝓝[>] 0) (𝓝[S] (A (1, v))) :=
        tendsto_nhdsWithin_iff.2 ⟨hq.mono_left nhdsWithin_le_nhds,
          ((hq.eventually hre).filter_mono nhdsWithin_le_nhds).mono fun t ht => hS' _ ht h1⟩
      refine ht.frequently (Eventually.frequently ?_)
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t h0
      rw [hqv, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      rcases (abs_eq zero_le_one).1 hs with rfl | rfl
      · simpa using Real.sin_pos_of_pos_of_lt_pi h0.1 h0.2
      · simpa using Real.sin_pos_of_pos_of_lt_pi h0.1 h0.2
  refine natAbs_degree_eq_one (c := c)
    (fun u => ⟨fun h => hv u ((hB _ (hAS u)).2 h), fun h => h ▸ hpc⟩) ?_ ?_
  · simpa using side 1 (by simp)
  · simpa using side (-1) (by simp)

/-- **A parallel and a meridian cross** on a surface that is, near their common point, the torus
about the solid torus. -/
theorem exists_isCrossingChart {S A B : Set (ℂ × Circle)} {w v : Circle}
    (hS : ∀ x : ℂ × Circle, 1 / 2 < ‖x.1‖ → 0 < ((x.2 / v : Circle) : ℂ).re → (x ∈ S ↔ ‖x.1‖ = 1))
    (hA : ∀ᶠ x in 𝓝 ((w : ℂ), v), ‖x.1‖ = 1 → (x ∈ A ↔ x.2 = v))
    (hB : ∀ᶠ x in 𝓝 ((w : ℂ), v), ‖x.1‖ = 1 → (x ∈ B ↔ x.1 = w)) :
    ∃ c, IsCrossingChart S A B ((w : ℂ), v) c := by
  -- the half circle
  let e : ℝ → Circle := fun t => Circle.exp (Real.arctan t)
  have he : Continuous e := Circle.exp.continuous.comp Real.continuous_arctan
  have him : ∀ t, (e t : ℂ).im = Real.sin (Real.arctan t) := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hre : ∀ t, 0 < (e t : ℂ).re := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_arctan_pos t
  have he1 : ∀ t, e t = 1 ↔ t = 0 := fun t => by
    refine ⟨fun h => Real.sin_arctan_eq_zero.1 ?_, fun h => by simp [e, h]⟩
    rw [← him, h, Circle.coe_one, Complex.one_im]
  have hsurj : ∀ u : Circle, 0 < (u : ℂ).re → ∃ t, e t = u := fun u hu => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hu))
    exact ⟨Real.tan (Complex.arg u), by simp only [e, Real.arctan_tan h1 h2, Circle.exp_arg]⟩
  -- the torus near the point
  let G : ℂ → ℂ × Circle := fun z => (((w * e z.re : Circle) : ℂ), v * e z.im)
  have hG : Continuous G := by fun_prop
  have hG0 : G 0 = ((w : ℂ), v) := by simp [G, (he1 0).2 rfl]
  have hG1 : ∀ z, (G z).1 / w = e z.re := fun z => by simp [G]
  have hG2 : ∀ z, (G z).2 / v = e z.im := fun z => by simp [G]
  have hemb : IsEmbedding G := by
    have : OrdConnected (range fun t => Real.sin (Real.arctan t)) :=
      (isPreconnected_range (Real.continuous_sin.comp Real.continuous_arctan)).ordConnected
    have hs : IsEmbedding fun t => Real.sin (Real.arctan t) :=
      Real.sin_arctan_strictMono.isEmbedding_of_ordConnected this
    have hg : Continuous fun x : ℂ × Circle => ((x.1 / w).im, ((x.2 / v : Circle) : ℂ).im) := by
      fun_prop
    refine IsEmbedding.of_comp hG hg ?_
    convert (hs.prodMap hs).comp Complex.equivRealProdCLM.toHomeomorph.isEmbedding using 1
    exact funext fun z => Prod.ext (by simp [hG1, him])
      ((congrArg (fun u : Circle => (u : ℂ).im) (hG2 z)).trans (him _))
  rw [← hG0] at hA hB ⊢
  refine BranchedCover.exists_isCrossingChart_of_plane hemb
    (W := {x | 1 / 2 < ‖x.1‖ ∧ 0 < (x.1 / w).re ∧ 0 < ((x.2 / v : Circle) : ℂ).re}) ?_ ?_ ?_
  · have h1 : Continuous fun x : ℂ × Circle => ‖x.1‖ := by fun_prop
    have h2 : Continuous fun x : ℂ × Circle => (x.1 / w).re := by fun_prop
    have h3 : Continuous fun x : ℂ × Circle => ((x.2 / v : Circle) : ℂ).re := by fun_prop
    exact (isOpen_lt continuous_const h1).inter
      ((isOpen_lt continuous_const h2).inter (isOpen_lt continuous_const h3))
  · refine subset_antisymm (range_subset_iff.2 fun z => ?_) ?_
    · have h1 : ‖(G z).1‖ = 1 := Circle.norm_coe _
      exact ⟨⟨by rw [h1]; norm_num, by rw [hG1]; exact hre _, by rw [hG2]; exact hre _⟩,
        (hS _ (by rw [h1]; norm_num) (by rw [hG2]; exact hre _)).2 h1⟩
    · rintro ⟨x, u⟩ ⟨⟨h1, h2, h3⟩, h⟩
      obtain ⟨x, rfl⟩ : ∃ y : Circle, (y : ℂ) = x :=
        ⟨⟨x, mem_sphere_zero_iff_norm.2 ((hS _ h1 h3).1 h)⟩, rfl⟩
      obtain ⟨a, ha⟩ := hsurj (x / w) (by simpa using h2)
      obtain ⟨b, hb⟩ := hsurj (u / v) h3
      exact ⟨⟨a, b⟩, Prod.ext (by simp [G, ha]) (by simp [G, hb])⟩
  · filter_upwards [hG.continuousAt.eventually hA, hG.continuousAt.eventually hB] with z h1 h2
    have hn : ‖(G z).1‖ = 1 := Circle.norm_coe _
    rw [h1 hn, h2 hn]
    refine ⟨?_, ?_⟩
    · rw [← div_eq_one, hG2, he1]
    · rw [← div_eq_one_iff_eq (Circle.coe_ne_zero w), hG1, ← Circle.coe_one, Circle.coe_inj, he1]

end FloerAnalysis.DualCore

end
