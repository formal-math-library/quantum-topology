/-
Lemmas only: holomorphic functions on halves of Riemann surfaces.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Annulus
import Mathlib.Geometry.Manifold.Complex

/-!
# Halves of Riemann surfaces and the maximum principle

A Riemann surface with a real structure has two halves.  A function that is real for this structure
maps a half of a part of the surface to the upper half plane if it does so near the edge of the
part, and an annulus whose circles are exchanged has halves that are annuli.

## Main results

* `BareCurves.mem_half_iff_im_nonneg`: a half over the upper half plane.
* `BareCurves.mem_half_iff_le_norm`: a half of an annulus.
* `BareCurves.exists_isClopen_of_eventually_eq`: where a holomorphic function is constant.
-/

open Filter Function Manifold Metric Set Topology
open scoped ComplexConjugate

noncomputable section

namespace BareCurves

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [RiemannSurface D] {N : Set D}
  {F : D → ℂ}

omit [RiemannSurface D] in
theorem not_eventually_eq (x : D) : ¬∀ᶠ y in 𝓝 x, y = x := fun h => by
  have h1 := (chartAt ℂ x).isOpen_image_of_subset_source ((isOpen_singleton_iff_nhds_eq_pure x).2
    (le_antisymm (le_pure_iff.2 h) (pure_le_nhds x)))
      (singleton_subset_iff.2 (mem_chart_source ℂ x))
  rw [image_singleton] at h1
  exact not_isOpen_singleton _ h1

/-- A holomorphic function is open at a point near which it is not constant. -/
theorem nhds_le_map_of_mdifferentiableOn (hN : IsOpen N) (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F N)
    {x : D} (hx : x ∈ N) (hn : ¬∀ᶠ y in 𝓝 x, F y = F x) : 𝓝 (F x) ≤ map F (𝓝 x) := by
  set χ := chartAt ℂ x
  have hxχ : x ∈ χ.source := mem_chart_source ℂ x
  have h0 : χ.symm (χ x) = x := χ.left_inv hxχ
  have h1 : map χ.symm (𝓝 (χ x)) = 𝓝 x := by
    rw [χ.symm.map_nhds_eq (χ.map_source hxχ), h0]
  have h2 : IsOpen (χ.target ∩ χ.symm ⁻¹' N) := χ.isOpen_inter_preimage_symm hN
  have h3 : DifferentiableOn ℂ (F ∘ χ.symm) (χ.target ∩ χ.symm ⁻¹' N) := fun z hz =>
    ((hF.mdifferentiableAt (hN.mem_nhds hz.2)).comp z
      (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hz.1)).differentiableAt
        |>.differentiableWithinAt
  have h4 : χ x ∈ χ.target ∩ χ.symm ⁻¹' N := ⟨χ.map_source hxχ, by rwa [mem_preimage, h0]⟩
  have h5 := (h3.analyticAt (h2.mem_nhds h4)).eventually_constant_or_nhds_le_map_nhds
  rw [Function.comp_apply, h0, ← Filter.map_map, h1] at h5
  refine h5.resolve_left fun h => hn ?_
  rw [← h1, eventually_map]
  exact h

/-- An open set on which a function of an open map is large, but not at its frontier, is empty. -/
theorem eq_empty_of_forall_le {X : Type*} [TopologicalSpace X] [T2Space X] {K B : Set X}
    {b : X → ℂ} {h : ℂ → ℝ} {c : ℝ} (hK : IsCompact K) (hBK : B ⊆ K) (hB : IsOpen B)
    (hh : Continuous h) (hbc : ContinuousOn b K) (hb : ∀ x ∈ B, 𝓝 (b x) ≤ map b (𝓝 x))
    (hm : ∀ z, c < h z → ∃ᶠ w in 𝓝 z, h z < h w) (hB1 : ∀ x ∈ closure B, x ∉ B → h (b x) ≤ c)
    (hB2 : ∀ x ∈ B, c < h (b x)) : B = ∅ := by
  by_contra h0
  have h1 : closure B ⊆ K := closure_minimal hBK hK.isClosed
  obtain ⟨x, hx, hxm⟩ := (hK.of_isClosed_subset isClosed_closure h1).exists_isMaxOn
    ((nonempty_iff_ne_empty.2 h0).mono subset_closure) (hh.comp_continuousOn (hbc.mono h1))
  have h2 : c < h (b x) := by
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 h0
    exact (hB2 y hy).trans_le (hxm (subset_closure hy))
  have h3 : x ∈ B := by
    by_contra h3
    exact (hB1 x hx h3).not_gt h2
  have h4 : ∃ᶠ y in 𝓝 x, h (b x) < h (b y) := (hm _ h2).filter_mono (hb x h3)
  obtain ⟨y, hy, hyB⟩ := (h4.and_eventually (hB.mem_nhds h3)).exists
  exact (hxm (subset_closure hyB)).not_gt hy

/-- If a holomorphic function is constant near a point, it is so on a compact part of the
surface. -/
theorem exists_isClopen_of_eventually_eq (hN : IsOpen N) (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F N)
    {K : Set D} (hK : IsCompact K) (hKN : K ⊆ N)
    (h : ∀ x ∈ N, (∀ᶠ y in 𝓝 x, F y = F x) → x ∈ K) {x : D} (hx : x ∈ N)
    (hx' : ∀ᶠ y in 𝓝 x, F y = F x) : ∃ C : Set D, IsClopen C ∧ x ∈ C ∧ C ⊆ N := by
  set C := {x ∈ N | ∀ᶠ y in 𝓝 x, F y = F x} with hC
  refine ⟨C, ⟨isClosed_of_closure_subset fun y hy => ?_, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩,
    ⟨hx, hx'⟩, fun y hy => hy.1⟩
  · have h1 : y ∈ N := hKN (closure_minimal (fun y hy => h y hy.1 hy.2) hK.isClosed hy)
    by_contra h2
    have h3 : ¬∀ᶠ z in 𝓝 y, F z = F y := fun h3 => h2 ⟨h1, h3⟩
    have h4 := StableMappingClass.Moduli.Necks.eventually_exists_injOn hN hF h1 h3
    have h5 : ∃ᶠ z in 𝓝[≠] y, z ∈ C := by
      refine frequently_nhdsWithin_iff.2 ((mem_closure_iff_frequently.1 hy).mono fun z hz =>
        ⟨hz, ?_⟩)
      rintro rfl
      exact h2 hz
    obtain ⟨z, hz, V, hV, hi⟩ := (h5.and_eventually h4).exists
    refine not_eventually_eq z ?_
    filter_upwards [hz.2, hV] with w hw hwV using hi hwV (mem_of_mem_nhds hV) hw
  · filter_upwards [hN.mem_nhds hy.1, hy.2.eventually_nhds, hy.2] with z hz hz' hz''
    exact ⟨hz, hz'.mono fun w hw => hw.trans hz''.symm⟩

theorem frequently_im_lt (z : ℂ) : ∃ᶠ w in 𝓝 z, w.im < z.im := by
  refine frequently_iff.2 fun {U} hU => ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨z - (ε / 2 : ℝ) * Complex.I, hεU ?_, ?_⟩
  · rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  · simpa using hε

theorem frequently_norm_lt {z : ℂ} (hz : z ≠ 0) : ∃ᶠ w in 𝓝 z, ‖z‖ ^ 2 < ‖w‖ ^ 2 := by
  have h1 : Tendsto (fun t : ℝ => (1 + t) • z) (𝓝[>] 0) (𝓝 z) := by
    have h2 : Continuous fun t : ℝ => (1 + t) • z := by fun_prop
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  refine h1.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h2 := norm_pos_iff.2 hz
  rw [norm_smul, Real.norm_of_nonneg (by linarith [mem_Ioi.1 ht])]
  exact pow_lt_pow_left₀ (by nlinarith [mem_Ioi.1 ht]) h2.le two_ne_zero

section Half

variable {τ : D → D} (hτ : Continuous τ) (hτi : Involutive τ) {A : Set D} (hA : IsClosed A)
  (hAτ : ∀ x, x ∈ A ∨ τ x ∈ A) (hfix : ∀ x ∈ A, τ x ∈ A → τ x = x) (hN : IsOpen N)
  (hNτ : ∀ x ∈ N, τ x ∈ N) {K : Set D} (hK : IsCompact K) (hKN : K ⊆ N)
include hτ hτi hA hAτ hfix hN hNτ hK hKN

/-- A real function that maps the edge of a half to the upper half plane maps the half there. -/
theorem mem_half_iff_im_nonneg (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F N)
    (hFn : ∀ x ∈ N, ¬∀ᶠ y in 𝓝 x, F y = F x) (hFτ : ∀ x ∈ N, F (τ x) = conj (F x))
    (hr : ∀ x ∈ N, x ∈ A → x ∉ K → 0 ≤ (F x).im) {x : D} (hx : x ∈ N) :
    (x ∈ A ↔ 0 ≤ (F x).im) ∧ (τ x = x ↔ (F x).im = 0) := by
  have hreal {x : D} (hx : x ∈ N) (h : τ x = x) : (F x).im = 0 := by
    rw [← Complex.conj_eq_iff_im, ← hFτ x hx, h]
  have hmem {x : D} (h : τ x ∉ A) : x ∈ A := (hAτ x).resolve_right h
  set B : Set D := {x ∈ N | τ x ∉ A ∧ (F x).im < 0} with hB
  have hBe : B = ∅ := by
    have h1 : IsOpen B := by
      have h2 := hF.continuousOn.isOpen_inter_preimage hN
        (isOpen_lt Complex.continuous_im continuous_const : IsOpen {z : ℂ | z.im < 0})
      convert h2.inter (hA.isOpen_compl.preimage hτ) using 1
      ext x
      simp only [hB, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff]
      tauto
    have h2 : B ⊆ K := fun x hx => by
      by_contra h
      exact (hr x hx.1 (hmem hx.2.1) h).not_gt hx.2.2
    refine eq_empty_of_forall_le hK h2 h1 (h := fun z => -z.im) (c := 0)
      Complex.continuous_im.neg (hF.continuousOn.mono hKN)
      (fun x hx => nhds_le_map_of_mdifferentiableOn hN hF hx.1 (hFn x hx.1))
      (fun z _ => (frequently_im_lt z).mono fun w hw => neg_lt_neg hw) (fun x hx hxB => ?_)
      fun x hx => neg_pos.2 hx.2.2
    have h3 : x ∈ N := hKN (closure_minimal h2 hK.isClosed hx)
    have h4 : x ∈ A := closure_minimal (fun x hx => hmem hx.2.1) hA hx
    rw [neg_nonpos]
    by_contra! h5
    exact hxB ⟨h3, fun h6 => h5.ne (hreal h3 (hfix x h4 h6)), h5⟩
  have h1 {x : D} (hx : x ∈ N) (hxA : x ∈ A) : 0 ≤ (F x).im := by
    by_contra! h
    exact (eq_empty_iff_forall_notMem.1 hBe x)
      ⟨hx, fun h' => h.ne (hreal hx (hfix x hxA h')), h⟩
  have h2 {x : D} (hx : x ∈ N) (hxA : x ∈ A) (h : (F x).im = 0) : τ x = x := by
    by_contra h'
    have h3 : τ x ∉ A := fun h4 => h' (hfix x hxA h4)
    have h4 := (frequently_im_lt (F x)).filter_mono
      (nhds_le_map_of_mdifferentiableOn hN hF hx (hFn x hx))
    have h5 : ∃ᶠ y in 𝓝 x, (F y).im < (F x).im := h4
    obtain ⟨y, hy, hyN, hyA⟩ := (h5.and_eventually ((hN.eventually_mem hx).and
      ((hA.isOpen_compl.preimage hτ).eventually_mem h3))).exists
    rw [h] at hy
    exact (h1 hyN (hmem hyA)).not_gt hy
  have h3 {x : D} (hx : x ∈ N) (h : (F x).im = 0) : τ x = x := by
    rcases hAτ x with h4 | h4
    · exact h2 hx h4 h
    · have h5 := h2 (hNτ x hx) h4 (by rw [hFτ x hx, Complex.conj_im, h, neg_zero])
      rw [hτi] at h5
      exact h5.symm
  refine ⟨⟨h1 hx, fun h => ?_⟩, hreal hx, h3 hx⟩
  by_contra h4
  have h5 := (hAτ x).resolve_left h4
  have h6 := h1 (hNτ x hx) h5
  rw [hFτ x hx, Complex.conj_im, neg_nonneg] at h6
  rw [← h3 hx (le_antisymm h6 h)] at h4
  exact h4 h5

omit hτi hNτ in
/-- A coordinate of an annulus that exchanges the circles is large on a half that contains one of
them. -/
theorem mem_half_iff_le_norm {a : D → ℂ} {ρ : ℝ} (ha : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) a N)
    (hai : InjOn a N) (ha0 : ∀ x ∈ N, a x ≠ 0) {L : Set D} (hLN : L ⊆ N) (hKL : K ⊆ L)
    (hL : ∀ x ∈ L, τ x ∈ L ∧ a (τ x) = -ρ / conj (a x))
    (hr : ∀ x ∈ N, x ∉ K → |ρ| < ‖a x‖ ^ 2 → x ∈ A) :
    (∀ x ∈ L, x ∈ A ↔ |ρ| ≤ ‖a x‖ ^ 2) ∧ ∀ x ∈ L, ‖a x‖ ^ 2 = |ρ| → ρ < 0 := by
  have hopen (x : D) (hx : x ∈ N) : 𝓝 (a x) ≤ map a (𝓝 x) :=
    nhds_le_map_of_mdifferentiableOn hN ha hx fun h => not_eventually_eq x (by
      filter_upwards [h, hN.mem_nhds hx] with y hy hyN using hai hyN hx hy)
  have hfix' {x : D} (hx : x ∈ L) (h1 : x ∈ A) (h2 : τ x ∈ A) : ‖a x‖ ^ 2 = -ρ := by
    have h3 := (hL x hx).2
    rw [hfix x h1 h2, eq_div_iff ((map_ne_zero _).2 (ha0 x (hLN hx))), Complex.mul_conj] at h3
    rw [Complex.sq_norm]
    exact_mod_cast h3
  have hτn {x : D} (hx : x ∈ L) : ‖a (τ x)‖ ^ 2 * ‖a x‖ ^ 2 = |ρ| ^ 2 := by
    rw [(hL x hx).2, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
      ← mul_pow, div_mul_cancel₀ _ (norm_ne_zero_iff.2 (ha0 x (hLN hx)))]
  set B : Set D := {x ∈ N | x ∉ A ∧ |ρ| < ‖a x‖ ^ 2} with hB
  have hBe : B = ∅ := by
    have h1 : IsOpen B := by
      have h2 := ha.continuousOn.isOpen_inter_preimage hN
        (isOpen_lt continuous_const (by fun_prop) : IsOpen {z : ℂ | |ρ| < ‖z‖ ^ 2})
      convert h2.inter hA.isOpen_compl using 1
      ext x
      simp only [hB, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff]
      tauto
    have h2 : B ⊆ K := fun x hx => by
      by_contra h
      exact hx.2.1 (hr x hx.1 h hx.2.2)
    refine eq_empty_of_forall_le hK h2 h1 (h := fun z => ‖z‖ ^ 2) (c := |ρ|) (by fun_prop)
      (ha.continuousOn.mono hKN) (fun x hx => hopen x hx.1)
      (fun z hz => frequently_norm_lt fun h => ?_) (fun x hx hxB => ?_) fun x hx => hx.2.2
    · rw [h, norm_zero] at hz
      norm_num at hz
      exact hz.not_ge (abs_nonneg ρ)
    · have h3 : x ∈ L := hKL (closure_minimal h2 hK.isClosed hx)
      have h4 : τ x ∈ A := closure_minimal (fun x hx => (hAτ x).resolve_left hx.2.1)
        (hA.preimage hτ) hx
      by_contra! h5
      have h6 : x ∈ A := by
        by_contra h6
        exact hxB ⟨hLN h3, h6, h5⟩
      have h7 := hfix' h3 h6 h4
      exact h5.not_ge (h7.trans_le (neg_le_abs ρ))
  have h1 {x : D} (hx : x ∈ N) (h : |ρ| < ‖a x‖ ^ 2) : x ∈ A := by
    by_contra h'
    exact (eq_empty_iff_forall_notMem.1 hBe x) ⟨hx, h', h⟩
  have h2 {x : D} (hx : x ∈ L) (h : |ρ| ≤ ‖a x‖ ^ 2) : x ∈ A := by
    have h3 : ∃ᶠ y in 𝓝 x, ‖a x‖ ^ 2 < ‖a y‖ ^ 2 :=
      (frequently_norm_lt (ha0 x (hLN hx))).filter_mono (hopen x (hLN hx))
    refine hA.closure_subset (mem_closure_iff_frequently.2 ?_)
    exact (h3.and_eventually (hN.eventually_mem (hLN hx))).mono fun y hy =>
      h1 hy.2 (h.trans_lt hy.1)
  refine ⟨fun x hx => ⟨fun h => ?_, h2 hx⟩, fun x hx h => ?_⟩
  · by_contra! h3
    have h4 : |ρ| < ‖a (τ x)‖ ^ 2 := by
      have h5 := hτn hx
      have h6 : 0 < ‖a x‖ ^ 2 := pow_pos (norm_pos_iff.2 (ha0 x (hLN hx))) 2
      by_contra! h7
      nlinarith [abs_nonneg ρ, sq_nonneg ‖a (τ x)‖]
    have h5 := hfix' hx h (h1 (hLN (hL x hx).1) h4)
    have h6 := hτn hx
    rw [hfix x h (h1 (hLN (hL x hx).1) h4)] at h4
    exact h3.not_gt h4
  · have h3 := hτn hx
    have h4 : 0 < ‖a x‖ ^ 2 := pow_pos (norm_pos_iff.2 (ha0 x (hLN hx))) 2
    rw [h] at h3 h4
    have h5 : ‖a (τ x)‖ ^ 2 = |ρ| := mul_right_cancel₀ h4.ne' (h3.trans (sq _))
    have h6 := hfix' hx (h2 hx h.ge) (h2 (hL x hx).1 h5.ge)
    linarith

end Half

end BareCurves
