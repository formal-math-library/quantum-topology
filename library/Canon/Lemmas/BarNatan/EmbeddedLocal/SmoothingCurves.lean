/-
The arcs and the loops of a smoothing as smooth curves.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CurveFunction
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.LevelOrbits
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscArcs
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Loop

/-!
# The arcs and the loops of a smoothing

A smoothing is locally an orbit of a flow of the plane.  So its components that meet the circle are
smooth arcs across the disc, and its other components are smooth closed curves.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_isLocallyOrbit_of_isSmoothing`: the flow.
* `RefinedNotions.EmbeddedLocal.exists_isSmoothDiscArc`: the arcs.
* `RefinedNotions.EmbeddedLocal.exists_isLoop`: the loops.
-/

open Set Metric Function Filter Topology BarNatan.CylinderCobordism Canon.PlaneCurves
  FurtherNotions.PlanarIsotopy
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {B S : Set ℂ}

/-- A smoothing is locally an orbit of a flow of the plane. -/
theorem exists_isLocallyOrbit_of_isSmoothing (hS : IsSmoothing B S) :
    ∃ (ϕ : Flow ℝ ℂ) (W : ℂ → ℂ), ϕ.IsLocallyOrbit S B ∧ (∀ z, ContDiff ℝ ∞ fun t => ϕ t z) ∧
      (∀ z t, HasDerivAt (fun t => ϕ t z) (W (ϕ t z)) t) ∧ (∀ z ∈ S, ∀ t, W (ϕ t z) ≠ 0) ∧
        ∀ p ∈ B, inner ℝ p (W p) ≠ 0 := by
  obtain ⟨g, hg, hgS, hgv⟩ := ComparisonTheorems.WehrliEmbedded.exists_function hS
  obtain ⟨-, hc, hsub, -, hB⟩ := hS
  have hBS : B ⊆ S := hB ▸ inter_subset_left
  have hB1 : ∀ p ∈ B, ‖p‖ = 1 := fun p hp => mem_sphere_zero_iff_norm.1 (hB.symm.subset hp).2
  have hg0 : ∀ p ∈ S, g p = 0 := fun p hp => (hgS p (mem_closedBall_zero_iff.1 (hsub hp))).1 hp
  have hreg : ∀ p ∈ S, fderiv ℝ g p ≠ 0 := fun p hp h => by
    obtain ⟨v, -, hv⟩ := hgv p hp
    exact hv (by rw [h]; rfl)
  have hcross : ∀ p ∈ B, inner ℝ p (turnedGradient g p) ≠ 0 := fun p hp h => by
    obtain ⟨v, hv, hne⟩ := hgv p (hBS hp)
    -- both vectors are tangent to the circle
    have h1 := turnedGradient_ne_zero (hreg p (hBS hp))
    have h2 : ∀ w : ℂ, p.re * w.re + p.im * w.im = 0 →
        w = (p.re * w.im - p.im * w.re) • (p * Complex.I) := fun w hw => by
      have h3 : p.re * p.re + p.im * p.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hB1 p hp, one_pow]
      apply Complex.ext
      · simp
        linear_combination (-w.re) * h3 + p.re * hw
      · simp
        linear_combination (-w.im) * h3 + p.im * hw
    have h3 := h2 _ (show p.re * (turnedGradient g p).re + p.im * (turnedGradient g p).im = 0 by
      rw [Complex.inner] at h
      simpa [mul_comm] using h)
    have h4 := fderiv_turnedGradient g p
    rw [h3, map_smul, smul_eq_mul] at h4
    rcases mul_eq_zero.1 h4 with h5 | h5
    · rw [h5, zero_smul] at h3
      exact h1 h3
    · rw [h2 v (hv (hB1 p hp)), map_smul, h5, smul_zero] at hne
      exact hne rfl
  have hint : ∀ p ∈ S \ B, ∀ᶠ q in 𝓝 p, q ∈ S ↔ g q = g p := fun p hp => by
    have h1 : ‖p‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hsub hp.1)) fun h =>
      hp.2 (hB ▸ ⟨hp.1, mem_sphere_zero_iff_norm.2 h⟩)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1)] with q hq
    rw [hg0 p hp.1, hgS q (mem_ball_zero_iff.1 hq).le]
  have hedge : ∀ p ∈ B, ∃ f : ℂ → ℝ, DifferentiableAt ℝ f p ∧ f p = 0 ∧
      fderiv ℝ f p (turnedGradient g p) ≠ 0 ∧ ∀ᶠ q in 𝓝 p, q ∈ S ↔ g q = g p ∧ 0 ≤ f q :=
    fun p hp => by
    have h1 : HasFDerivAt (fun q : ℂ => 1 - ‖q‖ ^ 2) (-(2 • innerSL ℝ p)) p := by
      simpa using ((hasFDerivAt_id p).norm_sq).const_sub 1
    refine ⟨fun q => 1 - ‖q‖ ^ 2, h1.differentiableAt, by simp [hB1 p hp], ?_,
      .of_forall fun q => ?_⟩
    · rw [h1.fderiv, neg_apply, smul_apply, innerSL_apply_apply]
      exact neg_ne_zero.2 (smul_ne_zero two_ne_zero (hcross p hp))
    · rw [hg0 p (hBS hp), sub_nonneg, sq_le_one_iff₀ (norm_nonneg q)]
      exact ⟨fun h => ⟨hg0 q h, mem_closedBall_zero_iff.1 (hsub h)⟩, fun h => (hgS q h.2).2 h.1⟩
  obtain ⟨ϕ, W, h1, h2, h3, h4, h5⟩ := exists_isLocallyOrbit hg hc hBS hreg hint hedge
  exact ⟨ϕ, W, h1, h2, h3, h4, fun p hp => h5 p (hBS hp) ▸ hcross p hp⟩

/-- **The arcs of a smoothing**: the component of an end point is a smooth arc across the disc. -/
theorem exists_isSmoothDiscArc (hS : IsSmoothing B S) {p : ℂ} (hp : p ∈ B) :
    ∃ u : ℝ → ℂ, IsSmoothDiscArc u ∧ u 0 = p ∧ u '' Icc 0 1 = connectedComponentIn S p := by
  obtain ⟨ϕ, W, h1, h2, h3, h4, h5⟩ := exists_isLocallyOrbit_of_isSmoothing hS
  obtain ⟨-, -, hsub, -, hB⟩ := hS
  have hpS := h1.subset hp
  have hB1 : ∀ p ∈ B, ‖p‖ = 1 := fun p hp => mem_sphere_zero_iff_norm.1 (hB.symm.subset hp).2
  -- orbits between two end points are arcs
  have key : ∀ q ∈ S, ∀ a : ℝ, a ≠ 0 → InjOn (fun t => ϕ (a * t) q) (Icc 0 1) →
      (fun t => ϕ (a * t) q) '' Icc 0 1 ⊆ S →
      (∀ t ∈ Icc (0 : ℝ) 1, ϕ (a * t) q ∈ B ↔ t = 0 ∨ t = 1) →
      IsSmoothDiscArc fun t => ϕ (a * t) q := fun q hq a ha hi hsubS hE => by
    have hs : ContDiff ℝ ∞ fun t => ϕ (a * t) q := (h2 q).comp (contDiff_const.mul contDiff_id)
    have hd : ∀ t, HasDerivAt (fun t => ϕ (a * t) q) (a • W (ϕ (a * t) q)) t := fun t => by
      refine ((h3 q (a * t)).scomp t ((hasDerivAt_id t).const_mul a)).congr_deriv ?_
      rw [mul_one]
    have hends : ∀ t : ℝ, t = 0 ∨ t = 1 → ϕ (a * t) q ∈ B := fun t ht => (hE t (by
      rcases ht with rfl | rfl
      exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩])).2 ht
    refine { continuousOn := hs.continuous.continuousOn, injOn := hi,
             norm_zero := hB1 _ (hends 0 (Or.inl rfl)), norm_one := hB1 _ (hends 1 (Or.inr rfl)),
             mapsTo := fun t ht => ?_, smooth := ⟨univ, isOpen_univ, subset_univ _, hs.contDiffOn⟩,
             deriv_ne := fun t _ => ?_, transverse := fun t ht => ?_ }
    · have ht' := Ioo_subset_Icc_self ht
      have hS' := hsubS ⟨t, ht', rfl⟩
      refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hsub hS')) fun h => ?_)
      rcases (hE t ht').1 (hB ▸ ⟨hS', mem_sphere_zero_iff_norm.2 h⟩) with h' | h'
      exacts [ht.1.ne' h', ht.2.ne h']
    · rw [(hd t).deriv]
      exact smul_ne_zero ha (h4 q hq _)
    · have h6 := (hd t).norm_sq
      simp only [Complex.normSq_eq_norm_sq]
      rw [h6.deriv, inner_smul_right]
      exact mul_ne_zero two_ne_zero (mul_ne_zero ha (h5 _ (hends t ht)))
  obtain ⟨q, hq, a, ha, hi, him, hE⟩ := exists_arc h1 ⟨p, hpS, rfl⟩
    ⟨p, mem_connectedComponentIn hpS, hp⟩
  have hsubS : (fun t => ϕ (a * t) q) '' Icc 0 1 ⊆ S := him ▸ connectedComponentIn_subset S p
  obtain ⟨t, ht, rfl⟩ := him.symm.subset (mem_connectedComponentIn hpS)
  rcases (hE t ht).1 hp with rfl | rfl
  · exact ⟨_, key q hq a ha.ne' hi hsubS hE, rfl, him⟩
  · have e : (fun t => ϕ (-a * t) (ϕ (a * 1) q)) = fun t => ϕ (a * (1 - t)) q := funext fun t => by
      rw [← ϕ.map_add]
      congr 1
      ring
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have him' : (fun t => ϕ (a * (1 - t)) q) '' Icc 0 1 = (fun t => ϕ (a * t) q) '' Icc 0 1 := by
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨1 - t, hm t ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨1 - t, hm t ht, by simp only [sub_sub_cancel]⟩
    refine ⟨fun t => ϕ (-a * t) (ϕ (a * 1) q),
      key _ hpS _ (neg_ne_zero.2 ha.ne') ?_ ?_ fun t ht => ?_,
      by simp [ϕ.map_zero_apply], by rw [e, him', him]⟩
    · rw [e]
      exact fun s hs t ht h => by linarith [hi (hm s hs) (hm t ht) h]
    · rwa [e, him']
    · rw [congrFun e t, hE _ (hm t ht), or_comm]
      refine or_congr ⟨fun h => by linarith, fun h => by linarith⟩
        ⟨fun h => by linarith, fun h => by linarith⟩

/-- **The loops of a smoothing**: a component that does not meet the circle is a smooth closed
curve. -/
theorem exists_isLoop (hS : IsSmoothing B S) {K : Set ℂ} (hK : K ∈ connectedComponentIn S '' S)
    (hd : Disjoint K (sphere 0 1)) : ∃ c : ℝ → ℂ, IsLoop c ∧ range c = K := by
  obtain ⟨ϕ, W, h1, h2, h3, h4, -⟩ := exists_isLocallyOrbit_of_isSmoothing hS
  obtain ⟨-, -, -, -, hB⟩ := hS
  obtain ⟨q, hq, a, ha, hi, him, hper⟩ := exists_loop h1 hK
    (hd.mono_right (hB ▸ inter_subset_right))
  refine ⟨fun t => ϕ (a * t) q, ⟨(h2 q).comp (contDiff_const.mul contDiff_id), hper,
    fun s t h => ?_, fun t => ?_⟩, ?_⟩
  · have hf : ∀ x, ϕ (a * Int.fract x) q = ϕ (a * x) q := fun x => by
      have := hper.sub_int_mul_eq (x := x) ⌊x⌋
      rwa [mul_one] at this
    rw [← hf s, ← hf t] at h
    have h5 := hi ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ h
    refine ⟨⌊t⌋ - ⌊s⌋, ?_⟩
    rw [Int.fract, Int.fract] at h5
    push_cast
    linarith
  · have h5 : HasDerivAt (fun t => ϕ (a * t) q) ((a * 1) • W (ϕ (a * t) q)) t :=
      (h3 q (a * t)).scomp t ((hasDerivAt_id t).const_mul a)
    rw [h5.deriv]
    exact smul_ne_zero (by rw [mul_one]; exact ha.ne') (h4 q hq _)
  · rw [← him]
    refine (image_subset_range _ _).antisymm' ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs, h⟩ := hper.exists_mem_Ico₀ one_pos t
    exact ⟨s, Ico_subset_Icc_self hs, h.symm⟩

end RefinedNotions.EmbeddedLocal
