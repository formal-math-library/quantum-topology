/-
Radial extension of maps of the boundary of a star-shaped set.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Star-shaped bodies given by gauges

A body `{g ≤ 1}` is described by a positively homogeneous continuous function `g` that is positive
away from the origin. A bijection of the level `{g = 1}` onto the unit sphere extends along rays to
a homeomorphism of the body onto the closed unit ball. We also record that a compact relation
which is single valued in both directions is the graph of a homeomorphism of its two projections.
-/

open Set Metric Function Topology

namespace DiscEmbedding

/-- A continuous bijection of a compact set onto a subset of a Hausdorff space is a
homeomorphism. -/
theorem exists_homeomorph_of_bijOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {s : Set X} {t : Set Y} {f : X → Y} (hs : IsCompact s) (hf : ContinuousOn f s)
    (hb : BijOn f s t) : ∃ h : s ≃ₜ t, ∀ x : s, (h x : Y) = f x := by
  have : CompactSpace s := isCompact_iff_compactSpace.1 hs
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := hb.equiv f)
    ((hf.mapsToRestrict hb.mapsTo)), fun x => rfl⟩

/-- A compact relation which is single valued in both directions is the graph of a continuous
bijection of its first projection onto its second. -/
theorem exists_bijOn_of_graph {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [Nonempty Y] {G : Set (X × Y)} (hG : IsCompact G) (h1 : InjOn Prod.fst G)
    (h2 : InjOn Prod.snd G) :
    ∃ f : X → Y, ContinuousOn f (Prod.fst '' G) ∧ BijOn f (Prod.fst '' G) (Prod.snd '' G) ∧
      ∀ p ∈ G, f p.1 = p.2 := by
  classical
  obtain ⟨h, hh⟩ := exists_homeomorph_of_bijOn hG continuous_fst.continuousOn h1.bijOn_image
  let f : X → Y := fun x =>
    if hx : x ∈ Prod.fst '' G then ((h.symm ⟨x, hx⟩ : G) : X × Y).2 else Classical.arbitrary Y
  have hf : ∀ p ∈ G, f p.1 = p.2 := fun p hp => by
    have hx : p.1 ∈ Prod.fst '' G := mem_image_of_mem _ hp
    have : h.symm ⟨p.1, hx⟩ = ⟨p, hp⟩ := by
      rw [h.symm_apply_eq]
      exact Subtype.ext (hh ⟨p, hp⟩).symm
    simp only [f, dif_pos hx, this]
  refine ⟨f, ?_, ⟨?_, ?_, ?_⟩, hf⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_snd.comp (continuous_subtype_val.comp h.symm.continuous)).congr fun x => ?_
    simp only [f, Set.domRestrict_apply, dif_pos x.2, comp_apply]
  · rintro _ ⟨p, hp, rfl⟩
    rw [hf p hp]
    exact mem_image_of_mem _ hp
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he
    rw [hf p hp, hf q hq] at he
    rw [h2 hp hq he]
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p.1, mem_image_of_mem _ hp, hf p hp⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous positively homogeneous function, positive away from the origin. -/
structure IsGauge (g : E → ℝ) : Prop where
  /-- It is continuous. -/
  continuous : Continuous g
  /-- It is positively homogeneous. -/
  smul : ∀ r : ℝ, 0 ≤ r → ∀ x, g (r • x) = r * g x
  /-- It is positive away from the origin. -/
  pos : ∀ x, x ≠ 0 → 0 < g x

namespace IsGauge

variable {g : E → ℝ}

theorem zero (hg : IsGauge g) : g 0 = 0 := by
  simpa using hg.smul 0 le_rfl 0

theorem nonneg (hg : IsGauge g) (x : E) : 0 ≤ g x := by
  rcases eq_or_ne x 0 with rfl | h
  · exact hg.zero.ge
  · exact (hg.pos x h).le

theorem eq_zero_iff (hg : IsGauge g) {x : E} : g x = 0 ↔ x = 0 :=
  ⟨fun h => by_contra fun hx => (hg.pos x hx).ne' h, fun h => h ▸ hg.zero⟩

theorem inv_smul_eq_one (hg : IsGauge g) {x : E} (hx : x ≠ 0) : g ((g x)⁻¹ • x) = 1 := by
  rw [hg.smul _ (inv_nonneg.2 (hg.nonneg x)), inv_mul_cancel₀ (hg.pos x hx).ne']

theorem isClosed_le (hg : IsGauge g) (r : ℝ) : IsClosed {x | g x ≤ r} :=
  _root_.isClosed_le hg.continuous continuous_const

theorem isCompact_le [FiniteDimensional ℝ E] (hg : IsGauge g) (r : ℝ) :
    IsCompact {x | g x ≤ r} := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨c, hc, hcg⟩ : ∃ c : ℝ, 0 < c ∧ ∀ u ∈ sphere (0 : E) 1, c ≤ g u := by
    rcases (sphere (0 : E) 1).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne
      hg.continuous.continuousOn
    exact ⟨g u, hg.pos u (ne_zero_of_mem_unit_sphere ⟨u, hu⟩), fun v hv => hmin hv⟩
  refine (isCompact_closedBall (0 : E) (|r| / c)).of_isClosed_subset (hg.isClosed_le r)
    fun x hx => ?_
  rw [mem_closedBall_zero_iff, le_div_iff₀ hc]
  rcases eq_or_ne x 0 with rfl | h
  · simp [abs_nonneg]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 h
  have hu : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have := hcg _ hu
  rw [hg.smul _ (inv_nonneg.2 hn.le), le_inv_mul_iff₀ hn] at this
  exact this.trans (hx.trans (le_abs_self r))

protected theorem norm : IsGauge fun x : E => ‖x‖ :=
  ⟨continuous_norm, fun r hr x => by rw [norm_smul, Real.norm_of_nonneg hr],
    fun _ hx => norm_pos_iff.2 hx⟩

protected theorem min {g' : E → ℝ} (hg : IsGauge g) (hg' : IsGauge g') :
    IsGauge fun x => min (g x) (g' x) :=
  ⟨hg.continuous.min hg'.continuous,
    fun r hr x => by rw [hg.smul r hr, hg'.smul r hr, mul_min_of_nonneg _ _ hr],
    fun x hx => lt_min (hg.pos x hx) (hg'.pos x hx)⟩

end IsGauge

/-- The radial extension of a map of the level `g = 1`. -/
noncomputable def cone (g : E → ℝ) (f : E → F) (x : E) : F := g x • f ((g x)⁻¹ • x)

theorem cone_of_eq_one (g : E → ℝ) (f : E → F) {x : E} (hx : g x = 1) : cone g f x = f x := by
  rw [cone, hx, one_smul, inv_one, one_smul]

variable {g : E → ℝ} {f : E → F}

theorem norm_cone (hg : IsGauge g) (hf : MapsTo f {x | g x = 1} (sphere 0 1)) (x : E) :
    ‖cone g f x‖ = g x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [cone, hg.zero]
  · rw [cone, norm_smul, Real.norm_of_nonneg (hg.nonneg x),
      mem_sphere_zero_iff_norm.1 (hf (hg.inv_smul_eq_one hx)), mul_one]

theorem continuous_cone (hg : IsGauge g) (hf : MapsTo f {x | g x = 1} (sphere 0 1))
    (hc : ContinuousOn f {x | g x = 1}) : Continuous (cone g f) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : cone g f 0 = 0 := by simp [cone, hg.zero]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_cone hg hf]
    simpa [hg.zero] using hg.continuous.tendsto 0
  · refine ContinuousOn.continuousAt (s := {y | y ≠ 0}) ?_ (isOpen_ne.mem_nhds hx)
    refine hg.continuous.continuousOn.smul (hc.comp ?_ fun y hy => hg.inv_smul_eq_one hy)
    exact (hg.continuous.continuousOn.inv₀ fun y hy => (hg.pos y hy).ne').smul continuousOn_id

/-- The radial extension of a bijection of the level `g = 1` onto the unit sphere is a bijection
of the body onto the unit ball. -/
theorem bijOn_cone (hg : IsGauge g) (hf : BijOn f {x | g x = 1} (sphere 0 1)) :
    BijOn (cone g f) {x | g x ≤ 1} (closedBall 0 1) := by
  refine ⟨fun x hx => mem_closedBall_zero_iff.2 ((norm_cone hg hf.mapsTo x).trans_le hx), ?_, ?_⟩
  · intro x _ y _ he
    have hxy : g x = g y := by rw [← norm_cone hg hf.mapsTo x, ← norm_cone hg hf.mapsTo y, he]
    rcases eq_or_ne x 0 with rfl | hx
    · exact (hg.eq_zero_iff.1 (hxy.symm.trans hg.zero)).symm
    have hy : y ≠ 0 := fun h => hx (hg.eq_zero_iff.1 (by rw [hxy, h, hg.zero]))
    rw [cone, cone, hxy] at he
    have := hf.injOn (hxy ▸ hg.inv_smul_eq_one hx) (hg.inv_smul_eq_one hy)
      (smul_right_injective F (hg.pos y hy).ne' he)
    exact smul_right_injective E (inv_ne_zero (hg.pos y hy).ne') this
  · intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact ⟨0, by simp [hg.zero], by simp [cone, hg.zero]⟩
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    obtain ⟨u, hu, hfu⟩ := hf.surjOn (show ‖z‖⁻¹ • z ∈ sphere (0 : F) 1 by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    have hgu : g (‖z‖ • u) = ‖z‖ := by rw [hg.smul _ hn.le, (hu : g u = 1), mul_one]
    refine ⟨‖z‖ • u, hgu.trans_le (mem_closedBall_zero_iff.1 hz), ?_⟩
    rw [cone, hgu, smul_smul, inv_mul_cancel₀ hn.ne', one_smul, hfu, smul_smul,
      mul_inv_cancel₀ hn.ne', one_smul]

/-- Rescaling the rays of a body to unit length. -/
theorem bijOn_normalize (hg : IsGauge g) :
    BijOn (fun x => ‖x‖⁻¹ • x) {x | g x = 1} (sphere 0 1) := by
  have hne : ∀ {x : E}, g x = 1 → 0 < ‖x‖ := fun {x} h => norm_pos_iff.2 fun h0 => by
    simp [h0, hg.zero] at h
  refine ⟨fun x hx => ?_, fun x hx y hy he => ?_, fun z hz => ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne hx).ne']
  · simp only at he
    have h := congrArg g he
    rw [hg.smul _ (inv_nonneg.2 (norm_nonneg _)), hg.smul _ (inv_nonneg.2 (norm_nonneg _)),
      (hx : g x = 1), (hy : g y = 1), mul_one, mul_one] at h
    rw [h] at he
    exact smul_right_injective E (inv_ne_zero (hne hy).ne') he
  · have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hz0 : z ≠ 0 := fun h => by simp [h] at hn
    refine ⟨(g z)⁻¹ • z, hg.inv_smul_eq_one hz0, ?_⟩
    simp only [norm_smul, hn, mul_one, Real.norm_of_nonneg (inv_nonneg.2 (hg.nonneg z)),
      inv_inv, smul_smul, mul_inv_cancel₀ (hg.pos z hz0).ne', one_smul]

end DiscEmbedding
