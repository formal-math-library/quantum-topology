/-
The jumps of a split function along graphs in disjoint bands, and their removal.
-/
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.FloerAnalysis.ISO.AnnulusCombination
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Jumps along graphs in bands

Let finitely many bands, with coordinates `(θ, y)`, `|y| < 1`, lie on a surface with disjoint
images, and let a function be split along a set `A`, along the cores of the bands and along the
graphs of finitely many families of periodic functions.  Along each graph it then has one jump
`c`, and subtracting `c` times the chain between the core and the graph leaves a function that
is split along `A` and the cores alone.  So a multi-periodic domain of `α`, `β` and small
translates of `β` is a periodic domain of `(α, β)` plus a combination of chains in the bands.

## Main results

* `FloerAnalysis.IsBandSystem`: band coordinates with disjoint images.
* `FloerAnalysis.exists_isSplit_sub_bandWeight`: removal of the jumps along the graphs.
-/

open Set Topology Filter Function

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {ι κ : Type*}

/-- The strip of the band coordinates. -/
def bandStrip : Set (ℝ × ℝ) :=
  univ ×ˢ Ioo (-1) 1

/-- The maps `G i` are band coordinates with disjoint images: continuous, periodic in `θ`, open
on the strip and injective there up to the period and across the bands. -/
structure IsBandSystem (G : ι → ℝ × ℝ → S) : Prop where
  /-- Band maps are continuous. -/
  continuous : ∀ i, Continuous (G i)
  /-- Band maps are periodic in the angle. -/
  periodic : ∀ i y, Periodic (fun θ => G i (θ, y)) (2 * Real.pi)
  /-- Band maps are open on the strip. -/
  isOpen_image : ∀ i (O : Set (ℝ × ℝ)), IsOpen O → O ⊆ bandStrip → IsOpen (G i '' O)
  /-- Two points of the strips have one image only if they differ by periods. -/
  eq_of_apply_eq : ∀ i j (p q : ℝ × ℝ), p ∈ bandStrip → q ∈ bandStrip → G i p = G j q →
    i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi)

/-- The union over the bands of the graphs of the functions `f i`. -/
def bandGraph (G : ι → ℝ × ℝ → S) (f : ι → ℝ → ℝ) : Set S :=
  ⋃ i, range fun θ => G i (θ, f i θ)

open Classical in
/-- The multiplicity of the chain between the core and the graph of `f` in the band `i`, zero
outside the band. -/
noncomputable def bandWeight (G : ι → ℝ × ℝ → S) (i : ι) (f : ℝ → ℝ) (x : S) : ℤ :=
  if h : ∃ p ∈ bandStrip, G i p = x then graphWeight (f h.choose.1) h.choose.2 else 0

open Classical in
/-- One below the core in the band `i`, zero elsewhere. -/
noncomputable def belowCore (G : ι → ℝ × ℝ → S) (i : ι) (x : S) : ℤ :=
  if ∃ p ∈ bandStrip, p.2 < 0 ∧ G i p = x then 1 else 0

variable {G : ι → ℝ × ℝ → S} (hG : IsBandSystem G)
include hG

/-- A periodic function takes one value at two angles with one image. -/
theorem IsBandSystem.apply_eq_of_apply_eq {i : ι} {f : ℝ → ℝ} (hf : Periodic f (2 * Real.pi))
    {p q : ℝ × ℝ} (hp : p ∈ bandStrip) (hq : q ∈ bandStrip) (h : G i p = G i q) :
    f p.1 = f q.1 ∧ p.2 = q.2 := by
  obtain ⟨-, h2, k, hk⟩ := hG.eq_of_apply_eq i i p q hp hq h
  refine ⟨?_, h2⟩
  rw [show p.1 = q.1 + k * (2 * Real.pi) by linarith]
  exact hf.int_mul k q.1

/-- A point of the strip lies on the graphs only at the height of its own graph. -/
theorem IsBandSystem.mem_bandGraph_iff {i : ι} {f : ι → ℝ → ℝ}
    (hf : ∀ j, Periodic (f j) (2 * Real.pi)) (hbd : ∀ j θ, f j θ ∈ Ioo (-1 : ℝ) 1)
    {p : ℝ × ℝ} (hp : p ∈ bandStrip) : G i p ∈ bandGraph G f ↔ p.2 = f i p.1 := by
  simp only [bandGraph, mem_iUnion, mem_range]
  refine ⟨?_, fun h => ⟨i, p.1, by rw [← h]⟩⟩
  rintro ⟨j, θ, h⟩
  obtain ⟨rfl, -, -⟩ := hG.eq_of_apply_eq i j p (θ, f j θ) hp ⟨mem_univ _, hbd j θ⟩ h.symm
  obtain ⟨h1, h2⟩ := hG.apply_eq_of_apply_eq (hf i) hp (q := (θ, f i θ))
    ⟨mem_univ _, hbd i θ⟩ h.symm
  exact h2.trans h1.symm

/-- The chain in the band `i` at a point of that band. -/
theorem IsBandSystem.bandWeight_apply {i : ι} {f : ℝ → ℝ} (hf : Periodic f (2 * Real.pi))
    {p : ℝ × ℝ} (hp : p ∈ bandStrip) :
    bandWeight G i f (G i p) = graphWeight (f p.1) p.2 := by
  have h : ∃ q ∈ bandStrip, G i q = G i p := ⟨p, hp, rfl⟩
  obtain ⟨h1, h2⟩ := hG.apply_eq_of_apply_eq hf h.choose_spec.1 hp h.choose_spec.2
  rw [bandWeight, dif_pos h, h1, h2]

/-- The chain in the band `i` vanishes on the other bands. -/
theorem IsBandSystem.bandWeight_apply_of_ne {i j : ι} (hij : j ≠ i) {f : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ bandStrip) : bandWeight G j f (G i p) = 0 := by
  rw [bandWeight, dif_neg]
  rintro ⟨q, hq, h⟩
  exact hij (hG.eq_of_apply_eq j i q p hq hp h).1

/-- The lower half of the band `i` at a point of that band. -/
theorem IsBandSystem.belowCore_apply {i : ι} {p : ℝ × ℝ} (hp : p ∈ bandStrip) :
    belowCore G i (G i p) = if p.2 < 0 then 1 else 0 := by
  rw [belowCore]
  by_cases h : p.2 < 0
  · rw [if_pos h, if_pos ⟨p, hp, h, rfl⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨q, hq, h0, h'⟩
    exact h ((hG.eq_of_apply_eq i i q p hq hp h').2.1 ▸ h0)

/-- The lower half is locally constant off the cores, in the band. -/
theorem IsBandSystem.continuousOn_belowCore (i : ι) {O : Set (ℝ × ℝ)} (hO : O ⊆ bandStrip) :
    ContinuousOn (belowCore G i) (G i '' O \ bandGraph G fun _ _ => 0) := by
  rintro x ⟨⟨p, hp, rfl⟩, hne⟩
  have hp0 : p.2 ≠ 0 := fun h => hne ((hG.mem_bandGraph_iff (fun _ _ => rfl)
    (fun _ _ => by norm_num) (hO hp)).2 h)
  rcases hp0.lt_or_gt with h | h
  · refine (continuousWithinAt_const (b := (1 : ℤ))).congr_of_eventuallyEq ?_
      (by simp [hG.belowCore_apply (hO hp), h])
    have hopen := hG.isOpen_image i (univ ×ˢ Ioo (-1 : ℝ) 0) (isOpen_univ.prod isOpen_Ioo)
      (prod_mono_right fun y hy => ⟨hy.1, hy.2.trans one_pos⟩)
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hopen.mem_nhds ⟨p, ⟨mem_univ _, (hO hp).2.1, h⟩, rfl⟩)] with x ⟨q, hq, hqx⟩
    rw [← hqx, hG.belowCore_apply ⟨mem_univ _, hq.2.1, hq.2.2.trans one_pos⟩, if_pos hq.2.2]
  · refine (continuousWithinAt_const (b := (0 : ℤ))).congr_of_eventuallyEq ?_
      (by simp [hG.belowCore_apply (hO hp), h.not_gt])
    have hopen := hG.isOpen_image i (univ ×ˢ Ioo (0 : ℝ) 1) (isOpen_univ.prod isOpen_Ioo)
      (prod_mono_right fun y hy => ⟨neg_one_lt_zero.trans hy.1, hy.2⟩)
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hopen.mem_nhds ⟨p, ⟨mem_univ _, h, (hO hp).2.2⟩, rfl⟩)] with x ⟨q, hq, hqx⟩
    rw [← hqx, hG.belowCore_apply ⟨mem_univ _, neg_one_lt_zero.trans hq.2.1, hq.2.2⟩,
      if_neg hq.2.1.not_gt]

variable {A : Set S} {φ : S → ℤ} {f : ι → κ → ℝ → ℝ}
  (hf : ∀ i j, Continuous (f i j)) (hper : ∀ i j, Periodic (f i j) (2 * Real.pi))
  (hbd : ∀ i j θ, f i j θ ∈ Ioo (-1 : ℝ) 1)

/-- Near a point of a graph a local summand that is continuous off the graph takes one value
below it and one above. -/
theorem IsBandSystem.exists_box {U : Set S} {g : S → ℤ} {j : κ}
    (hper : ∀ i, Periodic (f i j) (2 * Real.pi)) (hbd : ∀ i θ, f i j θ ∈ Ioo (-1 : ℝ) 1)
    {i : ι} (hf : Continuous (f i j))
    (hg : ContinuousOn g (U \ bandGraph G fun l => f l j)) (θ₀ : ℝ) (hU : IsOpen U)
    (hpU : G i (θ₀, f i j θ₀) ∈ U) :
    ∃ (a c : ℤ) (O : Set (ℝ × ℝ)), IsOpen O ∧ (θ₀, f i j θ₀) ∈ O ∧ O ⊆ bandStrip ∧
      (∀ p ∈ O, G i p ∈ U) ∧ ∀ p ∈ O, p.2 ≠ f i j p.1 →
        g (G i p) = a + c * (if p.2 < f i j p.1 then 1 else 0) := by
  set y₀ := f i j θ₀ with hy₀
  have hn : bandStrip ∩ G i ⁻¹' U ∈ 𝓝 (θ₀, y₀) :=
    inter_mem ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hbd i θ₀⟩)
      ((hG.continuous i).continuousAt.preimage_mem_nhds (hU.mem_nhds hpU))
  obtain ⟨ε, hε, hεn⟩ := Metric.mem_nhds_iff.1 hn
  have hfn : ∀ᶠ θ in 𝓝 θ₀, dist (f i j θ) y₀ < ε / 2 :=
    hf.continuousAt.eventually_mem (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨δ, hδ, hδn⟩ := Metric.eventually_nhds_iff.1 hfn
  set δ' := min δ (ε / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (half_pos hε)
  set I := Ioo (θ₀ - δ') (θ₀ + δ') with hI
  have hbox : ∀ θ ∈ I, ∀ y : ℝ, |y - y₀| < ε → (θ, y) ∈ bandStrip ∩ G i ⁻¹' U := by
    intro θ hθ y hy
    refine hεn ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨abs_sub_lt_iff.2 ⟨by linarith [hθ.2, min_le_right δ (ε / 2)],
      by linarith [hθ.1, min_le_right δ (ε / 2)]⟩, hy⟩
  have hfI : ∀ θ ∈ I, |f i j θ - y₀| < ε / 2 := fun θ hθ => by
    rw [← Real.dist_eq]
    refine hδn ?_
    rw [Real.dist_eq]
    exact abs_sub_lt_iff.2 ⟨by linarith [hθ.2, min_le_left δ (ε / 2)],
      by linarith [hθ.1, min_le_left δ (ε / 2)]⟩
  set O := I ×ˢ Ioo (y₀ - ε) (y₀ + ε) with hOdef
  have hO : ∀ p ∈ O, p ∈ bandStrip ∧ G i p ∈ U := fun p hp =>
    hbox p.1 hp.1 p.2 (abs_sub_lt_iff.2 ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩)
  -- the two halves of the box are connected
  have hhalf : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∃ b : ℤ, ∀ p ∈ O, 0 < σ * (p.2 - f i j p.1) →
      g (G i p) = b := by
    intro σ hσ
    set Φ : ℝ × ℝ → ℝ × ℝ := fun q =>
      (q.1, f i j q.1 + q.2 * (σ * ε + y₀ - f i j q.1)) with hΦ
    have hpre : IsPreconnected (Φ '' (I ×ˢ Ioo (0 : ℝ) 1)) :=
      (isPreconnected_Ioo.prod isPreconnected_Ioo).image Φ (by fun_prop)
    have hsub : ∀ q ∈ I ×ˢ Ioo (0 : ℝ) 1, Φ q ∈ O ∧ (Φ q).2 ≠ f i j (Φ q).1 := by
      rintro ⟨θ, t⟩ ⟨hθ, ht⟩
      obtain ⟨ht0, ht1⟩ := ht
      obtain ⟨h1, h2⟩ := abs_sub_lt_iff.1 (hfI θ hθ)
      refine ⟨⟨hθ, ?_, ?_⟩, fun h => ?_⟩
      · rcases hσ with rfl | rfl <;> simp only [hΦ] <;> nlinarith
      · rcases hσ with rfl | rfl <;> simp only [hΦ] <;> nlinarith
      · have h' : t * (σ * ε + y₀ - f i j θ) = 0 := by simpa [hΦ] using h
        rcases mul_eq_zero.1 h' with h'' | h''
        · exact ht0.ne' h''
        · rcases hσ with rfl | rfl <;> linarith
    have hcov : ∀ p ∈ O, 0 < σ * (p.2 - f i j p.1) → p ∈ Φ '' (I ×ˢ Ioo (0 : ℝ) 1) := by
      rintro ⟨θ, y⟩ ⟨hθ, hy⟩ hpos
      obtain ⟨h1, h2⟩ := abs_sub_lt_iff.1 (hfI θ hθ)
      have hne : σ * ε + y₀ - f i j θ ≠ 0 := by rcases hσ with rfl | rfl <;> intro h <;> linarith
      refine ⟨(θ, (y - f i j θ) / (σ * ε + y₀ - f i j θ)), ⟨hθ, ?_, ?_⟩, ?_⟩
      · rcases hσ with rfl | rfl
        · exact div_pos (by simpa using hpos) (by linarith)
        · exact div_pos_of_neg_of_neg (by simpa using hpos) (by linarith)
      · rcases hσ with rfl | rfl
        · rw [div_lt_one (by linarith)]; linarith [hy.2]
        · rw [div_lt_one_of_neg (by linarith)]; linarith [hy.1]
      · simp only [hΦ, Prod.mk.injEq, true_and]
        field_simp
        ring
    have himg : ContinuousOn g (G i '' (Φ '' (I ×ˢ Ioo (0 : ℝ) 1))) := by
      refine hg.mono ?_
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨h1, h2⟩ := hsub q hq
      exact ⟨(hO _ h1).2, fun h => h2 ((hG.mem_bandGraph_iff hper hbd (hO _ h1).1).1 h)⟩
    by_cases hne : ∃ p ∈ O, 0 < σ * (p.2 - f i j p.1)
    · obtain ⟨p, hp, hppos⟩ := hne
      refine ⟨g (G i p), fun q hq hqpos => eq_of_continuousOn_of_isPreconnected himg
        (hpre.image _ (hG.continuous i).continuousOn) subset_rfl
        (mem_image_of_mem _ (hcov q hq hqpos)) (mem_image_of_mem _ (hcov p hp hppos))⟩
    · exact ⟨0, fun p hp hpos => absurd ⟨p, hp, hpos⟩ hne⟩
  obtain ⟨a, ha⟩ := hhalf 1 (Or.inl rfl)
  obtain ⟨b, hb⟩ := hhalf (-1) (Or.inr rfl)
  refine ⟨a, b - a, O, isOpen_Ioo.prod isOpen_Ioo,
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
    fun p hp => (hO p hp).1, fun p hp => (hO p hp).2, fun p hp hne => ?_⟩
  rcases hne.lt_or_gt with h | h
  · rw [if_pos h, hb p hp (by linarith)]; ring
  · rw [if_neg h.not_gt, ha p hp (by linarith)]; ring

variable [Fintype κ]

/-- The function is split along `A`, along the cores and along the graphs. -/
def IsGraphSplit (G : ι → ℝ × ℝ → S) (A : Set S) (f : ι → κ → ℝ → ℝ) (φ : S → ℤ) : Prop :=
  ∀ p, ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ (gA g₀ : S → ℤ) (g : κ → S → ℤ),
    ContinuousOn gA (U \ A) ∧ ContinuousOn g₀ (U \ bandGraph G fun _ _ => 0) ∧
      (∀ j, ContinuousOn (g j) (U \ bandGraph G fun i => f i j)) ∧
      ∀ x ∈ U, x ∉ A → x ∉ (bandGraph G fun _ _ => 0) → (∀ j, x ∉ bandGraph G fun i => f i j) →
        φ x = gA x + g₀ x + ∑ j, g j x

/-- The function drops by `c` from just below the graph `j` in the band `i` to just above it, at
the angle `θ`. -/
def HasBandJump (G : ι → ℝ × ℝ → S) (f : ι → κ → ℝ → ℝ) (φ : S → ℤ) (i : ι) (j : κ) (θ : ℝ)
    (c : ℤ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), φ (G i (θ, f i j θ - ε)) - φ (G i (θ, f i j θ + ε)) = c

/-- The angles at which the graph `j` of the band `i` is clear of `A`, the core and the other
graphs. -/
def clearAngles (G : ι → ℝ × ℝ → S) (A : Set S) (f : ι → κ → ℝ → ℝ) (i : ι) (j : κ) : Set ℝ :=
  {θ | G i (θ, f i j θ) ∉ A ∧ f i j θ ≠ 0 ∧ ∀ l, l ≠ j → f i l θ ≠ f i j θ}

variable (hA : IsClosed A)
include hf hper hbd hA

omit hf in
/-- A local decomposition near a point of a graph fixes the jump at the clear angles nearby. -/
theorem IsBandSystem.hasJump_of_box {U : Set S} {gA g₀ : S → ℤ} {g : κ → S → ℤ} {i : ι} {j : κ}
    (hgA : ContinuousOn gA (U \ A)) (hg₀ : ContinuousOn g₀ (U \ bandGraph G fun _ _ => 0))
    (hg : ∀ l, ContinuousOn (g l) (U \ bandGraph G fun i => f i l))
    (hsum : ∀ x ∈ U, x ∉ A → x ∉ (bandGraph G fun _ _ => 0) →
      (∀ l, x ∉ bandGraph G fun i => f i l) → φ x = gA x + g₀ x + ∑ l, g l x)
    {a c : ℤ} {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOs : O ⊆ bandStrip)
    (hOU : ∀ p ∈ O, G i p ∈ U)
    (hgj : ∀ p ∈ O, p.2 ≠ f i j p.1 →
      g j (G i p) = a + c * (if p.2 < f i j p.1 then 1 else 0))
    {θ : ℝ} (hθO : (θ, f i j θ) ∈ O) (hθ : θ ∈ clearAngles G A f i j) :
    HasBandJump G f φ i j θ c := by
  classical
  obtain ⟨hθA, hθ0, hθl⟩ := hθ
  set y := f i j θ with hy
  set x : ℝ → S := fun z => G i (θ, z) with hx
  have hxc : Continuous x := (hG.continuous i).comp (continuous_const.prodMk continuous_id)
  have hz : ∀ᶠ z in 𝓝 y, (θ, z) ∈ O :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hO.mem_nhds hθO)
  have hzA : ∀ᶠ z in 𝓝 y, x z ∉ A :=
    hxc.continuousAt.preimage_mem_nhds (hA.isOpen_compl.mem_nhds hθA)
  -- summands other than the `j`-th do not change near the point
  have key : ∀ (k : S → ℤ) (B : Set S), ContinuousOn k (U \ B) → x y ∉ B →
      (∀ᶠ z in 𝓝 y, x z ∉ B) → ∀ᶠ z in 𝓝 y, k (x z) = k (x y) := by
    intro k B hk hyB hev
    have h1 : Tendsto x (𝓝 y) (𝓝[U \ B] x y) :=
      tendsto_nhdsWithin_iff.2 ⟨hxc.continuousAt, by
        filter_upwards [hz, hev] with z hz hz' using ⟨hOU _ hz, hz'⟩⟩
    have h2 := (hk _ ⟨hOU _ hθO, hyB⟩).tendsto.comp h1
    rw [nhds_discrete ℤ, tendsto_pure] at h2
    exact h2
  have hgraph : ∀ (F : ι → ℝ → ℝ), (∀ i, Periodic (F i) (2 * Real.pi)) →
      (∀ i t, F i t ∈ Ioo (-1 : ℝ) 1) → F i θ ≠ y →
      x y ∉ bandGraph G F ∧ ∀ᶠ z in 𝓝 y, x z ∉ bandGraph G F := by
    intro F hF hFb hne
    refine ⟨fun h => hne ((hG.mem_bandGraph_iff hF hFb (hOs hθO)).1 h).symm, ?_⟩
    filter_upwards [hz, isOpen_ne.mem_nhds hne.symm] with z hz hz' h
    exact hz' ((hG.mem_bandGraph_iff hF hFb (hOs hz)).1 h)
  obtain ⟨h0y, h0ev⟩ := hgraph (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => by norm_num) hθ0.symm
  have hall : ∀ᶠ z in 𝓝 y, z ≠ y → φ (x z) =
      gA (x y) + g₀ (x y) + (∑ l ∈ Finset.univ.erase j, g l (x y)) +
        (a + c * (if z < y then 1 else 0)) := by
    have e : ∀ᶠ z in 𝓝 y, ∀ l, l ≠ j →
        x z ∉ bandGraph G (fun i => f i l) ∧ g l (x z) = g l (x y) := by
      refine eventually_all.2 fun l => ?_
      by_cases hl : l = j
      · exact Eventually.of_forall fun z h => absurd hl h
      obtain ⟨h1, h2⟩ := hgraph (fun i => f i l) (fun i => hper i l) (fun i => hbd i l)
        (hθl l hl)
      filter_upwards [h2, key _ _ (hg l) h1 h2] with z h3 h4 _ using ⟨h3, h4⟩
    filter_upwards [hz, hzA, h0ev, e, key _ _ hgA hθA hzA, key _ _ hg₀ h0y h0ev]
      with z hz hzA hz0 hzl eA e0 hne
    have hzj : x z ∉ bandGraph G fun i => f i j := fun h =>
      hne ((hG.mem_bandGraph_iff (fun i => hper i j) (fun i => hbd i j) (hOs hz)).1 h)
    have hzall : ∀ l, x z ∉ bandGraph G fun i => f i l := fun l => by
      by_cases hl : l = j
      · exact hl ▸ hzj
      · exact (hzl l hl).1
    rw [hsum _ (hOU _ hz) hzA hz0 hzall, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      hgj _ hz hne, eA, e0,
      Finset.sum_congr rfl fun l hl => (hzl l (Finset.mem_erase.1 hl).1).2]
    ring
  have hlim : ∀ σ : ℝ, Tendsto (fun ε : ℝ => y + σ * ε) (𝓝[>] 0) (𝓝 y) := fun σ => by
    refine (Continuous.tendsto' (by fun_prop) 0 y (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [(hlim 1).eventually hall, (hlim (-1)).eventually hall, self_mem_nhdsWithin]
    with ε h1 h2 hε
  have hε' : 0 < ε := hε
  rw [show y - ε = y + -1 * ε by ring, show y + ε = y + 1 * ε by ring]
  rw [show φ (G i (θ, y + -1 * ε)) = _ from h2 (by linarith),
    show φ (G i (θ, y + 1 * ε)) = _ from h1 (by linarith), if_pos (by linarith : y + -1 * ε < y),
    if_neg (by linarith : ¬ y + 1 * ε < y)]
  ring

/-- Along a whole graph a split function has one jump. -/
theorem IsBandSystem.exists_jump (hφ : IsGraphSplit G A f φ) (i : ι) (j : κ)
    (hd : Dense (clearAngles G A f i j)) :
    ∃ c : ℤ, ∀ θ ∈ clearAngles G A f i j, HasBandJump G f φ i j θ c := by
  have hloc : ∀ θ₀, ∃ c : ℤ, ∀ᶠ θ in 𝓝 θ₀, θ ∈ clearAngles G A f i j →
      HasBandJump G f φ i j θ c := by
    intro θ₀
    obtain ⟨U, hU, hpU, gA, g₀, g, hgA, hg₀, hg, hsum⟩ := hφ (G i (θ₀, f i j θ₀))
    obtain ⟨a, c, O, hO, hmem, hOs, hOU, hgj⟩ := hG.exists_box (fun i => hper i j)
      (fun i => hbd i j) (hf i j) (hg j) θ₀ hU hpU
    refine ⟨c, ?_⟩
    filter_upwards [(continuous_id.prodMk (hf i j)).continuousAt.preimage_mem_nhds
      (hO.mem_nhds hmem)] with θ hθ hθc
    exact hG.hasJump_of_box hper hbd hA hgA hg₀ hg hsum hO hOs hOU hgj hθ hθc
  choose c hc using hloc
  have hconst : IsLocallyConstant c := by
    refine (IsLocallyConstant.iff_eventually_eq c).2 fun θ₀ => ?_
    filter_upwards [(hc θ₀).eventually_nhds] with θ₁ hθ₁
    have hne : (𝓝 θ₁ ⊓ 𝓟 (clearAngles G A f i j)).NeBot := mem_closure_iff_clusterPt.1 (hd θ₁)
    obtain ⟨θ, ⟨h1, h2⟩, hθ⟩ := ((((hθ₁.and (hc θ₁)).filter_mono inf_le_left).and
      (mem_inf_of_right (mem_principal_self _))) : ∀ᶠ θ in
        𝓝 θ₁ ⊓ 𝓟 (clearAngles G A f i j), _).exists
    obtain ⟨ε, e1, e2⟩ := ((h1 hθ).and (h2 hθ)).exists
    exact e2.symm.trans e1
  refine ⟨c 0, fun θ hθ => ?_⟩
  rw [hconst.apply_eq_of_preconnectedSpace 0 θ]
  exact (hc θ).self_of_nhds hθ

variable [Fintype ι] [T2Space S]

/-- **Removal of the jumps along the graphs.**  A function split along `A`, the cores and the
graphs agrees, off all of them, with a function split along `A` and the cores plus an integral
combination of the chains between the cores and the graphs. -/
theorem exists_isSplit_sub_bandWeight (hAd : Dense Aᶜ) (hφ : IsGraphSplit G A f φ)
    (hd : ∀ i j, Dense (clearAngles G A f i j)) :
    ∃ (c : ι → κ → ℤ) (ψ : S → ℤ), IsSplit A (bandGraph G fun _ _ => 0) ψ ∧
      ∀ x, x ∉ A → x ∉ (bandGraph G fun _ _ => 0) → (∀ j, x ∉ bandGraph G fun i => f i j) →
        φ x = ψ x + ∑ i, ∑ j, c i j * bandWeight G i (f i j) x := by
  classical
  choose c hc using fun i j => hG.exists_jump hf hper hbd hA hφ i j (hd i j)
  set cores := bandGraph G fun _ _ => (0 : ℝ) with hcores
  set good : Set S := {x | x ∉ A ∧ x ∉ cores ∧ ∀ j, x ∉ bandGraph G fun i => f i j} with hgood
  set val : S → ℤ := fun x => φ x - ∑ i, ∑ j, c i j * bandWeight G i (f i j) x with hval'
  -- near every point, a decomposition of `val` on the good points
  have hlocal : ∀ p, ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ u v : S → ℤ, ContinuousOn u (U \ A) ∧
      ContinuousOn v (U \ cores) ∧ ∀ x ∈ U ∩ good, val x = u x + v x := by
    intro p
    obtain ⟨U, hU, hpU, gA, g₀, g, hgA, hg₀, hg, hsum⟩ := hφ p
    by_cases hp : ∃ i, ∃ q ∈ bandStrip, G i q = p
    · obtain ⟨i, ⟨θ₀, y₀⟩, hq, rfl⟩ := hp
      -- for every graph of this band, one box and one constant
      have hboxes : ∀ j, ∀ᶠ q in 𝓝 (θ₀, y₀), q.2 ≠ f i j q.1 →
          (y₀ ≠ f i j θ₀ → (if q.2 < f i j q.1 then (1 : ℤ) else 0) =
            if y₀ < f i j θ₀ then 1 else 0) := fun j => by
        by_cases h : y₀ = f i j θ₀
        · exact Eventually.of_forall fun q _ h' => absurd h h'
        rcases Ne.lt_or_gt h with h' | h'
        · filter_upwards [(isOpen_lt continuous_snd ((hf i j).comp continuous_fst)).mem_nhds
            (show (θ₀, y₀) ∈ {q : ℝ × ℝ | q.2 < f i j q.1} from h')] with q hq _ _
          rw [if_pos (show q.2 < f i j q.1 from hq), if_pos h']
        · filter_upwards [(isOpen_lt ((hf i j).comp continuous_fst) continuous_snd).mem_nhds
            (show (θ₀, y₀) ∈ {q : ℝ × ℝ | f i j q.1 < q.2} from h')] with q hq _ _
          rw [if_neg (not_lt.2 (le_of_lt (show f i j q.1 < q.2 from hq))), if_neg h'.not_gt]
      have hab : ∀ j, ∃ a : ℤ, ∃ O : Set (ℝ × ℝ), IsOpen O ∧ (θ₀, y₀) ∈ O ∧ O ⊆ bandStrip ∧
          (∀ q ∈ O, G i q ∈ U) ∧ ∀ q ∈ O, q.2 ≠ f i j q.1 →
            (y₀ = f i j θ₀ → g j (G i q) - c i j * (if q.2 < f i j q.1 then 1 else 0) = a) ∧
            (y₀ ≠ f i j θ₀ → (if q.2 < f i j q.1 then (1 : ℤ) else 0) =
              if y₀ < f i j θ₀ then 1 else 0) := by
        intro j
        by_cases h : y₀ = f i j θ₀
        · subst h
          obtain ⟨a, b, O, hO, hmem, hOs, hOU, hgj⟩ := hG.exists_box (fun i => hper i j)
            (fun i => hbd i j) (hf i j) (hg j) θ₀ hU hpU
          obtain ⟨θ, hθO, hθ⟩ := (hd i j).inter_open_nonempty _
            (hO.preimage (continuous_id.prodMk (hf i j))) ⟨θ₀, hmem⟩
          have hbc : b = c i j := by
            obtain ⟨ε, e1, e2⟩ := ((hG.hasJump_of_box hper hbd hA hgA hg₀ hg hsum hO hOs hOU hgj
              hθO hθ).and (hc i j θ hθ)).exists
            exact e1.symm.trans e2
          refine ⟨a, O, hO, hmem, hOs, hOU, fun q hq hne => ⟨fun _ => ?_, fun h => absurd rfl h⟩⟩
          rw [hgj q hq hne, hbc]
          ring
        · obtain ⟨O, hOsub, hO, hmem⟩ := eventually_nhds_iff.1 ((hboxes j).and
            (inter_mem ((isOpen_univ.prod isOpen_Ioo).mem_nhds hq)
              ((hG.continuous i).continuousAt.preimage_mem_nhds (hU.mem_nhds hpU))))
          exact ⟨0, O, hO, hmem, fun q hq => (hOsub q hq).2.1, fun q hq => (hOsub q hq).2.2,
            fun q hq hne => ⟨fun h' => absurd h' h, fun h' => (hOsub q hq).1 hne h'⟩⟩
      choose a O hO hmem hOs hOU hval using hab
      set W : Set (ℝ × ℝ) := bandStrip ∩ G i ⁻¹' U ∩ ⋂ j, O j with hW
      have hWo : IsOpen W := ((isOpen_univ.prod isOpen_Ioo).inter
        (hU.preimage (hG.continuous i))).inter (isOpen_iInter_of_finite hO)
      have hWs : W ⊆ bandStrip := fun q hq => hq.1.1
      refine ⟨G i '' W, hG.isOpen_image i W hWo hWs, ⟨_, ⟨⟨hq, hpU⟩, mem_iInter.2 hmem⟩, rfl⟩,
        fun x => gA x + ∑ j, if y₀ = f i j θ₀ then a j
          else g j x - c i j * (if y₀ < f i j θ₀ then 1 else 0),
        fun x => g₀ x + (∑ j, c i j) * belowCore G i x, ?_, ?_, ?_⟩
      · have hcj : ∀ j, ContinuousOn (fun x => if y₀ = f i j θ₀ then a j
            else g j x - c i j * (if y₀ < f i j θ₀ then 1 else 0)) (G i '' W \ A) := by
          intro j
          by_cases h : y₀ = f i j θ₀
          · simp only [if_pos h]; exact continuousOn_const
          simp only [if_neg h]
          rintro x ⟨⟨q, hqW, rfl⟩, -⟩
          have hne : G i (θ₀, y₀) ∉ bandGraph G fun l => f l j := fun hm =>
            h ((hG.mem_bandGraph_iff (fun l => hper l j) (fun l => hbd l j) hq).1 hm)
          by_cases hqe : q.2 = f i j q.1
          · -- a graph cannot enter a box on which its indicator is constant
            exfalso
            have hopen : ∀ᶠ t in 𝓝 (0 : ℝ), (q.1, q.2 + t) ∈ O j :=
              (continuous_const.prodMk (continuous_const.add continuous_id)).continuousAt
                |>.preimage_mem_nhds (by simpa using (hO j).mem_nhds (mem_iInter.1 hqW.2 j))
            obtain ⟨ε, hε, hεO⟩ := Metric.eventually_nhds_iff.1 hopen
            have h1 := (hval j _ (hεO (y := ε / 2) (by
              rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith))
              (by dsimp only; linarith)).2 h
            have h2 := (hval j _ (hεO (y := -(ε / 2)) (by
              rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]; linarith))
              (by dsimp only; linarith)).2 h
            dsimp only at h1 h2
            rw [if_neg (by linarith)] at h1
            rw [if_pos (by linarith)] at h2
            omega
          have hqn : G i q ∉ bandGraph G fun l => f l j := fun hm =>
            hqe ((hG.mem_bandGraph_iff (fun l => hper l j) (fun l => hbd l j) (hWs hqW)).1 hm)
          refine ((hg j _ ⟨hqW.1.2, hqn⟩).sub continuousWithinAt_const).mono_of_mem_nhdsWithin ?_
          have hn : ∀ᶠ x in 𝓝 (G i q), x ∈ G i '' (W ∩ {r | r.2 ≠ f i j r.1}) :=
            (hG.isOpen_image i _ (hWo.inter (isOpen_ne_fun continuous_snd
              ((hf i j).comp continuous_fst))) fun r hr => hWs hr.1).mem_nhds ⟨q, ⟨hqW, hqe⟩, rfl⟩
          refine mem_nhdsWithin_of_mem_nhds ?_
          filter_upwards [hn] with x ⟨r, hr, hrx⟩
          rw [← hrx]
          exact ⟨hr.1.1.2, fun hm => hr.2
            ((hG.mem_bandGraph_iff (fun l => hper l j) (fun l => hbd l j) (hWs hr.1)).1 hm)⟩
        refine (hgA.mono ?_).add (continuousOn_finsetSum _ fun j _ => hcj j)
        rintro _ ⟨⟨q, hqW, rfl⟩, hxA⟩
        exact ⟨hqW.1.2, hxA⟩
      · refine (hg₀.mono ?_).add
          ((continuousOn_const).mul (hG.continuousOn_belowCore i hWs))
        rintro _ ⟨⟨q, hqW, rfl⟩, hxc⟩
        exact ⟨hqW.1.2, hxc⟩
      · rintro x ⟨⟨q, hqW, rfl⟩, hxA, hx0, hnm⟩
        have hoth : ∑ l, ∑ j, c l j * bandWeight G l (f l j) (G i q) =
            ∑ j, c i j * graphWeight (f i j q.1) q.2 := by
          rw [Finset.sum_eq_single i
            (fun l _ hl => Finset.sum_eq_zero fun j _ => by
              rw [hG.bandWeight_apply_of_ne hl (hWs hqW), mul_zero])
            fun h => absurd (Finset.mem_univ i) h]
          exact Finset.sum_congr rfl fun j _ => by rw [hG.bandWeight_apply (hper i j) (hWs hqW)]
        have hgr : ∀ j, q.2 ≠ f i j q.1 := fun j hj => hnm j
          ((hG.mem_bandGraph_iff (fun l => hper l j) (fun l => hbd l j) (hWs hqW)).2 hj)
        simp only [hval', hoth, hG.belowCore_apply (hWs hqW), hsum _ hqW.1.2 hxA hx0 hnm,
          Finset.sum_mul]
        rw [add_add_add_comm, ← Finset.sum_add_distrib, add_sub_assoc, ← Finset.sum_sub_distrib]
        refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
        have hv := hval j q (mem_iInter.1 hqW.2 j) (hgr j)
        by_cases h : y₀ = f i j θ₀
        · rw [if_pos h, ← hv.1 h, graphWeight]; ring
        · rw [if_neg h, graphWeight, hv.2 h]; ring
    · push Not at hp
      -- the chains and their ends stay in compact parts of the bands
      set Z : Set S := ⋃ i, ⋃ j, (fun u : ℝ × ℝ => G i (u.1, u.2 * f i j u.1)) ''
        (Icc 0 (0 + 2 * Real.pi) ×ˢ Icc (0 : ℝ) 1) with hZ
      have hZc : IsClosed Z := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
        ((isCompact_Icc.prod isCompact_Icc).image
          ((hG.continuous i).comp (continuous_fst.prodMk
            (continuous_snd.mul ((hf i j).comp continuous_fst))))).isClosed
      have hpZ : p ∉ Z := by
        simp only [hZ, mem_iUnion, mem_image, not_exists, not_and]
        intro i j u hu h
        refine hp i (u.1, u.2 * f i j u.1) ⟨mem_univ _, ?_⟩ h
        obtain ⟨h0, h1⟩ := hu.2
        obtain ⟨b0, b1⟩ := hbd i j u.1
        constructor <;> nlinarith
      have hmemZ : ∀ i j θ, ∀ t ∈ Icc (0 : ℝ) 1, G i (θ, t * f i j θ) ∈ Z := by
        intro i j θ t ht
        refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, ?_⟩⟩
        have hper' : Periodic (fun θ => G i (θ, t * f i j θ)) (2 * Real.pi) := fun θ => by
          dsimp only
          rw [hper i j θ]; exact hG.periodic i _ θ
        obtain ⟨θ', hθ', e⟩ := hper'.exists_mem_Ico₀ Real.two_pi_pos θ
        exact ⟨(θ', t), ⟨⟨hθ'.1, by linarith [hθ'.2]⟩, ht⟩, e.symm⟩
      refine ⟨U \ Z ∩ (⋃ i, (fun θ => G i (θ, 0)) '' Icc 0 (0 + 2 * Real.pi))ᶜ,
        (hU.sdiff hZc).inter (isClosed_iUnion_of_finite fun i =>
          (isCompact_Icc.image ((hG.continuous i).comp
            (continuous_id.prodMk continuous_const))).isClosed).isOpen_compl,
        ⟨⟨hpU, hpZ⟩, ?_⟩, fun x => gA x + (g₀ x + ∑ j, g j x), fun _ => 0, ?_,
        continuousOn_const, ?_⟩
      · simp only [mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
        exact fun i θ _ => hp i (θ, 0) ⟨mem_univ _, by norm_num⟩
      · refine (hgA.mono fun x hx => ⟨hx.1.1.1, hx.2⟩).add (ContinuousOn.add (hg₀.mono ?_)
          (continuousOn_finsetSum _ fun j _ => (hg j).mono ?_))
        · rintro x ⟨⟨⟨hxU, -⟩, hxc⟩, -⟩
          refine ⟨hxU, fun h => hxc ?_⟩
          obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 h
          obtain ⟨θ', hθ', e⟩ := (hG.periodic i 0).exists_mem_Ico₀ Real.two_pi_pos θ
          exact mem_iUnion.2 ⟨i, θ', ⟨hθ'.1, by linarith [hθ'.2]⟩, e.symm⟩
        · rintro x ⟨⟨⟨hxU, hxZ⟩, -⟩, -⟩
          refine ⟨hxU, fun h => hxZ ?_⟩
          obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 h
          simpa using hmemZ i j θ 1 (by norm_num)
      · rintro x ⟨⟨⟨hxU, hxZ⟩, -⟩, hxA, hx0, hxg⟩
        have hw : ∀ i j, bandWeight G i (f i j) x = 0 := by
          intro i j
          by_cases h : ∃ q ∈ bandStrip, G i q = x
          swap
          · rw [bandWeight, dif_neg h]
          obtain ⟨⟨θ, y⟩, hq, rfl⟩ := h
          rw [hG.bandWeight_apply (hper i j) hq]
          by_contra hne
          refine hxZ ?_
          have hne' : (y < f i j θ ∧ 0 ≤ y) ∨ (f i j θ ≤ y ∧ y < 0) := by
            simp only [graphWeight] at hne
            split_ifs at hne with h1 h2 h3
            · simp at hne
            · exact Or.inl ⟨h1, not_lt.1 h2⟩
            · exact Or.inr ⟨not_lt.1 h1, h3⟩
            · simp at hne
          have hf0 : f i j θ ≠ 0 := by rcases hne' with h | h <;> intro e <;> linarith [h.1, h.2]
          have ht : y / f i j θ ∈ Icc (0 : ℝ) 1 := by
            rcases hne' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨div_nonneg h2 (h2.trans h1.le), (div_le_one (h2.trans_lt h1)).2 h1.le⟩
            · exact ⟨div_nonneg_of_nonpos h2.le (h1.trans h2.le),
                (div_le_one_of_neg (h1.trans_lt h2)).2 h1⟩
          have h := hmemZ i j θ _ ht
          rwa [div_mul_cancel₀ _ hf0] at h
        simp only [hval', hsum x hxU hxA hx0 hxg, hw, mul_zero, Finset.sum_const_zero, sub_zero,
          add_zero, add_assoc]
  -- the good points are dense, so the decompositions define a function off `A` and the cores
  have hdense : ∀ x, ∀ O, IsOpen O → x ∈ O → (O ∩ good).Nonempty := by
    intro x O hO hxO
    have hg' : Dense (⋂ j : Option κ, (bandGraph G fun i => j.elim (0 : ℝ → ℝ) (f i))ᶜ) := by
      rw [← sInter_range]
      refine (finite_range _).dense_sInter (forall_mem_range.2 fun j => ?_)
        (forall_mem_range.2 fun j => ?_)
      · refine (isClosed_iUnion_of_finite fun i => ?_).isOpen_compl
        have hP : Periodic (fun θ => G i (θ, j.elim (0 : ℝ → ℝ) (f i) θ)) (2 * Real.pi) := by
          intro θ
          cases j with
          | none => exact hG.periodic i 0 θ
          | some j => simp only [Option.elim]; rw [hper i j θ]; exact hG.periodic i _ θ
        rw [← hP.image_Icc Real.two_pi_pos 0]
        refine (isCompact_Icc.image ((hG.continuous i).comp (continuous_id.prodMk ?_))).isClosed
        cases j with
        | none => exact continuous_const
        | some j => exact hf i j
      · refine dense_iff_inter_open.2 fun V hV ⟨v, hv⟩ => ?_
        by_cases hvg : v ∈ bandGraph G fun i => j.elim (0 : ℝ → ℝ) (f i)
        swap
        · exact ⟨v, hv, hvg⟩
        obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hvg
        set F : ι → ℝ → ℝ := fun i => j.elim (0 : ℝ → ℝ) (f i) with hF
        have hFp : ∀ l, Periodic (F l) (2 * Real.pi) ∧ ∀ t, F l t ∈ Ioo (-1 : ℝ) 1 := fun l => by
          cases j with
          | none => exact ⟨fun _ => rfl, fun _ => by norm_num [hF]⟩
          | some j => exact ⟨hper l j, hbd l j⟩
        have hev : ∀ᶠ y in 𝓝 (F i θ), (θ, y) ∈ bandStrip ∧ G i (θ, y) ∈ V := by
          have h1 : bandStrip ∩ G i ⁻¹' V ∈ 𝓝 (θ, F i θ) :=
            inter_mem ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, (hFp i).2 θ⟩)
              ((hG.continuous i).continuousAt.preimage_mem_nhds (hV.mem_nhds hv))
          exact (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds h1
        obtain ⟨y, ⟨hy, hyV⟩, hne⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (a := F i θ) (s := {F i θ}ᶜ))).exists
        exact ⟨_, hyV, fun h => hne ((hG.mem_bandGraph_iff (fun l => (hFp l).1)
          (fun l => (hFp l).2) hy).1 h)⟩
    obtain ⟨y, hyO, hy⟩ := (hAd.inter_of_isOpen_left hg' hA.isOpen_compl).inter_open_nonempty O hO
      ⟨x, hxO⟩
    simp only [mem_inter_iff, mem_iInter, mem_compl_iff] at hy
    exact ⟨y, hyO, hy.1, hy.2 none, fun j => hy.2 (some j)⟩
  choose U hU hpU u v hu hv huv using hlocal
  have hcoresC : IsClosed cores := isClosed_iUnion_of_finite fun i => by
    rw [← (hG.periodic i 0).image_Icc Real.two_pi_pos 0]
    exact (isCompact_Icc.image ((hG.continuous i).comp
      (continuous_id.prodMk continuous_const))).isClosed
  refine ⟨c, fun x => u x x + v x x, fun p => ⟨U p, hU p, hpU p, u p, v p, hu p, hv p, ?_⟩, ?_⟩
  · rintro x ⟨hxU, hx⟩
    rw [mem_union, not_or] at hx
    have hcont : ∀ q, x ∈ U q → ∀ᶠ y in 𝓝 x, u q y + v q y = u q x + v q x ∧ y ∈ U q := by
      intro q hxq
      have hW : U q \ (A ∪ cores) ∈ 𝓝 x :=
        ((hU q).sdiff (hA.union hcoresC)).mem_nhds ⟨hxq, fun h => h.elim hx.1 hx.2⟩
      have h1 : ContinuousAt (fun y => u q y + v q y) x :=
        (((hu q).mono fun y hy => ⟨hy.1, fun h => hy.2 (Or.inl h)⟩).add
          ((hv q).mono fun y hy => ⟨hy.1, fun h => hy.2 (Or.inr h)⟩)).continuousAt hW
      rw [ContinuousAt, nhds_discrete ℤ, tendsto_pure] at h1
      filter_upwards [h1, (hU q).mem_nhds hxq] with y hy hy' using ⟨hy, hy'⟩
    obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 ((hcont x (hpU x)).and (hcont p hxU))
    obtain ⟨y, hyO, hyg⟩ := hdense x O hOo hxO
    obtain ⟨⟨e1, h1⟩, e2, h2⟩ := hO y hyO
    show u x x + v x x = _
    rw [← e1, ← e2, ← huv x y ⟨h1, hyg⟩, huv p y ⟨h2, hyg⟩]
  · intro x hxA hx0 hxg
    have h := huv x x ⟨hpU x, hxA, hx0, hxg⟩
    simp only [hval'] at h
    show φ x = u x x + v x x + _
    rw [← h]
    ring

end FloerAnalysis
