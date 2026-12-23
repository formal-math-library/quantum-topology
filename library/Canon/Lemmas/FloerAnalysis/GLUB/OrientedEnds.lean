/-
The signs of the ends of an oriented one-manifold add up to zero.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.EndsCompactification
import Canon.Lemmas.Port.Topology.OneManifoldBoundary
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Oriented ends

A one-manifold is oriented by local coordinates whose orders agree near the common points.  A
curve is directed by `1` or `-1` at a time according as the coordinates grow or fall along it.
With the points at infinity of a system of half lines the manifold is compact, so every half line
lies in an arc that joins two of them, and the direction is constant along the arc.  One of the
two half lines runs with it and the other against it, so their signs are opposite and all the
signs add up to zero.

## Main definitions

* `FloerAnalysis.GLUB.IsOrientingFamily C`: coordinates that orient a one-manifold.
* `FloerAnalysis.GLUB.IsDirectedAt C γ ε r`: the direction of a curve at a time.

## Main results

* `FloerAnalysis.GLUB.IsEndSystem.sum_sign_eq_zero`: the signs of the ends add up to zero.
-/

open Set Filter Topology

noncomputable section

namespace FloerAnalysis.GLUB

universe u v

variable {M : Type u} [TopologicalSpace M] {C : Set (Set M × (M → ℝ))}

/-- A family of coordinates orienting a one-manifold: each is continuous and injective on an open
set, their domains cover, and any two order the points near a common point in the same way. -/
structure IsOrientingFamily (C : Set (Set M × (M → ℝ))) : Prop where
  /-- The domains are open. -/
  isOpen : ∀ c ∈ C, IsOpen c.1
  /-- The coordinates are continuous. -/
  continuousOn : ∀ c ∈ C, ContinuousOn c.2 c.1
  /-- The coordinates are injective. -/
  injOn : ∀ c ∈ C, InjOn c.2 c.1
  /-- The domains cover. -/
  exists_mem : ∀ p, ∃ c ∈ C, p ∈ c.1
  /-- Near a common point two coordinates give one order. -/
  agree : ∀ c ∈ C, ∀ c' ∈ C, ∀ p ∈ c.1 ∩ c'.1,
    ∃ V ∈ 𝓝 p, ∀ a ∈ V, ∀ b ∈ V, c.2 a < c.2 b ↔ c'.2 a < c'.2 b

/-- The curve `γ` runs at the time `r` in the direction `ε`: `ε` times each coordinate at `γ r`
increases along it. -/
def IsDirectedAt (C : Set (Set M × (M → ℝ))) (γ : ℝ → M) (ε : ℤ) (r : ℝ) : Prop :=
  ∀ c ∈ C, γ r ∈ c.1 →
    ∃ δ > 0, StrictMonoOn (fun s => (ε : ℝ) * c.2 (γ s)) (Ioo (r - δ) (r + δ))

namespace IsDirectedAt

variable {γ γ' : ℝ → M} {ε ε' : ℤ} {r : ℝ}

omit [TopologicalSpace M] in
/-- The direction at a time depends only on the curve near it. -/
theorem congr (h : IsDirectedAt C γ ε r) (he : γ =ᶠ[𝓝 r] γ') : IsDirectedAt C γ' ε r := by
  intro c hc hr
  obtain ⟨δ, hδ, hm⟩ := h c hc (he.eq_of_nhds ▸ hr)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 he
  refine ⟨min δ η, lt_min hδ hη, ((hm.mono fun s hs => ?_).congr fun s hs => ?_)⟩
  · exact ⟨by linarith [hs.1, min_le_left δ η], by linarith [hs.2, min_le_left δ η]⟩
  · have hs' : dist s r < η := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hs.1, hs.2, min_le_right δ η]
    simp [hball hs']

/-- A curve has at most one direction. -/
theorem eq (hC : IsOrientingFamily C) (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (h : IsDirectedAt C γ ε r) (h' : IsDirectedAt C γ ε' r) : ε = ε' := by
  obtain ⟨c, hc, hr⟩ := hC.exists_mem (γ r)
  obtain ⟨δ, hδ, hm⟩ := h c hc hr
  obtain ⟨δ', hδ', hm'⟩ := h' c hc hr
  have hlt : r < r + min δ δ' / 2 := by
    have := lt_min hδ hδ'
    linarith
  have l₁ := min_le_left δ δ'
  have l₂ := min_le_right δ δ'
  have hd := lt_min hδ hδ'
  have e₁ := hm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
  have e₂ := hm' ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
  simp only at e₁ e₂
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;>
    first
    | rfl
    | (push_cast at e₁ e₂; linarith)

omit [TopologicalSpace M] in
/-- A change of time that increases keeps the direction and one that decreases reverses it. -/
theorem comp {θ : ℝ → ℝ} {k : ℤ} {t : ℝ} (h : IsDirectedAt C γ ε (θ t)) (hθ : ContinuousAt θ t)
    (hk : k = 1 ∨ k = -1) {δ : ℝ} (hδ : 0 < δ)
    (hm : StrictMonoOn (fun s => (k : ℝ) * θ s) (Ioo (t - δ) (t + δ))) :
    IsDirectedAt C (γ ∘ θ) (ε * k) t := by
  intro c hc ht
  obtain ⟨η, hη, hγ⟩ := h c hc ht
  obtain ⟨δ', hδ', hball⟩ := Metric.eventually_nhds_iff.1
    (hθ.eventually (isOpen_Ioo.mem_nhds (show θ t ∈ Ioo (θ t - η) (θ t + η) from
      ⟨by linarith, by linarith⟩)))
  refine ⟨min δ δ', lt_min hδ hδ', fun a ha b hb hab => ?_⟩
  have hin : ∀ {s}, s ∈ Ioo (t - min δ δ') (t + min δ δ') →
      θ s ∈ Ioo (θ t - η) (θ t + η) ∧ s ∈ Ioo (t - δ) (t + δ) := fun {s} hs => by
    refine ⟨hball ?_, by linarith [hs.1, min_le_left δ δ'], by linarith [hs.2, min_le_left δ δ']⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hs.1, hs.2, min_le_right δ δ']
  have hkθ := hm (hin ha).2 (hin hb).2 hab
  simp only [Function.comp_apply] at hkθ ⊢
  rcases hk with rfl | rfl
  · push_cast at hkθ ⊢
    have := hγ (hin ha).1 (hin hb).1 (by linarith)
    simpa using this
  · push_cast at hkθ ⊢
    have := hγ (hin hb).1 (hin ha).1 (by linarith)
    simp only at this
    linarith

end IsDirectedAt

namespace IsOrientingFamily

variable (hC : IsOrientingFamily C) {γ : ℝ → M} {ε : ℤ} {r : ℝ}
include hC

/-- One coordinate decides the direction. -/
theorem isDirectedAt {c : Set M × (M → ℝ)} (hc : c ∈ C) (hr : γ r ∈ c.1)
    (hγ : ContinuousAt γ r) (hε : ε = 1 ∨ ε = -1) {δ : ℝ} (hδ : 0 < δ)
    (hm : StrictMonoOn (fun s => (ε : ℝ) * c.2 (γ s)) (Ioo (r - δ) (r + δ))) :
    IsDirectedAt C γ ε r := by
  intro c' hc' hr'
  obtain ⟨V, hV, hag⟩ := hC.agree c hc c' hc' _ ⟨hr, hr'⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hγ.eventually hV)
  refine ⟨min δ η, lt_min hδ hη, fun a ha b hb hab => ?_⟩
  have hin : ∀ {s}, s ∈ Ioo (r - min δ η) (r + min δ η) →
      γ s ∈ V ∧ s ∈ Ioo (r - δ) (r + δ) := fun {s} hs => by
    refine ⟨hball ?_, by linarith [hs.1, min_le_left δ η], by linarith [hs.2, min_le_left δ η]⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hs.1, hs.2, min_le_right δ η]
  have h := hm (hin ha).2 (hin hb).2 hab
  rcases hε with rfl | rfl
  · push_cast at h ⊢
    have := (hag _ (hin ha).1 _ (hin hb).1).1 (by linarith)
    linarith
  · push_cast at h ⊢
    have := (hag _ (hin hb).1 _ (hin ha).1).1 (by linarith)
    linarith

/-- An injective curve has a direction at each time, constant on an interval. -/
theorem exists_isDirectedAt {a b : ℝ} (hc : ContinuousOn γ (Ioo a b))
    (hi : InjOn γ (Ioo a b)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ r ∈ Ioo a b, IsDirectedAt C γ ε r := by
  -- each time has an interval with one direction
  have key : ∀ r ∈ Ioo a b, ∃ δ > 0, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ s ∈ Ioo (r - δ) (r + δ), IsDirectedAt C γ ε s := by
    intro r hr
    obtain ⟨c, hcC, hrc⟩ := hC.exists_mem (γ r)
    have hin : ∀ᶠ s in 𝓝 r, γ s ∈ c.1 :=
      (hc.continuousAt (isOpen_Ioo.mem_nhds hr)).eventually ((hC.isOpen c hcC).eventually_mem hrc)
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.eventually_nhds_iff.1 (hin.and (isOpen_Ioo.eventually_mem hr))
    have hsub : ∀ s ∈ Ioo (r - δ) (r + δ), γ s ∈ c.1 ∧ s ∈ Ioo a b := fun s hs => hball (by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hs.1, hs.2])
    have hdir : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
        StrictMonoOn (fun s => (ε : ℝ) * c.2 (γ s)) (Ioo (r - δ) (r + δ)) →
        ∀ s ∈ Ioo (r - δ) (r + δ), IsDirectedAt C γ ε s := fun ε hε hm s hs =>
      hC.isDirectedAt hcC (hsub s hs).1 (hc.continuousAt (isOpen_Ioo.mem_nhds (hsub s hs).2)) hε
        (δ := min (s - (r - δ)) (r + δ - s)) (lt_min (by linarith [hs.1]) (by linarith [hs.2]))
        (hm.mono fun u hu => ⟨by linarith [hu.1, min_le_left (s - (r - δ)) (r + δ - s)],
          by linarith [hu.2, min_le_right (s - (r - δ)) (r + δ - s)]⟩)
    rcases ((hC.continuousOn c hcC).comp (hc.mono fun s hs => (hsub s hs).2)
        fun s hs => (hsub s hs).1).strictMonoOn_of_injOn_Ioo (by linarith)
        ((hC.injOn c hcC).comp (hi.mono fun s hs => (hsub s hs).2) fun s hs => (hsub s hs).1) with
      hm | hm
    · exact ⟨δ, hδ, 1, .inl rfl, hdir 1 (.inl rfl) (hm.congr fun s _ => by simp)⟩
    · exact ⟨δ, hδ, -1, .inr rfl, hdir (-1) (.inr rfl) (hm.neg.congr fun s _ => by simp)⟩
  let S : ℤ → Set ℝ := fun ε => {r | r ∈ Ioo a b ∧ IsDirectedAt C γ ε r}
  have hopen : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → IsOpen (S ε) := fun ε hε => by
    refine isOpen_iff_mem_nhds.2 fun r hr => ?_
    obtain ⟨δ, hδ, ε', hε', hdir⟩ := key r hr.1
    obtain rfl := hr.2.eq hC hε hε' (hdir r ⟨by linarith, by linarith⟩)
    filter_upwards [isOpen_Ioo.mem_nhds hr.1,
      isOpen_Ioo.mem_nhds (show r ∈ Ioo (r - δ) (r + δ) from ⟨by linarith, by linarith⟩)]
      with s hs hs' using ⟨hs, hdir s hs'⟩
  have hcov : Ioo a b ⊆ S 1 ∪ S (-1) := fun r hr => by
    obtain ⟨δ, hδ, ε, rfl | rfl, hdir⟩ := key r hr
    exacts [.inl ⟨hr, hdir r ⟨by linarith, by linarith⟩⟩,
      .inr ⟨hr, hdir r ⟨by linarith, by linarith⟩⟩]
  have hdisj : Disjoint (S 1) (S (-1)) := Set.disjoint_left.2 fun r h h' =>
    absurd (h.2.eq hC (.inl rfl) (.inr rfl) h'.2) (by decide)
  rcases (Ioo a b ∩ S 1).eq_empty_or_nonempty with h0 | h0
  · refine ⟨-1, .inr rfl, fun r hr => ?_⟩
    rcases hcov hr with h | h
    · exact absurd (h0 ▸ ⟨hr, h⟩ : r ∈ (∅ : Set ℝ)) (notMem_empty r)
    · exact h.2
  · exact ⟨1, .inl rfl, fun r hr => (isPreconnected_Ioo.subset_left_of_subset_union
      (hopen 1 (.inl rfl)) (hopen (-1) (.inr rfl)) hdisj hcov h0 hr).2⟩

end IsOrientingFamily

/-- An injective continuous function on a half line which stays below its limit increases. -/
theorem strictMonoOn_of_tendsto_lt {f : ℝ → ℝ} {a L : ℝ} (hc : ContinuousOn f (Ioi a))
    (hi : InjOn f (Ioi a)) (hlt : ∀ t ∈ Ioi a, f t < L) (hlim : Tendsto f atTop (𝓝 L)) :
    StrictMonoOn f (Ioi a) := by
  intro x hx y hy hxy
  by_contra hle
  have hne : f y ≠ f x := fun h => hxy.ne' (hi hy hx h)
  have hyx : f y < f x := lt_of_le_of_ne (not_lt.1 hle) hne
  obtain ⟨z, hz, hyz⟩ :=
    ((hlim.eventually (eventually_gt_nhds (hlt x hx))).and (eventually_gt_atTop y)).exists
  obtain ⟨w, hw, hwx⟩ := intermediate_value_Ioo hyz.le
    (hc.mono fun s hs => lt_of_lt_of_le (mem_Ioi.1 hy) hs.1) (show f x ∈ Ioo (f y) (f z) from
      ⟨hyx, hz⟩)
  have := hi (lt_trans (mem_Ioi.1 hy) hw.1) hx hwx
  linarith [hw.1]

namespace IsEndSystem

open EndsExtension

variable {ι : Type v} {e : ι → ℝ → M} (h : IsEndSystem e)
  (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source)
include h hM

/-- The extension by the ends has short arcs, and half arcs at the added points. -/
theorem exists_oneManifoldBoundary [Finite ι] [Nonempty ι] [T2Space M]
    [SecondCountableTopology M] :
    ∃ φ : EndsExtension e → ℝ, Port.OneManifoldBoundary φ ∧
      ∀ x, φ x = 0 ↔ x ∈ range (tip (e := e)) := by
  have := h.compactSpace
  have := h.t2Space hM
  have := h.secondCountableTopology hM
  let := TopologicalSpace.metrizableSpaceMetric (EndsExtension e)
  have hcl : IsClosed (range (tip (e := e))) := (finite_range _).isClosed
  have hzero : ∀ x, Metric.infDist x (range (tip (e := e))) = 0 ↔ x ∈ range (tip (e := e)) :=
    fun x => (hcl.mem_iff_infDist_zero (range_nonempty _)).symm
  have hpos : ∀ p : M, 0 < Metric.infDist (point (e := e) p) (range (tip (e := e))) := fun p =>
    lt_of_le_of_ne Metric.infDist_nonneg fun h0 => by
      obtain ⟨i, hi⟩ := (hzero _).1 h0.symm
      exact point_ne_tip p i hi.symm
  refine ⟨_, ⟨Metric.continuous_infDist_pt _, fun x => Metric.infDist_nonneg, ?_, ?_⟩, hzero⟩
  · intro x hx
    obtain ⟨p, rfl⟩ | ⟨i, rfl⟩ := point_or_tip x
    swap
    · exact absurd ((hzero _).2 (mem_range_self i)) hx.ne'
    obtain ⟨Φ, hΦ⟩ := hM p
    obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (Φ.open_target.mem_nhds (Φ.map_source hΦ))
    have hin : ∀ s ∈ Icc (-1 : ℝ) 1, Φ p + δ * s ∈ Φ.target := fun s hs => hball (by
      rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le (abs_le.2 hs))
    refine ⟨fun s => point (Φ.symm (Φ p + δ * s)), ?_, ?_, by simp [Φ.left_inv hΦ], ?_,
      fun s _ => hpos _⟩
    · exact isOpenEmbedding_point.continuous.comp_continuousOn
        (Φ.continuousOn_symm.comp (by fun_prop) hin)
    · intro s hs s' hs' he
      have := Φ.symm.injOn (hin s hs) (hin s' hs') (point_injective he)
      exact mul_left_cancel₀ hδ.ne' (by linarith)
    · have ho : IsOpen ((fun s => Φ.symm (Φ p + δ * s)) '' Ioo (-1) 1) := by
        refine isOpen_image_of_injOn_line (fun t => ⟨OpenPartialHomeomorph.refl ℝ, mem_univ t⟩) hM
          isOpen_Ioo (Φ.continuousOn_symm.comp (by fun_prop) fun s hs =>
            hin s (Ioo_subset_Icc_self hs)) fun s hs s' hs' he => ?_
        have := Φ.symm.injOn (hin s (Ioo_subset_Icc_self hs)) (hin s' (Ioo_subset_Icc_self hs')) he
        exact mul_left_cancel₀ hδ.ne' (by linarith)
      simpa [image_image] using isOpen_image_point (e := e) ho
  · intro x hx
    obtain ⟨i, rfl⟩ := (hzero x).1 hx
    classical
    let g : ℝ → EndsExtension e := fun s => if s = 0 then tip i else point (e i s⁻¹)
    have hg : ∀ s, 0 < s → g s = point (e i s⁻¹) := fun s hs => if_neg hs.ne'
    refine ⟨g, ?_, ?_, if_pos rfl, ?_, fun s hs => by rw [hg s hs.1]; exact hpos _⟩
    · intro s hs
      rcases hs.1.eq_or_lt with rfl | hs0
      · show Tendsto g (𝓝[Icc 0 1] 0) (𝓝 (g 0))
        rw [show g 0 = tip i from if_pos rfl]
        refine tendsto_nhds.2 fun V hV hiV => ?_
        obtain ⟨T, hT⟩ := eventually_atTop.1 (hV.2 i hiV)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (Iio_mem_nhds (show (0 : ℝ) < (max T 1)⁻¹ by positivity))] with r hr hr'
        rcases hr.1.eq_or_lt with rfl | hr0
        · show g 0 ∈ V
          rwa [show g 0 = tip i from if_pos rfl]
        · rw [mem_preimage, hg r hr0]
          exact hT _ ((le_max_left T 1).trans
            ((lt_inv_comm₀ hr0 (lt_of_lt_of_le one_pos (le_max_right T 1))).1 hr').le)
      · refine ContinuousAt.continuousWithinAt ?_
        refine ContinuousAt.congr (isOpenEmbedding_point.continuous.continuousAt.comp
          (((h.continuousOn i).continuousAt (Ioi_mem_nhds (inv_pos.2 hs0))).comp
            (f := fun r : ℝ => r⁻¹) (continuousAt_inv₀ hs0.ne'))) ?_
        filter_upwards [Ioi_mem_nhds hs0] with r hr using (hg r hr).symm
    · intro s hs s' hs' he
      rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases hs'.1.eq_or_lt with rfl | hs0'
      · rfl
      · rw [show g 0 = tip i from if_pos rfl, hg s' hs0'] at he
        exact absurd he.symm (point_ne_tip _ _)
      · rw [show g 0 = tip i from if_pos rfl, hg s hs0] at he
        exact absurd he (point_ne_tip _ _)
      · rw [hg s hs0, hg s' hs0'] at he
        exact inv_injective (h.injOn i (inv_pos.2 hs0) (inv_pos.2 hs0') (point_injective he))
    · have heq : g '' Ico 0 1 = nbhd e i 1 := by
        ext y
        constructor
        · rintro ⟨s, hs, rfl⟩
          rcases hs.1.eq_or_lt with rfl | hs0
          · exact .inl (if_pos rfl)
          · exact .inr ⟨_, ⟨s⁻¹, (one_lt_inv₀ hs0).2 hs.2, rfl⟩, (hg s hs0).symm⟩
        · rintro (rfl | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
          · exact ⟨0, ⟨le_rfl, one_pos⟩, if_pos rfl⟩
          · have ht0 : 0 < t := one_pos.trans (mem_Ioi.1 ht)
            exact ⟨t⁻¹, ⟨(inv_pos.2 ht0).le, inv_lt_one_of_one_lt₀ ht⟩, by
              rw [hg _ (inv_pos.2 ht0), inv_inv]⟩
      rw [heq]
      exact h.isOpen_nbhd hM i zero_le_one

/-- The other end of the arc of an end, with the opposite sign. -/
theorem exists_partner [Finite ι] [T2Space M] [SecondCountableTopology M]
    (hC : IsOrientingFamily C) {σ : ι → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hend : ∀ i, ∀ᶠ t in atTop, IsDirectedAt C (e i) (σ i) t) (i : ι) :
    ∃ j, j ≠ i ∧ σ i + σ j = 0 ∧
      ∀ k, tip (e := e) k ∈ connectedComponent (tip (e := e) i) ↔ k = i ∨ k = j := by
  classical
  have : Nonempty ι := ⟨i⟩
  have : Nonempty M := ⟨e i 1⟩
  have := h.compactSpace
  have := h.t2Space hM
  obtain ⟨φ, hφ, hzero⟩ := h.exists_oneManifoldBoundary hM
  set S := connectedComponent (tip (e := e) i)
  obtain ⟨H, hH⟩ : ∃ H : Icc (0 : ℝ) 1 ≃ₜ S, ∀ t, φ (H t).1 = 0 ↔ t.1 = 0 ∨ t.1 = 1 :=
    (hφ.arc_or_circle (tip i)).resolve_right fun hc =>
      absurd ((hzero _).2 (mem_range_self i)) (hc.2 _ mem_connectedComponent).ne'
  obtain ⟨a, ha⟩ := (hzero _).1 ((hH 0).2 (.inl rfl))
  obtain ⟨b, hb⟩ := (hzero _).1 ((hH 1).2 (.inr rfl))
  have hmem : ∀ k, tip k ∈ S ↔ k = a ∨ k = b := fun k => by
    refine ⟨fun hk => ?_, ?_⟩
    · have h0k : φ (H (H.symm ⟨_, hk⟩)).1 = 0 := by
        rw [H.apply_symm_apply]
        exact (hzero _).2 (mem_range_self k)
      rcases (hH _).1 h0k with h0 | h1
      · left
        apply tip_injective (e := e)
        rw [ha, ← show H.symm ⟨_, hk⟩ = 0 from Subtype.ext h0, H.apply_symm_apply]
      · right
        apply tip_injective (e := e)
        rw [hb, ← show H.symm ⟨_, hk⟩ = 1 from Subtype.ext h1, H.apply_symm_apply]
    · rintro (rfl | rfl)
      · rw [ha]; exact (H 0).2
      · rw [hb]; exact (H 1).2
  have hab : a ≠ b := by
    rintro rfl
    exact zero_ne_one (congrArg Subtype.val (H.injective (Subtype.ext (ha.symm.trans hb))))
  -- the open arc, as a curve in the manifold
  let G : ℝ → EndsExtension e := fun s => (H (projIcc 0 1 zero_le_one s)).1
  have hG : ∀ s, ∀ hs : s ∈ Icc (0 : ℝ) 1, G s = (H ⟨s, hs⟩).1 := fun s hs => by
    simp [G, projIcc_of_mem _ hs]
  let γ : ℝ → M := fun s => Function.invFun (point (e := e)) (G s)
  have hγ : ∀ s ∈ Ioo (0 : ℝ) 1, point (γ s) = G s := fun s hs => by
    refine Function.invFun_eq ?_
    obtain ⟨p, hp⟩ | ⟨k, hk⟩ := point_or_tip (G s)
    · exact ⟨p, hp.symm⟩
    · have hs' := Ioo_subset_Icc_self hs
      rw [hG s hs'] at hk
      rcases (hH ⟨s, hs'⟩).1 ((hzero _).2 ⟨k, hk.symm⟩) with h0 | h1
      · exact absurd h0 hs.1.ne'
      · exact absurd h1 hs.2.ne
  have hGc : Continuous G := continuous_subtype_val.comp (H.continuous.comp continuous_projIcc)
  have hγc : ContinuousOn γ (Ioo 0 1) :=
    isOpenEmbedding_point.isInducing.continuousOn_iff.2 (hGc.continuousOn.congr hγ)
  have hγi : InjOn γ (Ioo 0 1) := fun s hs s' hs' he => by
    have := congrArg (point (e := e)) he
    rw [hγ s hs, hγ s' hs', hG s (Ioo_subset_Icc_self hs), hG s' (Ioo_subset_Icc_self hs')] at this
    exact congrArg Subtype.val (H.injective (Subtype.ext this))
  obtain ⟨ε, hε, hdir⟩ := hC.exists_isDirectedAt hγc hγi
  -- a half line of the arc, read on the arc
  have hsign : ∀ k (hk : tip (e := e) k ∈ S) (l : ℤ), l = 1 ∨ l = -1 →
      (H.symm ⟨_, hk⟩ : ℝ) = (if l = 1 then 1 else 0) → σ k = ε * l := by
    intro k hk l hl hlk
    have hline : ∀ t, point (e k (max t 1)) ∈ S := fun t => by
      have hpre : IsPreconnected (closure ((fun t => point (e := e) (e k t)) '' Ioi 0)) :=
        (isPreconnected_Ioi.image _
          (isOpenEmbedding_point.continuous.comp_continuousOn (h.continuousOn k))).closure
      have htip : tip k ∈ closure ((fun t => point (e := e) (e k t)) '' Ioi 0) :=
        mem_closure_of_tendsto (tendsto_tip k)
          ((eventually_gt_atTop 0).mono fun t ht => mem_image_of_mem _ ht)
      rw [show S = connectedComponent (tip k) from connectedComponent_eq hk]
      exact hpre.subset_connectedComponent htip
        (subset_closure ⟨_, mem_Ioi.2 (lt_max_of_lt_right one_pos), rfl⟩)
    let Θ : ℝ → ℝ := fun t => (H.symm ⟨_, hline t⟩).1
    have hek : Continuous fun t => e k (max t 1) :=
      (h.continuousOn k).comp_continuous (continuous_id.max continuous_const)
        fun t => mem_Ioi.2 (lt_max_of_lt_right one_pos)
    have hΘc : Continuous Θ := continuous_subtype_val.comp (H.symm.continuous.comp
      ((isOpenEmbedding_point.continuous.comp hek).subtype_mk hline))
    have hΘG : ∀ t, G (Θ t) = point (e k (max t 1)) := fun t => by
      rw [hG _ (H.symm ⟨_, hline t⟩).2]
      simp
    have hΘI : ∀ t, Θ t ∈ Ioo (0 : ℝ) 1 := fun t => by
      have hne : ∀ s : Icc (0 : ℝ) 1, H.symm ⟨_, hline t⟩ = s → s.1 ≠ 0 ∧ s.1 ≠ 1 := by
        rintro s rfl
        rw [← not_or, ← hH, H.apply_symm_apply, hzero]
        rintro ⟨m, hm⟩
        exact point_ne_tip _ _ hm.symm
      obtain ⟨n0, n1⟩ := hne _ rfl
      exact ⟨(H.symm ⟨_, hline t⟩).2.1.lt_of_ne' n0, (H.symm ⟨_, hline t⟩).2.2.lt_of_ne n1⟩
    have hγΘ : ∀ t > 1, γ (Θ t) = e k t := fun t ht => point_injective (e := e) (by
      rw [hγ _ (hΘI t), hΘG, max_eq_left ht.le])
    have hΘi : InjOn Θ (Ioi 1) := fun s hs t ht he => by
      have := congrArg G he
      rw [hΘG, hΘG, max_eq_left (mem_Ioi.1 hs).le, max_eq_left (mem_Ioi.1 ht).le] at this
      exact h.injOn k (mem_Ioi.2 (one_pos.trans (mem_Ioi.1 hs)))
        (mem_Ioi.2 (one_pos.trans (mem_Ioi.1 ht))) (point_injective this)
    have hlim : Tendsto Θ atTop (𝓝 (if l = 1 then 1 else 0)) := by
      rw [← hlk]
      refine (continuous_subtype_val.comp H.symm.continuous).continuousAt.tendsto.comp
        (tendsto_subtype_rng.2 ?_)
      exact (tendsto_tip k).congr' ((eventually_ge_atTop 1).mono fun t ht => by
        show point (e k t) = point (e k (max t 1))
        rw [max_eq_left ht])
    have hmono : StrictMonoOn (fun t => (l : ℝ) * Θ t) (Ioi 1) := by
      refine strictMonoOn_of_tendsto_lt (L := (l : ℝ) * if l = 1 then 1 else 0)
        (continuousOn_const.mul hΘc.continuousOn) (fun s hs t ht he => hΘi hs ht ?_)
        (fun t _ => ?_) (hlim.const_mul _)
      · rcases hl with rfl | rfl <;> simpa using he
      · rcases hl with rfl | rfl
        · simpa using (hΘI t).2
        · simpa using (hΘI t).1
    obtain ⟨t, ht, ht'⟩ := ((hend k).and (eventually_gt_atTop 2)).exists
    have h2 := (hdir _ (hΘI t)).comp hΘc.continuousAt hl one_pos
      (hmono.mono fun s hs => show 1 < s by linarith [hs.1])
    exact ht.eq hC (hσ k) (by rcases hε with rfl | rfl <;> rcases hl with rfl | rfl <;> simp)
      (h2.congr ((eventually_gt_nhds (show (1 : ℝ) < t by linarith)).mono hγΘ))
  have haS : tip a ∈ S := (hmem a).2 (.inl rfl)
  have hbS : tip b ∈ S := (hmem b).2 (.inr rfl)
  have hsa : σ a = ε * -1 := hsign a haS (-1) (.inr rfl) (by
    rw [show (⟨_, haS⟩ : S) = H 0 from Subtype.ext ha, H.symm_apply_apply]; simp)
  have hsb : σ b = ε * 1 := hsign b hbS 1 (.inl rfl) (by
    rw [show (⟨_, hbS⟩ : S) = H 1 from Subtype.ext hb, H.symm_apply_apply]; simp)
  rcases (hmem i).1 mem_connectedComponent with rfl | rfl
  · exact ⟨b, hab.symm, by rw [hsa, hsb]; ring, hmem⟩
  · exact ⟨a, hab, by rw [hsa, hsb]; ring, fun k => (hmem k).trans or_comm⟩

/-- **The signs of the ends add up to zero.**  In a one-manifold oriented by coordinates, with a
finite system of ends, let the sign of each end be the direction of its half line far out.  Then
the sum of the signs is zero. -/
theorem sum_sign_eq_zero [Finite ι] [T2Space M] [SecondCountableTopology M]
    (hC : IsOrientingFamily C) {σ : ι → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hend : ∀ i, ∀ᶠ t in atTop, IsDirectedAt C (e i) (σ i) t) : ∑ᶠ i, σ i = 0 := by
  classical
  have := Fintype.ofFinite ι
  choose g hne hsum hcomp using h.exists_partner hM hC hσ hend
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_involution (fun i _ => g i) (fun i _ => hsum i) (fun i _ _ => hne i)
    (fun i _ => Finset.mem_univ _) fun i _ => ?_
  have hgi : tip (g i) ∈ connectedComponent (tip (e := e) i) := (hcomp i _).2 (.inr rfl)
  have hgg : tip (g (g i)) ∈ connectedComponent (tip (e := e) (g i)) := (hcomp _ _).2 (.inr rfl)
  rw [← connectedComponent_eq hgi] at hgg
  exact ((hcomp i _).1 hgg).resolve_right (hne (g i))

end IsEndSystem

end FloerAnalysis.GLUB
