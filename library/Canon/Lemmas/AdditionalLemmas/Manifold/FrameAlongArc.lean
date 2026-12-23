import Canon.Lemmas.AdditionalLemmas.Manifold.StraightFrame

/-!
# Straight coordinates along an arc

Straight coordinates at the two ends of an arc on a surface in a four-manifold, and at each of its
interior points, combine to straight coordinates along the whole arc.

## Main results

* `AdditionalLemmas.exists_eventuallyEq_nhdsSet`: gluing germs along closed sets.
* `AdditionalLemmas.exists_isFrameAt_along`: straight coordinates along an arc.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

open NormalDiscs (E₄)

/-- Two functions that agree near the intersection of two closed sets have a common extension. -/
theorem exists_eventuallyEq_nhdsSet {X Y : Type*} [TopologicalSpace X] [NormalSpace X] {K L : Set X}
    (hK : IsClosed K) (hL : IsClosed L) {f g : X → Y} (h : f =ᶠ[𝓝ˢ (K ∩ L)] g) :
    ∃ e : X → Y, e =ᶠ[𝓝ˢ K] f ∧ e =ᶠ[𝓝ˢ L] g := by
  classical
  obtain ⟨U, hU, hKU, hUe⟩ := mem_nhdsSet_iff_exists.1 h
  obtain ⟨P, Q, hP, hQ, hKP, hLQ, hPQ⟩ := normal_separation (hK.sdiff hU) (hL.sdiff hU)
    (disjoint_left.2 fun x hx hx' => hx.2 (hKU ⟨hx.1, hx'.1⟩))
  refine ⟨P.piecewise f g, mem_of_superset ((hU.union hP).mem_nhdsSet.2 fun x hx => ?_) ?_,
    mem_of_superset ((hU.union hQ).mem_nhdsSet.2 fun x hx => ?_) ?_⟩
  · by_cases h : x ∈ U
    exacts [.inl h, .inr (hKP ⟨hx, h⟩)]
  · rintro x (hx | hx)
    · by_cases h : x ∈ P
      · exact piecewise_eq_of_mem _ _ _ h
      · exact (piecewise_eq_of_notMem _ _ _ h).trans (hUe hx).symm
    · exact piecewise_eq_of_mem _ _ _ hx
  · by_cases h : x ∈ U
    exacts [.inl h, .inr (hLQ ⟨hx, h⟩)]
  · rintro x (hx | hx)
    · by_cases h : x ∈ P
      · exact (piecewise_eq_of_mem _ _ _ h).trans (hUe hx)
      · exact piecewise_eq_of_notMem _ _ _ h
    · exact piecewise_eq_of_notMem _ _ _ fun h => disjoint_left.1 hPQ h hx

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]
  [IsManifold (𝓡∂ (3 + 1)) ∞ W] {S A : Set W} {V : ∀ x : W, TangentSpace (𝓡∂ (3 + 1)) x}

/-- **Gluing straight coordinates.**  Two closed sets meet in one interior point of the curve.
Straight coordinates near the first set extend to the second, where they are the given ones followed
by a straight map that is diagonal away from the point. -/
theorem IsFrameAt.exists_gluing [NormalSpace W] {f g : W → E₄} {p : W} (hf : IsFrameAt S A V f p)
    (hg : IsFrameAt S A V g p) (hp : (𝓡∂ (3 + 1)).IsInteriorPoint p) (hpA : p ∈ A)
    (hZ : ∀ᶠ y in 𝓝 p, g y 2 = 0 → g y 3 = 0 → y ∈ S ∧ (g y 1 = 0 → y ∈ A)) {K L : Set W}
    (hK : IsClosed K) (hL : IsClosed L) (hKL : K ∩ L ⊆ {p}) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (e : W → E₄) (G : E₄ → E₄) (k : ℝ → ℝ) (s t : ℝ), e =ᶠ[𝓝ˢ K] f ∧
      e =ᶠ[𝓝ˢ L] (fun y => G (g y)) ∧ (∀ u, IsStraightAt G u) ∧ ContDiff ℝ ∞ k ∧
      (∀ u, deriv k u ≠ 0) ∧ s * s = 1 ∧ t * t = 1 ∧
      ∀ y, δ ≤ |y 0 - g p 0| → G y = !₂[k (y 0), s * y 1, y 2, t * y 3] := by
  obtain ⟨F, hF, hfF⟩ := hf.exists_isStraightAt hg hp hpA hZ
  obtain ⟨G, k, s, t, hG, hk, hk', hs, ht, hGδ, hGs⟩ := hF.exists_extension hδ
  have h1 : f =ᶠ[𝓝 p] fun y => G (g y) := by
    have h2 : Tendsto g (𝓝 p) (𝓝 (axisPoint (g p 0))) := by
      rw [← hg.curve.self_of_nhds hpA]
      exact hg.contMDiffAt.self_of_nhds.continuousAt
    filter_upwards [hfF, h2.eventually hG] with y h3 h4
    exact h3.trans h4.symm
  obtain ⟨e, he, he'⟩ := exists_eventuallyEq_nhdsSet hK hL
    (h1.filter_mono ((nhdsSet_mono hKL).trans nhdsSet_singleton.le))
  exact ⟨e, G, k, s, t, he, he', hGs, hk, hk', hs, ht, hGδ⟩

/-- **Straight coordinates along an arc.**  Straight coordinates at the interior points of an arc,
near a closed set `K₁` at its beginning and near a closed set `K₀` at its end combine to straight
coordinates along the arc.  Near `K₁` they are the given ones, and near `K₀` they are so up to a
change of the first coordinate and two signs. -/
theorem exists_isFrameAt_along [T2Space W] [CompactSpace W] {a : unitInterval → W}
    (ha : Continuous a) (hinj : Function.Injective a) (haA : ∀ t, a t ∈ A)
    (hint : ∀ t, 0 < t → t < 1 → (𝓡∂ (3 + 1)).IsInteriorPoint (a t))
    (hZ : ∀ (g : W → E₄) (t), IsFrameAt S A V g (a t) →
      ∀ᶠ y in 𝓝 (a t), g y 2 = 0 → g y 3 = 0 → y ∈ S ∧ (g y 1 = 0 → y ∈ A))
    (hloc : ∀ t, 0 < t → t < 1 → ∃ g, IsFrameAt S A V g (a t)) {K₁ K₀ : Set W} (hK₁ : IsClosed K₁)
    (hK₀ : IsClosed K₀) (hK : Disjoint K₁ K₀) (hK₁a : ∀ t, a t ∈ K₁ → t = 0)
    (hK₀a : ∀ t, a t ∈ K₀ → t = 1) {f₁ f₀ : W → E₄} (h₁ : IsFrameAt S A V f₁ (a 0))
    (h₀ : IsFrameAt S A V f₀ (a 1)) (h₀c : ∀ y ∈ K₀, ContinuousAt f₀ y ∧ f₀ y 0 = 0)
    (h₀a : ∀ᶠ t in 𝓝 1, f₀ (a t) 0 = 0 → t = 1) :
    ∃ f : W → E₄, (∀ t, IsFrameAt S A V f (a t)) ∧ f =ᶠ[𝓝ˢ K₁] f₁ ∧
      ∃ (k : ℝ → ℝ) (s t : ℝ), ContDiff ℝ ∞ k ∧ (∀ u, deriv k u ≠ 0) ∧ s * s = 1 ∧ t * t = 1 ∧
        f =ᶠ[𝓝ˢ K₀] fun y => !₂[k (f₀ y 0), s * f₀ y 1, f₀ y 2, t * f₀ y 3] := by
  have hev {g : W → E₄} {t : unitInterval} (h : IsFrameAt S A V g (a t)) :
      ∀ᶠ s in 𝓝 t, IsFrameAt S A V g (a s) := (ha.tendsto t).eventually h.eventually
  have hcl (s : Set unitInterval) (hs : IsClosed s) : IsClosed (a '' s) :=
    (hs.isCompact.image ha).isClosed
  -- straight coordinates along a part of the arc
  let P (t : unitInterval) : Prop :=
    ∃ f : W → E₄, f =ᶠ[𝓝ˢ K₁] f₁ ∧ ∀ s ≤ t, IsFrameAt S A V f (a s)
  have hPo : IsOpen {t | P t} := by
    refine isOpen_iff_mem_nhds.2 fun t ⟨f, hf, hft⟩ => ?_
    have h : ∀ᶠ r in 𝓝 t, ∀ s ∈ Icc t r, IsFrameAt S A V f (a s) :=
      (tendsto_const_nhds.Icc tendsto_id).eventually
        (eventually_smallSets_forall.2 (hev (hft t le_rfl)))
    filter_upwards [h] with r hr
    exact ⟨f, hf, fun s hs => (le_total s t).elim (hft s) fun h => hr s ⟨h, hs⟩⟩
  have hP : Ioo 0 1 ⊆ {t | P t} := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset hPo ?_ fun x ⟨hx, hx0, hx1⟩ => ?_
    · have h0 : (0 : unitInterval) ∈ {t | P t} :=
        ⟨f₁, .rfl, fun s hs => le_antisymm hs unitInterval.nonneg' ▸ h₁⟩
      obtain ⟨t, ht0, ht⟩ := exists_Ico_subset_of_mem_nhds (hPo.mem_nhds h0) ⟨1, zero_lt_one⟩
      obtain ⟨r, hr0, hr⟩ := exists_between ht0
      exact ⟨r, ⟨hr0, hr.trans_le unitInterval.le_one'⟩, ht ⟨hr0.le, hr⟩⟩
    · obtain ⟨g, hg⟩ := hloc x hx0 hx1
      have h : ∀ᶠ r in 𝓝 x, ∀ s ∈ Icc r x, IsFrameAt S A V g (a s) :=
        (tendsto_id.Icc tendsto_const_nhds).eventually (eventually_smallSets_forall.2 (hev hg))
      obtain ⟨t, ⟨ht, ht0⟩, f, hf, hft⟩ := mem_closure_iff_nhds.1 hx _ (h.and (lt_mem_nhds hx0))
      rcases le_total x t with hxt | hxt
      · exact ⟨f, hf, fun s hs => hft s (hs.trans hxt)⟩
      · obtain ⟨e, G, -, -, -, he, he', hG, -⟩ := (hft t le_rfl).exists_gluing (ht t ⟨le_rfl, hxt⟩)
          (hint t ht0 (hxt.trans_lt hx1)) (haA t) (hZ g t (ht t ⟨le_rfl, hxt⟩))
          (hK₁.union (hcl _ isClosed_Iic)) (hcl _ isClosed_Icc) (K := K₁ ∪ a '' Iic t)
          (L := a '' Icc t x) (by
            rintro _ ⟨hy | ⟨s, hs, hsr⟩, r, hr, rfl⟩
            · exact absurd (hK₁a r hy) (ht0.trans_le hr.1).ne'
            · rw [hinj hsr] at hs
              rw [le_antisymm hs hr.1]
              rfl) one_pos
        refine ⟨e, (he.filter_mono (nhdsSet_mono subset_union_left)).trans hf, fun s hs => ?_⟩
        rcases le_total s t with hst | hst
        · exact (hft s hst).congr (he.filter_mono (nhds_le_nhdsSet (.inr ⟨s, hst, rfl⟩)))
        · exact ((ht s ⟨hst, hs⟩).comp (haA s) (hG _)).congr
            (he'.filter_mono (nhds_le_nhdsSet ⟨s, ⟨hst, hs⟩, rfl⟩))
  -- the end of the arc
  have h : ∀ᶠ r in 𝓝 1, ∀ s ∈ Icc r 1, IsFrameAt S A V f₀ (a s) :=
    (tendsto_id.Icc tendsto_const_nhds).eventually (eventually_smallSets_forall.2 (hev h₀))
  obtain ⟨l, hl, hl'⟩ := exists_Ioc_subset_of_mem_nhds (h.and h₀a) ⟨0, zero_lt_one⟩
  obtain ⟨t, hlt, ht1⟩ := exists_between hl
  obtain ⟨ht, ht'⟩ := hl' ⟨hlt, ht1.le⟩
  have ht0 : 0 < t := unitInterval.nonneg'.trans_lt hlt
  have hδ : 0 < |f₀ (a t) 0| / 2 := half_pos (abs_pos.2 fun h => ht1.ne (ht' h))
  obtain ⟨f, hf, hft⟩ := hP ⟨ht0, ht1⟩
  obtain ⟨e, G, k, s, r, he, he', hG, hk, hk', hs, hr, hGδ⟩ :=
    (hft t le_rfl).exists_gluing (ht t ⟨le_rfl, ht1.le⟩)
      (hint t ht0 ht1) (haA t) (hZ f₀ t (ht t ⟨le_rfl, ht1.le⟩))
      (hK₁.union (hcl _ isClosed_Iic)) ((hcl _ isClosed_Icc).union hK₀) (K := K₁ ∪ a '' Iic t)
      (L := a '' Icc t 1 ∪ K₀) (by
        rintro _ ⟨hy | ⟨s, hs, rfl⟩, ⟨r, hr, hsr⟩ | hy'⟩
        · exact absurd (hK₁a r (hsr ▸ hy)) (ht0.trans_le hr.1).ne'
        · exact absurd hy' (disjoint_left.1 hK hy)
        · obtain rfl := hinj hsr
          exact congrArg a (le_antisymm hs hr.1)
        · exact absurd (hK₀a s hy') (hs.trans_lt ht1).ne) hδ
  refine ⟨e, fun s => ?_, (he.filter_mono (nhdsSet_mono subset_union_left)).trans hf,
    k, s, r, hk, hk', hs, hr, ?_⟩
  · rcases le_total s t with hst | hst
    · exact (hft s hst).congr (he.filter_mono (nhds_le_nhdsSet (.inr ⟨s, hst, rfl⟩)))
    · exact ((ht s ⟨hst, unitInterval.le_one'⟩).comp (haA s) (hG _)).congr
        (he'.filter_mono (nhds_le_nhdsSet (.inl ⟨s, ⟨hst, unitInterval.le_one'⟩, rfl⟩)))
  · refine (he'.filter_mono (nhdsSet_mono subset_union_right)).trans
      (eventually_nhdsSet_iff_forall.2 fun y hy => ?_)
    have h0 : Continuous fun y : E₄ => |y 0| := by fun_prop
    have h1 : Tendsto (fun y => |f₀ y 0|) (𝓝 y) (𝓝 0) := by
      simpa [ContinuousAt, Function.comp_def, (h₀c y hy).2] using h0.continuousAt.comp (h₀c y hy).1
    filter_upwards [h1.eventually_lt_const hδ] with w hw
    refine hGδ _ ?_
    have h2 := abs_sub_abs_le_abs_sub (f₀ (a t) 0) (f₀ w 0)
    rw [abs_sub_comm] at h2
    linarith

end AdditionalLemmas
