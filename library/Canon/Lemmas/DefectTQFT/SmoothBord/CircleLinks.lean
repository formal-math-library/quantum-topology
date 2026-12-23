/-
The links of the vertices of triangulated surfaces are circles.
-/
import Canon.Lemmas.DefectTQFT.Bord.StarEmbedding
import Canon.Lemmas.DefectTQFT.Gray.Realise.CyclicOrder
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenPart
import Canon.Lemmas.DefectTQFT.SmoothBord.TwoCofaces
import Canon.Lemmas.FurtherTheory.RTDefect.Suspension
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The links of the vertices of triangulated surfaces

Where a labelled complex with signs is an oriented topological surface, the link of a vertex is a
circle, whose vertices come in a cyclic order.

## Main results

* `DefectTQFT.StratifiedComplex.nonempty_space_link`: links are not empty in manifolds of positive
  dimension.
* `DefectTQFT.StratifiedComplex.preconnectedSpace_link`: links are connected where small
  neighbourhoods of the vertex stay connected without it.
* `DefectTQFT.StratifiedComplex.HasTwoCofaces.exists_isSignedPair`: a vertex of the link has a
  neighbour on each side.
* `DefectTQFT.StratifiedComplex.nonempty_cyclicOrder_link`
-/

open Set Filter Topology SignedModel
open scoped unitInterval

universe u

namespace DefectTQFT.StratifiedComplex

/-- A point with a coordinate one is a vertex. -/
private theorem eq_single_of_apply_eq_one {n c : ℕ} {L : Fin (n + 1) → Type u}
    {P : StratifiedComplex L c} {x : P.Space} {a : ℕ} (h : x.1 a = 1) :
    x.1 = Pi.single a 1 := by
  have hs : ∑ i ∈ P.vertexFinset, x.1 i = 1 := x.2.2.2.2
  have hP (i : ℕ) (hi : x.1 i ≠ 0) : i ∈ P.vertexFinset :=
    by_contra fun h' => hi (x.2.2.1 i h')
  funext l
  rcases eq_or_ne l a with rfl | hl
  · rw [h, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hl]
    by_contra h0
    have h' := Finset.sum_le_sum_of_subset_of_nonneg (f := x.1) (Finset.insert_subset (hP l h0)
      (Finset.singleton_subset_iff.2 (hP a (h.trans_ne one_ne_zero)))) fun i _ _ => x.2.1 i
    rw [hs, Finset.sum_pair hl, h] at h'
    exact h0 (le_antisymm (by linarith) (x.2.1 l))

/-- The link of a vertex is not empty where the complex is a manifold of positive dimension. -/
theorem nonempty_space_link {n c k : ℕ} {L : Fin (n + 1) → Type u} {Q : StratifiedComplex L c}
    {X : Type*} [TopologicalSpace X] {f : X → Q.Space} (hf : IsOpenEmbedding f)
    {C : Set (Fin (k + 1) → ℝ)} {e : OpenPartialHomeomorph X (SignedModel C)} {x : X}
    (hx : x ∈ e.source) (hi : ((e x).2 : Fin (k + 1) → ℝ) ∈ interior C) {v : ℕ}
    (hv : (f x).1 = Pi.single v 1) : Nonempty (Q.link v).Space := by
  obtain ⟨U, γ, hU, hzU, hc, hγ, hγe⟩ := exists_localInverse hx hi
  have h1 : ContinuousAt (fun p => (f (γ p)).1 v) (e x).2 :=
    ((continuous_apply v).comp continuous_subtype_val).continuousAt.comp
      (hf.continuous.continuousAt.comp (hc.continuousAt (hU.mem_nhds hzU)))
  have h2 : (f (γ (e x).2)).1 v = 1 := by rw [hγe x hx rfl, hv, Pi.single_eq_same]
  obtain ⟨p, ⟨hpv, hpU⟩, hp⟩ := (((h1.eventually (lt_mem_nhds (h2 ▸ zero_lt_one))).and
    (hU.mem_nhds hzU)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := {((e x).2 : Fin (k + 1) → ℝ)}ᶜ))).exists
  obtain ⟨z, -⟩ := exists_rayPoint_eq (f (γ p)) hpv fun h3 => hp <| by
    have h4 : f (γ p) = f x := Subtype.ext ((val_eq_single_of_apply_eq_one h3).trans hv.symm)
    rw [mem_singleton_iff, ← (hγ p hpU).2, hf.injective h4]
  exact ⟨z⟩

/-- The link of a vertex is connected if small neighbourhoods of the vertex stay connected without
it. -/
theorem preconnectedSpace_link {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}
    {v : ℕ} {x : P.Space} (hx : x.1 = Pi.single v 1)
    (h : ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V \ {x})) :
    PreconnectedSpace (P.link v).Space := by
  have hc : Continuous fun y : P.Space => y.1 v := (continuous_apply v).comp continuous_subtype_val
  obtain ⟨V, hV, hVU, hVx⟩ := h {y | 0 < y.1 v}
    ((isOpen_lt continuous_const hc).mem_nhds (by simp [hx]))
  let m (q : (P.link v).Space × {t : I // t ≠ 0}) : P.Space := rayPoint q.1 q.2.1
  have hm : IsEmbedding m := isEmbedding_rayPoint
  have hmV : m '' (m ⁻¹' (V \ {x})) = V \ {x} := by
    refine image_preimage_eq_of_subset fun y hy => ?_
    obtain ⟨z, t, h0, -, -, e⟩ := exists_rayPoint_eq y (hVU hy.1) fun h1 =>
      hy.2 (Subtype.ext ((val_eq_single_of_apply_eq_one h1).trans hx.symm))
    exact ⟨(z, ⟨t, h0⟩), e⟩
  have h1 := (hm.isInducing.isPreconnected_image.1 (hmV.symm ▸ hVx)).image Prod.fst
    continuous_fst.continuousOn
  refine ⟨?_⟩
  convert h1
  refine (eq_univ_of_forall fun z => ?_).symm
  have h2 : Tendsto (fun t : I => rayPoint z t) (𝓝[>] 0) (𝓝 x) := by
    have h3 := (continuous_rayPoint.comp (Continuous.prodMk_right z)).tendsto 0
    have h4 : rayPoint z 0 = x := Subtype.ext ((ray_zero v _).trans hx.symm)
    exact (h4 ▸ h3 : Tendsto (fun t : I => rayPoint z t) (𝓝 0) (𝓝 x)).mono_left nhdsWithin_le_nhds
  have : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  obtain ⟨t, htV, ht0⟩ := ((h2.eventually hV).and self_mem_nhdsWithin).exists
  refine ⟨(z, ⟨t, ne_of_gt ht0⟩), ⟨htV, fun h5 => ?_⟩, rfl⟩
  have h6 := congrArg (fun y : P.Space => y.1 v) h5
  have h7 : (0 : ℝ) < t := ht0
  simp only [hx, Pi.single_eq_same] at h6
  linarith [(rayPoint_apply_self z t).symm.trans h6]

/-- A ball without its centre is connected. -/
theorem isPreconnected_ball_diff_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : 1 < Module.rank ℝ E) (x : E) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball x r \ {x}) := by
  let b := OpenPartialHomeomorph.univBall x r
  have hs : b.source = univ := OpenPartialHomeomorph.univBall_source x r
  have hb : b '' {0}ᶜ = Metric.ball x r \ {x} := by
    rw [compl_eq_univ_sdiff, (b.injOn.mono hs.ge).image_sdiff_subset (subset_univ _), ← hs,
      b.image_source_eq_target, OpenPartialHomeomorph.univBall_target x hr, image_singleton,
      OpenPartialHomeomorph.univBall_apply_zero]
  rw [← hb]
  exact (isConnected_compl_singleton_of_one_lt_rank h 0).isPreconnected.image _
    (b.continuousOn.mono (hs ▸ subset_univ _))

/-- Points with a chart of dimension at least two have small neighbourhoods that stay connected
without the point. -/
theorem exists_isPreconnected_diff_singleton {k : ℕ} (hk : 1 < k) {C : Set (Fin k → ℝ)}
    {Z : Type*} [TopologicalSpace Z] {e : OpenPartialHomeomorph Z (SignedModel C)} {z : Z}
    (hz : z ∈ e.source) (hi : ((e z).2 : Fin k → ℝ) ∈ interior C) {N : Set Z} (hN : N ∈ 𝓝 z) :
    ∃ V ∈ 𝓝 z, V ⊆ N ∧ IsPreconnected (V \ {z}) := by
  obtain ⟨U, γ, hU, hzU, hc, hγ, hγe⟩ := exists_localInverse hz hi
  obtain ⟨M, hMN, hM, hzM⟩ := mem_nhds_iff.1 hN
  have hγz : γ (e z).2 = z := hγe z hz rfl
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (hc.isOpen_inter_preimage hU hM) _
    ⟨hzU, by rwa [mem_preimage, hγz]⟩
  have hinj : InjOn γ (Metric.ball ((e z).2 : Fin k → ℝ) r) := fun p hp q hq h => by
    rw [← (hγ p (hrU hp).1).2, ← (hγ q (hrU hq).1).2, h]
  refine ⟨γ '' Metric.ball ((e z).2 : Fin k → ℝ) r, ?_, ?_, ?_⟩
  · have := image_mem_nhds_of_chart (e := e) Metric.isOpen_ball (hc.mono fun p hp => (hrU hp).1)
      hinj (Metric.mem_ball_self hr) (hγz.symm ▸ hz)
    rwa [hγz] at this
  · rintro _ ⟨p, hp, rfl⟩
    exact hMN (hrU hp).2
  · have h1 : γ '' Metric.ball ((e z).2 : Fin k → ℝ) r \ {z} =
        γ '' (Metric.ball ((e z).2 : Fin k → ℝ) r \ {((e z).2 : Fin k → ℝ)}) := by
      rw [hinj.image_sdiff_subset (singleton_subset_iff.2 (Metric.mem_ball_self hr)),
        image_singleton, hγz]
    rw [h1]
    exact (isPreconnected_ball_diff_singleton (by simpa using hk) _ hr).image _
      (hc.mono fun p hp => (hrU hp.1).1)

/-- The cofaces of a vertex are the vertices of its link. -/
theorem isCoface_underlying_iff {n c : ℕ} {L : Fin (n + 1) → Type u} {S : StratifiedComplex L c}
    {b d : ℕ} (hb : b ∈ S.vertices) :
    S.underlying.IsCoface {b} d ↔ d ∈ (S.link b).vertices := by
  rw [mem_vertices_link, IsCoface, Finset.mem_singleton, eq_comm, ne_eq, Finset.pair_comm]
  refine and_congr_right fun _ => ?_
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (show (S.label {b}).isSome from hb)
  cases hd : S.label {b, d} <;> simp [underlying, hy, hd, mem_faces]

/-- All strata of the underlying manifold are top. -/
theorem labelAt_underlying {n c : ℕ} {L : Fin (n + 1) → Type u} {S : StratifiedComplex L c}
    (y : S.underlying.Space) : S.underlying.labelAt y = some ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (mem_faces.1 y.2.2.2.1)
  obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 hz
  exact hz

section Pairs

variable {n : ℕ} {L : Fin (n + 2) → Type u} {S : StratifiedComplex L n} {b : ℕ}

/-- Their signs in the link are opposite to those as cofaces. -/
theorem orient_link_eq_neg_cofaceSign {d : ℕ} (hd : d ∈ (S.link b).vertices) :
    (S.link b).orient {d} = -S.underlying.cofaceSign {b} d := by
  obtain ⟨hdb, hf⟩ := mem_vertices_link.1 hd
  have hT : S.underlying.IsTop {d, b} := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hf)
    rw [Finset.pair_comm] at hy
    exact ⟨⟨Fin.last _, ⟨⟨⟩, rfl⟩⟩, by simp [underlying, hy],
      by simp [Finset.card_pair hdb.symm]; omega⟩
  have hT' : (S.link b).IsTop {d} := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hd
    exact (eq_singleton_of_label hy).2.2
  rw [cofaceSign_eq, (FieldTheoryResults.RTDefect.isTop_of_underlying hT).2, orient_link hT',
    shuffleSign_singleton_swap hdb, mul_neg, neg_neg, Finset.pair_comm]

/-- A vertex of a circle with two cofaces has a neighbour on each side. -/
theorem HasTwoCofaces.exists_isSignedPair (hb : b ∈ S.vertices)
    (h : S.underlying.HasTwoCofaces {b}) : ∃ Λ, IsSignedPair (S.link b) Λ := by
  obtain ⟨a, a', -, hiff, hsign⟩ := h
  have hface (d : ℕ) := isCoface_underlying_iff (d := d) hb
  have horient {d : ℕ} (hd : S.underlying.IsCoface {b} d) :=
    orient_link_eq_neg_cofaceSign ((hface d).1 hd)
  have key {c c' : ℕ} (hc : ∀ d, S.underlying.IsCoface {b} d ↔ d = c ∨ d = c')
      (hs : S.underlying.cofaceSign {b} c' = -S.underlying.cofaceSign {b} c) {τ : ℤˣ}
      (hτ : S.underlying.cofaceSign {b} c = -τ) :
      ∃ y v, (S.link b).label {v} = some y ∧ (S.link b).orient {v} = τ ∧
        ∀ w ∈ (S.link b).vertices, (S.link b).orient {w} = τ → w = v := by
    have hcc := (hc c).2 (.inl rfl)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((hface c).1 hcc)
    refine ⟨y, c, hy, by rw [horient hcc, hτ, neg_neg], fun w hw hwτ => ?_⟩
    have hwc := (hface w).2 hw
    refine ((hc w).1 hwc).resolve_right fun h => ?_
    subst h
    rw [horient hwc, hs, hτ, neg_neg] at hwτ
    exact units_ne_neg_self τ hwτ.symm
  have h (τ : ℤˣ) : ∃ y v, (S.link b).label {v} = some y ∧ (S.link b).orient {v} = τ ∧
      ∀ w ∈ (S.link b).vertices, (S.link b).orient {w} = τ → w = v := by
    rcases Int.units_eq_one_or (S.underlying.cofaceSign {b} a * τ) with h | h
    · refine key (fun d => (hiff d).trans or_comm) (by rw [hsign, neg_neg]) ?_
      rw [hsign, ← mul_one τ, ← h, mul_comm _ τ, ← mul_assoc, Int.units_mul_self, one_mul]
    · refine key hiff hsign ?_
      rw [← mul_neg_one τ, ← h, mul_comm _ τ, ← mul_assoc, Int.units_mul_self, one_mul]
  choose Λ w hw using h
  exact ⟨Λ, fun τ => ⟨w τ, hw τ⟩⟩

end Pairs

/-- **The link of a vertex of an oriented triangulated surface is a circle.** -/
theorem nonempty_cyclicOrder_link {L : Fin 4 → Type u} {Q : StratifiedComplex L 1} {X : Type*}
    [TopologicalSpace X] {f : X → Q.Space} (hf : IsOpenEmbedding f) {C : Set (Fin 2 → ℝ)}
    {e : OpenPartialHomeomorph X (SignedModel C)} (he : Q.IsOriented f e) {x : X}
    (hx : x ∈ e.source) (hi : ((e x).2 : Fin 2 → ℝ) ∈ interior C) {v : ℕ}
    (hv : (f x).1 = Pi.single v 1) : Nonempty (CyclicOrder (Q.link v)) := by
  have hx1 : Q.support (f x).1 = {v} := by
    ext u
    rw [← ne_zero_iff_mem_support, hv]
    simp [Pi.single_apply]
  have hb (b : ℕ) (hb : b ∈ (Q.link v).vertices) :
      (Q.link v).underlying.HasTwoCofaces {b} := by
    obtain ⟨hvb, -, hface⟩ := mem_faces_link.1 hb
    rw [Finset.mem_singleton] at hvb
    have h1 := frequently_support_eq hface (x := f x) (by simp [hx1])
    rw [← hf.map_nhds_eq, frequently_map] at h1
    have hex : Tendsto (fun y => ((e y).2 : Fin 2 → ℝ)) (𝓝 x) (𝓝 (e x).2) :=
      (continuous_subtype_val.comp continuous_snd).continuousAt.comp (e.continuousAt hx)
    obtain ⟨y, hy, hye, hyi⟩ := (h1.and_eventually ((e.open_source.eventually_mem hx).and
      (hex.eventually (isOpen_interior.eventually_mem hi)))).exists
    have hy' : Q.underlying.support (Q.underlyingSpace (f y)).1 = {v, b} :=
      (FieldTheoryResults.RTDefect.support_underlying Q _).trans hy
    have h2 := IsOriented.hasTwoCofaces (isPart_underlying hf)
      ((isOriented_underlying_iff rfl).2 he) hye hyi
      (.of_forall fun z => by simp only [labelAt_underlying])
      (by rw [Function.comp_apply, hy', Finset.card_pair hvb])
    rw [Function.comp_apply, hy'] at h2
    have h3 := (sameCofaces_link (K := Q.underlying) (f := {v, b}) (v := v)
      (by rw [← hy']; exact labelAt_underlying _) (by simp) (by simp [Finset.card_pair hvb])
      (by simp [hvb])).symm.hasTwoCofaces h2
    rwa [link_underlying, Finset.erase_insert (by simpa using hvb)] at h3
  refine exists_cyclicOrder_of_isSignedPair (preconnectedSpace_link hv fun N hN => ?_) ?_
    fun b => (hb b b.2).exists_isSignedPair b.2
  · obtain ⟨V, hV, hVN, hVx⟩ := exists_isPreconnected_diff_singleton one_lt_two hx hi
      (hf.continuous.continuousAt hN)
    refine ⟨f '' V, hf.image_mem_nhds.2 hV, image_subset_iff.2 hVN, ?_⟩
    rw [← image_singleton, ← image_sdiff hf.injective]
    exact hVx.image f hf.continuous.continuousOn
  · obtain ⟨z⟩ := nonempty_space_link hf hx hi hv
    obtain ⟨u, hu⟩ := nonempty_of_mem_faces z.2.2.2.1
    exact ⟨u, mem_vertices_of_mem z.2.2.2.1 hu⟩

end DefectTQFT.StratifiedComplex
