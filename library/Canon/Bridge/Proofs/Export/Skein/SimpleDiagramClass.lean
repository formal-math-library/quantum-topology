/-
The class of the tangle of a simple diagram by lifts on a model.
-/
import Canon.Bridge.Proofs.Export.Skein.SimpleCurves
import Canon.Bridge.Proofs.MullerSkein.Exchange
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpanningRelations
import Canon.Lemmas.Skein.MullerTransport.BraceletClass
import Canon.Lemmas.Skein.TanglePieceCount

/-!
# The class of the tangle of a simple diagram

When the marked points are on the boundary the curves of the tangle of a simple diagram meet the
boundary only at their ends, and the ends at one marked point have heights more than a band apart:
otherwise one band would reach along two curves.  So the tangle is the image of a lift of the
irreducible diagram of a model, and its class is a power of the parameter times that of the
diagram.

## Main results

* `Export.IsSimpleDiagramTangle.exists_curves`
* `Export.IsSimpleDiagramTangle.exists_eq_smul_liftValue`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Export

open _root_.Skein _root_.Skein.HomotopicMulticurves

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S}
  {T : MarkedTangle (𝓡∂ 2) (U : Set S)ᶜ} {n : ℕ}
  {c : Fin n → MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ}

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A point over a boundary point is on the boundary of the thickened surface. -/
lemma mem_boundary_prod_iff {p : S × ℝ} :
    p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 ∈ (𝓡∂ 2).boundary S :=
  TangleStack.mem_boundary_prod_real_iff

/-- **The curves of the tangle of a simple diagram are curves of a diagram.** -/
theorem IsSimpleDiagramTangle.exists_curves {loop : Fin n → Bool} {x : Fin n → ℝ → S}
    (h : IsSimpleDiagramTangle T loop x) :
    ∃ c : Fin n → MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ,
      loop = (fun i => (c i).loop) ∧ x = (fun i => (c i).toFun) ∧ IsDiagramCurves c := by
  obtain ⟨⟨c, hcx, hsimple, htrans⟩, η, r, hr, -, hT⟩ := h
  obtain rfl : loop = fun i => (c i).loop := funext fun i => (hcx i).1.symm
  obtain rfl : x = fun i => (c i).toFun := funext fun i => (hcx i).2.symm
  refine ⟨c, rfl, rfl, hsimple, htrans, fun i t ht => ?_⟩
  by_contra hint
  rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint, not_not] at hint
  obtain ⟨n', m, c', a, σ, hpar, hB, -⟩ := T.2
  have htd : t ∈ MarkedCurve.domain (c i).loop := by
    cases hl : (c i).loop
    · obtain ht' := ht.resolve_left (by simp [hl])
      simp [MarkedCurve.domain, ht'.1.le, ht'.2.le]
    · simp [MarkedCurve.domain]
  have hmem : verticalBand (c i).toFun (η i) r (t, 0) ∈ T.1.1 :=
    hT ▸ mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨htd, by norm_num, by norm_num⟩⟩
  rw [hB] at hmem
  obtain ⟨k, t', ht', s, hs, e⟩ :=
    hpar.exists_end_of_mem_boundary hmem (mem_boundary_prod_iff.2 hint)
  refine (c i).2.2.2.2.2.2 t ht ?_
  have h1 := (hpar.2.1 k t' ht' s hs).1
  rwa [congrArg Prod.fst e] at h1

/-- The third of an arc at one of its ends. -/
def endThird (b : Bool) : Set ℝ := bif b then Icc (2 / 3) 1 else Icc 0 (1 / 3)

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- A third is within the parameters. -/
lemma endThird_subset (b : Bool) : endThird b ⊆ Icc 0 1 := by
  cases b
  · exact Icc_subset_Icc le_rfl (by norm_num)
  · exact Icc_subset_Icc (by norm_num) le_rfl

/-- The part of a curve near one of its ends. -/
def endPiece (c : Fin n → MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ) (e : Fin n × Bool) : Set S :=
  if (c e.1).loop then ∅ else (c e.1).toFun '' endThird e.2

/-- The parameters of a curve away from its ends. -/
def middleParams (l : Bool) : Set ℝ := bif l then Icc 0 1 else Icc (1 / 3) (2 / 3)

/-- A part near an end is compact. -/
lemma isCompact_endPiece (e : Fin n × Bool) : IsCompact (endPiece c e) := by
  rw [endPiece]
  split_ifs with hl
  · exact isCompact_empty
  · refine (show IsCompact (endThird e.2) by
      cases e.2 <;> exact isCompact_Icc).image_of_continuousOn
      ((c e.1).2.2.2.1.continuousOn.mono ?_)
    exact (endThird_subset e.2).trans
      (show MarkedCurve.domain (c e.1).loop = Icc (0 : ℝ) 1 by
        simp [MarkedCurve.domain, hl]).superset

/-- The middle of a curve is compact. -/
lemma isCompact_middle (i : Fin n) :
    IsCompact ((c i).toFun '' middleParams (c i).loop) := by
  refine (show IsCompact (middleParams (c i).loop) by
    cases (c i).loop <;> exact isCompact_Icc).image_of_continuousOn
      ((c i).2.2.2.1.continuousOn.mono ?_)
  rcases Bool.eq_false_or_eq_true (c i).loop with hl | hl
  · exact (subset_univ _).trans
      (show MarkedCurve.domain (c i).loop = (univ : Set ℝ) by
        simp [MarkedCurve.domain, hl]).superset
  · refine Subset.trans ?_ (show MarkedCurve.domain (c i).loop = Icc (0 : ℝ) 1 by
      simp [MarkedCurve.domain, hl]).superset
    rw [show middleParams (c i).loop = Icc (1 / 3 : ℝ) (2 / 3) by simp [middleParams, hl]]
    exact Icc_subset_Icc (by norm_num) (by norm_num)

/-- An unmarked point of a curve is in the middle or near an end. -/
lemma mem_endPiece_of_notMem {i : Fin n} {t : ℝ} (ht : t ∈ MarkedCurve.domain (c i).loop)
    (h : (c i).toFun t ∉ (c i).toFun '' middleParams (c i).loop) :
    ∃ b, (c i).toFun t ∈ endPiece c (i, b) := by
  cases hl : (c i).loop
  · rw [hl] at ht h
    simp only [MarkedCurve.domain, Bool.false_eq_true, if_false] at ht
    rcases le_or_gt t (1 / 3) with h1 | h1
    · exact ⟨false, by rw [endPiece, if_neg (by simp [hl])]; exact ⟨t, ⟨ht.1, h1⟩, rfl⟩⟩
    · rcases le_or_gt t (2 / 3) with h2 | h2
      · exact absurd ⟨t, (⟨h1.le, h2⟩ : t ∈ Icc (1 / 3 : ℝ) (2 / 3)), rfl⟩ h
      · exact ⟨true, by rw [endPiece, if_neg (by simp [hl])]; exact ⟨t, ⟨h2.le, ht.2⟩, rfl⟩⟩
  · refine absurd ?_ h
    refine ⟨Int.fract t, ?_, ?_⟩
    · rw [hl]; exact ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    · have h' := ((c i).2.1 hl).sub_int_mul_eq ⌊t⌋ (x := t)
      rwa [mul_one] at h'

/-- Unmarked points near two different ends are different. -/
lemma eq_of_mem_endPiece (hc : IsDiagramCurves c) {e e' : Fin n × Bool} {y : S}
    (hy : y ∉ (U : Set S)ᶜ) (he : y ∈ endPiece c e) (he' : y ∈ endPiece c e') : e = e' := by
  obtain ⟨i, b⟩ := e
  obtain ⟨j, b'⟩ := e'
  rw [endPiece] at he he'
  by_cases hi : (c i).loop = true
  · rw [if_pos hi] at he; exact he.elim
  by_cases hj : (c j).loop = true
  · rw [if_pos hj] at he'; exact he'.elim
  rw [if_neg hi] at he
  rw [if_neg hj] at he'
  obtain ⟨t, ht, rfl⟩ := he
  obtain ⟨t', ht', e⟩ := he'
  have hin : ∀ {k : Fin n} {u : ℝ} {d : Bool}, (c k).loop = false → u ∈ endThird d →
      (c k).toFun u ∉ (U : Set S)ᶜ → u ∈ Ioo (0 : ℝ) 1 := fun {k u d} hk hu hm => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (endThird_subset d hu) with rfl | rfl | h
    exacts [absurd ((c k).2.2.2.2.2.1 hk).1 hm, absurd ((c k).2.2.2.2.2.1 hk).2 hm, h]
  simp only [Bool.not_eq_true] at hi hj
  have ht1 := hin hi ht hy
  have ht2 := hin hj ht' (e.symm ▸ hy)
  obtain ⟨rfl, k, hk⟩ := hc.eq_and_period (.inr ht1) (.inr ht2) e.symm
  have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht1.1, ht2.2]
  have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [ht1.2, ht2.1]
  rw [Int.cast_lt] at h1 h2
  rw [show k = 0 by omega, Int.cast_zero, add_zero] at hk
  subst hk
  cases b <;> cases b' <;> simp only [endThird, cond_false, cond_true, mem_Icc] at ht ht' <;>
    first
    | rfl
    | exact absurd ht.1 (by linarith [ht'.1, ht'.2, ht.2])

/-- **Ends at one marked point are more than a band apart.** -/
theorem end_gap [T2Space S] (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) (hc : IsDiagramCurves c)
    {η : Fin n → ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hη : ∀ i, ContinuousOn (η i) (MarkedCurve.domain (c i).loop))
    (hT : T.1.1 = ⋃ i, verticalBand (c i).toFun (η i) r ''
      (MarkedCurve.domain (c i).loop ×ˢ Icc (-1) 1))
    {i j : Fin n} (hi : (c i).loop = false) (hj : (c j).loop = false) {b b' : Bool}
    (e : (c i).toFun (endParam b) = (c j).toFun (endParam b')) (hne : ¬(i = j ∧ b = b')) :
    2 * r < |η i (endParam b) - η j (endParam b')| := by
  classical
  by_contra hle
  rw [not_lt, abs_le] at hle
  set x := (c i).toFun (endParam b) with hx
  set h₀ := (η i (endParam b) + η j (endParam b')) / 2 with hh₀
  have hxM : x ∈ (U : Set S)ᶜ := by
    cases b
    exacts [((c i).2.2.2.2.2.1 hi).1, ((c i).2.2.2.2.2.1 hi).2]
  have hxb : x ∈ (𝓡∂ 2).boundary S := hb hxM
  obtain ⟨n', m, c', a, σ, hpar, hB, -⟩ := T.2
  have hband : ∀ {l t s}, t ∈ MarkedCurve.domain (c l).loop → s ∈ Icc (-1 : ℝ) 1 →
      verticalBand (c l).toFun (η l) r (t, s) ∈ bandSystemSet c' a := fun ht hs =>
    hB ▸ hT ▸ mem_iUnion.2 ⟨_, mem_image_of_mem _ ⟨ht, hs⟩⟩
  have hdom : ∀ {l}, (c l).loop = false → MarkedCurve.domain (c l).loop = Icc (0 : ℝ) 1 :=
    fun hl => by simp [MarkedCurve.domain, hl]
  have hend : ∀ d : Bool, endParam d ∈ Icc (0 : ℝ) 1 := fun d => by cases d <;> simp [endParam]
  have key : ∀ {l : Fin n} {d : Bool}, (c l).loop = false → (c l).toFun (endParam d) = x →
      |h₀ - η l (endParam d)| ≤ r →
      ∃ s ∈ Icc (-1 : ℝ) 1, verticalBand (c l).toFun (η l) r (endParam d, s) = (x, h₀) := by
    intro l d hl hlx hh
    rw [abs_le] at hh
    refine ⟨(h₀ - η l (endParam d)) / r, ⟨?_, ?_⟩, Prod.ext hlx ?_⟩
    · rw [le_div_iff₀ hr]; linarith
    · rw [div_le_iff₀ hr]; linarith
    · show η l (endParam d) + r * _ = h₀
      field_simp
      ring
  obtain ⟨si, hsi, hqi⟩ := key hi rfl (abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨sj, hsj, hqj⟩ := key hj e.symm (abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨k, t₀, ht₀, s₀, hs₀, hq⟩ := hpar.exists_end_of_mem_boundary
    (hqi ▸ hband (by rw [hdom hi]; exact hend b) hsi : (x, h₀) ∈ bandSystemSet c' a)
    (mem_boundary_prod_iff.2 hxb)
  have hp₀ : (t₀, s₀) ∈ bandRect := ⟨by rcases ht₀ with rfl | rfl <;> simp, hs₀⟩
  -- the middles of the curves are away from the point
  set W : Set S := (⋃ l, (c l).toFun '' middleParams (c l).loop)ᶜ with hW
  have hWopen : IsOpen W :=
    (isClosed_iUnion_of_finite fun l => (isCompact_middle l).isClosed).isOpen_compl
  have hxW : x ∈ W := by
    simp only [hW, mem_compl_iff, mem_iUnion, not_exists]
    rintro l ⟨u, hu, hux⟩
    rw [← hux] at hxM
    refine (c l).2.2.2.2.2.2 u ?_ hxM
    rcases Bool.eq_false_or_eq_true (c l).loop with hl | hl
    · exact .inl hl
    · rw [hl] at hu
      exact .inr ⟨lt_of_lt_of_le (by norm_num) hu.1, lt_of_le_of_lt hu.2 (by norm_num)⟩
  -- a box about the end of the band through the point
  have hev : ∀ᶠ p in 𝓝[bandRect] (t₀, s₀), (a k p).1 ∈ W := by
    refine ((hpar.1.2.1 k).continuousOn.continuousWithinAt hp₀).fst.eventually_mem
      (hWopen.mem_nhds ?_)
    show (a k (t₀, s₀)).1 ∈ W
    rw [hq]; exact hxW
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set V : Set (ℝ × ℝ) := (Metric.ball t₀ δ ∩ Ioo 0 1) ×ˢ (Metric.ball s₀ δ ∩ Icc (-1) 1) with hV
  have hVrect : V ⊆ Metric.ball (t₀, s₀) δ ∩ bandRect := fun p hp =>
    ⟨by rw [← ball_prod_same]; exact ⟨hp.1.1, hp.2.1⟩, Ioo_subset_Icc_self hp.1.2, hp.2.2⟩
  have hVpre : IsPreconnected ((fun p => (a k p).1) '' V) :=
    (((convex_ball t₀ δ).inter (convex_Ioo 0 1)).isPreconnected.prod
      ((convex_ball s₀ δ).inter (convex_Icc (-1) 1)).isPreconnected).image _
      (continuous_fst.comp_continuousOn
        ((hpar.1.2.1 k).continuousOn.mono fun p hp => (hVrect hp).2))
  have hVsub : ∀ y ∈ (fun p => (a k p).1) '' V, y ∉ (U : Set S)ᶜ ∧ ∃ e', y ∈ endPiece c e' := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hball, hrect⟩ := hVrect hp
    have hnb : a k p ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := fun hbd => by
      rcases (hpar.1.2.2.2.2.1 k p hrect).1 hbd with h | h <;> have := hp.1.2 <;> rw [h] at this
      exacts [lt_irrefl _ this.1, lt_irrefl _ this.2]
    have hU : (a k p).1 ∉ (U : Set S)ᶜ := fun hm => hnb (mem_boundary_prod_iff.2 (hb hm))
    have hmem : a k p ∈ T.1.1 := hB ▸ Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ hrect⟩)
    rw [hT] at hmem
    obtain ⟨l, ⟨t, s⟩, hts, hl⟩ := mem_iUnion.1 hmem
    have hlt : (c l).toFun t = (a k p).1 := congrArg Prod.fst hl
    obtain ⟨d, hd⟩ := mem_endPiece_of_notMem hts.1 fun hmid =>
      (hδW ⟨hball, hrect⟩ : (a k p).1 ∈ W) (mem_iUnion.2 ⟨l, hlt ▸ hmid⟩)
    rw [hlt] at hd
    exact ⟨hU, (l, d), hd⟩
  -- the rest of the bands is away from the point
  set G : Set (S × ℝ) := (⋃ k', ⋃ (_ : k' ≠ Sum.inr k), tangleBand c' a k') ∪
    a k '' (bandRect \ Metric.ball (t₀, s₀) δ) with hG
  have hGc : IsClosed G := by
    refine IsClosed.union (isClosed_iUnion_of_finite fun k' =>
      isClosed_iUnion_of_finite fun _ => hpar.isClosed_tangleBand k') ?_
    exact (((isCompact_Icc.prod isCompact_Icc : IsCompact bandRect).diff
      Metric.isOpen_ball).image_of_continuousOn
      ((hpar.1.2.1 k).continuousOn.mono sdiff_subset)).isClosed
  have hqG : (x, h₀) ∉ G := by
    rintro (h | ⟨p, hp, hp'⟩)
    · simp only [mem_iUnion] at h
      obtain ⟨k', hk', h'⟩ := h
      exact Set.disjoint_left.1 (hpar.pairwise_disjoint_tangleBand hk') h'
        ⟨_, hp₀, hq⟩
    · obtain ⟨-, rfl⟩ := hpar.1.2.2.2.1 k k p hp.1 _ hp₀ (hp'.trans hq.symm)
      exact hp.2 (Metric.mem_ball_self hδ)
  have meets : ∀ {l : Fin n} {d : Bool} {s : ℝ}, (c l).loop = false → s ∈ Icc (-1 : ℝ) 1 →
      verticalBand (c l).toFun (η l) r (endParam d, s) = (x, h₀) →
      ∃ y ∈ (fun p => (a k p).1) '' V, y ∈ endPiece c (l, d) := by
    intro l d s hl hs hls
    have hcont : ContinuousWithinAt (fun t => verticalBand (c l).toFun (η l) r (t, s))
        (Icc 0 1) (endParam d) :=
      ((hdom hl ▸ (c l).2.2.2.1.continuousOn).prodMk
        ((hdom hl ▸ hη l).add continuousOn_const)).continuousWithinAt (hend d)
    have : (𝓝[Ioo (0 : ℝ) 1] endParam d).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo zero_ne_one]; exact hend d)
    have hev1 : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] endParam d,
        verticalBand (c l).toFun (η l) r (t, s) ∈ Gᶜ :=
      (hcont.mono Ioo_subset_Icc_self).eventually_mem
        (hGc.isOpen_compl.mem_nhds (show verticalBand (c l).toFun (η l) r (endParam d, s) ∈ Gᶜ by
          rw [hls]; exact hqG))
    have hev2 : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] endParam d, t ∈ endThird d := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (endParam d) (by norm_num : (0 : ℝ) < 1 / 3))]
        with t ht ht'
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht'
      cases d <;> simp only [endParam, endThird, cond_false, cond_true, mem_Icc] at ht' ⊢ <;>
        exact ⟨by linarith [ht.1, ht'.1], by linarith [ht.2, ht'.2]⟩
    obtain ⟨t, ⟨htG, ht3⟩, ht⟩ := ((hev1.and hev2).and self_mem_nhdsWithin).exists
    have hmem := hband (l := l) (t := t) (s := s) (by rw [hdom hl]; exact Ioo_subset_Icc_self ht) hs
    rw [bandSystemSet_eq_iUnion_tangleBand] at hmem
    obtain ⟨k', hk'⟩ := mem_iUnion.1 hmem
    obtain rfl : k' = Sum.inr k := by
      by_contra hkk
      exact htG (Or.inl (mem_iUnion₂.2 ⟨k', hkk, hk'⟩))
    obtain ⟨p, hp, hpe⟩ := hk'
    have hball : p ∈ Metric.ball (t₀, s₀) δ := by
      by_contra hpb
      exact htG (Or.inr ⟨p, ⟨hp, hpb⟩, hpe⟩)
    have hlt : (a k p).1 = (c l).toFun t := congrArg Prod.fst hpe
    have hp1 : p.1 ∈ Ioo (0 : ℝ) 1 := by
      have hint := hc.interior l t (.inr ht)
      rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint] at hint
      have hnot : ¬(p.1 = 0 ∨ p.1 = 1) := fun h01 =>
        hint (hlt ▸ mem_boundary_prod_iff.1 ((hpar.1.2.2.2.2.1 k p hp).2 h01))
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hp.1 with h | h | h
      exacts [absurd (.inl h) hnot, absurd (.inr h) hnot, h]
    rw [← ball_prod_same] at hball
    refine ⟨_, ⟨p, ⟨⟨hball.1, hp1⟩, hball.2, hp.2⟩, rfl⟩, ?_⟩
    rw [endPiece, if_neg (by simp [hl])]
    exact ⟨t, ht3, hlt.symm⟩
  obtain ⟨y, hy, hy'⟩ := meets hi hsi hqi
  obtain ⟨y', hy1, hy2⟩ := meets hj hsj hqj
  obtain ⟨z, hz, hzu, hzv⟩ := isPreconnected_closed_iff.1 hVpre (endPiece c (i, b))
    (⋃ e', ⋃ (_ : e' ≠ (i, b)), endPiece c e') (isCompact_endPiece _).isClosed
    (isClosed_iUnion_of_finite fun e' => isClosed_iUnion_of_finite fun _ =>
      (isCompact_endPiece e').isClosed)
    (fun z hz => by
      obtain ⟨-, e', he'⟩ := hVsub z hz
      by_cases h' : e' = (i, b)
      exacts [.inl (h' ▸ he'), .inr (mem_iUnion₂.2 ⟨e', h', he'⟩)])
    ⟨y, hy, hy'⟩
    ⟨y', hy1, mem_iUnion₂.2 ⟨(j, b'), fun h => hne ⟨(Prod.ext_iff.1 h).1.symm,
      (Prod.ext_iff.1 h).2.symm⟩, hy2⟩⟩
  obtain ⟨e', he', hzv⟩ := mem_iUnion₂.1 hzv
  exact he' (eq_of_mem_endPiece hc (hVsub z hz).1 hzv hzu)

open Canon.MarkedSurface in
/-- **The class of the tangle of a simple diagram by lifts on a model.** -/
theorem IsSimpleDiagramTangle.exists_eq_smul_liftValue [T2Space S]
    (h : IsSimpleDiagramTangle T (fun i => (c i).loop) fun i => (c i).toFun)
    (hc : IsDiagramCurves c) (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S)
    {M : Canon.MarkedSurface} (hM : M.BoundaryMarked)
    (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (himg : Φ '' (M.punctured : Set M.carrier) = U)
    (o : Manifold.Orientation (𝓡∂ 2) S)
    (hj : Skein.IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation) o
      (M.punctured : Set M.carrier)ᶜ (U : Set S)ᶜ Φ)
    (hid : Skein.IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
      (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier)
      (M.punctured : Set M.carrier)ᶜ id)
    {k : Type*} [CommRing k] (v : kˣ) :
    ∃ (hd : (pulledDiagram Φ himg hb hc).IsCrossingless) (z : ℤ),
      MullerSkein.mk o (U : Set S)ᶜ k (v ^ 2) T =
        ((v ^ z : kˣ) : k) • MullerSkein.map hj k (v ^ 2) (MullerSkein.map hid k (v ^ 2)
          (liftValue hM (Manifold.Orientation.ofOther M.orientation) v hd.flatLink)) := by
  obtain ⟨-, η, r, hr, hη, hT⟩ := h
  have hd := (isIrreducible_pulledDiagram Φ himg hb hc).1
  have hdom : ∀ i, paramDomain (!(c i).loop) = MarkedCurve.domain (c i).loop := fun i =>
    paramDomain_eq_domain _
  have hloop : ∀ (l : Fin n) (q : Bool), (!(c l).loop) = q → (c l).loop = !q := fun l q e => by
    rw [← e, Bool.not_not]
  have H : IsLiftHeight hd.flatLink η r := by
    refine
      { contDiffOn := fun i => (hdom i).symm ▸ (hη i).1
        periodic := fun i hi => (hη i).2 (hloop i _ hi)
        crossing := fun i j s hs t ht he hne => absurd (hd i j s hs t ht he) hne
        end_ne := fun i hi a j hj' b he hne e => ?_
        width_pos := hr
        crossing_gap := fun i j s hs t ht he hne => absurd (hd i j s hs t ht he) hne
        end_gap := fun i hi a j hj' b he hne => end_gap hb hc hr (fun l => (hη l).1.continuousOn)
          hT (hloop i _ hi) (hloop j _ hj') (Φ.symm.injective he) hne }
    have hg := end_gap hb hc hr (fun l => (hη l).1.continuousOn) hT (hloop i _ hi)
      (hloop j _ hj') (Φ.symm.injective he) hne
    rw [show η i (Skein.endParam a) = η j (Skein.endParam b) from e, sub_self, abs_zero] at hg
    linarith
  have himage : ((liftTangle hM H).image hid).image hj = T := by
    refine StatedTangle.ext_of_fst_eq ?_
    show Prod.map Φ (id : ℝ → ℝ) '' (Prod.map id (id : ℝ → ℝ) '' (liftTangle hM H).1.1) = T.1.1
    rw [Prod.map_id, image_id, hT]
    ext p
    simp only [mem_image, mem_liftTangle_iff hM H, mem_iUnion]
    constructor
    · rintro ⟨_, ⟨i, t, ht, s, hs, rfl⟩, rfl⟩
      exact ⟨i, (t, s), ⟨hdom i ▸ ht, hs⟩, Prod.ext (Φ.apply_symm_apply _).symm rfl⟩
    · rintro ⟨i, ⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      exact ⟨_, ⟨i, t, (hdom i).symm ▸ ht, s, hs, rfl⟩, Prod.ext (Φ.apply_symm_apply _) rfl⟩
  refine ⟨hd, -liftExponent hd.flatLink η, ?_⟩
  rw [(hasLiftExchange hM v).liftValue_eq_smul_mk H, map_smul, map_smul,
    MullerSkein.map_apply_mk, MullerSkein.map_apply_mk, himage, smul_smul, ← Units.val_mul,
    ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

end Export

end
