/-
The ribbons of a replacement at the discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Replace.Legs

/-!
# Replacements at the discs

## Main results

* `DefectTQFT.FRS.IsReplacement.starts`, `DefectTQFT.FRS.IsReplacement.ends`: ribbons start in the
  discs of vertices and end in those of edges.
* `DefectTQFT.FRS.IsReplacement.interval`: a ribbon is outside a disc during one interval at most.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
  {K K' H : Network X} {q : X.carrier} {c : ℝ}

/-- A spliced ribbon is in the closure of the region where its outer part begins and ends. -/
theorem Network.IsSplicedStrand.mem_closure {N N' : Network X} {O : Set X.carrier}
    {r : Fin N'.graph.ribbons} {f : ℝ → X.carrier × ℝ} {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    {a b : ℝ} {σ : ℝ → ℝ} (hs : Network.IsSplicedStrand N N' O r f ν a b σ) :
    (0 < a → (f a).1 ∈ closure O) ∧ (b < 1 → (f b).1 ∈ closure O) := by
  have hc : ContinuousOn (fun t => (f t).1) (Icc 0 1) :=
    continuous_fst.comp_continuousOn hs.framed.1.continuousOn
  refine ⟨fun ha => ?_, fun hb => ?_⟩
  · have haI : a ∈ Icc (0 : ℝ) 1 := ⟨hs.nonneg, hs.lt.le.trans hs.le_one⟩
    refine ((hc a haI).mono (show Ico 0 a ⊆ Icc 0 1 from fun t ht =>
      ⟨ht.1, ht.2.le.trans haI.2⟩)).mem_closure (by rw [closure_Ico ha.ne]; exact ⟨ha.le, le_rfl⟩)
      fun t ht => by_contra fun hn => ?_
    exact (not_le.2 ht.2) ((hs.outside t ⟨ht.1, ht.2.le.trans haI.2⟩).1 hn).1
  · have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hs.nonneg.trans hs.lt.le, hs.le_one⟩
    refine ((hc b hbI).mono (show Ioc b 1 ⊆ Icc 0 1 from fun t ht =>
      ⟨hbI.1.trans ht.1.le, ht.2⟩)).mem_closure (by rw [closure_Ioc hb.ne]; exact ⟨le_rfl, hb.le⟩)
      fun t ht => by_contra fun hn => ?_
    exact (not_le.2 ht.1) ((hs.outside t ⟨hbI.1.trans ht.1.le, ht.2⟩).1 hn).2

namespace IsReplacement

variable (h : IsReplacement P G V E disc K G' V' E' disc' K' q c H)
include h

/-- A ribbon which is out of the region somewhere is spliced. -/
theorem exists_spliced {r : Fin H.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hout : (H.strand r s).1 ∉ P.openReach c (disc q).openPart) :
    ∃ r₀ a b σ, H.colouring.ribbon r = K'.colouring.ribbon r₀ ∧
      Network.IsSplicedStrand K K' (P.openReach c (disc q).openPart) r₀ (H.strand r)
        (H.framing r) a b σ ∧ s ∈ Icc a b := by
  rcases h.splice.ribbon r with ⟨ρ, hT, e1, -, -⟩ | ⟨r₀, a, b, σ, hcol, hst⟩
  · have : s ∈ K.outsideTimes (P.openReach c (disc q).openPart) ρ := ⟨hs, e1 ▸ hout⟩
    rw [hT] at this
    exact absurd this id
  · exact ⟨r₀, a, b, σ, hcol, hst, (hst.outside s hs).1 hout⟩

/-- Where a ribbon of the first network comes out of the region, it passes a rim point, next to
points outside the disc, or is the ribbon of a boundary field. -/
theorem exists_outside_of_crossing {ρ : Fin K.graph.ribbons} {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1)
    (hfr : (K.strand ρ u).1 ∈ frontier (P.openReach c (disc q).openPart)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hd : 1 ≤ P.depth (K.strand ρ s).1) :
    ∃ v ∈ Icc (0 : ℝ) 1, (K.strand ρ v).1 ∉ P.reach (disc q).carrier ∧
      v ∈ K.outsideTimes (P.openReach c (disc q).openPart) ρ := by
  rcases h.drawn.frontier_cases h.mem_union h.half_lt.le h.lt_one hu hfr with
    ⟨x, hx, e⟩ | ⟨-, b, hb, -⟩
  · obtain ⟨v, ⟨-, hv⟩, hvn⟩ := h.drawn.exists_notMem_reach h.mem_union hx hu e one_pos
    exact ⟨v, hv, hvn, hv, fun hin => hvn (P.reach_mono (disc q).openPart_subset_carrier
      (P.openReach_subset_reach h.half_lt.le _ hin))⟩
  · exact absurd (h.drawn.leg_depth b ρ hb s hs) (not_lt.2 hd)

/-- **Ribbons of `A` start in the discs of vertices.** -/
theorem starts {q' : X.carrier} (hq' : q' ∈ V') (r : Fin H.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hA : H.colouring.ribbon r = A)
    (hp : (H.strand r s).1 ∈ P.push '' ((disc' q').carrier \ ⋃ b, (P.zone b).openPart))
    (hd : 1 < P.depth (H.strand r s).1) {s' : ℝ} (hs' : s' ∈ Icc (0 : ℝ) 1) (hle : s' ≤ s) :
    (H.strand r s').1 ∈ P.reach (disc' q').carrier := by
  have hreach : (H.strand r s).1 ∈ P.reach (disc' q').carrier :=
    Or.inl (image_mono sdiff_subset hp)
  -- outside the region the second network answers
  have hK' : ∀ {r₀ : Fin K'.graph.ribbons} {a b : ℝ} {σ : ℝ → ℝ},
      H.colouring.ribbon r = K'.colouring.ribbon r₀ →
      Network.IsSplicedStrand K K' (P.openReach c (disc q).openPart) r₀ (H.strand r)
        (H.framing r) a b σ → s ∈ Icc a b → ∀ t ∈ Icc a b, t ≤ s →
        (H.strand r t).1 ∈ P.reach (disc' q').carrier :=
    fun {r₀ a b σ} hcol hst hsI t ht hts => by
      rw [(hst.same t ht).1]
      refine h.drawn'.starts q' hq' r₀ (σ s) (hst.mem_outsideTimes hsI).1 (hcol ▸ hA) ?_ ?_ (σ t)
        (hst.mem_outsideTimes ht).1 (hst.strictMono.monotoneOn ht hsI hts)
      · rw [← (hst.same s hsI).1]; exact hp
      · rw [← (hst.same s hsI).1]; exact hd
  by_cases hne : q' = q
  · subst hne
    rw [h.disc_eq] at hreach hp hK' ⊢
    by_cases hin' : (H.strand r s').1 ∈ P.openReach c (disc q').openPart
    · exact P.reach_mono (disc q').openPart_subset_carrier
        (P.openReach_subset_reach h.half_lt.le _ hin')
    obtain ⟨r₀, a, b, σ, hcol, hst, hs'I⟩ := h.exists_spliced hs' hin'
    by_cases hin : (H.strand r s).1 ∈ P.openReach c (disc q').openPart
    swap
    · exact hK' hcol hst ((hst.outside s hs).1 hin) s' hs'I hle
    exfalso
    obtain ⟨ρ, t, ht, -, hcolρ, hsame, hside⟩ := hst.exists_inside hs hin
    rcases hside with ⟨hsa, -⟩ | ⟨-, u, hu, hut, -, hT⟩
    · linarith [hs'I.1]
    obtain ⟨U, -, -, hs₁, -⟩ := h.band
    obtain ⟨α, β, -, hαβ, -, hTeq⟩ := hs₁.exists_outsideTimes_eq h.isOpen_region ⟨u, hu⟩
    have huβ : u = β := le_antisymm (hTeq ▸ hu : u ∈ Icc α β).2
      (hT (hTeq ▸ right_mem_Icc.2 hαβ.le))
    have hfr := Network.outsideTimes_end_mem_frontier h.isOpen_region hTeq hαβ.le
      (huβ ▸ hut.trans_le ht.2)
    rw [← huβ] at hfr
    have hdt : 1 < P.depth (K.strand ρ t).1 := by rw [← hsame.1]; exact hd
    obtain ⟨v, hv, hvn, hvT⟩ := h.exists_outside_of_crossing hu.1 hfr ht hdt.le
    refine hvn (h.drawn.starts q' (h.side.elim (·.1) fun e => ?_) ρ t ht ?_ ?_ hdt v hv
      ((hT hvT).trans hut.le))
    · exact absurd (mem_of_mem_of_subset hq' Subset.rfl)
        (h.drawn'.division.disjoint.notMem_of_mem_right e.2)
    · rw [hcolρ, ← hcol]; exact hA
    · rw [← hsame.1]; exact hp
  · have hout : (H.strand r s).1 ∉ P.openReach c (disc q).openPart := fun hin =>
      disjoint_left.1 (h.disjoint_region (Or.inl hq') hne) hreach (subset_closure hin)
    obtain ⟨r₀, a, b, σ, hcol, hst, hsI⟩ := h.exists_spliced hs hout
    by_cases has : a ≤ s'
    · exact hK' hcol hst hsI s' ⟨has, hle.trans hsI.2⟩ hle
    · exfalso
      exact disjoint_left.1 (h.disjoint_region (Or.inl hq') hne)
        (hK' hcol hst hsI a (left_mem_Icc.2 hst.lt.le) hsI.1)
        (hst.mem_closure.1 (hs'.1.trans_lt (not_le.1 has)))

/-- **Ribbons end in the discs of edges.** -/
theorem ends {q' : X.carrier} (hq' : q' ∈ E') (r : Fin H.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hp : (H.strand r s).1 ∈ P.push '' (disc' q').carrier) {s' : ℝ}
    (hs' : s' ∈ Icc (0 : ℝ) 1) (hle : s ≤ s') :
    (H.strand r s').1 ∈ P.push '' (disc' q').carrier := by
  have hdep : 1 ≤ P.depth (H.strand r s).1 := by
    obtain ⟨y, -, e⟩ := hp
    exact e ▸ P.one_le_depth_push y
  have hK' : ∀ {r₀ : Fin K'.graph.ribbons} {a b : ℝ} {σ : ℝ → ℝ},
      Network.IsSplicedStrand K K' (P.openReach c (disc q).openPart) r₀ (H.strand r)
        (H.framing r) a b σ → s ∈ Icc a b → ∀ t ∈ Icc a b, s ≤ t →
        (H.strand r t).1 ∈ P.push '' (disc' q').carrier :=
    fun {r₀ a b σ} hst hsI t ht hts => by
      rw [(hst.same t ht).1]
      refine h.drawn'.ends q' hq' r₀ (σ s) (hst.mem_outsideTimes hsI).1 ?_ (σ t)
        (hst.mem_outsideTimes ht).1 (hst.strictMono.monotoneOn hsI ht hts)
      rw [← (hst.same s hsI).1]
      exact hp
  by_cases hne : q' = q
  · subst hne
    rw [h.disc_eq] at hp hK' ⊢
    by_cases hin' : (H.strand r s').1 ∈ P.openReach c (disc q').openPart
    · rcases hin' with h' | ⟨h1, h2, h3⟩
      · exact image_mono (disc q').openPart_subset_carrier h'
      exfalso
      have hch := h.half_lt.le.trans h1.le
      rcases h.source r hs' with ⟨-, ρ, t, ht, -, hsame, -, hleg, -⟩ |
        ⟨-, ρ, t, ht, -, hsame, -, hleg, -⟩
      · rw [hsame.1] at h2 hch
        obtain ⟨b, hb, -⟩ := h.drawn.strand_leg ht hch h2
        exact absurd (h.leg_props ((hleg b).2 hb) hs).1 (not_lt.2 hdep)
      · rw [hsame.1] at h2 hch
        obtain ⟨b, hb, -⟩ := h.drawn'.strand_leg ht hch h2
        exact absurd (h.leg_props ((hleg b).2 hb) hs).1 (not_lt.2 hdep)
    obtain ⟨r₀, a, b, σ, hcol, hst, hs'I⟩ := h.exists_spliced hs' hin'
    by_cases hin : (H.strand r s).1 ∈ P.openReach c (disc q').openPart
    swap
    · exact hK' hst ((hst.outside s hs).1 hin) s' hs'I hle
    exfalso
    obtain ⟨ρ, t, ht, -, -, hsame, hside⟩ := hst.exists_inside hs hin
    rcases hside with ⟨-, u, hu, htu, -, hT⟩ | ⟨hsb, -⟩
    swap
    · linarith [hs'I.2]
    obtain ⟨U, -, -, hs₁, -⟩ := h.band
    obtain ⟨α, β, -, hαβ, -, hTeq⟩ := hs₁.exists_outsideTimes_eq h.isOpen_region ⟨u, hu⟩
    have huα : u = α := le_antisymm (hT (hTeq ▸ left_mem_Icc.2 hαβ.le))
      (hTeq ▸ hu : u ∈ Icc α β).1
    have hfr := Network.outsideTimes_start_mem_frontier h.isOpen_region hTeq hαβ.le
      (huα ▸ ht.1.trans_lt htu)
    rw [← huα] at hfr
    obtain ⟨v, hv, hvn, hvT⟩ :=
      h.exists_outside_of_crossing hu.1 hfr ht (by rw [← hsame.1]; exact hdep)
    refine hvn (Or.inl (h.drawn.ends q' (h.side.elim (fun e => ?_) (·.1)) ρ t ht ?_ v hv
      (htu.le.trans (hT hvT))))
    · exact absurd e.2 (h.drawn'.division.disjoint.notMem_of_mem_right hq')
    · rw [← hsame.1]; exact hp
  · have hsub : P.push '' (disc' q').carrier ⊆ P.reach (disc' q').carrier :=
      subset_union_left
    have hout : (H.strand r s).1 ∉ P.openReach c (disc q).openPart := fun hin =>
      disjoint_left.1 (h.disjoint_region (Or.inr hq') hne) (hsub hp) (subset_closure hin)
    obtain ⟨r₀, a, b, σ, hcol, hst, hsI⟩ := h.exists_spliced hs hout
    by_cases hsb : s' ≤ b
    · exact hK' hst hsI s' ⟨hsI.1.trans hle, hsb⟩ hle
    · exfalso
      exact disjoint_left.1 (h.disjoint_region (Or.inr hq') hne)
        (hsub (hK' hst hsI b (right_mem_Icc.2 hst.lt.le) hsI.2))
        (hst.mem_closure.2 ((not_le.1 hsb).trans_le hs'.2))

/-- **A ribbon is outside each disc during one interval at most.** -/
theorem interval {q' : X.carrier} (hq' : q' ∈ V' ∪ E') (r : Fin H.graph.ribbons) :
    OrdConnected {s ∈ Icc (0 : ℝ) 1 | (H.strand r s).1 ∉ P.reach (disc' q').openPart} := by
  refine ⟨fun x hx y hy t ht => ?_⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hx.1.1.trans ht.1, ht.2.trans hy.1.2⟩
  refine ⟨htI, fun hin => ?_⟩
  -- the outer part decides
  have hfin : ∀ {r₀ : Fin K'.graph.ribbons} {a b : ℝ} {σ : ℝ → ℝ},
      Network.IsSplicedStrand K K' (P.openReach c (disc q).openPart) r₀ (H.strand r)
        (H.framing r) a b σ → ∀ x' ∈ Icc a b, ∀ y' ∈ Icc a b, x' ≤ t → t ≤ y' →
        (H.strand r x').1 ∉ P.reach (disc' q').openPart →
        (H.strand r y').1 ∉ P.reach (disc' q').openPart → False :=
    fun {r₀ a b σ} hst x' hx' y' hy' hxt hty hxn hyn => by
      have htm : t ∈ Icc a b := ⟨hx'.1.trans hxt, hty.trans hy'.2⟩
      rw [(hst.same x' hx').1] at hxn
      rw [(hst.same y' hy').1] at hyn
      rw [(hst.same t htm).1] at hin
      exact ((h.drawn'.interval q' hq' r₀).out ⟨(hst.mem_outsideTimes hx').1, hxn⟩
        ⟨(hst.mem_outsideTimes hy').1, hyn⟩ ⟨hst.strictMono.monotoneOn hx' htm hxt,
          hst.strictMono.monotoneOn htm hy' hty⟩).2 hin
  by_cases hne : q' = q
  · subst hne
    have hsub : P.openReach c (disc q').openPart ⊆ P.reach (disc' q').openPart := by
      rw [h.disc_eq]
      exact P.openReach_subset_reach h.half_lt.le _
    obtain ⟨r₀, a, b, σ, -, hst, hxI⟩ := h.exists_spliced hx.1 fun e => hx.2 (hsub e)
    have hyI := (hst.outside y hy.1).1 fun e => hy.2 (hsub e)
    exact hfin hst x hxI y hyI ht.1 ht.2 hx.2 hy.2
  · have hdis := h.disjoint_region hq' hne
    have hsub : P.reach (disc' q').openPart ⊆ P.reach (disc' q').carrier :=
      P.reach_mono (disc' q').openPart_subset_carrier
    have hout : (H.strand r t).1 ∉ P.openReach c (disc q).openPart := fun e =>
      disjoint_left.1 hdis (hsub hin) (subset_closure e)
    obtain ⟨r₀, a, b, σ, -, hst, htI'⟩ := h.exists_spliced htI hout
    refine hfin hst (max x a) ⟨le_max_right _ _, (max_le ht.1 htI'.1).trans htI'.2⟩ (min y b)
      ⟨htI'.1.trans (le_min ht.2 htI'.2), min_le_right _ _⟩ (max_le ht.1 htI'.1)
      (le_min ht.2 htI'.2) ?_ ?_
    · rcases le_or_gt a x with h' | h'
      · rw [max_eq_left h']; exact hx.2
      · rw [max_eq_right h'.le]
        exact fun e => disjoint_left.1 hdis (hsub e) (hst.mem_closure.1 (hx.1.1.trans_lt h'))
    · rcases le_or_gt y b with h' | h'
      · rw [min_eq_left h']; exact hy.2
      · rw [min_eq_right h'.le]
        exact fun e => disjoint_left.1 hdis (hsub e) (hst.mem_closure.2 (h'.trans_le hy.1.2))

/-- **The contents of the discs are connected.** -/
theorem connected {q' : X.carrier} (hq' : q' ∈ V' ∪ E') :
    IsPreconnected
      (H.trace ∩ P.push '' ((disc' q').carrier \ ⋃ b, (P.zone b).openPart)) := by
  by_cases hne : q' = q
  · subst hne
    rw [h.disc_eq]
    have e : H.trace ∩ P.push '' ((disc q').carrier \ ⋃ b, (P.zone b).openPart) =
        K.trace ∩ P.push '' ((disc q').carrier \ ⋃ b, (P.zone b).openPart) := by
      refine Set.ext fun y => and_congr_left fun hy => ?_
      obtain ⟨x, hx, rfl⟩ := hy
      exact h.push_mem_trace_iff hx.1
    rw [e]
    exact h.drawn.connected q' h.mem_union
  · have e : H.trace ∩ P.push '' ((disc' q').carrier \ ⋃ b, (P.zone b).openPart) =
        K'.trace ∩ P.push '' ((disc' q').carrier \ ⋃ b, (P.zone b).openPart) := by
      refine Set.ext fun y => and_congr_left fun hy => ?_
      refine h.mem_trace_iff_of_notMem fun e => ?_
      exact disjoint_left.1 (h.disjoint_region hq' hne) (Or.inl (image_mono sdiff_subset hy))
        (subset_closure e)
    rw [e]
    exact h.drawn'.connected q' hq'

end IsReplacement

end DefectTQFT.FRS

end
