/-
The surface tubed along an annulus, pushed off the torus.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.PushedPieces
import Canon.Bridge.Proofs.Manifold3.Sides.PushedOff

/-!
# Pushing a tubed surface off the torus

Pushing the annulus up to height one, and with it the parts of the straight surface above its
circles, is a homeomorphism of the tubed surface onto the pushed one.  It is deformed to the
inclusion by sliding along the collar and fixes the other circles.  The pushed surface lies
between two sides, so it has an open bicollar.

## Main results

* `CyclicSurgery.Split.exists_pushedTube_bicollar`: the bicollar.
* `CyclicSurgery.Split.exists_tubedAt_homeomorph_pushedTube`: the homeomorphism.
-/

open Set Metric Topology Real Filter
open scoped NNReal unitInterval

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type*} [TopologicalSpace M] (S : Split M)

/-- The pushed surface has an open bicollar. -/
theorem exists_pushedTube_bicollar [CompactSpace M]
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) {l : ℕ} (hl : Odd l)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0)) :
    ∃ e : S.pushedTube l × ℝ → M, IsOpenEmbedding e ∧ ∀ x, e (x, 0) = x := by
  have := hM.t2Space
  have := hM.secondCountable
  choose c hc hcs using fun x : S.pushedTube l => S.exists_pushed_chart hl hflat x.2
  have hmem : ∀ (x : S.pushedTube l), ∀ y ∈ (c x).source,
      y ∈ S.pushedTube l ↔ (c x y).2 = 0 := fun x y hy => by
    rw [pushedTube, mem_inter_iff, (hcs x y hy).1, (hcs x y hy).2, and_comm, ← le_antisymm_iff]
  have hK : IsCompact (S.pushedTube l) := (S.isClosed_pushedTube l).isCompact
  obtain ⟨N, f, hN, hSN, hf, hz, hloc⟩ :=
    Canon.SurfaceSide.exists_height_of_coherent hM hK c hc hmem fun p q s hp hq => by
      filter_upwards [(c p).open_source.mem_nhds hp, (c q).open_source.mem_nhds hq] with y hyp hyq
      rw [← not_le, ← not_le, ← (hcs p y hyp).2, ← (hcs q y hyq).2]
  obtain ⟨d, hd, hd0⟩ := Canon.SurfaceSide.isTwoSided_of_height hM hN hK hSN
    (Canon.isProperlyEmbeddedSurface_of_charts (S.isClosed_pushedTube l)
      fun x hx => ⟨c ⟨x, hx⟩, hc ⟨x, hx⟩, hmem ⟨x, hx⟩⟩)
    hf.continuousOn hz hloc
  refine ⟨d ∘ (Homeomorph.refl _).prodCongr (orderIsoIooNegOneOne ℝ).toHomeomorph,
    hd.comp (Homeomorph.isOpenEmbedding _), fun x => ?_⟩
  show d (x, orderIsoIooNegOneOne ℝ 0) = _
  rw [show orderIsoIooNegOneOne ℝ 0 = ⟨0, by simp⟩ from
    Subtype.ext (by
      simp [orderIsoIooNegOneOne]
      show (0 : ℝ) / (1 + |0|) = 0
      simp)]
  exact hd0 x

/-- The push of the annulus: height one from below, all heights from two on unchanged. -/
def rise (r : ℝ≥0) : ℝ≥0 := max r (r / 2 + 1)

theorem rise_zero : rise 0 = 1 := by simp [rise]

theorem one_le_rise (r : ℝ≥0) : 1 ≤ rise r :=
  le_trans (le_add_of_nonneg_left (zero_le (a := r / 2))) (le_max_right r _)

theorem rise_of_two_le {r : ℝ≥0} (hr : 2 ≤ r) : rise r = r := by
  refine max_eq_left ?_
  rw [← NNReal.coe_le_coe]
  have : (2 : ℝ) ≤ r := by exact_mod_cast hr
  push_cast
  linarith

theorem strictMono_rise : StrictMono rise := fun a b hab =>
  max_lt_iff.2 ⟨lt_max_of_lt_left hab, lt_max_of_lt_right (by
    rw [← NNReal.coe_lt_coe] at hab ⊢
    push_cast
    linarith)⟩

theorem exists_rise_eq {r : ℝ≥0} (hr : 1 ≤ r) : ∃ r', rise r' = r := by
  rcases le_total 2 r with h | h
  · exact ⟨r, rise_of_two_le h⟩
  · have h' : (r : ℝ) ≤ 2 := by exact_mod_cast h
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    refine ⟨2 * (r - 1), NNReal.eq ?_⟩
    rw [rise, NNReal.coe_max]
    push_cast [NNReal.coe_sub hr]
    rw [max_eq_right (by linarith)]
    ring

/-- The height of a point of the collar when its fibre is slid by `t`. -/
def slideHeight (l : ℕ) [DecidablePred (· ∈ S.band l)] (t : I) (p : (Circle × Circle) × ℝ≥0) :
    ℝ≥0 :=
  if p.1.2 ∈ S.band l then ((1 - (t : ℝ)) * p.2 + t * rise p.2).toNNReal else p.2

/-- **The push.**  The tubed surface is homeomorphic to the pushed one by a map that is deformed
to the inclusion within the first piece without moving a point of another circle, and that reaches
the torus there only. -/
theorem exists_tubedAt_homeomorph_pushedTube [CompactSpace M] [T2Space M] {l : ℕ} (hl : Odd l) :
    ∃ (E : S.tubedAt l ≃ₜ S.pushedTube l) (K : C(I × S.tubedAt l, M)),
      (∀ x, K (0, x) = x) ∧ (∀ x, K (1, x) = E x) ∧ (∀ p, K p ∈ S.pieceOne) ∧
      ∀ (u : Circle) (k : ℕ), S.rimAngle k ∉ S.band l →
        ∀ (t : I) (x : S.tubedAt l), (x : M) = S.circle k u → K (t, x) = S.circle k u := by
  classical
  let φ := S.slideHeight l
  let move : I × M → M := fun p =>
    Function.extend S.collar (fun q => S.collar (q.1, φ p.1 q)) id p.2
  have hmove : ∀ t q, move (t, S.collar q) = S.collar (q.1, φ t q) := fun t q =>
    S.isOpenEmbedding_collar.injective.extend_apply _ _ q
  have hout : ∀ t x, x ∉ range S.collar → move (t, x) = x := fun t x hx =>
    Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hx ⟨q, hq⟩
  let A : Set M := S.collar '' {q | q.1.2 ∈ S.band l ∧ q.2 ≤ 2}
  let B : Set M := (S.collar '' {q | q.1.2 ∈ S.window l ∧ q.2 < 2})ᶜ
  have hA : IsCompact A := by
    refine IsCompact.image ?_ S.isOpenEmbedding_collar.continuous
    have : {q : (Circle × Circle) × ℝ≥0 | q.1.2 ∈ S.band l ∧ q.2 ≤ 2} =
        (univ ×ˢ S.band l) ×ˢ Icc 0 2 := by ext q; simp
    rw [this]
    exact (isCompact_univ.prod (S.isCompact_band l)).prod isCompact_Icc
  have hB : IsClosed B := (S.isOpenEmbedding_collar.isOpenMap _
    (((S.isOpen_window l).preimage (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const))).isClosed_compl
  have hφband : ∀ t (q : (Circle × Circle) × ℝ≥0), q.1.2 ∈ S.band l → 2 ≤ q.2 → φ t q = q.2 :=
    fun t q hq h2 => by
      simp only [φ, slideHeight, if_pos hq, rise_of_two_le h2]
      rw [show (1 - (t : ℝ)) * q.2 + t * q.2 = q.2 by ring, Real.toNNReal_coe]
  have hcontA : ContinuousOn move (univ ×ˢ A) := by
    let e := S.isOpenEmbedding_collar.toOpenPartialHomeomorph S.collar
    have hg : ContinuousOn (fun p : I × M => S.collar ((e.symm p.2).1,
        ((1 - (p.1 : ℝ)) * (e.symm p.2).2 + p.1 * rise (e.symm p.2).2).toNNReal))
        (univ ×ˢ range S.collar) := by
      have hs : ContinuousOn (fun p : I × M => e.symm p.2) (univ ×ˢ range S.collar) :=
        e.continuousOn_symm.comp continuous_snd.continuousOn fun p hp => by simpa [e] using hp.2
      refine S.isOpenEmbedding_collar.continuous.comp_continuousOn ?_
      exact (show Continuous fun z : I × (Circle × Circle) × ℝ≥0 =>
        (z.2.1, ((1 - (z.1 : ℝ)) * z.2.2 + z.1 * rise z.2.2).toNNReal) by
          unfold rise; fun_prop).comp_continuousOn (continuous_fst.continuousOn.prodMk hs)
    refine (hg.mono (prod_mono subset_rfl (image_subset_range _ _))).congr ?_
    rintro ⟨t, _⟩ ⟨-, q, ⟨hq, -⟩, rfl⟩
    have hsymm : e.symm (S.collar q) = q :=
      S.isOpenEmbedding_collar.toOpenPartialHomeomorph_left_inv _
    simp only [hmove, hsymm, φ, slideHeight, if_pos hq]
  have hBid : ∀ t, ∀ x ∈ B, move (t, x) = x := fun t x hx => by
    by_cases hr : x ∈ range S.collar
    · obtain ⟨q, rfl⟩ := hr
      rw [hmove]
      by_cases hq : q.1.2 ∈ S.band l
      · rw [hφband t q hq (not_lt.1 fun h2 => hx ⟨q, ⟨S.band_subset_window l hq, h2⟩, rfl⟩)]
      · simp only [φ, slideHeight, if_neg hq, Prod.mk.eta]
    · exact hout t x hr
  have hcontB : ContinuousOn move (univ ×ˢ B) :=
    continuous_snd.continuousOn.congr fun p hp => hBid p.1 p.2 hp.2
  have hsub : S.tubedAt l ⊆ A ∪ B := fun x hx => by
    by_contra hAB
    simp only [mem_union, not_or, B, mem_compl_iff, not_not] at hAB
    obtain ⟨hxA, q, ⟨hw, h2⟩, rfl⟩ := hAB
    refine hxA ⟨q, ⟨?_, h2.le⟩, rfl⟩
    rcases hx with hx | hx
    · exact S.mem_band_of_mem_window hl hw ((S.collar_mem_pieceOne q).1 hx.1)
    · exact S.mem_band_of_mem_window hl hw
        ((S.collar_mem_pieceOne q).1 (S.annulus_subset_pieceOne hl hx))
  let K : C(I × S.tubedAt l, M) := ⟨fun p => move (p.1, p.2), by
    refine ((hcontA.union_of_isClosed hcontB (isClosed_univ.prod hA.isClosed)
      (isClosed_univ.prod hB)).comp_continuous (by fun_prop) fun p => ?_)
    rw [← prod_union]
    exact ⟨trivial, hsub p.2.2⟩⟩
  have hK0 : ∀ x, K (0, x) = x := fun x => by
    show move (0, (x : M)) = x
    by_cases hr : (x : M) ∈ range S.collar
    · obtain ⟨q, hq⟩ := hr
      rw [← hq, hmove]
      simp [φ, slideHeight]
    · exact hout _ _ hr
  -- the end of the slide
  have hone : ∀ (q : (Circle × Circle) × ℝ≥0),
      φ 1 q = if q.1.2 ∈ S.band l then rise q.2 else q.2 := fun q => by
    simp [φ, slideHeight]
  -- the collar part of the tubed surface
  have htub : ∀ q : (Circle × Circle) × ℝ≥0, S.collar q ∈ S.tubedAt l ↔
      ((q.1.2 : ℂ) ^ S.num).im = 0 ∨ q.1.2 ∈ S.band l ∧ q.2 = 0 := fun q => by
    rw [tubedAt, mem_union, surface, mem_inter_iff, S.collar_mem_pieceOne,
      S.collar_mem_pieceTwo, ← le_antisymm_iff]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨⟨u, t⟩, ⟨-, ht⟩, he⟩
      obtain rfl : ((u, S.rimAngle t), 0) = q := S.isOpenEmbedding_collar.injective he
      exact ⟨mem_image_of_mem _ ht, rfl⟩
    · rintro ⟨⟨t, ht, hte⟩, h0⟩
      refine ⟨(q.1.1, t), ⟨trivial, ht⟩, ?_⟩
      show S.collar ((q.1.1, S.rimAngle t), 0) = S.collar q
      rw [hte, ← h0]
  have hoff : ∀ x ∈ S.tubedAt l, x ∉ range S.collar → x ∈ S.surface := fun x hx hr =>
    hx.resolve_right fun ⟨p, _, hp⟩ => hr ⟨_, hp⟩
  have hmaps : ∀ x : S.tubedAt l, move (1, (x : M)) ∈ S.pushedTube l := fun x => by
    by_cases hr : (x : M) ∈ range S.collar
    · obtain ⟨q, hq⟩ := hr
      have hq' := (htub q).1 (hq.symm ▸ x.2)
      rw [← hq, hmove, hone, pushedTube, mem_inter_iff, collar_mem_pushedOne,
        collar_mem_pushedTwo]
      by_cases hb : q.1.2 ∈ S.band l
      · rw [if_pos hb]
        refine ⟨⟨S.im_pow_nonpos_of_mem_band hl hb, fun h => (one_le_rise _).not_gt h.2⟩, ?_⟩
        rcases hq' with h | ⟨-, h⟩
        · exact .inl h.ge
        · exact .inr ⟨hb, by rw [h, rise_zero]⟩
      · rw [if_neg hb]
        have h := hq'.resolve_right fun h => hb h.1
        exact ⟨⟨h.le, fun hw => hb (S.mem_band_of_mem_window hl hw.1 h.le)⟩, .inl h.ge⟩
    · rw [hout _ _ hr]
      have h := hoff x x.2 hr
      exact ⟨⟨h.1, fun ⟨q, _, hq⟩ => hr ⟨q, hq⟩⟩, .inl h.2⟩
  let f : S.tubedAt l → S.pushedTube l := fun x => ⟨move (1, x), hmaps x⟩
  have hf : Continuous f := (K.continuous.comp (Continuous.prodMk_right 1)).subtype_mk _
  have hrange : ∀ x : M, move (1, x) ∈ range S.collar ↔ x ∈ range S.collar := fun x => by
    by_cases hr : x ∈ range S.collar
    · obtain ⟨q, rfl⟩ := hr
      rw [hmove]
      exact iff_of_true (mem_range_self _) (mem_range_self _)
    · rw [hout _ _ hr]
  have hinj : Function.Injective f := fun x y h => by
    have h' : move (1, (x : M)) = move (1, (y : M)) := congrArg Subtype.val h
    refine Subtype.ext ?_
    by_cases hr : (x : M) ∈ range S.collar
    · obtain ⟨p, hp⟩ := hr
      obtain ⟨q, hq⟩ := (hrange y).1 (h' ▸ (hrange x).2 ⟨p, hp⟩)
      rw [← hp, ← hq, hmove, hmove] at h'
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (S.isOpenEmbedding_collar.injective h')
      simp only at h1 h2
      rw [hone, hone, h1] at h2
      rw [← hp, ← hq]
      refine congrArg S.collar (Prod.ext h1 ?_)
      split_ifs at h2 with hb
      exacts [strictMono_rise.injective h2, h2]
    · have hry : (y : M) ∉ range S.collar := fun hy =>
        hr ((hrange x).1 (h'.symm ▸ (hrange y).2 hy))
      rwa [hout _ _ hr, hout _ _ hry] at h'
  have hsurj : Function.Surjective f := fun y => by
    by_cases hr : (y : M) ∈ range S.collar
    · obtain ⟨⟨⟨u, θ⟩, r⟩, hp⟩ := hr
      have hy := y.2
      rw [← hp, pushedTube, mem_inter_iff, collar_mem_pushedOne, collar_mem_pushedTwo] at hy
      obtain ⟨⟨h1, hw⟩, h2⟩ := hy
      simp only at h1 hw h2
      by_cases hb : θ ∈ S.band l
      · obtain ⟨r', hr'⟩ := exists_rise_eq
          (not_lt.1 fun h => hw ⟨S.band_subset_window l hb, h⟩)
        have hmem : S.collar ((u, θ), r') ∈ S.tubedAt l := (htub _).2 (by
          rcases h2 with h2 | ⟨-, h2⟩
          · exact .inl (le_antisymm h1 h2)
          · refine .inr ⟨hb, le_antisymm (not_lt.1 fun h => ?_) zero_le⟩
            have h' : rise 0 < rise r' := strictMono_rise h
            rw [rise_zero, hr'] at h'
            exact h2.not_gt h')
        refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
        show move (1, S.collar ((u, θ), r')) = y
        rw [hmove, hone, if_pos hb, hr', hp]
      · refine ⟨⟨S.collar ((u, θ), r), (htub _).2 (.inl (le_antisymm h1
          (h2.resolve_right fun h => hb h.1)))⟩, Subtype.ext ?_⟩
        show move (1, S.collar ((u, θ), r)) = y
        rw [hmove, hone, if_neg hb, hp]
    · refine ⟨⟨y, .inl ⟨y.2.1.1, y.2.2.resolve_right fun ⟨q, _, hq⟩ => hr ⟨q, hq⟩⟩⟩,
        Subtype.ext ?_⟩
      exact hout _ _ hr
  have : CompactSpace (S.tubedAt l) := by
    refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
    exact (S.isClosed_pieceOne.inter S.isClosed_pieceTwo).union
      ((isCompact_univ.prod isCompact_Icc).image (S.torus.continuous.comp
        (by fun_prop : Continuous fun p : Circle × ℝ =>
          (p.1, Circle.exp (π * p.2 / S.num))))).isClosed
  refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩), K, hK0,
    fun x => rfl, fun p => ?_, fun u k hk t x hx => ?_⟩
  · show move (p.1, (p.2 : M)) ∈ S.pieceOne
    have h1 : (p.2 : M) ∈ S.pieceOne :=
      union_subset inter_subset_left (S.annulus_subset_pieceOne hl) p.2.2
    by_cases hr : (p.2 : M) ∈ range S.collar
    · obtain ⟨q, hq⟩ := hr
      rw [← hq] at h1 ⊢
      rw [hmove]
      exact (S.collar_mem_pieceOne (q.1, φ p.1 q)).2 ((S.collar_mem_pieceOne q).1 h1)
    · rwa [hout _ _ hr]
  show move (t, (x : M)) = _
  rw [hx]
  show move (t, S.collar ((u, S.rimAngle k), 0)) = S.collar ((u, S.rimAngle k), 0)
  rw [hmove]
  simp only [φ, slideHeight, if_neg hk]

end CyclicSurgery.Split

end
