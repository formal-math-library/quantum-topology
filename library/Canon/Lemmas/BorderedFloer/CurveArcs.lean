/-
The α-arcs met by a curve of a bordered diagram along the line at one.
-/
import Canon.Lemmas.BorderedFloer.CurveProjection
import Canon.Lemmas.BorderedFloer.CurvePunctures

/-!
# The arcs along the line at one

A curve of a bordered diagram meets over each height off the punctures at east infinity exactly
`k` arcs.  They do not change between two such heights with no puncture between them, are the
arcs occupied by the first generator far down and those occupied by the second far up, and at a
height with `l` punctures there are `k - l` of them.

## Main results

* `BorderedFloer.CurveArcs.ncard_arcsAt`.
* `BorderedFloer.CurveArcs.arcsAt_eq_of_noPuncture`.
* `BorderedFloer.CurveArcs.eventually_arcsAt_atBot`,
  `BorderedFloer.CurveArcs.eventually_arcsAt_atTop`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.CurveArcs

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type}

variable (H) in
/-- The arcs met off the punctures over `1 + i t`. -/
def arcsAt (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ) (t : ℝ) : Set (Fin (2 * k)) :=
  {i | ∃ q, q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + t * Complex.I ∧ u q ∈ range (H.arc i)}

/-- A generator occupies `k` arcs. -/
theorem card_occupied (x : H.Generator) : (H.occupied x).card = k := by
  classical
  choose f hf hu using fun l => x.2.2.2.1 l
  have hA : (x.1 ∩ ⋃ l, range (H.alpha l)).ncard = H.alphaCount := by
    have hx : x.1 ∩ ⋃ l, range (H.alpha l) = range f := by
      refine subset_antisymm (fun a ha => ?_) ?_
      · obtain ⟨l, hl⟩ := mem_iUnion.1 ha.2
        exact ⟨l, (hu l a ⟨ha.1, hl⟩).symm⟩
      · rintro _ ⟨l, rfl⟩
        exact ⟨(hf l).1, mem_iUnion.2 ⟨l, (hf l).2⟩⟩
    rw [hx, ← image_univ, InjOn.ncard_image, ncard_univ, Nat.card_fin]
    intro l _ m _ hlm
    by_contra hne
    exact disjoint_left.1 (H.circle_spec.2.2.2 hne) (hf l).2 (hlm ▸ (hf m).2)
  have hmem : ∀ i, i ∈ H.occupied x ↔ (x.1 ∩ range (H.arc i)).Nonempty := fun i => by
    simp [AnalyticBorderedDiagram.occupied]
  let p : Fin (2 * k) → H.Surface := fun i =>
    if h : (x.1 ∩ range (H.arc i)).Nonempty then h.choose else H.puncture
  have hp : ∀ i ∈ H.occupied x, p i ∈ x.1 ∩ range (H.arc i) := fun i hi => by
    simp only [p, dif_pos ((hmem i).1 hi)]
    exact ((hmem i).1 hi).choose_spec
  have hB : (x.1 ∩ ⋃ i, range (H.arc i)).ncard = (H.occupied x).card := by
    have himg : x.1 ∩ ⋃ i, range (H.arc i) = p '' ↑(H.occupied x) := by
      refine subset_antisymm (fun a ha => ?_) ?_
      · obtain ⟨i, hi⟩ := mem_iUnion.1 ha.2
        have hi' : i ∈ H.occupied x := (hmem i).2 ⟨a, ha.1, hi⟩
        exact ⟨i, hi', x.2.2.2.2 i (hp i hi') ⟨ha.1, hi⟩⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨(hp i hi).1, mem_iUnion.2 ⟨i, (hp i hi).2⟩⟩
    rw [himg, InjOn.ncard_image, ncard_coe_finset]
    intro i hi j hj hij
    by_contra hne
    exact (x.2.1 (hp i hi).1).1.2 ((H.arc_spec.2 i j hne).subset ⟨(hp i hi).2, hij ▸ (hp j hj).2⟩)
  have hsplit : x.1 = (x.1 ∩ ⋃ l, range (H.alpha l)) ∪ (x.1 ∩ ⋃ i, range (H.arc i)) := by
    refine subset_antisymm (fun a ha => ?_) (union_subset inter_subset_left inter_subset_left)
    rcases (x.2.1 ha).1.1 with (h | h) | h
    · exact absurd h (x.2.1 ha).1.2
    · exact .inl ⟨ha, h⟩
    · exact .inr ⟨ha, h⟩
  have hdis : Disjoint (x.1 ∩ ⋃ l, range (H.alpha l)) (x.1 ∩ ⋃ i, range (H.arc i)) :=
    disjoint_left.2 fun a ha hb => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 ha.2
      obtain ⟨i, hi⟩ := mem_iUnion.1 hb.2
      exact disjoint_left.1 ((H.arc_spec.1 i).2.2.2 l) hi hl
  have hfin := CurvePunctures.finite_generator x
  have hg := CurveProjection.ncard_generator x
  rw [hsplit, ncard_union_eq hdis (hfin.inter_of_left _) (hfin.inter_of_left _), hA, hB] at hg
  simp only [AnalyticBorderedDiagram.genus] at hg
  omega

variable [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}

/-- Over each height the arcs met and the punctures at east infinity are together `k`. -/
theorem ncard_arcsAt (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (t : ℝ) :
    (arcsAt H Pm Pp E u v t).ncard + {q | q ∈ E ∧ v q = 1 + t * Complex.I}.ncard = k := by
  set A := {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + t * Complex.I ∧ u q ∈ ⋃ i, range (H.arc i)}
  have hidx : ∀ q : A, ∃ i, u q ∈ range (H.arc i) := fun q => mem_iUnion.1 q.2.2.2
  choose idx hidx' using hidx
  have hne : ∀ q : A, u q ≠ H.puncture := fun q hq => q.2.1 (.inr ((h.eq_puncture_iff q).1 hq))
  have himg : arcsAt H Pm Pp E u v t = range idx := by
    refine subset_antisymm ?_ ?_
    · rintro i ⟨q, h1, h2, h3⟩
      refine ⟨⟨q, h1, h2, mem_iUnion.2 ⟨i, h3⟩⟩, ?_⟩
      by_contra hne'
      exact hne ⟨q, h1, h2, mem_iUnion.2 ⟨i, h3⟩⟩ ((H.arc_spec.2 _ i hne').subset ⟨hidx' _, h3⟩)
    · rintro _ ⟨q, rfl⟩
      exact ⟨q, q.2.1, q.2.2.1, hidx' q⟩
  have hinj : Function.Injective idx := fun q r hqr =>
    Subtype.ext ((h.monotone t).2.2 (idx q) ⟨q.2.1, q.2.2.1, hidx' q⟩
      ⟨r.2.1, r.2.2.1, hqr ▸ hidx' r⟩)
  rw [himg, ← image_univ, hinj.injOn.ncard_image, ncard_univ, Nat.card_coe_set_eq]
  exact CurveProjection.ncard_arc_add_east h t

/-- Off the heights of the punctures exactly `k` arcs are met. -/
theorem ncard_arcsAt_of_noPuncture (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {t : ℝ}
    (ht : ∀ q ∈ E, v q ≠ 1 + t * Complex.I) : (arcsAt H Pm Pp E u v t).ncard = k := by
  have h1 := ncard_arcsAt h t
  rwa [show {q | q ∈ E ∧ v q = 1 + t * Complex.I} = ∅ from
    eq_empty_of_forall_notMem fun q hq => ht q hq.1 hq.2, ncard_empty, add_zero] at h1

/-- An arc met over a height is met over the nearby heights. -/
theorem eventually_mem_arcsAt (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {t : ℝ} {i : Fin (2 * k)}
    (hi : i ∈ arcsAt H Pm Pp E u v t) : ∀ᶠ t' in 𝓝 t, i ∈ arcsAt H Pm Pp E u v t' := by
  obtain ⟨q, hq, hvq, huq⟩ := hi
  exact (h.isWeakCurve.eventually_exists_near hq hvq huq univ_mem).mono fun _ ⟨p, _, hp⟩ => ⟨p, hp⟩

/-- Between two heights with no puncture between them the arcs met do not change. -/
theorem arcsAt_eq_of_noPuncture (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {S : Set ℝ}
    (hS : IsPreconnected S) (hE : ∀ q ∈ E, ∀ t ∈ S, v q ≠ 1 + t * Complex.I) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) : arcsAt H Pm Pp E u v a = arcsAt H Pm Pp E u v b := by
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    (f := fun t : S => arcsAt H Pm Pp E u v t)
    ((IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_) ⟨a, ha⟩ ⟨b, hb⟩
  have hall : ∀ᶠ s in 𝓝 (t : ℝ), ∀ i : arcsAt H Pm Pp E u v t, (i : Fin (2 * k)) ∈
      arcsAt H Pm Pp E u v s :=
    eventually_all.2 fun i => eventually_mem_arcsAt h i.2
  filter_upwards [continuous_subtype_val.continuousAt.eventually hall] with s hs
  exact (eq_of_subset_of_ncard_le (fun i hi => hs ⟨i, hi⟩) (by
    rw [ncard_arcsAt_of_noPuncture h fun q hq => hE q hq s s.2,
      ncard_arcsAt_of_noPuncture h fun q hq => hE q hq t t.2]) (toFinite _)).symm

/-- Far from the ends an arc occupied by the generator at an end is met, if a branch of the curve
there takes all values near the end. -/
theorem exists_mem_arc_near_end (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {q : X}
    (hq : q ∈ Pm ∪ Pp) {i : Fin (2 * k)} (hi : u q ∈ range (H.arc i)) :
    ∃ N ∈ 𝓝 q, ∀ p ∈ N \ {q}, ∀ t : ℝ, p ∉ Pm ∪ Pp → v p = 1 + t * Complex.I →
      i ∈ arcsAt H Pm Pp E u v t := by
  have := h.source.2
  have hv := CurveProjection.isStripMap h
  have hqE : q ∉ E := fun h' => disjoint_left.1 h.punctures.2.2.2 hq h'
  have hne : u q ≠ H.puncture := fun h' => hqE ((h.eq_puncture_iff q).1 h')
  refine ⟨u ⁻¹' {b | b ∈ H.alphaSet → b ≠ H.puncture → b ∈ range (H.arc i)} ∩ Eᶜ,
    inter_mem (h.continuous.1.continuousAt.preimage_mem_nhds (eventually_mem_arc hi hne))
      ((h.punctures.1.subset subset_union_right).isClosed.isOpen_compl.mem_nhds hqE),
    fun p hp t hpPQ hpv => ?_⟩
  obtain ⟨⟨hpu, hpE⟩, -⟩ := hp
  have hP : p ∉ Pm ∪ Pp ∪ E := fun h' => h'.elim hpPQ hpE
  refine ⟨p, hP, hpv, hpu ?_ fun h' => hpE ((h.eq_puncture_iff p).1 h')⟩
  have hpb : p ∈ (𝓡∂ 2).boundary X := by
    by_contra hpb
    exact (hv.re_mem_Ioo hpb).2.ne (by simp [hpv])
  rcases h.boundary p ⟨hpb, hP⟩ with h1 | h1
  · exact h1.2
  · rw [hpv] at h1
    simp at h1

/-- The punctures at east infinity have bounded heights. -/
theorem exists_height_bound (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) :
    ∃ R : ℝ, ∀ q ∈ E, ∀ t : ℝ, v q = 1 + t * Complex.I → |t| < R := by
  obtain ⟨R, hR⟩ := ((h.punctures.1.subset subset_union_right).image
    fun q => |(v q).im|).bddAbove
  refine ⟨R + 1, fun q hq t ht => ?_⟩
  have : |(v q).im| ≤ R := hR ⟨q, hq, rfl⟩
  simp [ht] at this
  linarith

/-- Far down the arcs met are those occupied by the first generator. -/
theorem eventually_arcsAt_atBot (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) :
    ∀ᶠ t in atBot, arcsAt H Pm Pp E u v t = ↑(H.occupied x) := by
  have := h.source.1
  have := h.source.2
  obtain ⟨R, hR⟩ := exists_height_bound h
  have hsub : ∀ i : ↥(↑(H.occupied x) : Set (Fin (2 * k))), ∀ᶠ t in atBot,
      (i : Fin (2 * k)) ∈ arcsAt H Pm Pp E u v t := fun ⟨i, hi⟩ => by
    obtain ⟨a, hax, hai⟩ : (x.1 ∩ range (H.arc i)).Nonempty := by
      simpa [AnalyticBorderedDiagram.occupied] using hi
    obtain ⟨q, hq, rfl⟩ := h.asymptotic.1.2.symm.subset hax
    obtain ⟨N, hN, hN'⟩ := exists_mem_arc_near_end h (.inl hq) hai
    obtain ⟨U, hU, -, -, -, R', hR'⟩ := (CurveProjection.isStripMap h).exists_injOn_bot hq hN
    filter_upwards [eventually_lt_atBot R'] with t ht
    obtain ⟨p, hp, hpP, hpv⟩ := hR' (1 + t * Complex.I) (by simp) (by simpa using ht)
    exact hN' p ⟨hU hp.1, hp.2⟩ t hpP hpv
  filter_upwards [eventually_all.2 hsub, eventually_le_atBot (-R)] with t ht htR
  refine (eq_of_subset_of_ncard_le (fun i hi => ht ⟨i, hi⟩) ?_ (toFinite _)).symm
  rw [ncard_coe_finset, card_occupied, ncard_arcsAt_of_noPuncture h fun q hq hvq => ?_]
  have := (abs_lt.1 (hR q hq t hvq)).1
  linarith

/-- Far up the arcs met are those occupied by the second generator. -/
theorem eventually_arcsAt_atTop (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) :
    ∀ᶠ t in atTop, arcsAt H Pm Pp E u v t = ↑(H.occupied y) := by
  have := h.source.1
  have := h.source.2
  obtain ⟨R, hR⟩ := exists_height_bound h
  have hsub : ∀ i : ↥(↑(H.occupied y) : Set (Fin (2 * k))), ∀ᶠ t in atTop,
      (i : Fin (2 * k)) ∈ arcsAt H Pm Pp E u v t := fun ⟨i, hi⟩ => by
    obtain ⟨a, hay, hai⟩ : (y.1 ∩ range (H.arc i)).Nonempty := by
      simpa [AnalyticBorderedDiagram.occupied] using hi
    obtain ⟨q, hq, rfl⟩ := h.asymptotic.2.2.symm.subset hay
    obtain ⟨N, hN, hN'⟩ := exists_mem_arc_near_end h (.inr hq) hai
    obtain ⟨U, hU, -, -, -, R', hR'⟩ := (CurveProjection.isStripMap h).exists_injOn_top hq hN
    filter_upwards [eventually_gt_atTop R'] with t ht
    obtain ⟨p, hp, hpP, hpv⟩ := hR' (1 + t * Complex.I) (by simp) (by simpa using ht)
    exact hN' p ⟨hU hp.1, hp.2⟩ t hpP hpv
  filter_upwards [eventually_all.2 hsub, eventually_ge_atTop R] with t ht htR
  refine (eq_of_subset_of_ncard_le (fun i hi => ht ⟨i, hi⟩) ?_ (toFinite _)).symm
  rw [ncard_coe_finset, card_occupied, ncard_arcsAt_of_noPuncture h fun q hq hvq => ?_]
  have := (abs_lt.1 (hR q hq t hvq)).2
  linarith

end BorderedFloer.CurveArcs
