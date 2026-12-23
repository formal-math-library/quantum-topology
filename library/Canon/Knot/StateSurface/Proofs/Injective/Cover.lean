import Canon.Knot.StateSurface.Proofs.Injective.Pocket
import Canon.Other.Proofs.Lemmas.Topology.GraphCoverLoops

/-!
# The surface of a drawing, less the link, is covered along its state graph

The piece of a disc is the disc with more than half of every band that ends on it, and the gate
of a band is its middle, both off the link.  Pieces are open in the surface less the link.  Where
the two ends of every band are on two discs, a piece shrinks along its bands onto its disc and
there to the centre, as the inside of a disc is off the link, so it is simply connected.  Pieces
of two discs meet only in gates.

## Main results

* `SkeinStructure.StateSurface.Drawing.exists_graphCover`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  {d : Drawing L F V} {e : Fin C.numCrossings → Bool → Fin d.numDiscs}
  {c : Fin C.numCrossings} {w : ℝ × ℝ}

/-- The domain of the band coordinates. -/
abbrev bandRect : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc 0 1

/-- The band coordinates of more than half of a band, on the side of one end. -/
def halfBand (σ : Bool) : Set (ℝ × ℝ) :=
  {w | w ∈ bandRect ∧ -(1 / 2 : ℝ) < endCoord σ * w.1}

/-- The disc `j` and more than half of each band that ends on it. -/
def pieceSet (d : Drawing L F V) (e : Fin C.numCrossings → Bool → Fin d.numDiscs)
    (j : Fin d.numDiscs) : Set (EuclideanSpace ℝ (Fin 3)) :=
  range (d.disc j) ∪ {p | ∃ c σ, e c σ = j ∧ p ∈ d.bandPoint c '' halfBand σ}

/-- The middle of a band, off its edges. -/
def gateSet (d : Drawing L F V) (c : Fin C.numCrossings) : Set (EuclideanSpace ℝ (Fin 3)) :=
  d.bandPoint c '' (Ioo (-(1 / 2)) (1 / 2) ×ˢ Ioo 0 1)

/-- The band coordinates moved towards the end `σ`. -/
def slideTo (σ : Bool) (w : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := ((1 - t) * w.1 + t * endCoord σ, w.2)

/-- Sliding towards an end stays in its half of the band. -/
theorem slideTo_mem {σ : Bool} (hw : w ∈ halfBand σ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    slideTo σ w t ∈ halfBand σ := by
  obtain ⟨⟨⟨s0, s1⟩, hu⟩, hσ⟩ := hw
  obtain ⟨t0, t1⟩ := ht
  cases σ <;> simp only [endCoord, if_true, Bool.false_eq_true, if_false] at hσ <;>
    refine ⟨⟨⟨?_, ?_⟩, hu⟩, ?_⟩ <;>
    simp only [slideTo, endCoord, if_true, Bool.false_eq_true, if_false] <;> nlinarith

/-- The points of the bands have their coordinates once. -/
theorem bandPoint_inj {c' : Fin C.numCrossings} {v : ℝ × ℝ} (hw : w ∈ bandRect)
    (hv : v ∈ bandRect) (h : d.bandPoint c w = d.bandPoint c' v) : c = c' ∧ w = v := by
  obtain ⟨hg, hz⟩ := Prod.ext_iff.1 (planeHeightHomeomorph.injective h)
  obtain rfl : c = c' := by
    by_contra hne
    exact disjoint_left.1 (d.disjoint_box hne) ⟨_, bandBase_mem_square hw.1 hw.2, hg⟩
      ⟨_, bandBase_mem_square hv.1 hv.2, rfl⟩
  have hb := d.injOn_box c (bandBase_mem_square hw.1 hw.2) (bandBase_mem_square hv.1 hv.2) hg
  simp only [bandBase, Prod.mk.injEq] at hb hz
  have h1 : w.1 = v.1 := by linarith [hb.1, hb.2]
  refine ⟨rfl, Prod.ext h1 ?_⟩
  rcases eq_or_ne v.1 0 with h0 | h0
  · rw [h1, h0, neg_zero] at hz
    have := d.hi_pos c 0 (by norm_num)
    have := d.lo_neg c 0 (by norm_num)
    by_contra hne
    exact mul_ne_zero (sub_ne_zero.2 hne) (show d.lo c 0 - d.hi c 0 ≠ 0 by linarith)
      (by linear_combination hz)
  · exact mul_right_cancel₀ h0 (by rw [h1] at hb; linarith [hb.2])

/-- A band meets the link in its two long edges. -/
theorem bandPoint_mem_carrier_iff (hw : w ∈ bandRect) :
    d.bandPoint c w ∈ L.carrier ↔ w.2 = 0 ∨ w.2 = 1 := by
  rw [bandPoint, d.mem_carrier_iff c _ (bandBase_mem_square hw.1 hw.2)]
  simp only [bandBase]
  constructor
  · rintro (⟨h0, hz⟩ | ⟨h0, hz⟩) <;> rcases eq_or_ne w.1 0 with hs | hs
    · simp only [hs, mul_zero, neg_zero] at hz
      have := d.hi_pos c 0 (by norm_num)
      have := d.lo_neg c 0 (by norm_num)
      exact Or.inl (mul_right_cancel₀ (show d.lo c 0 - d.hi c 0 ≠ 0 by linarith)
        (by linear_combination hz))
    · exact Or.inl ((mul_eq_zero.1 (neg_eq_zero.1 h0)).resolve_right hs)
    · simp only [hs, mul_zero, neg_zero] at hz
      have := d.hi_pos c 0 (by norm_num)
      have := d.lo_neg c 0 (by norm_num)
      exact Or.inr (mul_right_cancel₀ (show d.lo c 0 - d.hi c 0 ≠ 0 by linarith)
        (by linear_combination hz))
    · exact Or.inr (by linarith [(mul_eq_zero.1 h0).resolve_right hs])
  · rintro (h | h) <;> simp [h]

/-- A band meets a disc only at an end on that disc. -/
theorem exists_end_of_mem_disc (he : d.IsEndDisc e) {j : Fin d.numDiscs} (hw : w ∈ bandRect)
    (h : d.bandPoint c w ∈ range (d.disc j)) : ∃ σ, w.1 = endCoord σ ∧ e c σ = j := by
  obtain ⟨σ, hσ⟩ : ∃ σ, w.1 = endCoord σ := by
    rcases d.disc_inter_band j c _ hw.1 _ hw.2 h with hs | hs
    exacts [⟨false, by simp [endCoord, hs]⟩, ⟨true, by simp [endCoord, hs]⟩]
  refine ⟨σ, hσ, ?_⟩
  by_contra hne
  refine disjoint_left.1 (d.disjoint_disc hne) (he c σ w.2 hw.2) ?_
  rwa [← hσ]

/-- A half of a band holds one of the two ends only. -/
theorem eq_of_end_mem_halfBand {σ τ : Bool} (hw : w ∈ halfBand σ) (h : w.1 = endCoord τ) :
    σ = τ := by
  have := hw.2
  rw [h] at this
  cases σ <;> cases τ <;>
    simp only [endCoord, if_true, Bool.false_eq_true, if_false] at this <;>
    first | rfl | linarith

/-- The surface is the union of its discs and bands. -/
theorem surface_eq_union_band (d : Drawing L F V) :
    F = (⋃ j, range (d.disc j)) ∪ ⋃ c, d.band c := d.surface_eq

/-- A piece lies on the surface. -/
theorem pieceSet_subset (j : Fin d.numDiscs) : d.pieceSet e j ⊆ F := by
  rintro p (h | ⟨c, σ, -, w, hw, rfl⟩) <;> refine d.surface_eq_union_band.ge ?_
  exacts [Or.inl (mem_iUnion.2 ⟨j, h⟩), Or.inr (mem_iUnion.2 ⟨c, w, hw.1, rfl⟩)]

/-- The centre of a disc lies on the surface off the link. -/
theorem disc_zero_mem (j : Fin d.numDiscs) : d.disc j 0 ∈ F \ L.carrier :=
  ⟨d.surface_eq_union_band.ge (Or.inl (mem_iUnion.2 ⟨j, mem_range_self _⟩)),
    disc_not_mem_carrier (by simp)⟩

/-- The pieces cover the surface. -/
theorem exists_mem_pieceSet (d : Drawing L F V) (e : Fin C.numCrossings → Bool → Fin d.numDiscs)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) : ∃ j, p ∈ d.pieceSet e j := by
  rw [d.surface_eq_union_band] at hp
  rcases hp with hp | hp
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    exact ⟨j, Or.inl hj⟩
  · obtain ⟨c, w, hw, rfl⟩ := mem_iUnion.1 hp
    rcases le_total 0 w.1 with h | h
    · exact ⟨_, Or.inr ⟨c, true, rfl, w, ⟨hw, by simp [endCoord]; linarith⟩, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨c, false, rfl, w, ⟨hw, by simp [endCoord]; linarith⟩, rfl⟩⟩

/-- A piece is open in the surface less the link. -/
theorem isOpen_pieceSet (he : d.IsEndDisc e) (j : Fin d.numDiscs) :
    IsOpen (Subtype.val ⁻¹' d.pieceSet e j : Set ↥(F \ L.carrier)) := by
  let B : Fin C.numCrossings → Set (ℝ × ℝ) := fun c =>
    bandRect ∩ ⋂ σ, ⋂ (_ : e c σ = j), {w | endCoord σ * w.1 ≤ -(1 / 2)}
  let K := (⋃ k ∈ {k | k ≠ j}, range (d.disc k)) ∪ ⋃ c, d.bandPoint c '' B c
  have hK : IsClosed K := by
    refine ((toFinite _).isClosed_biUnion fun k _ => (isCompact_range
      (d.isEmbedding_disc k).continuous).isClosed).union (isClosed_iUnion_of_finite fun c => ?_)
    exact (((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_iInter fun σ =>
      isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)).image
        (d.continuous_bandPoint c)).isClosed
  suffices h : ∀ p ∈ F, p ∈ d.pieceSet e j ↔ p ∉ K by
    rw [show (Subtype.val ⁻¹' d.pieceSet e j : Set ↥(F \ L.carrier)) = Subtype.val ⁻¹' Kᶜ from
      Set.ext fun p => h p.1 p.2.1]
    exact hK.isOpen_compl.preimage continuous_subtype_val
  intro p hp
  constructor
  · rintro (hj | ⟨c, σ, hσj, w, hw, rfl⟩) (hK | hK)
    · obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 hK
      exact disjoint_left.1 (d.disjoint_disc hk) hpk hj
    · obtain ⟨c, w, ⟨hw, hB⟩, rfl⟩ := mem_iUnion.1 hK
      obtain ⟨σ, hs, hσj⟩ := exists_end_of_mem_disc he hw hj
      have := mem_iInter₂.1 hB σ hσj
      simp only [mem_ofPred_eq, hs] at this
      cases σ <;> norm_num [endCoord] at this
    · obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 hK
      obtain ⟨τ, hs, rfl⟩ := exists_end_of_mem_disc he hw.1 hpk
      exact hk (eq_of_end_mem_halfBand hw hs ▸ hσj)
    · obtain ⟨c', v, ⟨hv, hB⟩, hvw⟩ := mem_iUnion.1 hK
      obtain ⟨rfl, rfl⟩ := bandPoint_inj hv hw.1 hvw
      exact not_lt.2 (mem_iInter₂.1 hB σ hσj) hw.2
  · intro h
    rw [d.surface_eq_union_band] at hp
    rcases hp with hp | hp
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
      by_cases hkj : k = j
      · exact Or.inl (hkj ▸ hk)
      · exact absurd (Or.inl (mem_iUnion₂.2 ⟨k, hkj, hk⟩)) h
    · obtain ⟨c, w, hw, rfl⟩ := mem_iUnion.1 hp
      by_contra hn
      refine h (Or.inr (mem_iUnion.2 ⟨c, w, ⟨hw, mem_iInter₂.2 fun σ hσ => ?_⟩, rfl⟩))
      exact le_of_not_gt fun hlt => hn (Or.inr ⟨c, σ, hσ, w, ⟨hw, hlt⟩, rfl⟩)

/-- The middle of a band is in the pieces of its two ends, off the link. -/
theorem gateSet_subset (c : Fin C.numCrossings) (σ : Bool) :
    d.gateSet c ⊆ (F \ L.carrier) ∩ d.pieceSet e (e c σ) := by
  rintro _ ⟨w, ⟨⟨s0, s1⟩, u0, u1⟩, rfl⟩
  have hw : w ∈ bandRect := ⟨⟨by linarith, by linarith⟩, u0.le, u1.le⟩
  have hp : d.bandPoint c w ∈ d.pieceSet e (e c σ) :=
    Or.inr ⟨c, σ, rfl, w, ⟨hw, by cases σ <;> simp [endCoord] <;> linarith⟩, rfl⟩
  refine ⟨⟨pieceSet_subset _ hp, fun h => ?_⟩, hp⟩
  rcases (bandPoint_mem_carrier_iff hw).1 h with h' | h' <;> linarith

/-- Pieces of two discs meet only in the middles of the bands between the discs. -/
theorem exists_gateSet_of_mem_pieceSet (he : d.IsEndDisc e) {i j : Fin d.numDiscs} (hij : i ≠ j)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ L.carrier) (hi : p ∈ d.pieceSet e i)
    (hj : p ∈ d.pieceSet e j) :
    ∃ c, p ∈ d.gateSet c ∧ (e c true = i ∧ e c false = j ∨ e c true = j ∧ e c false = i) := by
  have key : ∀ {i j}, i ≠ j → ∀ {c σ}, ∀ w ∈ halfBand σ, e c σ = i →
      d.bandPoint c w ∉ range (d.disc j) := by
    rintro i j hij c σ w hw rfl h
    obtain ⟨τ, hs, rfl⟩ := exists_end_of_mem_disc he hw.1 h
    exact hij (eq_of_end_mem_halfBand hw hs ▸ rfl)
  rcases hi with hi | ⟨c, σ, hσ, w, hw, rfl⟩
  · rcases hj with hj | ⟨c, σ, hσ, w, hw, rfl⟩
    · exact absurd hj (disjoint_left.1 (d.disjoint_disc hij) hi)
    · exact absurd hi (key hij.symm w hw hσ)
  · rcases hj with hj | ⟨c', τ, hτ, v, hv, hvw⟩
    · exact absurd hj (key hij w hw hσ)
    · obtain ⟨rfl, rfl⟩ := bandPoint_inj hv.1 hw.1 hvw
      have hne : σ ≠ τ := fun h => hij (by rw [← hσ, h, hτ])
      have hu : v.2 ≠ 0 ∧ v.2 ≠ 1 := not_or.1 (mt (bandPoint_mem_carrier_iff hv.1).2 hp)
      refine ⟨c', ⟨v, ⟨?_, hv.1.2.1.lt_of_ne hu.1.symm, hv.1.2.2.lt_of_ne hu.2⟩, rfl⟩, ?_⟩
      · have h1 := hw.2
        have h2 := hv.2
        cases σ <;> cases τ <;>
          simp only [endCoord, if_true, Bool.false_eq_true, if_false] at h1 h2 <;>
          first | exact absurd rfl hne | exact ⟨by linarith, by linarith⟩
      · cases σ <;> cases τ
        exacts [absurd rfl hne, Or.inr ⟨hτ, hσ⟩, Or.inl ⟨hσ, hτ⟩, absurd rfl hne]

/-- A piece of the surface less the link is contractible, when the two ends of each band are on
two discs. -/
theorem contractibleSpace_pieceSet (he : d.IsEndDisc e) (hne : ∀ c, e c true ≠ e c false)
    (j : Fin d.numDiscs) : ContractibleSpace ↥(d.pieceSet e j ∩ (F \ L.carrier)) := by
  classical
  set P := d.pieceSet e j ∩ (F \ L.carrier)
  let end' : Fin C.numCrossings → Bool := fun c => decide (e c true = j)
  have hend : ∀ {c σ}, e c σ = j → end' c = σ := by
    rintro c σ rfl
    cases σ
    · exact decide_eq_false (hne c)
    · exact decide_eq_true rfl
  -- the slide onto the disc
  obtain ⟨S, hSband, hSout⟩ : ∃ S : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ c, ∀ w ∈ bandRect, ∀ t,
        S (d.bandPoint c w, t) = d.bandPoint c (slideTo (end' c) w t)) ∧
      ∀ p t, (∀ c, p ∉ d.band c) → S (p, t) = p := by
    refine ⟨fun a => if h : ∃ c, a.1 ∈ d.band c then d.bandPoint h.choose
      (slideTo (end' h.choose) (Function.invFunOn (d.bandPoint h.choose) bandRect a.1) a.2)
      else a.1, fun c w hw t => ?_, fun p t h => dif_neg fun ⟨c, hc⟩ => h c hc⟩
    have h : ∃ c', d.bandPoint c w ∈ d.band c' := ⟨c, w, hw, rfl⟩
    obtain ⟨v, hv, hvw⟩ := h.choose_spec
    obtain ⟨hd, -⟩ := bandPoint_inj hv hw hvw
    have hinv : Function.invFunOn (d.bandPoint c) bandRect (d.bandPoint c w) = w :=
      InjOn.leftInvOn_invFunOn (fun _ ha _ hb hab => (bandPoint_inj ha hb hab).2) hw
    simp only [dif_pos h, hd, hinv]
  have hSdisc : ∀ z t, S (d.disc j z, t) = d.disc j z := by
    intro z t
    by_cases h : ∃ c, d.disc j z ∈ d.band c
    · obtain ⟨c, w, hw, hwz⟩ := h
      obtain ⟨σ, hs, hσ⟩ := exists_end_of_mem_disc he hw (j := j) ⟨z, hwz.symm⟩
      rw [← hwz, hSband c w hw, hend hσ]
      exact congrArg _ (Prod.ext (by simp only [slideTo, hs]; ring) rfl)
    · exact hSout _ t fun c hc => h ⟨c, hc⟩
  have hScont : ContinuousOn S (((⋃ c, d.band c) ∪ range (d.disc j)) ×ˢ univ) := by
    rw [union_prod, iUnion_prod_const]
    refine ContinuousOn.union_of_isClosed ((locallyFinite_of_finite _).continuousOn_iUnion
      (fun c => isClosed_band.prod isClosed_univ) fun c => ?_) ?_
      (isClosed_iUnion_of_finite fun c => isClosed_band.prod isClosed_univ)
      ((isCompact_range (d.isEmbedding_disc j).continuous).isClosed.prod isClosed_univ)
    · have hinj : InjOn (d.bandPoint c) bandRect := fun _ ha _ hb hab =>
        (bandPoint_inj ha hb hab).2
      have hcoord : ContinuousOn (fun a : EuclideanSpace ℝ (Fin 3) × ℝ =>
          (Function.invFunOn (d.bandPoint c) bandRect a.1, a.2)) (d.band c ×ˢ univ) :=
        ((Canon.StateSurface.continuousOn_invFunOn (isCompact_Icc.prod isCompact_Icc)
          (d.continuous_bandPoint c).continuousOn hinj).comp continuousOn_fst
          fun a ha => ha.1).prodMk continuousOn_snd
      have hslide : Continuous fun a : (ℝ × ℝ) × ℝ =>
          d.bandPoint c (slideTo (end' c) a.1 a.2) :=
        (d.continuous_bandPoint c).comp (by unfold slideTo; fun_prop)
      refine (hslide.comp_continuousOn hcoord).congr ?_
      rintro ⟨_, t⟩ ⟨⟨w, hw, rfl⟩, -⟩
      simp only [Function.comp_apply, hSband c w hw, hinj.leftInvOn_invFunOn hw]
    · refine continuous_fst.continuousOn.congr ?_
      rintro ⟨_, t⟩ ⟨⟨z, rfl⟩, -⟩
      exact hSdisc z t
  have hdom : ∀ p ∈ P, p ∈ (⋃ c, d.band c) ∪ range (d.disc j) := by
    rintro p ⟨h | ⟨c, σ, -, w, hw, rfl⟩, -⟩
    exacts [Or.inr h, Or.inl (mem_iUnion.2 ⟨c, w, hw.1, rfl⟩)]
  have hslide : ∀ p ∈ P, ∀ t ∈ Icc (0 : ℝ) 1,
      S (p, t) ∈ P ∧ S (p, 0) = p ∧ S (p, 1) ∈ range (d.disc j) := by
    rintro p ⟨⟨z, rfl⟩ | ⟨c, σ, hσ, w, hw, rfl⟩, hp⟩ t ht
    · simp only [hSdisc]
      exact ⟨⟨Or.inl (mem_range_self z), hp⟩, trivial, mem_range_self z⟩
    · simp only [hSband c w hw.1, hend hσ]
      have hm := slideTo_mem hw ht
      have hpiece : d.bandPoint c (slideTo σ w t) ∈ d.pieceSet e j :=
        Or.inr ⟨c, σ, hσ, _, hm, rfl⟩
      refine ⟨⟨hpiece, pieceSet_subset _ hpiece, fun h => hp.2 ?_⟩, ?_, ?_⟩
      · exact (bandPoint_mem_carrier_iff hw.1).2 ((bandPoint_mem_carrier_iff hm.1).1 h)
      · simp [slideTo]
      · simpa [slideTo, hσ] using he c σ w.2 hw.1.2
  -- the disc shrinks to its centre off the link
  let h := (d.isEmbedding_disc j).toHomeomorph
  let back : C(P, Metric.closedBall (0 : ℂ) 1) := (h.symm : C(_, _)).comp
    ⟨fun p : P => (⟨S (p.1, 1), (hslide _ p.2 1 ⟨zero_le_one, le_rfl⟩).2.2⟩ :
        range (d.disc j)),
      (hScont.comp_continuous (f := fun p : P => (p.1, (1 : ℝ))) (by fun_prop)
        fun p => ⟨hdom _ p.2, mem_univ _⟩).subtype_mk _⟩
  have hback : ∀ p : P, d.disc j (back p) = S (p.1, 1) := fun p =>
    congrArg Subtype.val (h.apply_symm_apply _)
  have hmemball : ∀ a : unitInterval × P,
      ((1 - (a.1 : ℝ)) • (back a.2 : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro a
    have hb := mem_closedBall_zero_iff.1 (back a.2).2
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 a.1.2.2)]
    exact mul_le_one₀ (by linarith [a.1.2.1]) (norm_nonneg _) hb
  have hshrink : ∀ a : unitInterval × P, d.disc j ⟨_, hmemball a⟩ ∈ P := by
    intro a
    refine ⟨Or.inl (mem_range_self _), ?_, ?_⟩
    · exact d.surface_eq_union_band.ge (Or.inl (mem_iUnion.2 ⟨j, mem_range_self _⟩))
    · rcases a.1.2.1.eq_or_lt with ht | ht
      · rw [show (⟨_, hmemball a⟩ : Metric.closedBall (0 : ℂ) 1) = back a.2 from
          Subtype.ext (by simp [← ht]), hback]
        exact (hslide _ a.2.2 1 ⟨zero_le_one, le_rfl⟩).1.2.2
      · refine disc_not_mem_carrier ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 a.1.2.2)]
        exact mul_lt_one_of_nonneg_of_lt_one_left (by linarith [a.1.2.2]) (by linarith)
          (mem_closedBall_zero_iff.1 (back a.2).2)
  let H₁ : C(unitInterval × P, P) := ⟨fun a => ⟨S (a.2.1, a.1), (hslide _ a.2.2 _ a.1.2).1⟩,
    (hScont.comp_continuous (by fun_prop) fun a => ⟨hdom _ a.2.2, mem_univ _⟩).subtype_mk _⟩
  let H₂ : C(unitInterval × P, P) := ⟨fun a => ⟨_, hshrink a⟩,
    ((d.isEmbedding_disc j).continuous.comp
      ((by fun_prop : Continuous fun a : unitInterval × P =>
        (1 - (a.1 : ℝ)) • (back a.2 : ℂ)).subtype_mk _)).subtype_mk _⟩
  have hcentre : d.disc j 0 ∈ P := ⟨Or.inl (mem_range_self _), disc_zero_mem j⟩
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨_, hcentre⟩, ?_⟩
  let f : C(P, P) := H₁.comp ((ContinuousMap.const P 1).prodMk (ContinuousMap.id P))
  refine ContinuousMap.Homotopic.trans (g := f) ?_ ?_
  · exact ⟨⟨H₁, fun p => Subtype.ext (hslide _ p.2 0 ⟨le_rfl, zero_le_one⟩).2.1, fun p => rfl⟩⟩
  · refine ⟨⟨H₂, fun p => Subtype.ext ?_, fun p => Subtype.ext (congrArg (d.disc j) ?_)⟩⟩
    · show d.disc j ⟨_, hmemball (0, p)⟩ = S (p.1, 1)
      rw [show (⟨_, hmemball (0, p)⟩ : Metric.closedBall (0 : ℂ) 1) = back p from
        Subtype.ext (by simp), hback]
    · exact Subtype.ext (by simp)

/-- A piece of the surface less the link is simply connected, when the two ends of each band are
on two discs. -/
theorem isSimplyConnected_pieceSet (he : d.IsEndDisc e) (hne : ∀ c, e c true ≠ e c false)
    (j : Fin d.numDiscs) :
    IsSimplyConnected (Subtype.val ⁻¹' d.pieceSet e j : Set ↥(F \ L.carrier)) := by
  rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, image_preimage_eq_inter_range,
    Subtype.range_coe]
  have := contractibleSpace_pieceSet he hne j
  exact SimplyConnectedSpace.ofContractible _

/-- The surface of a drawing less the link is covered along the graph with a vertex for each disc
and an edge for each band, when the two ends of each band are on two discs: from the middle of a
band the piece of each end holds that end's half. -/
theorem exists_graphCover (d : Drawing L F V) {e : Fin C.numCrossings → Bool → Fin d.numDiscs}
    (he : d.IsEndDisc e) (hne : ∀ c, e c true ≠ e c false) :
    ∃ G : Canon.GraphCover ↥(F \ L.carrier) (Fin d.numDiscs) (Fin C.numCrossings),
      G.src = (e · true) ∧ G.tgt = (e · false) ∧
      (∀ c, (G.middle c).1 = d.bandPoint c (0, 1 / 2)) ∧
      (∀ j, (G.centre j).1 = d.disc j 0) ∧
      (∀ j, ∀ q : ↥(F \ L.carrier), q.1 ∈ range (d.disc j) → q ∈ G.piece j) ∧
      ∀ c σ s u, ∀ q : ↥(F \ L.carrier), s ∈ Icc (-1 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
        0 ≤ endCoord σ * s → q.1 = d.bandPoint c (s, u) → q ∈ G.piece (e c σ) := by
  have hpc : ∀ c, IsPathConnected (Subtype.val ⁻¹' d.gateSet c : Set ↥(F \ L.carrier)) := by
    intro c
    rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_eq_left.2 ((gateSet_subset (e := e) c true).trans
        inter_subset_left)]
    exact (((convex_Ioo _ _).prod (convex_Ioo _ _)).isPathConnected
      (show (Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1).Nonempty from
        ⟨(0, 1 / 2), by norm_num, by norm_num⟩)).image (d.continuous_bandPoint c)
  have hmid : ∀ c, d.bandPoint c (0, 1 / 2) ∈ d.gateSet c := fun c =>
    ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine ⟨{
    piece := fun j => Subtype.val ⁻¹' d.pieceSet e j
    isOpen_piece := isOpen_pieceSet he
    isSimplyConnected_piece := isSimplyConnected_pieceSet he hne
    exists_mem_piece := fun q => d.exists_mem_pieceSet e q.2.1
    centre := fun j => ⟨_, disc_zero_mem j⟩
    centre_mem := fun j => Or.inl (mem_range_self _)
    gate := fun c => Subtype.val ⁻¹' d.gateSet c
    isPathConnected_gate := hpc
    middle := fun c => ⟨_, (gateSet_subset (e := e) c true (hmid c)).1⟩
    middle_mem := hmid
    src := (e · true)
    tgt := (e · false)
    gate_subset := fun c q hq => ⟨(gateSet_subset c true hq).2, (gateSet_subset c false hq).2⟩
    exists_gate := fun i j q hij hi hj =>
      exists_gateSet_of_mem_pieceSet he hij q.2.2 hi hj },
    rfl, rfl, fun c => rfl, fun j => rfl, fun j q hq => Or.inl hq, ?_⟩
  intro c σ s u q hs hu hsσ hq
  exact Or.inr ⟨c, σ, rfl, (s, u), ⟨⟨hs, hu⟩, by linarith⟩, hq.symm⟩

end SkeinStructure.StateSurface.Drawing
