/-
Flat pictures of diagrams, from the drawings of their matchings.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CurveTails
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StripPlaces
import Canon.Lemmas.WRT.PointStateSpace.Coloured

/-!
# Drawn tangles consist of flat pictures of diagrams

The bands along the drawing of a matching in the strip over a banded point, at the levels from `-24`
to `24`, are carried into the square `[-1, 1] × [0, 1]`.  There they are a flat picture of the
diagram of the matching.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.squarePlace`: the places of the strip in the square.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsDrawing.isFlatDiagram`: the bands along a drawing.
* `FurtherTheorems.GraphLikeBasis.IsDrawnTangle.exists_isFlatDiagram`: the drawn tangles.
-/

noncomputable section

open BordismB Function Set GilmerMasbaum Skein Sum
open Canon (PlanarMatching)
open Canon.Skein (IsPlanarTangle)
open TemperleyLiebB (Diagram)
open WRT (BandedPoints IsFlatDiagram PointFilling)
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.GraphLikeBasis

variable {m n N M : ℕ} {S : Set (ℝ × ℝ)} {b : Fin N → ℝ × ℝ → ℝ × ℝ} {a : Fin M → ℝ × ℝ → ℝ × ℝ}

/-- **The rectangles of a flat picture** along a tangle without circles: there are no annuli, and a
rectangle ends in the two ends of an arc of the matching. -/
theorem exists_partner_of_isFlatPicture {D : PlanarMatching m n}
    (hS : IsPlanarTangle (fun r => strandPlace m r 0) (fun r => strandPlace n r 0) (-24) 24 S D 0)
    (h : IsFlatPicture m n S b a) :
    IsEmpty (Fin N) ∧ ∀ j, ∃ z, ∀ w,
      Canon.Skein.stripEnd (fun r => strandPlace m r 0) (fun r => strandPlace n r 0) (-24) 24 w ∈
        a j '' Icc 0 1 ×ˢ Icc (-1) 1 ↔ w = z ∨ w = D.partner z := by
  obtain ⟨P, hSP, hP, hPP, hPs, hPe⟩ := exists_tangle_pieces hS
  obtain ⟨hb, hbN, hsm, -, hemb, hba, haN, -, -⟩ := h.param
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h00 : |(0 : ℝ)| ≤ 1 := by norm_num
  -- the middle lines
  let L : Fin N ⊕ Fin M → Set (ℝ × ℝ) :=
    Sum.elim (fun i => (fun s => b i (s, 0)) '' Icc 0 1) fun j => (fun s => a j (s, 0)) '' Icc 0 1
  have hLc : ∀ k, IsCompact (L k) ∧ IsPreconnected (L k) := by
    rintro (i | j)
    · have hc : Continuous fun s => b i (s, 0) := (hb.1 i).continuous.comp (by fun_prop)
      exact ⟨isCompact_Icc.image hc, isPreconnected_Icc.image _ hc.continuousOn⟩
    · have hc : ContinuousOn (fun s => a j (s, 0)) (Icc 0 1) :=
        (hsm j).continuousOn.comp (by fun_prop) fun s hs => ⟨hs, h0⟩
      exact ⟨isCompact_Icc.image_of_continuousOn hc, isPreconnected_Icc.image _ hc⟩
  have hLS : S = ⋃ k, L k := by
    rw [← h.core_eq]
    ext z
    simp only [L, iUnion_sum, mem_union, mem_iUnion, Sum.elim_inl, Sum.elim_inr, mem_image]
    refine or_congr_left ⟨fun ⟨i, s, hs⟩ => ⟨i, ?_⟩, fun ⟨i, s, _, hs⟩ => ⟨i, s, hs⟩⟩
    have hper : Periodic (fun s => b i (s, 0)) 1 := fun s => hb.2.1 i s 0
    obtain ⟨s', hs', e⟩ := hper.exists_mem_Ico₀ one_pos s
    exact ⟨s', Ico_subset_Icc_self hs', e.symm.trans hs⟩
  have hLd : ∀ k l, L k = L l ∨ Disjoint (L k) (L l) := by
    refine fun k l => or_iff_not_imp_right.2 fun hkl => ?_
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hkl
    rcases k with i | j <;> rcases l with i' | j'
    · obtain ⟨s, -, rfl⟩ := hx
      obtain ⟨s', -, e⟩ := hx'
      rw [(hb.2.2.2.1 i' i s' 0 s 0 h00 h00 e).1]
    · obtain ⟨s, -, rfl⟩ := hx
      obtain ⟨s', hs', e⟩ := hx'
      exact (hba i j' s 0 h00 _ ⟨hs', h0⟩ e.symm).elim
    · obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨s', -, e⟩ := hx'
      exact (hba i' j s' 0 h00 _ ⟨hs, h0⟩ e).elim
    · obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨s', hs', e⟩ := hx'
      rw [(hemb j' j _ ⟨hs', h0⟩ _ ⟨hs, h0⟩ e).1]
  have hPd : ∀ u v, P u = P v ∨ Disjoint (P u) (P v) := by
    refine fun u v => or_iff_not_imp_right.2 fun huv => ?_
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 huv
    obtain rfl | ⟨z, rfl, rfl⟩ := hPP u v x hx hx'
    exacts [rfl, (hPe z).2.symm]
  -- a middle line is the piece of an arc
  have hLP : ∀ k, ∃ z, L k = P (inl z) := fun k => by
    obtain ⟨x, hx⟩ : (L k).Nonempty := by
      rcases k with i | j
      exacts [⟨_, 0, by norm_num, rfl⟩, ⟨_, 0, by norm_num, rfl⟩]
    have hxS : x ∈ ⋃ u, P u := hSP ▸ hLS ▸ mem_iUnion.2 ⟨k, hx⟩
    obtain ⟨z | i, hu⟩ := mem_iUnion.1 hxS
    · refine ⟨z, ?_⟩
      rw [← connectedComponentIn_iUnion_eq (fun k => (hLc k).1.isClosed) (fun k => (hLc k).2) hLd
        hx, ← hLS, hSP]
      exact connectedComponentIn_iUnion_eq (fun u => (hP u).1.isClosed)
        (fun u => (hP u).2.isPreconnected) hPd hu
    · exact i.elim0
  refine ⟨⟨fun i => ?_⟩, fun j => ?_⟩
  · obtain ⟨z, hz⟩ := hLP (inl i)
    obtain ⟨s, -, hs⟩ : _ ∈ L (inl i) := hz ▸ (hPe z).1
    have h1 : b i (s, 0) ∈ interior pictureRegion := hbN i s 0 h00
    have h2 : b i (s, 0) ∈ regionBoundary 𝓘(ℝ, ℝ × ℝ) pictureRegion := by
      rw [mem_regionBoundary_pictureRegion_iff]
      have hs' : b i (s, 0) = _ := hs
      rw [hs']
      rcases z with r | r
      exacts [.inl rfl, .inr rfl]
    rw [regionBoundary_eq_frontier] at h2
    exact h2.2 h1
  · obtain ⟨z, hz⟩ := hLP (inr j)
    refine ⟨z, fun w => ?_⟩
    have hw : ∀ x ∈ S, x ∈ a j '' Icc 0 1 ×ˢ Icc (-1) 1 ↔ x ∈ L (inr j) := fun x hx => by
      refine ⟨fun ⟨q, hq, e⟩ => ?_, fun ⟨s, hs, e⟩ => ⟨(s, 0), ⟨hs, h0⟩, e⟩⟩
      obtain ⟨i | j', hk⟩ := mem_iUnion.1 (hLS ▸ hx)
      · obtain ⟨s, -, e'⟩ := hk
        exact (hba i j s 0 h00 q hq (e'.trans e.symm)).elim
      · obtain ⟨s, hs, e'⟩ := id hk
        rwa [← (hemb j' j _ ⟨hs, h0⟩ q hq (e'.trans e.symm)).1]
    rw [hw _ (hSP ▸ mem_iUnion.2 ⟨_, (hPe w).1⟩), hz]
    constructor
    · intro h'
      obtain e | ⟨z', e, e'⟩ := hPP _ _ _ (hPe w).1 h'
      · exact .inl (inl_injective e)
      · obtain rfl := inl_injective e
        exact .inr (by rw [inl_injective e', D.partner_involutive])
    · rintro (rfl | rfl)
      exacts [(hPe w).1, (hPe z).2 ▸ (hPe _).1]

/-- At its ends a rectangle of a flat picture runs straight away from an edge of the strip. -/
theorem exists_hasDerivWithinAt_level (h : IsFlatPicture m n S b a) (j : Fin M) {s t : ℝ}
    (hs : s ∈ ({0, 1} : Set ℝ)) (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ c : ℝ, HasDerivWithinAt (fun u => (a j (u, t)).2) c (Icc 0 1) s ∧
      (∀ t' ∈ Icc (-1 : ℝ) 1, (a j (s, t')).2 = (a j (s, t)).2) ∧
      ((a j (s, t)).2 = -24 ∧ 0 < (1 - 2 * s) * c ∨
        (a j (s, t)).2 = 24 ∧ (1 - 2 * s) * c < 0) := by
  obtain ⟨-, -, -, -, -, -, haN, hend, -⟩ := h.param
  have hss : (1 - 2 * s) * (1 - 2 * s) = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs1 : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num
  -- the straight end
  obtain ⟨σ, δ, hσ, hδ, hd⟩ : ∃ σ δ : ℝ, |σ| = 1 ∧ δ ∈ Ioc (0 : ℝ) 1 ∧ ∀ u ∈ Icc (0 : ℝ) δ,
      a j (s + (1 - 2 * s) * u, t) = a j (s, t) + (0, σ * u) := by
    rcases hs with rfl | rfl
    · obtain ⟨σ, δ, hσ, hδ, hd⟩ := h.ends j false
      refine ⟨σ, min δ 1, hσ, ⟨lt_min hδ one_pos, min_le_right _ _⟩, fun u hu => ?_⟩
      simpa [endGerm] using hd u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩ (-t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · obtain ⟨σ, δ, hσ, hδ, hd⟩ := h.ends j true
      refine ⟨σ, min δ 1, hσ, ⟨lt_min hδ one_pos, min_le_right _ _⟩, fun u hu => ?_⟩
      have := hd u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩ t ht
      simp only [endGerm, if_true, sub_zero] at this
      rw [← this]
      ring_nf
  have hmem : ∀ u ∈ Icc (0 : ℝ) δ, s + (1 - 2 * s) * u ∈ Icc (0 : ℝ) 1 := fun u hu => by
    rcases hs with rfl | rfl <;> constructor <;> linarith [hu.1, hu.2, hδ.2]
  have hc : HasDerivAt (fun u : ℝ => (a j (s, t)).2 + σ * ((1 - 2 * s) * (u - s)))
      (σ * ((1 - 2 * s) * 1)) s :=
    ((((hasDerivAt_id s).sub_const s).const_mul _).const_mul _).const_add _
  refine ⟨_, hc.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp), fun t' ht' => ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hδ.1)]
      with u hu hu'
    rw [Real.ball_eq_Ioo] at hu'
    have hv : (1 - 2 * s) * (u - s) ∈ Icc (0 : ℝ) δ := by
      rcases hs with rfl | rfl <;> constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2]
    have e := hd _ hv
    rw [show s + (1 - 2 * s) * ((1 - 2 * s) * (u - s)) = u by rw [← mul_assoc, hss]; ring] at e
    rw [e]
    rfl
  · have key : ∀ i u u', (pictureEnd m n i u).2 = (pictureEnd m n i u').2 := fun i u u' => by
      refine Fin.addCases (fun r => ?_) (fun r => ?_) i <;> simp [pictureEnd]
    obtain ⟨i, i', hi⟩ := hend j
    rcases hs with rfl | rfl
    exacts [by rw [(hi t' ht').1, (hi t ht).1, key], by rw [(hi t' ht').2, (hi t ht).2, key]]
  · have h1 := ((haN j (s, t) ⟨hs1, ht⟩).2.2 hs)
    have h2 := (haN j (s + (1 - 2 * s) * δ, t) ⟨hmem δ ⟨hδ.1.le, le_rfl⟩, ht⟩).1
    rw [hd δ ⟨hδ.1.le, le_rfl⟩] at h2
    obtain ⟨h3, h4⟩ : -24 ≤ (a j (s, t)).2 + σ * δ ∧ (a j (s, t)).2 + σ * δ ≤ 24 := h2
    have e : (1 - 2 * s) * (σ * ((1 - 2 * s) * 1)) = σ := by linear_combination σ * hss
    rw [e]
    rw [mem_regionBoundary_pictureRegion_iff] at h1
    rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
    · exact .inl ⟨h1.resolve_right fun h => by linarith [hδ.1], one_pos⟩
    · exact .inr ⟨h1.resolve_left fun h => by linarith [hδ.1], by norm_num⟩

/-! ### The square of a diagram -/

/-- The boundary of the strip `ℝ × [0, 1]` consists of its two edges. -/
theorem mem_regionBoundary_univ_prod_Icc_iff (p : ℝ × ℝ) :
    p ∈ regionBoundary 𝓘(ℝ, ℝ × ℝ) (univ ×ˢ Icc (0 : ℝ) 1) ↔ p.2 = 0 ∨ p.2 = 1 := by
  rw [regionBoundary_eq_frontier, frontier_univ_prod_eq, frontier_Icc zero_le_one]
  simp

/-- The place in the square `[-1, 1] × [0, 1]` of a point of the strip over a banded point. -/
def squarePlace (q : ℝ × ℝ) : ℝ × ℝ := ((q.1 - 3) / (3 / 2), stripLevel q.2)

/-- The strip is embedded in the plane of the square. -/
theorem squarePlace_spec : ContDiff ℝ ∞ squarePlace ∧ InjOn squarePlace pictureRegion ∧
    ∀ x ∈ pictureRegion, Injective (fderiv ℝ squarePlace x) := by
  have hs := stripLevel_spec.1
  refine ⟨((contDiff_fst.sub contDiff_const).div_const _).prodMk (hs.smooth.comp contDiff_snd),
    fun p hp q hq e => ?_, fun x hx => ?_⟩
  · have e1 : (p.1 - 3) / (3 / 2) = (q.1 - 3) / (3 / 2) := congrArg Prod.fst e
    exact Prod.ext (by linarith) (hs.bounds.2.2.1.injOn hp hq (congrArg Prod.snd e))
  · have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 - 3) / (3 / 2))
        ((3 / 2 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
      simpa only [div_eq_inv_mul] using
        ((hasFDerivAt_fst (p := x)).sub_const 3).const_mul (3 / 2 : ℝ)⁻¹
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => stripLevel q.2)
        (deriv stripLevel x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
      (hs.smooth.differentiable (by simp) x.2).hasDerivAt.comp_hasFDerivAt x hasFDerivAt_snd
    have h3 : HasFDerivAt squarePlace _ x := h1.prodMk h2
    rw [h3.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨hv1, hv2⟩ := Prod.ext_iff.1 hv
    exact Prod.ext ((mul_eq_zero.1 hv1).resolve_left (by norm_num))
      ((mul_eq_zero.1 hv2).resolve_left (hs.deriv_neg x.2 hx).ne)

/-- **The bands along a drawing** of the matching of a diagram are a flat picture of the diagram. -/
theorem IsDrawing.isFlatDiagram {D : Diagram n n} {T : Set (ℝ × ℝ)}
    (hT : IsDrawing (Diagram.toMatching D) 0 T) (h : IsFlatPicture n n (stripLines n n T) b a) :
    IsFlatDiagram D (squarePlace '' (bandSet b ∪ arcSet a)) := by
  obtain ⟨hN, hpair⟩ := exists_partner_of_isFlatPicture hT.isPlanarTangle_stripLines h
  obtain ⟨e₁, e₀, hanti, hθ⟩ := stripLevel_spec.1.bounds
  obtain ⟨hsm, hinj, hder⟩ := squarePlace_spec
  have hreg : bandSet b ∪ arcSet a ⊆ pictureRegion := by
    rintro _ (⟨i, -⟩ | ⟨j, s, t, h0, h1, ht, rfl⟩)
    exacts [hN.elim i, (h.param.2.2.2.2.2.2.1 j (s, t) ⟨⟨h0, h1⟩, abs_le.1 ht⟩).1]
  have hlev : ∀ x ∈ pictureRegion, (squarePlace x).2 ∈ Icc (0 : ℝ) 1 ∧
      ((squarePlace x).2 = 0 ↔ x.2 = 24) ∧ ((squarePlace x).2 = 1 ↔ x.2 = -24) := fun x hx =>
    ⟨hθ _ hx, by rw [← e₀]; exact hanti.injOn.eq_iff hx (by norm_num),
      by rw [← e₁]; exact hanti.injOn.eq_iff hx (by norm_num)⟩
  have hξ : ∀ i, ∀ t, squarePlace (pictureEnd n n i t) =
      WRT.stripEnd n (finSumFinEquiv.symm i) t := fun i t => by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) i
    · rw [finSumFinEquiv_symm_apply_castAdd, pictureEnd, Fin.append_left]
      exact Prod.ext (strandPlace_arg n r t) e₁
    · rw [finSumFinEquiv_symm_apply_natAdd, pictureEnd, Fin.append_right]
      exact Prod.ext (strandPlace_arg n r (-t)) e₀
  obtain ⟨b', hp', -, hset⟩ := h.param.exists_map_on (K := univ) (f := squarePlace)
    (N' := univ ×ˢ Icc (0 : ℝ) 1) (ξ' := fun j => WRT.stripEnd n (finSumFinEquiv.symm j))
    (subset_univ _) (by simp) hsm.contMDiff.contMDiffOn
    (fun x hx => by
      rw [mfderivWithin_univ, mfderiv_eq_fderiv]
      exact hder x (hreg hx))
    (hinj.mono hreg)
    (fun x hx => ⟨⟨mem_univ _, (hlev x (hreg hx)).1⟩, by
      rw [mem_regionBoundary_univ_prod_Icc_iff, mem_regionBoundary_pictureRegion_iff,
        (hlev x (hreg hx)).2.1, (hlev x (hreg hx)).2.2, or_comm]⟩)
    fun i t _ => hξ i t
  have harc : ∀ j, a j '' Icc 0 1 ×ˢ Icc (-1) 1 ⊆ bandSet b ∪ arcSet a := by
    rintro j _ ⟨q, hq, rfl⟩
    exact .inr ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the rectangles are transverse to the edges
    rw [← hset]
    refine hp'.isDirectedRelLink (.of_hasDerivWithinAt hp'.2.2.1 fun j s hs t ht => ?_)
    obtain ⟨c, hc, hconst, hsign⟩ := exists_hasDerivWithinAt_level h j hs ht
    have hs1 : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num
    have hd : HasDerivWithinAt (fun u => stripLevel (a j (u, t)).2)
        (deriv stripLevel (a j (s, t)).2 * c) (Icc 0 1) s :=
      (stripLevel_spec.1.smooth.differentiable (by simp) _).hasDerivAt.comp_hasDerivWithinAt s hc
    have hmem : a j (s, t) ∈ pictureRegion := hreg (harc j ⟨_, ⟨hs1, ht⟩, rfl⟩)
    have hneg := stripLevel_spec.1.deriv_neg _ hmem
    have hl : ∀ t' ∈ Icc (-1 : ℝ) 1,
        (squarePlace (a j (s, t'))).2 = (squarePlace (a j (s, t))).2 := fun t' ht' =>
      congrArg stripLevel (hconst t' ht')
    rcases hsign with ⟨hz, hc0⟩ | ⟨hz, hc0⟩
    · have hz' := (hlev _ hmem).2.2.2 hz
      refine ⟨fun x => -x.2, _, ?_,
        (contDiff_snd (n := 1)).neg.contMDiff.mdifferentiableAt (by simp),
        fun t' ht' => congrArg Neg.neg (hl t' ht'), hd.neg, ?_⟩
      · nlinarith
      · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
          (show (0 : ℝ) < (squarePlace (a j (s, t))).2 by rw [hz']; exact one_pos)] with x hx hlt
        rw [mem_regionBoundary_univ_prod_Icc_iff]
        have hx' : 0 < x.2 := hx
        rintro (h | h) <;> linarith
    · have hz' := (hlev _ hmem).2.1.2 hz
      refine ⟨fun x => x.2, _, ?_, (contDiff_snd (n := 1)).contMDiff.mdifferentiableAt (by simp),
        hl, hd, ?_⟩
      · nlinarith
      · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
          (show (squarePlace (a j (s, t))).2 < 1 by rw [hz']; exact one_pos)] with x hx hlt
        rw [mem_regionBoundary_univ_prod_Icc_iff]
        have hx' : x.2 < 1 := hx
        rintro (h | h) <;> linarith
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 (h.over_interval x hx)
    exact ⟨⟨(lt_div_iff₀ (by norm_num)).2 (by linarith),
      (div_lt_one (by norm_num)).2 (by linarith)⟩, mem_univ _⟩
  · -- near the edges
    refine ⟨min (stripLevel 23) (1 - stripLevel (-23)),
      lt_min (e₀ ▸ hanti (by norm_num) (by norm_num) (by norm_num))
        (sub_pos.2 (e₁ ▸ hanti (by norm_num) (by norm_num) (by norm_num))), fun q hq => ?_⟩
    have h1 := hθ 23 (by norm_num)
    have h2 := hθ (-23) (by norm_num)
    have hq1 : q.2 ∈ Icc (0 : ℝ) 1 := by
      rcases hq with hq | hq
      · exact ⟨hq.1, hq.2.trans ((min_le_left _ _).trans h1.2)⟩
      · exact ⟨by linarith [hq.1, min_le_left (stripLevel 23) (1 - stripLevel (-23)), h1.2], hq.2⟩
    obtain ⟨v, hv, hvq⟩ : q.2 ∈ stripLevel '' Icc (-24) 24 :=
      intermediate_value_Icc' (by norm_num) stripLevel_spec.1.smooth.continuous.continuousOn
        (by rwa [e₀, e₁])
    have hy : squarePlace (3 + 3 / 2 * q.1, v) = q := by
      refine Prod.ext ?_ hvq
      change (3 + 3 / 2 * q.1 - 3) / (3 / 2) = q.1
      ring
    rw [← hy, hinj.mem_image_iff hreg hv, hy]
    have hpl : ∀ r t, 3 + 3 / 2 * q.1 = strandPlace n r t ↔ q.1 = cableStrand n r t := fun r t => by
      rw [strandPlace]
      constructor <;> intro h <;> linarith
    rcases hq with hq | hq
    · have h23 : 23 ≤ v := (hanti.le_iff_ge hv (by norm_num)).1
        (hvq.le.trans (hq.2.trans (min_le_left _ _)))
      constructor
      · intro hb
        obtain ⟨-, r, t, ht, e⟩ := h.above.le ⟨hb, h23⟩
        exact ⟨r, t, ht, (hpl r t).1 e⟩
      · rintro ⟨r, t, ht, e⟩
        exact (h.above.ge ⟨⟨h23, hv.2⟩, r, t, ht, (hpl r t).2 e⟩).1
    · have h23 : v ≤ -23 := (hanti.le_iff_ge (by norm_num) hv).1
        (by linarith [hq.1, hvq, min_le_right (stripLevel 23) (1 - stripLevel (-23))])
      constructor
      · intro hb
        obtain ⟨-, r, t, ht, e⟩ := h.below.le ⟨hb, h23⟩
        exact ⟨r, t, ht, (hpl r t).1 e⟩
      · rintro ⟨r, t, ht, e⟩
        exact (h.below.ge ⟨⟨hv.1, h23⟩, r, t, ht, (hpl r t).2 e⟩).1
  · -- the components
    have hR : squarePlace '' (bandSet b ∪ arcSet a) =
        ⋃ j, squarePlace '' (a j '' Icc 0 1 ×ˢ Icc (-1) 1) := by
      rw [← image_iUnion]
      refine congrArg _ (Subset.antisymm ?_ (iUnion_subset harc))
      rintro x (⟨i, -⟩ | ⟨j, s, t, h0, h1, ht, rfl⟩)
      exacts [hN.elim i, mem_iUnion.2 ⟨j, (s, t), ⟨⟨h0, h1⟩, abs_le.1 ht⟩, rfl⟩]
    rw [hR]
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨z, hz⟩ := hpair j
    have hc : ∀ j, ContinuousOn (fun q => squarePlace (a j q)) (Icc 0 1 ×ˢ Icc (-1) 1) := fun j =>
      hsm.continuous.comp_continuousOn (h.param.2.2.1 j).continuousOn
    refine ⟨z, fun w => ?_⟩
    have hw : WRT.stripEnd n w 0 = squarePlace (Canon.Skein.stripEnd (fun r => strandPlace n r 0)
        (fun r => strandPlace n r 0) (-24) 24 w) := by
      rcases w with r | r
      · exact (Prod.ext (strandPlace_arg n r 0) e₁).symm
      · exact (Prod.ext ((strandPlace_arg n r 0).trans (congrArg (cableStrand n r) neg_zero.symm))
          e₀).symm
    rw [connectedComponentIn_iUnion_eq (L := fun j => squarePlace '' (a j '' Icc 0 1 ×ˢ Icc (-1) 1))
      (fun j => ?_) (fun j => ?_) (fun j k => ?_) hj, hw,
      hinj.mem_image_iff ((harc j).trans hreg) ?_, hz]
    · rfl
    · rcases w with r | r <;> simp [pictureRegion, Canon.Skein.stripEnd]
    · rw [← image_comp]
      exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hc j)).isClosed
    · rw [← image_comp]
      exact (isPreconnected_Icc.prod isPreconnected_Icc).image _ (hc j)
    · refine or_iff_not_imp_right.2 fun hjk => ?_
      obtain ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, _, ⟨q', hq', rfl⟩, e⟩ := not_disjoint_iff.1 hjk
      rw [(h.param.2.2.2.2.1 k j q' hq' q hq (hinj (hreg (harc k ⟨_, hq', rfl⟩))
        (hreg (harc j ⟨_, hq, rfl⟩)) e)).1]

variable {E : ExtendedSurface} {P : BandedPoints E} {D : ∀ i, Diagram (P.colour i) (P.colour i)}

/-- **Drawn tangles consist of flat pictures** of the diagrams of the matchings. -/
theorem IsDrawnTangle.exists_isFlatDiagram {T : Fin P.count → Set (ℝ × ℝ)}
    (hT : ∀ i, IsDrawing (Diagram.toMatching (D i)) 0 (T i)) {V : Set (cylinder E.surface).carrier}
    (h : IsDrawnTangle P P.colour P.colour T V) :
    ∃ B : Fin P.count → Set (ℝ × ℝ), (∀ i, IsFlatDiagram (D i) (B i)) ∧
      V = ⋃ i, (fun q : ℝ × ℝ => (cylinderDiffeomorph E.surface).symm
        (projIcc 0 1 zero_le_one q.2, P.interval i q.1)) '' B i := by
  obtain ⟨N, M, b, a, hp, rfl⟩ := h
  refine ⟨fun i => squarePlace '' (bandSet (b i) ∪ arcSet (a i)),
    fun i => (hT i).isFlatDiagram (hp i), iUnion_congr fun i => ?_⟩
  rw [← image_comp]
  rfl

/-- **Diagrams can be put in** at the points of every 3-manifold with a tangle. -/
theorem exists_isInsertion (F : PointFilling P) (D : ∀ i, Diagram (P.colour i) (P.colour i)) :
    ∃ G, F.IsInsertion D G := by
  obtain ⟨j₁, j₂, hj, -⟩ := F.exists_isGluing_cylinder_self
  choose T hT using fun i => exists_isDrawing (Diagram.toMatching (D i))
  obtain ⟨V, hV⟩ := exists_isDrawnTangle P hT
  obtain ⟨B, hB, hVB⟩ := hV.exists_isFlatDiagram hT
  exact ⟨_, _, j₁, j₂, B, ⟨_, hV.isThrough.isTangle hj⟩, hj, hB, congrArg (j₁ '' F.2.2.1 ∪ ·)
    ((congrArg (image j₂) hVB).trans (image_iUnion.trans
      (iUnion_congr fun i => (image_comp j₂ _ (B i)).symm))), rfl⟩

/-- **The idempotents can be put in** at the points of every 3-manifold with a tangle. -/
theorem exists_isExpansion (A : ℂˣ) (F : PointFilling P) : ∃ x, F.IsExpansion A x := by
  choose G hG using exists_isInsertion F
  exact ⟨_, G, hG, rfl⟩

end FurtherTheorems.GraphLikeBasis
