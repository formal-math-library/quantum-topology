/-
The image of a submanifold in thin position lies in the submanifold of its targets.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.Outside
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.RimTrace
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Faces
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Parabolic
import Canon.Lemmas.SkeinStructure.Guts.ChordRim
import Canon.Lemmas.TopManifold.Boundary

/-!
# Containment

A motion that is a product on the slabs and moves the frontier of one thin submanifold into the
inside of another moves the whole submanifold into the other, once it does so on the rims of the
discs: a component outside would reach a side, and on its disc the rim.  On the rim it does so
once the chord ends and the gaps go to their targets, as a component meets an edge in an
interval.

## Main results

* `SkeinStructure.Guts.DiscSystem.ThinPosition.image_subset_of_rim`.
* `SkeinStructure.Guts.DiscSystem.ThinPosition.rim_mem_of_targets`.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P C C₀ : Set X} {m : ℕ} {D : DiscSystem P m}

/-- A preconnected part of a disc that misses the frontier of a closed set is inside it or
outside. -/
private theorem subset_middleTrace_or_compl (hC : IsClosed C) {i : Fin m}
    {S : Set (closedBall (0 : ℂ) 1)} (hS : IsPreconnected S)
    (hoff : ∀ w ∈ S, D.slab i (w, 0) ∉ frontier C) :
    S ⊆ D.middleTrace C i ∨ S ⊆ (D.middleTrace C i)ᶜ := by
  have hc : Continuous fun w => D.slab i (w, 0) :=
    (D.isOpenEmbedding_slab i).continuous.comp (Continuous.prodMk_left 0)
  refine (isPreconnected_iff_subset_of_disjoint.1 hS _ _ (isOpen_interior.preimage hc)
    (hC.preimage hc).isOpen_compl (fun w hw => ?_) ?_).imp
      (fun h => h.trans fun w hw => (interior_subset (s := C) hw :)) id
  · exact (em (D.slab i (w, 0) ∈ C)).imp (fun h => by_contra fun h' =>
      hoff w hw (hC.frontier_eq.symm.subset ⟨h, h'⟩)) id
  · exact eq_empty_of_forall_notMem fun w hw => hw.2.2 (interior_subset (s := C) hw.2.1)

/-- From a point of a closed set of angles an interval runs down to the bound or to the edge of
the set. -/
private theorem exists_interval_below {Q : Set ℝ} (hQ : IsClosed Q) {A θ : ℝ} (hA : A ≤ θ)
    (hθ : θ ∈ Q) : ∃ a ∈ Icc A θ, Icc a θ ⊆ Q ∧ (a = A ∨ a ∈ closure Qᶜ) := by
  by_cases h : Icc A θ ⊆ Q
  · exact ⟨A, ⟨le_rfl, hA⟩, h, Or.inl rfl⟩
  set Z := Icc A θ \ Q
  have hne : Z.Nonempty := Set.sdiff_nonempty.2 h
  have hbd : BddAbove Z := bddAbove_Icc.mono sdiff_subset
  have haθ : sSup Z ≤ θ := csSup_le hne fun s hs => hs.1.2
  have hAa : A ≤ sSup Z := hne.some_mem.1.1.trans (le_csSup hbd hne.some_mem)
  refine ⟨sSup Z, ⟨hAa, haθ⟩, ?_, Or.inr (closure_mono (fun s hs => hs.2)
    (csSup_mem_closure hne hbd))⟩
  rcases haθ.eq_or_lt with e | hlt
  · rw [e, Icc_self]
    exact singleton_subset_iff.2 hθ
  rw [← closure_Ioc hlt.ne]
  refine closure_minimal (fun s hs => by_contra fun hsQ => ?_) hQ
  exact hs.1.not_ge (le_csSup hbd ⟨⟨hAa.trans hs.1.le, hs.2⟩, hsQ⟩)

/-- Both ends of an edge are ends of gaps. -/
private theorem exists_gap_end {i : Fin m} (j : Fin (D.sides i)) {s : ℝ}
    (hs : s = π * (2 * (j : ℕ)) / D.sides i ∨ s = π * (2 * (j : ℕ) + 1) / D.sides i) :
    ∃ j', rimPoint s ∈ range (D.gapArc i j') := by
  rcases hs with rfl | rfl
  · obtain ⟨n, hn⟩ := j
    have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 (Nat.zero_lt_of_lt hn)
    rcases n with _ | n
    · refine ⟨⟨D.sides i - 1, by omega⟩, 1, Subtype.ext ?_⟩
      simp only [gapArc, rimPoint]
      refine congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨1, ?_⟩)
      have : ((D.sides i - 1 : ℕ) : ℝ) = D.sides i - 1 := by
        rw [Nat.cast_sub (Nat.one_le_of_lt hn), Nat.cast_one]
      simp [this]
      field_simp
      ring
    · refine ⟨⟨n, by omega⟩, 1, Subtype.ext ?_⟩
      simp only [gapArc, rimPoint, Icc.coe_one, Nat.cast_add, Nat.cast_one]
      ring_nf
  · exact ⟨j, 0, Subtype.ext (by simp [gapArc, rimPoint])⟩

namespace ThinPosition

/-- The frontier meets the rim only inside the edges. -/
private theorem im_pos_of_rim (T : D.ThinPosition C) {i : Fin m} {w : closedBall (0 : ℂ) 1}
    (hw : ‖(w : ℂ)‖ = 1) (hwf : D.slab i (w, 0) ∈ frontier C) :
    0 < ((w : ℂ) ^ D.sides i).im := by
  obtain ⟨k, rfl, u, rfl⟩ := (T.chords.slab_mem_iff i w 0 (by norm_num)).1 (Or.inl hwf)
  exact T.chords.im_pos k u ((T.chords.norm_chord k u).1 hw)

/-- A point of a disc off the set is joined outside it to a point of the rim. -/
private theorem exists_rim_notMem (T : D.ThinPosition C) {i : Fin m}
    {v : closedBall (0 : ℂ) 1} (hv : v ∉ D.middleTrace C i) :
    ∃ S, IsPreconnected S ∧ v ∈ S ∧ S ⊆ (D.middleTrace C i)ᶜ ∧
      ∃ w ∈ S, ‖(w : ℂ)‖ = 1 := by
  let K := T.chords
  have hC : IsClosed C := T.isNormal.isFibred.1
  have hK : ∀ k u, D.slab (K.disc k) (K.chord k u, 0) ∈ C := fun k u =>
    hC.frontier_subset ((K.slab_chord_mem k u (by norm_num)).resolve_right id)
  have hx0 : ∀ k : {k // K.disc k = i},
      chordMap (K.endA i k) (K.endB i k) (K.straight i v) ≠ 0 := fun k h0 => hv <| by
    obtain ⟨u, e⟩ := (K.mem_chord_iff k v).2 h0
    obtain ⟨k, rfl⟩ := k
    exact e ▸ hK k u
  have hd : Pairwise fun k l : {k // K.disc k = i} =>
      Disjoint (segment ℝ (K.endA i k) (K.endB i k))
        (segment ℝ (K.endA i l) (K.endB i l)) := by
    intro k l hkl
    refine disjoint_left.2 fun y hy hy' => ?_
    rw [← setOf_chordMap_eq_zero (K.norm_end k).1 (K.norm_end k).2.1 (K.norm_end k).2.2] at hy
    rw [← setOf_chordMap_eq_zero (K.norm_end l).1 (K.norm_end l).2.1 (K.norm_end l).2.2] at hy'
    have e : (K.straight i ((K.straight i).symm ⟨y, hy.1⟩) : ℂ) = y := by
      rw [Homeomorph.apply_symm_apply]
    exact disjoint_left.1 (K.disjoint_chord (fun h => hkl (Subtype.ext h))
      (k.2.trans l.2.symm)) ((K.mem_chord_iff k _).2 (e.symm ▸ hy.2))
        ((K.mem_chord_iff l _).2 (e.symm ▸ hy'.2))
  obtain ⟨c, hc, hside⟩ := exists_norm_eq_one_sameSide (fun k => K.norm_end k) hd
    (mem_closedBall_zero_iff.1 (K.straight i v).2) hx0
  set x : ℂ := (K.straight i v : ℂ) with hx
  let c' : closedBall (0 : ℂ) 1 := ⟨c, mem_closedBall_zero_iff.2 hc.le⟩
  let S : Set (closedBall (0 : ℂ) 1) := K.straight i ⁻¹' (Subtype.val ⁻¹' segment ℝ x c)
  have hsub : segment ℝ x c ⊆ closedBall 0 1 :=
    (convex_closedBall 0 1).segment_subset (K.straight i v).2 c'.2
  have hS : IsPreconnected S := (Homeomorph.isPreconnected_preimage _).2
    (IsInducing.subtypeVal.isPreconnected_image.1 (by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
      exact (convex_segment x c).isPreconnected))
  have hvS : v ∈ S := left_mem_segment ℝ x c
  have hoff : ∀ w ∈ S, D.slab i (w, 0) ∉ frontier C := by
    intro w hw hwf
    obtain ⟨k, hk, hwk⟩ := (K.slab_mem_iff i w 0 (by norm_num)).1 (Or.inl hwf)
    have h0 := (K.mem_chord_iff ⟨k, hk⟩ w).1 hwk
    change (K.straight i w : ℂ) ∈ segment ℝ x c at hw
    rw [segment_eq_image_lineMap] at hw
    obtain ⟨t, ⟨ht0, ht1⟩, e⟩ := hw
    rw [← e, chordMap_lineMap] at h0
    have h1 := mul_self_pos.2 (hx0 ⟨k, hk⟩)
    have h2 := hside ⟨k, hk⟩
    rcases ht1.eq_or_lt with rfl | ht
    · simp only [sub_self, zero_mul, zero_add, one_mul] at h0
      simp [h0] at h2
    · have := congrArg (chordMap (K.endA i ⟨k, hk⟩) (K.endB i ⟨k, hk⟩) x * ·) h0
      simp only [mul_zero] at this
      nlinarith [mul_pos (sub_pos.2 ht) h1, mul_nonneg ht0 h2.le]
  refine ⟨S, hS, hvS, (subset_middleTrace_or_compl hC hS hoff).resolve_left
    fun h => hv (h hvS), c', ?_, hc⟩
  change (K.straight i c' : ℂ) ∈ segment ℝ x c
  rw [K.straight_rim i c' hc]
  exact right_mem_segment ℝ x c

/-- **A component outside would reach the rim**: a motion that is a product on the slabs and
takes the frontier and the rims into `C₀` takes the submanifold into it. -/
theorem image_subset_of_rim (T : D.ThinPosition C) (T₀ : D.ThinPosition C₀) (hX : IsPared P)
    (hm : 0 < m) {h : I → X ≃ₜ X}
    {Φ : Fin m → (closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)}
    (hΦ : ∀ i z (t : ℝ), |t| ≤ 1 → h 1 (D.slab i (z, t)) = D.slab i (Φ i z, t))
    (hfr : h 1 '' frontier C ⊆ interior C₀)
    (hrim : ∀ i (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → z ∈ D.middleTrace C i →
      Φ i z ∈ D.middleTrace C₀ i) :
    h 1 '' C ⊆ C₀ := by
  rintro _ ⟨c, hc, rfl⟩
  by_contra hy
  set U := connectedComponentIn C₀ᶜ (h 1 c)
  -- the component stays in the image
  have hU : U ⊆ interior (h 1 '' C) := by
    have hcl : IsClosed (h 1 '' C) := (h 1).isClosedMap _ T.isNormal.isFibred.1
    refine (isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn _ _
      isOpen_interior hcl.isOpen_compl (fun w hw => ?_) ?_).resolve_right
        fun h' => h' (mem_connectedComponentIn hy) ⟨c, hc, rfl⟩
    · refine (em (w ∈ h 1 '' C)).imp (fun hwC => by_contra fun hn => ?_) id
      have hwf : w ∈ frontier (h 1 '' C) := ⟨subset_closure hwC, hn⟩
      rw [← (h 1).image_frontier] at hwf
      exact connectedComponentIn_subset _ _ hw (interior_subset (hfr hwf))
    · exact eq_empty_of_forall_notMem fun w hw => hw.2.2 (interior_subset hw.2.1)
  -- and with a point of a slab holds the middle one
  have hslab : ∀ i v (t : ℝ), |t| ≤ 2 → D.slab i (v, t) ∈ U → D.slab i (v, 0) ∈ U := by
    intro i v t ht hU'
    have hsub : (fun s => D.slab i (v, s)) '' Icc (-2 : ℝ) 2 ⊆ C₀ᶜ := by
      rintro _ ⟨s, hs, rfl⟩ hs'
      exact connectedComponentIn_subset _ _ hU' ((T₀.slab_mem_iff i v t ht).2
        ((T₀.slab_mem_iff i v s (abs_le.2 hs)).1 hs'))
    have := (isPreconnected_Icc.image _ ((D.isOpenEmbedding_slab i).continuous.comp
      (Continuous.prodMk_right v)).continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (abs_le.1 ht)) hsub
    exact (connectedComponentIn_eq hU').symm.subset (this (mem_image_of_mem _ (by norm_num)))
  obtain ⟨i, v, hv⟩ : ∃ i v, D.slab i (v, 0) ∈ U := by
    by_cases hcut : h 1 c ∈ D.cut
    · obtain ⟨i, b, z, hs⟩ := exists_side_mem_compl hX hm T₀ hcut hy
      exact ⟨i, z, hslab i z (height b) (by cases b <;> norm_num [height])
        (connectedComponentIn_mono _ (fun w hw => hw.2) hs)⟩
    · simp only [cut, mem_ofPred_eq, not_forall, not_not, mem_image] at hcut
      obtain ⟨i, ⟨v, t⟩, ht, e⟩ := hcut
      exact ⟨i, v, hslab i v t (by rw [abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (e ▸ mem_connectedComponentIn hy)⟩
  -- hence also a point of the rim
  obtain ⟨S, hS, hvS, hsub, w, hwS, hw⟩ :=
    exists_rim_notMem T₀ (v := v) (i := i) fun h' => connectedComponentIn_subset _ _ hv h'
  have hwU : D.slab i (w, 0) ∈ U := by
    have := (hS.image _ ((D.isOpenEmbedding_slab i).continuous.comp
      (Continuous.prodMk_left (0 : ℝ))).continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ hvS) (F := C₀ᶜ) (image_subset_iff.2 hsub)
    exact (connectedComponentIn_eq hv).symm.subset (this (mem_image_of_mem _ hwS))
  obtain ⟨c', hc', e⟩ := interior_subset (hU hwU)
  have e' := hΦ i ((Φ i).symm w) 0 (by norm_num)
  rw [Homeomorph.apply_symm_apply, ← e] at e'
  have hw' : ‖((Φ i).symm w : ℂ)‖ = 1 := by
    have hb : D.slab i (w, 0) ∈ TopManifold.boundary 3 X := (D.slab_mem_boundary_iff i _).2 hw
    rw [← e, ← e', ← mem_preimage, TopManifold.preimage_boundary] at hb
    exact (D.slab_mem_boundary_iff i _).1 hb
  have hr := hrim i ((Φ i).symm w) hw' (by
    show D.slab i ((Φ i).symm w, 0) ∈ C
    rwa [(h 1).injective e'])
  rw [Homeomorph.apply_symm_apply] at hr
  exact hsub hwS hr

/-- **The rim goes to the targets**: between two chord ends or ends of gaps a component meets an
edge in an interval. -/
theorem rim_mem_of_targets (T : D.ThinPosition C) (T₀ : D.ThinPosition C₀) (hD : D.IsPrime)
    (τ : Fin m → closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1)
    (hτ : ∀ i z, z ∈ D.middleTrace C i → ∀ z' ∈ connectedComponentIn (D.middleTrace C i) z,
      τ i z' ∈ connectedComponentIn (D.middleTrace C₀ i) (τ i z))
    (hgap : ∀ i z (j : Fin (D.sides i)), z ∈ D.middleTrace C i →
      range (D.gapArc i j) ⊆ connectedComponentIn (D.middleTrace C i) z →
      range (D.gapArc i j) ⊆ connectedComponentIn (D.middleTrace C₀ i) (τ i z))
    (Φ : Fin m → (closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1))
    (hΦ : ∀ i j, Φ i '' D.edgeArc i j = D.edgeArc i j ∧
      Φ i '' range (D.gapArc i j) = range (D.gapArc i j))
    (hchord : ∀ i z, z ∈ D.middleTrace (frontier C) i →
      Φ i z ∈ connectedComponentIn (D.middleTrace C₀ i) (τ i z))
    {i : Fin m} {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) (hzC : z ∈ D.middleTrace C i) :
    Φ i z ∈ D.middleTrace C₀ i := by
  have hk : D.sides i ≠ 0 := by have := hD.two_le_sides i; omega
  have hcl : IsClosed C := T.isNormal.isFibred.1
  set K := connectedComponentIn (D.middleTrace C₀ i) (τ i z)
  -- a gap in the component of `z` goes to the target
  have hgapK : ∀ j, ∀ w ∈ range (D.gapArc i j),
      w ∈ connectedComponentIn (D.middleTrace C i) z → Φ i w ∈ K := by
    intro j w hw hwz
    have hG : IsPreconnected (range (D.gapArc i j)) :=
      isPreconnected_range (continuous_gapArc i j)
    have hGC : range (D.gapArc i j) ⊆ D.middleTrace C i := by
      refine (subset_middleTrace_or_compl hcl hG ?_).resolve_right
        fun h => h hw (connectedComponentIn_subset _ _ hwz)
      rintro _ ⟨u, rfl⟩ hf
      have hpos := im_pos_of_rim T (Circle.norm_coe _) hf
      rw [show D.gapArc i j u = rimPoint (π * (2 * (j : ℕ) + 1 + (u : ℝ)) / D.sides i) from rfl,
        im_pow_rimPoint, sin_gapArc] at hpos
      exact hpos.not_ge (neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le u.2.1) (mul_le_of_le_one_right Real.pi_pos.le u.2.2)))
    have hGz := hG.subset_connectedComponentIn hw hGC
    rw [← connectedComponentIn_eq hwz] at hGz
    exact hgap i z j hzC hGz ((hΦ i j).2.subset (mem_image_of_mem _ hw))
  by_cases hze : z ∈ D.edges i
  swap
  · have hzP : D.slab i (z, 0) ∈ parabolic P := subset_closure
      ⟨(D.slab_mem_boundary_iff i _).2 hz, fun h => hze ((D.slab_mem_iff i _).1 h)⟩
    obtain ⟨j, u, rfl⟩ := exists_eq_gapArc hk hzP
    exact connectedComponentIn_subset _ _
      (hgapK j _ (mem_range_self u) (mem_connectedComponentIn hzC))
  obtain ⟨j, θ, ⟨hθA, hθB⟩, rfl⟩ := exists_mem_edgeArc hze hk
  set A := π * (2 * (j : ℕ)) / D.sides i
  set B := π * (2 * (j : ℕ) + 1) / D.sides i
  set Q : Set ℝ := rimPoint ⁻¹' D.middleTrace C i with hQ
  have hQc : IsClosed Q :=
    (hcl.preimage ((D.isOpenEmbedding_slab i).continuous.comp (Continuous.prodMk_left 0))
      ).preimage continuous_rimPoint
  obtain ⟨θ₁, h₁, hI₁, he₁⟩ := exists_interval_below hQc hθA (show θ ∈ Q from hzC)
  obtain ⟨a, ha, hIa, hea⟩ := exists_interval_below (Q := Neg.neg ⁻¹' Q) (A := -B) (θ := -θ)
    (hQc.preimage continuous_neg) (by linarith) (by simpa [hQ] using hzC)
  have hI : Icc θ₁ (-a) ⊆ Q := fun s hs => by
    rcases le_total s θ with h | h
    · exact hI₁ ⟨hs.1, h⟩
    · simpa using hIa (show -s ∈ Icc a (-θ) from ⟨by linarith [hs.2], by linarith⟩)
  have hIz : rimPoint '' Icc θ₁ (-a) ⊆ connectedComponentIn (D.middleTrace C i) (rimPoint θ) :=
    (isPreconnected_Icc.image _ continuous_rimPoint.continuousOn).subset_connectedComponentIn
      ⟨θ, ⟨h₁.2, by linarith [ha.2]⟩, rfl⟩ (image_subset_iff.2 hI)
  -- the ends go to the target
  have hend : ∀ s ∈ Icc θ₁ (-a), s = A ∨ s = B ∨ s ∈ closure Qᶜ → Φ i (rimPoint s) ∈ K := by
    intro s hs h
    have hsz := hIz (mem_image_of_mem _ hs)
    rcases h with h | h | h
    · obtain ⟨j', hj'⟩ := exists_gap_end j (Or.inl h)
      exact hgapK j' _ hj' hsz
    · obtain ⟨j', hj'⟩ := exists_gap_end j (Or.inr h)
      exact hgapK j' _ hj' hsz
    have hfr : D.slab i (rimPoint s, 0) ∈ frontier C := by
      refine ⟨subset_closure
        (connectedComponentIn_subset _ _ hsz : rimPoint s ∈ D.middleTrace C i), fun hint => ?_⟩
      obtain ⟨y, hy, hyQ⟩ := _root_.mem_closure_iff.1 h
        ((fun u => D.slab i (rimPoint u, 0)) ⁻¹' interior C)
        (isOpen_interior.preimage ((D.isOpenEmbedding_slab i).continuous.comp
          (continuous_rimPoint.prodMk continuous_const))) hint
      exact hyQ (show rimPoint y ∈ D.middleTrace C i from interior_subset (s := C) hy)
    have h1 := hτ i _ hzC _ hsz
    exact (connectedComponentIn_eq h1).symm.subset (hchord i _ hfr)
  have hK₁ := hend θ₁ ⟨le_rfl, by linarith [h₁.2, ha.2]⟩ (he₁.imp id Or.inr)
  have hK₂ := hend (-a) ⟨by linarith [h₁.2, ha.2], le_rfl⟩ (Or.inr (hea.imp (fun h => by linarith)
    fun h => continuous_neg.closure_preimage_subset Qᶜ h))
  -- and so does what is between them
  let g : Icc A B → closedBall (0 : ℂ) 1 := fun s => Φ i (rimPoint s)
  have hg : IsClosedEmbedding g := ((Φ i).continuous.comp
    (continuous_rimPoint.comp continuous_subtype_val)).isClosedEmbedding fun s t e =>
      Subtype.ext (rimPoint_injOn i j s.2 t.2 ((Φ i).injective e))
  have hgr : range g = D.edgeArc i j := by
    rw [← (hΦ i j).1, edgeArc, image_image]
    exact (image_eq_range (fun x => Φ i (rimPoint x)) _).symm
  have hT : ∀ {s}, s ∈ Icc A B → Φ i (rimPoint s) ∈ D.edgeArc i j := fun hs =>
    (hΦ i j).1.subset (mem_image_of_mem _ (mem_image_of_mem _ hs))
  have h₁' : θ₁ ∈ Icc A B := ⟨h₁.1, h₁.2.trans hθB⟩
  have h₂' : -a ∈ Icc A B := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  obtain ⟨φ₁, hφ₁, e₁⟩ := hT h₁'
  obtain ⟨φ₂, hφ₂, e₂⟩ := hT h₂'
  have hsub : rimPoint '' uIcc φ₁ φ₂ ⊆ K := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact ((T₀.ordConnected_component_edge i j (τ i (rimPoint θ))).uIcc_subset
      ⟨hφ₁, e₁ ▸ hK₁⟩ ⟨hφ₂, e₂ ▸ hK₂⟩ hφ).2
  have hpre := (isPreconnected_Icc.image _ continuous_rimPoint.continuousOn :
    IsPreconnected (rimPoint '' uIcc φ₁ φ₂)).preimage_of_isClosedMap hg.injective hg.isClosedMap
      (hgr ▸ image_mono (uIcc_subset_Icc hφ₁ hφ₂))
  have hθ : (⟨θ, hθA, hθB⟩ : Icc A B) ∈ g ⁻¹' (rimPoint '' uIcc φ₁ φ₂) :=
    hpre.ordConnected.out (x := ⟨θ₁, h₁'⟩) (y := ⟨-a, h₂'⟩) ⟨φ₁, left_mem_uIcc, e₁⟩
      ⟨φ₂, right_mem_uIcc, e₂⟩ ⟨h₁.2, show θ ≤ -a by linarith [ha.2]⟩
  exact connectedComponentIn_subset _ _ (hsub hθ)

end ThinPosition

end SkeinStructure.Guts.DiscSystem

end
