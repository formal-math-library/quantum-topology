/-
The faces of the new balls after a compression along a bigon.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.NewSystem

/-!
# The faces after a compression

Beside the new discs the faces come from those of the edges they follow.  An old face other than
that of the bigon stays in one outer part, and in the joined ball old faces are only joined along
the two edges of the bigon.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.IsUpperAt`: the old face on the far side that a point stands for.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsBigonSplit.face_fst`.
* `SkeinStructure.Guts.DiscSystem.IsBigonSplit.component_eq_inter`.
* `SkeinStructure.Guts.DiscSystem.IsBigonSplit.face_eq_of_mem_fst_snd`.
* `SkeinStructure.Guts.DiscSystem.IsBigonSplit.eq_or_of_isUpperAt`.
-/

open Set Metric Topology Filter TopManifold
open scoped Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ}

/-- The point `z` stands for the face `G` off the ball at the bigon: it is joined in the middle
to an edge with that face on the far side, or has that face. -/
def IsUpperAt (D : DiscSystem P m) (i : Fin m) (b : Bool) (M : Set X) (z : X) (G : Set X) : Prop :=
  (∃ l, G = D.edgeFace i (!b) l ∧
    z ∈ connectedComponentIn (P ∩ M) (D.side i b (D.edgePoint i l))) ∨
  (z ∈ P ∩ D.cut ∧ z ∉ connectedComponentIn D.cut (D.side i b 0) ∧ G = D.face z)

/-- The face of a point of a slab beyond a side is that of the side. -/
theorem face_slab_eq {D : DiscSystem P m} {l : Fin m} {a : Bool} {z : closedBall (0 : ℂ) 1}
    (hz : z ∈ D.edges l) {t : ℝ} (ht : 1 ≤ t) :
    D.face (D.slab l (z, height a * t)) = D.face (D.side l a z) := by
  have hsub : (fun u => D.slab l (z, height a * u)) '' Icc 1 t ⊆ P ∩ D.cut := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨(D.slab_mem_iff l _).2 hz, (slab_mem_cut_iff l _).2 ?_⟩
    cases a <;> simp [height] <;> intros <;> linarith [hu.1]
  refine (connectedComponentIn_eq ((isPreconnected_Icc.image _ ?_).subset_connectedComponentIn
    ⟨t, right_mem_Icc.2 ht, rfl⟩ hsub ⟨1, left_mem_Icc.2 ht, by simp [side]⟩))
  exact ((D.isOpenEmbedding_slab l).continuous.comp (by fun_prop)).continuousOn

variable {D : DiscSystem P m} {i : Fin m} {b : Bool} {j j' : Fin (D.sides i)} {c ε : ℝ}
  {τ : ℂ → X} {s s' : closedBall (0 : ℂ) 1 × ℝ → X} {M O O' : Set X}

namespace IsBigonSplit

variable (hs : IsBigonSplit D i b j j' ε τ s s' M O O') (h : IsBigonDisc D i b j j' c ε τ)
  (hne : j ≠ j')
include hs h hne

/-- Beside a new disc the old face is that of the edge it follows. -/
theorem face_fst (l : ℕ) (hl : l < edgeSteps j j') (l' : Fin (D.sides i))
    (hl' : (l' : ℕ) = ((j : ℕ) + l) % D.sides i) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    D.face (s (rimPoint (π * (2 * (l : ℝ) + 1 / 2) / edgeSteps j j'), t)) =
      D.edgeFace i b l' := by
  obtain ⟨u, hu, hsu, hut⟩ := hs.rim_fst
    (rimPoint (π * (2 * (l : ℝ) + 1 / 2) / edgeSteps j j'), t) (norm_rimPoint _)
  have hu4 : u ∈ Icc (-1 / 4 : ℝ) (1 / 4) := by
    rw [hut ht]
    cases b <;> simp [height] <;> constructor <;> linarith [ht.1, ht.2]
  rw [hsu]
  dsimp only
  rcases Nat.eq_zero_or_pos l with rfl | hlpos
  · obtain rfl : l' = j := Fin.ext (by simpa [Nat.mod_eq_of_lt j.isLt] using hl')
    rw [Nat.cast_zero, mul_zero, zero_add]
    obtain ⟨hi, hn⟩ := h.turnedCurve_first hne hu
    refine (connectedComponentIn_eq (h.strip _ (hn.trans ?_) ?_)).symm
    · rw [bandRadius]; linarith [hu.2]
    · rw [hi, bandHeight, abs_of_nonneg (mul_nonneg h.pos.le (by linarith [hu.2]))]
      nlinarith [h.pos, hu4.1]
  · have h1 : (1 : ℝ) ≤ l := Nat.one_le_cast.2 hlpos
    have h2 : (l : ℝ) + 1 ≤ edgeSteps j j' := by exact_mod_cast hl
    rw [h.turnedCurve_eq_slab hne hu ⟨by linarith, by linarith⟩, ← add_assoc, ← mul_add,
      ← Nat.cast_add, rimPoint_add_mod j.pos, ← hl']
    exact face_slab_eq (edgePoint_mem_edges D i l')
      (by rw [bandRadius]; nlinarith [h.pos_c, hu.2])

/-- A face that reaches both outer parts is that of the bigon. -/
theorem face_eq_of_mem_fst_snd (hX : IsPared P) {x y : X} (hx : x ∈ P ∩ O) (hy : y ∈ P ∩ O')
    (he : D.face x = D.face y) : D.face x = D.edgeFace i b j := by
  have := hX.t2Space
  set B := connectedComponentIn D.cut (D.side i b 0) with hBdef
  have hOB : x ∈ B := hs.subset_ball (Or.inl (Or.inr hx.2))
  have hxc : x ∈ P ∩ D.cut := ⟨hx.1, connectedComponentIn_subset _ _ hOB⟩
  have hyc : y ∈ P ∩ D.cut :=
    ⟨hy.1, connectedComponentIn_subset _ _ (hs.subset_ball (Or.inr hy.2))⟩
  have hFB : D.face x ⊆ P ∩ B := fun z hz => ⟨(connectedComponentIn_subset _ _ hz).1, by
    rw [hBdef, connectedComponentIn_eq hOB]
    exact connectedComponentIn_mono x inter_subset_right hz⟩
  set F := D.face x with hF
  set C := closedBall (0 : ℂ) 2 ∩ τ ⁻¹' F with hC
  have hCimg : τ '' C = F := by
    rw [image_inter_preimage, inter_eq_right]
    exact fun z hz => let ⟨w, hw, e⟩ := h.subset_image hne hX (hFB hz); ⟨w, hw, e⟩
  obtain ⟨v, hv, hvx⟩ : x ∈ τ '' C := hCimg.symm ▸ mem_connectedComponentIn hxc
  obtain ⟨w, hw, hwy⟩ : y ∈ τ '' C := hCimg.symm ▸ (he ▸ mem_connectedComponentIn hyc : y ∈ F)
  have hCp : IsPreconnected C := (isPreconnected_and_mem_closure_of_image
    (isCompact_closedBall 0 2) h.continuousOn h.injOn inter_subset_left hv.1
    (hCimg.symm ▸ isPreconnected_connectedComponentIn) (subset_closure (mem_image_of_mem τ hv))).1
  have hpos : 0 ≤ v.im ∧ w.im ≤ 0 := by
    obtain ⟨v', hv', e⟩ : τ v ∈ τ '' outerRegion ε :=
      hs.sphere_fst.subset ⟨hvx.symm ▸ hx.2, (h.mapsTo hv.1).2⟩
    obtain ⟨w', hw', e'⟩ : τ w ∈ (fun u => τ (-u)) '' outerRegion ε :=
      hs.sphere_snd.subset ⟨hwy.symm ▸ hy.2, (h.mapsTo hw.1).2⟩
    have h1 := ((bandLevel_le_iff h.pos).1 hv'.2).2
    have h2 := ((bandLevel_le_iff h.pos).1 hw'.2).2
    rw [h.injOn (mem_closedBall_zero_iff.2 hv'.1) hv.1 e] at h1
    rw [← h.injOn (mem_closedBall_zero_iff.2 (by rw [norm_neg]; exact hw'.1)) hw.1 e']
    rw [bandHeight] at h1 h2
    rw [Complex.neg_im]
    constructor <;> nlinarith [h.pos]
  obtain ⟨u, hu, hu0⟩ := hCp.intermediate_value hw hv Complex.continuous_im.continuousOn
    (⟨hpos.2, hpos.1⟩ : (0 : ℝ) ∈ Icc w.im v.im)
  have hstrip := h.strip u (mem_closedBall_zero_iff.1 hu.1)
    (by rw [show u.im = 0 from hu0]; simpa using h.pos.le)
  show D.face x = connectedComponentIn (P ∩ D.cut) (D.side i b (D.edgePoint i j))
  rw [connectedComponentIn_eq hstrip]
  exact connectedComponentIn_eq (show τ u ∈ connectedComponentIn (P ∩ D.cut) x from hu.2)

omit h hne in
/-- A point off the old slab and the middle part lies in a piece that is the part of its ball. -/
theorem subset_cut : O ∪ O' ∪ otherBalls D i b ⊆ D.cut := by
  rintro x ((hx | hx) | hx)
  exacts [connectedComponentIn_subset _ _ (hs.subset_ball (Or.inl (Or.inr hx))),
    connectedComponentIn_subset _ _ (hs.subset_ball (Or.inr hx)), hx.1]

variable (hX : IsPared P) (hface : D.edgeFace i b j = D.edgeFace i b j')
  (hsep : connectedComponentIn D.cut (D.side i b 0) ≠
    connectedComponentIn D.cut (D.side i (!b) 0))
include hX hface hsep

/-- Off the joined ball a face of the new balls is the part of the old face in the new ball. -/
theorem component_eq_inter {x : X} (hx : x ∈ P ∩ (O ∪ O' ∪ otherBalls D i b)) :
    connectedComponentIn (P ∩ splitCut D i s s') x =
      D.face x ∩ connectedComponentIn (splitCut D i s s') x := by
  have := hX.t2Space
  have hM := hX.isManifold
  obtain ⟨hO, hO', -, hR⟩ := hs.connectedComponentIn_splitCut hM hsep
  rcases hx.2 with (hxO | hxO) | hxR
  · obtain ⟨hsub, hn⟩ := hs.mem_nhdsWithin_fst hM hsep
    rw [hO x hxO, connectedComponentIn_inter_piece hsub
      (isClosed_isPreconnected_of_homeomorph hM hs.ball_fst).1 hn ⟨hx.1, hxO⟩,
      hs.connectedComponentIn_fst h hne hX ⟨hx.1, hxO⟩]
  · obtain ⟨hsub, hn⟩ := hs.swap.mem_nhdsWithin_fst hM hsep
    rw [hO' x hxO, splitCut_comm, connectedComponentIn_inter_piece hsub
      (isClosed_isPreconnected_of_homeomorph hM hs.ball_snd).1 hn ⟨hx.1, hxO⟩,
      hs.swap.connectedComponentIn_fst (h.neg hne hface) hne.symm hX ⟨hx.1, hxO⟩]
  · obtain ⟨-, hK, hKn⟩ := hs.mem_nhdsWithin_otherBalls hM hsep hxR
    have hxc : x ∈ P ∩ D.cut := ⟨hx.1, hxR.1⟩
    have hm : x ∈ P ∩ connectedComponentIn D.cut x := ⟨hx.1, mem_connectedComponentIn hxR.1⟩
    rw [hR x hxR, connectedComponentIn_inter_piece hK (isClosed_component hxR.1) hKn hm,
      ← connectedComponentIn_inter_piece (connectedComponentIn_subset D.cut x)
        (isClosed_component hxR.1) (fun y hy => connectedComponentIn_eq hy ▸
          connectedComponentIn_cut_mem_nhdsWithin hM (connectedComponentIn_subset _ _ hy)) hm]
    exact (inter_eq_left.2 (connectedComponentIn_mono x inter_subset_right)).symm

/-- In the joined ball old faces are only joined along the edges of the bigon. -/
theorem eq_or_of_isUpperAt {x y : X} {G G' : Set X} (hx : IsUpperAt D i b M x G)
    (hy : IsUpperAt D i b M y G')
    (he : connectedComponentIn (P ∩ splitCut D i s s') x =
      connectedComponentIn (P ∩ splitCut D i s s') y) :
    G = G' ∨ ((G = D.edgeFace i (!b) j ∨ G = D.edgeFace i (!b) j') ∧
      (G' = D.edgeFace i (!b) j ∨ G' = D.edgeFace i (!b) j')) := by
  have := hX.t2Space
  have hM := hX.isManifold
  obtain ⟨hMS, hBS⟩ := hs.inter_slab_eq hsep
  obtain ⟨-, hJc, -, hdJ⟩ := hs.splitCut_eq hM hsep
  obtain ⟨hJ, hJn⟩ := hs.mem_nhdsWithin_joinedBall hM hsep
  obtain ⟨-, -, hJcomp, hRcomp⟩ := hs.connectedComponentIn_splitCut hM hsep
  set B := connectedComponentIn D.cut (D.side i b 0) with hBdef
  set B' := connectedComponentIn D.cut (D.side i (!b) 0) with hB'def
  have hB'c := isClosed_component (D := D) (range_side_subset_cut i (!b) ⟨0, rfl⟩)
  have hMB : M ⊆ B := fun z hz => hs.subset_ball (Or.inl (Or.inl hz))
  -- the place of a point
  have hplace : ∀ {z H}, IsUpperAt D i b M z H → z ∈ P ∧
      (z ∈ joinedBall D i b M ∨ z ∈ otherBalls D i b ∧ H = D.face z) := by
    rintro z H (⟨l, -, hz⟩ | ⟨hz, hzB, rfl⟩)
    · have := connectedComponentIn_subset _ _ hz
      exact ⟨this.1, Or.inl (Or.inl (Or.inl this.2))⟩
    · refine ⟨hz.1, ?_⟩
      by_cases hzB' : z ∈ B'
      · exact Or.inl (Or.inr hzB')
      · exact Or.inr ⟨⟨hz.2, fun h => h.elim hzB hzB'⟩, rfl⟩
  obtain ⟨hxP, hxJ⟩ := hplace hx
  obtain ⟨hyP, hyJ⟩ := hplace hy
  have hxs : x ∈ splitCut D i s s' := hxJ.elim (fun h => hJ h) fun h =>
    (hs.mem_nhdsWithin_otherBalls hM hsep h.1).2.1 (mem_connectedComponentIn h.1.1)
  have hys : y ∈ splitCut D i s s' := hyJ.elim (fun h => hJ h) fun h =>
    (hs.mem_nhdsWithin_otherBalls hM hsep h.1).2.1 (mem_connectedComponentIn h.1.1)
  have hyx : y ∈ connectedComponentIn (P ∩ splitCut D i s s') x :=
    he ▸ mem_connectedComponentIn ⟨hyP, hys⟩
  rcases hxJ with hxJ | ⟨hxR, hG⟩
  swap
  · rcases hyJ with hyJ | ⟨hyR, hG'⟩
    · have : y ∈ connectedComponentIn (splitCut D i s s') x :=
        connectedComponentIn_mono x inter_subset_right hyx
      rw [hRcomp x hxR] at this
      exact absurd (Or.inr ((hs.mem_nhdsWithin_otherBalls hM hsep hxR).1 this))
        (disjoint_left.1 hdJ hyJ)
    · refine Or.inl ?_
      rw [hs.component_eq_inter h hne hX hface hsep ⟨hxP, Or.inr hxR⟩] at hyx
      rw [hG, hG']
      exact connectedComponentIn_eq hyx.1
  have hyN : y ∈ joinedBall D i b M := by
    have : y ∈ connectedComponentIn (splitCut D i s s') x :=
      connectedComponentIn_mono x inter_subset_right hyx
    rwa [hJcomp x hxJ] at this
  -- the class of `G`
  set 𝒢 : Set (Set X) := {H | H = G ∨ ((G = D.edgeFace i (!b) j ∨ G = D.edgeFace i (!b) j') ∧
    (H = D.edgeFace i (!b) j ∨ H = D.edgeFace i (!b) j'))} with h𝒢
  suffices hG' : G' ∈ 𝒢 by exact hG'.imp_left Eq.symm
  have hj : D.edgeFace i (!b) j ∈ 𝒢 ↔ D.edgeFace i (!b) j' ∈ 𝒢 := by
    constructor <;> rintro (h0 | h0)
    exacts [Or.inr ⟨Or.inl h0.symm, Or.inr rfl⟩, Or.inr ⟨h0.1, Or.inr rfl⟩,
      Or.inr ⟨Or.inr h0.symm, Or.inl rfl⟩, Or.inr ⟨h0.1, Or.inl rfl⟩]
  set sp : Fin (D.sides i) → Set X := fun l => D.slab i '' (D.edgeArc i l ×ˢ Icc (-1 : ℝ) 1)
  set mc : Fin (D.sides i) → Set X :=
    fun l => connectedComponentIn (P ∩ M) (D.side i b (D.edgePoint i l))
  let T : Set (Set X) → Set X := fun 𝒜 =>
    (⋃ l ∈ {l | D.edgeFace i (!b) l ∈ 𝒜}, mc l ∪ sp l) ∪ {z | z ∈ P ∩ B' ∧ D.face z ∈ 𝒜}
  have hspS : ∀ l, sp l ⊆ D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1) := fun l =>
    image_mono (prod_mono (subset_univ _) subset_rfl)
  have hTsub : ∀ 𝒜, T 𝒜 ⊆ P ∩ joinedBall D i b M := by
    intro 𝒜 z hz
    rcases hz with hz | ⟨hz, -⟩
    · obtain ⟨l, -, hz | hz⟩ := mem_iUnion₂.1 hz
      · have := connectedComponentIn_subset _ _ hz
        exact ⟨this.1, Or.inl (Or.inl this.2)⟩
      · obtain ⟨p, hp, rfl⟩ := hz
        exact ⟨(D.slab_mem_iff i p).2 (edgeArc_subset_edges i l hp.1),
          Or.inl (Or.inr (hspS l ⟨p, hp, rfl⟩))⟩
    · exact ⟨hz.1, Or.inr hz.2⟩
  have hmcc : ∀ l, IsClosed (mc l) := fun l => by
    have hm : D.side i b (D.edgePoint i l) ∈ P ∩ M :=
      ⟨(side_mem b (edgePoint_mem_edges D i l)).1, hs.side_subset ⟨_, rfl⟩⟩
    exact closure_subset_iff_isClosed.1
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hm))
        ((hX.isClosed.inter (isClosed_isPreconnected_of_homeomorph hM hs.ball_middle).1
          ).closure_subset_iff.2 (connectedComponentIn_subset _ _)))
  have hTc : ∀ 𝒜, IsClosed (T 𝒜) := by
    intro 𝒜
    refine ((Set.toFinite _).isClosed_biUnion fun l _ => (hmcc l).union
      (((isClosed_edgeArc i l).isCompact.prod isCompact_Icc).image
        (D.isOpenEmbedding_slab i).continuous).isClosed).union
      (isClosed_of_closure_subset fun z hz => ?_)
    have hz' : z ∈ P ∩ B' :=
      (hX.isClosed.inter hB'c).closure_subset_iff.2 (fun w hw => hw.1) hz
    obtain ⟨U, hU, hzU, hUs⟩ := mem_nhdsWithin.1
      (eventually_face_eq (D := D) ⟨hz'.1, connectedComponentIn_subset _ _ hz'.2⟩)
    obtain ⟨w, hwU, hw⟩ := mem_closure_iff.1 hz U hU hzU
    refine ⟨hz', ?_⟩
    rw [← show D.face w = D.face z from
      hUs ⟨hwU, hw.1.1, connectedComponentIn_subset _ _ hw.1.2⟩]
    exact hw.2
  -- one point stands for one class
  have hsep' : Disjoint (T 𝒢) (T 𝒢ᶜ) := by
    have hmm : ∀ l l', mc l = mc l' →
        (D.edgeFace i (!b) l ∈ 𝒢 ↔ D.edgeFace i (!b) l' ∈ 𝒢) := by
      intro l l' e
      rcases (hs.component_middle_eq_iff h hne hX l l').1 e with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Iff.rfl, hj, hj.symm]
    have hms : ∀ l l' z, z ∈ mc l → z ∈ sp l' → mc l = mc l' := by
      intro l l' z hz hz'
      have hzM := connectedComponentIn_subset _ _ hz
      obtain ⟨w, rfl⟩ : z ∈ range (D.side i b) := hMS.subset ⟨hzM.2, hspS l' hz'⟩
      obtain ⟨⟨v, t⟩, ⟨hv, -⟩, e⟩ := hz'
      obtain rfl : v = w := congrArg Prod.fst ((D.isOpenEmbedding_slab i).injective e)
      have hsub : D.side i b '' D.edgeArc i l' ⊆ P ∩ M := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨(side_mem b (edgeArc_subset_edges i l' hu)).1, hs.side_subset ⟨u, rfl⟩⟩
      have hin : D.side i b v ∈ mc l' :=
        ((isPreconnected_edgeArc i l').image _ (continuous_side i b).continuousOn
          ).subset_connectedComponentIn ⟨_, edgePoint_mem_edgeArc i l', rfl⟩ hsub ⟨v, hv, rfl⟩
      exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hin).symm
    have hmB : ∀ l z, z ∈ mc l → z ∉ B' := fun l z hz hzB => hsep
      ((connectedComponentIn_eq (hMB (connectedComponentIn_subset _ _ hz).2)).trans
        (connectedComponentIn_eq hzB).symm)
    have hsB : ∀ l z, z ∈ sp l → z ∈ B' → D.face z = D.edgeFace i (!b) l := by
      intro l z hz hzB
      obtain ⟨w, rfl⟩ : z ∈ range (D.side i (!b)) := hBS.subset ⟨hzB, hspS l hz⟩
      obtain ⟨⟨v, t⟩, ⟨hv, -⟩, e⟩ := hz
      obtain rfl : v = w := congrArg Prod.fst ((D.isOpenEmbedding_slab i).injective e)
      exact face_side_eq (!b) (edgePoint_mem_edges D i l)
        (by rw [connectedComponentIn_edgePoint]; exact hv)
    refine disjoint_left.2 fun z hz hz' => ?_
    rcases hz with hz | ⟨hzB, hzf⟩ <;> rcases hz' with hz' | ⟨hzB', hzf'⟩
    · obtain ⟨l, hl, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨l', hl', hz'⟩ := mem_iUnion₂.1 hz'
      rcases hz with hz | hz <;> rcases hz' with hz' | hz'
      · exact hl' ((hmm l l' ((connectedComponentIn_eq hz).trans
          (connectedComponentIn_eq hz').symm)).1 hl)
      · exact hl' ((hmm l l' (hms l l' z hz hz')).1 hl)
      · exact hl' ((hmm l' l (hms l' l z hz' hz)).2 hl)
      · obtain ⟨p, hp, rfl⟩ := hz
        obtain ⟨p', hp', e⟩ := hz'
        obtain rfl := (D.isOpenEmbedding_slab i).injective e
        exact hl' (eq_of_mem_edgeArc hp.1 hp'.1 ▸ hl)
    · obtain ⟨l, hl, hz⟩ := mem_iUnion₂.1 hz
      rcases hz with hz | hz
      · exact hmB l z hz hzB'.2
      · exact hzf' (hsB l z hz hzB'.2 ▸ hl)
    · obtain ⟨l, hl, hz'⟩ := mem_iUnion₂.1 hz'
      rcases hz' with hz' | hz'
      · exact hmB l z hz' hzB.2
      · exact hl (hsB l z hz' hzB.2 ▸ hzf)
    · exact hzf' hzf
  have hcover : P ∩ joinedBall D i b M ⊆ T 𝒢 ∪ T 𝒢ᶜ := by
    have hput : ∀ l z, z ∈ mc l ∪ sp l → z ∈ T 𝒢 ∪ T 𝒢ᶜ := fun l z hz =>
      (em (D.edgeFace i (!b) l ∈ 𝒢)).imp (fun hl => Or.inl (mem_biUnion hl hz))
        fun hl => Or.inl (mem_biUnion hl hz)
    rintro z ⟨hzP, (hz | hz) | hz⟩
    · obtain ⟨l, hl⟩ := hs.exists_edge_middle h hne hX ⟨hzP, hz⟩
      exact hput l z (Or.inl hl)
    · obtain ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩ := hz
      obtain ⟨l, hl⟩ := exists_mem_edgeArc ((D.slab_mem_iff i (v, t)).1 hzP) j.pos.ne'
      exact hput l _ (Or.inr ⟨(v, t), ⟨hl, ht⟩, rfl⟩)
    · exact (em (D.face z ∈ 𝒢)).imp (fun hl => Or.inr ⟨⟨hzP, hz⟩, hl⟩)
        fun hl => Or.inr ⟨⟨hzP, hz⟩, hl⟩
  have hmem : ∀ {z H} {𝒜 : Set (Set X)}, IsUpperAt D i b M z H → z ∈ joinedBall D i b M →
      H ∈ 𝒜 → z ∈ T 𝒜 := by
    rintro z H 𝒜 (⟨l, rfl, hz⟩ | ⟨hz, hzB, rfl⟩) hzJ hH
    · exact Or.inl (mem_biUnion (x := l) hH (Or.inl hz))
    · refine Or.inr ⟨⟨hz.1, ?_⟩, hH⟩
      rcases hzJ with (hzM | hzS) | hzB'
      · exact absurd (hMB hzM) hzB
      · obtain ⟨a, v, rfl⟩ := exists_side_eq_of_mem hz.2 hzS
        rcases Bool.eq_or_eq_not a b with rfl | rfl
        · exact absurd (hMB (hs.side_subset ⟨v, rfl⟩)) hzB
        · exact (hBS.symm.subset ⟨v, rfl⟩).1
      · exact hzB'
  by_contra hG'
  have hyx' : y ∈ connectedComponentIn (P ∩ joinedBall D i b M) x :=
    connectedComponentIn_inter_piece hJ hJc hJn ⟨hxP, hxJ⟩ ▸ hyx
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
    _ _ (hTc 𝒢) (hTc 𝒢ᶜ) ((connectedComponentIn_subset _ _).trans hcover)
    ⟨x, mem_connectedComponentIn ⟨hxP, hxJ⟩, hmem hx hxJ (Or.inl rfl)⟩
    ⟨y, hyx', hmem hy hyN hG'⟩
  exact disjoint_left.1 hsep' hz hz'

end IsBigonSplit

end SkeinStructure.Guts.DiscSystem

end
