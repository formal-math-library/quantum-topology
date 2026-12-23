/-
The disc system made by a compression along a bigon.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.MiddleEdges
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.NewCut

/-!
# The system after a compression

The two new slabs take the place of the old one and the other slabs are thinned until they miss
them.  The new balls are those of `splitCut`, and the system is a compression of the old one.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.IsSplitSystem`: the system with the two new slabs.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsBigonSplit.exists_isSplitSystem`.
* `SkeinStructure.Guts.DiscSystem.IsSplitSystem.isCompression`.
-/

open Set Metric Topology Filter TopManifold
open scoped Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ}

/-- The system `D'` is `D` with the disc `i` replaced by the slabs `s` and `s'`. -/
structure IsSplitSystem (D : DiscSystem P m) (i : Fin m) (j j' : Fin (D.sides i))
    (s s' : closedBall (0 : ℂ) 1 × ℝ → X) (D' : DiscSystem P (m + 1)) : Prop where
  slab_old : ∀ l, l ≠ i → ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, D'.slab l.castSucc (z, t) = D.slab l (z, t)
  sides_old : ∀ l, l ≠ i → D'.sides l.castSucc = D.sides l
  slab_fst : D'.slab i.castSucc = s
  slab_snd : D'.slab (Fin.last m) = s'
  sides_fst : D'.sides i.castSucc = edgeSteps j j'
  sides_snd : D'.sides (Fin.last m) = edgeSteps j' j
  cut_eq : D'.cut = splitCut D i s s'

variable {D : DiscSystem P m} {i : Fin m} {b : Bool} {j j' : Fin (D.sides i)} {c ε : ℝ}
  {τ : ℂ → X} {s s' : closedBall (0 : ℂ) 1 × ℝ → X} {M O O' : Set X}

/-- Every disc of the new system is one of the two new ones or an old one. -/
theorem cases_disc (i : Fin m) (a : Fin (m + 1)) :
    a = Fin.last m ∨ a = i.castSucc ∨ ∃ l, l ≠ i ∧ a = l.castSucc := by
  induction a using Fin.lastCases with
  | last => exact Or.inl rfl
  | cast l =>
    rcases eq_or_ne l i with rfl | hl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨l, hl, rfl⟩)

/-- The system with the two new slabs exists. -/
theorem IsBigonSplit.exists_isSplitSystem (hs : IsBigonSplit D i b j j' ε τ s s' M O O')
    (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j')
    (hface : D.edgeFace i b j = D.edgeFace i b j') (hX : IsPared P)
    (hsep : connectedComponentIn D.cut (D.side i b 0) ≠
      connectedComponentIn D.cut (D.side i (!b) 0)) :
    ∃ D', IsSplitSystem D i j j' s s' D' := by
  have := hX.t2Space
  classical
  obtain ⟨r, hr, hav⟩ := hs.avoid
  set q : closedBall (0 : ℂ) 1 × ℝ → closedBall (0 : ℂ) 1 × ℝ :=
    fun p => (p.1, squeeze r p.2) with hq
  have hqe : IsOpenEmbedding q := IsOpenEmbedding.id.prodMap (isOpenEmbedding_squeeze hr)
  have hqid : ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, q (z, t) = (z, t) := fun z t ht => by
    simp [q, squeeze_of_abs_le (abs_le.2 ht)]
  let sl : Fin (m + 1) → closedBall (0 : ℂ) 1 × ℝ → X :=
    Fin.lastCases s' fun l => if l = i then s else D.slab l ∘ q
  let sd : Fin (m + 1) → ℕ :=
    Fin.lastCases (edgeSteps j' j) fun l => if l = i then edgeSteps j j' else D.sides l
  have el : sl (Fin.last m) = s' := by simp [sl]
  have ei : sl i.castSucc = s := by simp [sl]
  have eo : ∀ l, l ≠ i → sl l.castSucc = D.slab l ∘ q := fun l hl => by simp [sl, hl]
  -- the new slabs are those of the two discs and thinned old ones
  have hrange : ∀ l, range (D.slab l ∘ q) ⊆ D.slab l '' (univ ×ˢ Icc (-r) r) := by
    rintro l _ ⟨p, rfl⟩
    have := abs_lt.1 (abs_squeeze_lt hr p.2)
    exact ⟨q p, ⟨mem_univ _, this.1.le, this.2.le⟩, rfl⟩
  have hIoo : ∀ l, (D.slab l ∘ q) '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} =
      D.slab l '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := fun l =>
    image_congr fun p hp => congrArg (D.slab l) (hqid p.1 p.2 (Ioo_subset_Icc_self hp))
  have hcut : {y | ∀ a, y ∉ sl a '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}} = splitCut D i s s' := by
    ext y
    constructor
    · intro hy
      by_cases hyi : y ∈ D.slab i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}
      · exact Or.inr hyi
      refine Or.inl ⟨fun l => ?_, fun h => h.elim (ei ▸ hy i.castSucc) (el ▸ hy (Fin.last m))⟩
      rcases eq_or_ne l i with rfl | hl
      · exact hyi
      · exact hIoo l ▸ eo l hl ▸ hy l.castSucc
    · intro hy a
      rcases cases_disc i a with rfl | rfl | ⟨l, hl, rfl⟩
      all_goals intro ha
      · rw [el] at ha
        rcases hy with hy | hy
        · exact hy.2 (Or.inr ha)
        · exact connectedComponentIn_subset _ _
            (hs.range_snd (image_subset_range _ _ ha)).1 i hy
      · rw [ei] at ha
        rcases hy with hy | hy
        · exact hy.2 (Or.inl ha)
        · exact connectedComponentIn_subset _ _
            (hs.range_fst (image_subset_range _ _ ha)).1 i hy
      · rw [eo l hl, hIoo] at ha
        rcases hy with hy | hy
        · exact hy.1 l ha
        · exact disjoint_left.1 (D.disjoint_range hl) (image_subset_range _ _ ha)
            (image_subset_range _ _ hy)
  have hball : ∀ x, (∀ a, x ∉ sl a '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) →
      Nonempty (↥(connectedComponentIn {y | ∀ a, y ∉ sl a '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}} x) ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    intro x hx
    rw [hcut]
    obtain ⟨g⟩ := hs.nonempty_homeomorph_splitCut hX.isManifold hsep (hcut.subset hx)
    have hE := D.nonempty_homeomorph_ball (D.side i b 0) (range_side_subset_cut i b ⟨0, rfl⟩)
    obtain ⟨g'⟩ := nonempty_homeomorph_cylinder hE
    exact ⟨g.trans (g'.symm.trans hE.some)⟩
  refine ⟨{
      slab := sl
      sides := sd
      isOpenEmbedding_slab := fun a => ?_
      disjoint_range := ?_
      slab_mem_boundary_iff := fun a p => ?_
      slab_mem_iff := fun a p => ?_
      nonempty_homeomorph_ball := hball
      face_mem_nhdsWithin := fun x hx hx' => ?_ },
    fun l hl z t ht => ?_, fun l hl => by simp [sd, hl], ei, el, by simp [sd], by simp [sd], hcut⟩
  · rcases cases_disc i a with rfl | rfl | ⟨l, hl, rfl⟩
    · rw [el]; exact hs.isOpenEmbedding_snd
    · rw [ei]; exact hs.isOpenEmbedding_fst
    · rw [eo l hl]; exact (D.isOpenEmbedding_slab l).comp hqe
  · intro a a' haa
    show Disjoint (range (sl a)) (range (sl a'))
    rcases cases_disc i a with rfl | rfl | ⟨l, hl, rfl⟩ <;>
      rcases cases_disc i a' with rfl | rfl | ⟨l', hl', rfl⟩
    · exact absurd rfl haa
    · rw [el, ei]; exact hs.disjoint_range.symm
    · rw [el, eo l' hl']; exact (hav l').2.mono_right (hrange l')
    · rw [el, ei]; exact hs.disjoint_range
    · exact absurd rfl haa
    · rw [ei, eo l' hl']; exact (hav l').1.mono_right (hrange l')
    · rw [el, eo l hl]; exact ((hav l).2.mono_right (hrange l)).symm
    · rw [ei, eo l hl]; exact ((hav l).1.mono_right (hrange l)).symm
    · rw [eo l hl, eo l' hl']
      exact (D.disjoint_range fun e => haa (congrArg Fin.castSucc e)).mono
        (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  · rcases cases_disc i a with rfl | rfl | ⟨l, hl, rfl⟩
    · rw [el]; exact hs.boundary_snd p
    · rw [ei]; exact hs.boundary_fst p
    · rw [eo l hl]; exact D.slab_mem_boundary_iff l (q p)
  · rcases cases_disc i a with rfl | rfl | ⟨l, hl, rfl⟩
    · rw [el, show sd (Fin.last m) = edgeSteps j' j by simp [sd]]; exact hs.mem_snd p
    · rw [ei, show sd i.castSucc = edgeSteps j j' by simp [sd]]; exact hs.mem_fst p
    · rw [eo l hl, show sd l.castSucc = D.sides l by simp [sd, hl]]
      exact D.slab_mem_iff l (q p)
  · rw [hcut]
    exact hs.face_mem_nhdsWithin_splitCut h hne hface hX hsep hx (hcut.subset hx')
  · show sl l.castSucc (z, t) = _
    rw [eo l hl]
    exact congrArg (D.slab l) (hqid z t ht)

namespace IsSplitSystem

variable {D' : DiscSystem P (m + 1)} (hD : IsSplitSystem D i j j' s s' D')
include hD

/-- The open slabs of the new discs. -/
theorem newBands_eq : newBands D' i =
    s '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ∪ s' '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
  rw [newBands, newDiscs, biUnion_pair, hD.slab_fst, hD.slab_snd]

/-- The sides of the first new disc. -/
theorem side_fst (a : Bool) (z : closedBall (0 : ℂ) 1) :
    D'.side i.castSucc a z = s (z, height a) := by
  rw [side, hD.slab_fst]

/-- The sides of the second new disc. -/
theorem side_snd (a : Bool) (z : closedBall (0 : ℂ) 1) :
    D'.side (Fin.last m) a z = s' (z, height a) := by
  rw [side, hD.slab_snd]

/-- An old disc keeps its sides. -/
theorem side_old {l : Fin m} (hl : l ≠ i) (a : Bool) (z : closedBall (0 : ℂ) 1) :
    D'.side l.castSucc a z = D.side l a z :=
  hD.slab_old l hl z _ (by cases a <;> simp [height])

/-- An old disc keeps the middles of its edges. -/
theorem edgePoint_old {l : Fin m} (hl : l ≠ i) (e : Fin (D'.sides l.castSucc))
    (e' : Fin (D.sides l)) (he : (e : ℕ) = e') :
    D'.edgePoint l.castSucc e = D.edgePoint l e' := by
  simp only [edgePoint, hD.sides_old l hl, he]

/-- The system is a compression of the old one. -/
theorem isCompression (hs : IsBigonSplit D i b j j' ε τ s s' M O O')
    (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j')
    (hface : D.edgeFace i b j = D.edgeFace i b j') (hX : IsPared P)
    (hsep : connectedComponentIn D.cut (D.side i b 0) ≠
      connectedComponentIn D.cut (D.side i (!b) 0)) :
    IsCompression D D' i b j j' M := by
  have := hX.t2Space
  have hM := hX.isManifold
  have h' := h.neg hne hface
  set B := connectedComponentIn D.cut (D.side i b 0) with hB
  obtain ⟨hOc, hOc', -, -⟩ := hs.connectedComponentIn_splitCut hM hsep
  obtain ⟨hcM, hpM⟩ := isClosed_isPreconnected_of_homeomorph hM hs.ball_middle
  obtain ⟨hcO, hpO⟩ := isClosed_isPreconnected_of_homeomorph hM hs.ball_fst
  obtain ⟨hcO', hpO'⟩ := isClosed_isPreconnected_of_homeomorph hM hs.ball_snd
  -- the three parts of the ball less the new bands
  have hpart : ∀ {K L : Set X}, IsPreconnected K → IsClosed K → IsClosed L → Disjoint K L →
      M ∪ O ∪ O' = K ∪ L → ∀ x ∈ K, connectedComponentIn (B \ newBands D' i) x = K := by
    intro K L hKp hKc hLc hd e x hx
    rw [hD.newBands_eq, hs.split, e]
    exact connectedComponentIn_eq_piece subset_union_left hKp hKc
      (fun y hy => mem_nhdsWithin_of_union_eq rfl hLc hd hy) hx
  have hMfst : ∀ x ∈ M, connectedComponentIn (B \ newBands D' i) x = M :=
    hpart hpM hcM (hcO.union hcO') (disjoint_union_right.2 ⟨hs.disjoint_fst, hs.disjoint_snd⟩)
      (union_assoc _ _ _)
  have hOfst : ∀ x ∈ O, connectedComponentIn (B \ newBands D' i) x = O :=
    hpart hpO hcO (hcM.union hcO')
      (disjoint_union_right.2 ⟨hs.disjoint_fst.symm, hs.disjoint_outer⟩)
      (by rw [union_comm M, union_assoc])
  have hOsnd : ∀ x ∈ O', connectedComponentIn (B \ newBands D' i) x = O' :=
    hpart hpO' hcO' (hcM.union hcO)
      (disjoint_union_right.2 ⟨hs.disjoint_snd.symm, hs.disjoint_outer.symm⟩)
      (union_comm _ _)
  have hrim : ∀ {a a' : Fin (D.sides i)} {f : ℂ → X}
      {σ σ' : closedBall (0 : ℂ) 1 × ℝ → X} {A A' : Set X},
      IsBigonSplit D i b a a' ε f σ σ' M A A' → IsBigonDisc D i b a a' c ε f → a ≠ a' →
      range σ ∩ boundary 3 X ⊆ range (D.slab i) ∪ D.edgeFace i b a := by
    rintro a a' f σ σ' A A' hσ hf haa _ ⟨⟨p, rfl⟩, hp⟩
    obtain ⟨hd, hεd⟩ := hf.small' haa
    have hn := (hσ.boundary_fst p).1 hp
    obtain ⟨u, hu, e, -⟩ := hσ.rim_fst p hn
    rw [e]
    refine hf.mem_range_union_edgeFace ?_
    rw [bandLevel_turnedCurve hd hf.pos hεd ⟨mem_sphere_zero_iff_norm.2 hn, hu⟩]
    exact hu
  refine ⟨hD.slab_old, hD.sides_old, hD.sides_fst, hD.sides_snd, ?_, ?_,
    (hMfst _ (hs.side_subset ⟨0, rfl⟩)).symm, ?_, ?_, ?_, ?_, ?_,
    fun x hx => hs.exists_edge_middle h hne hX hx, hs.component_middle_eq_iff h hne hX,
    fun l l' hl => ?_, fun l l' hl => ?_⟩
  · rintro a (rfl | rfl)
    · exact hD.slab_fst ▸ hs.range_fst
    · exact hD.slab_snd ▸ hs.range_snd
  · rintro a (rfl | rfl)
    · exact hD.slab_fst ▸ hrim hs h hne
    · rw [hD.slab_snd, hface]
      exact hrim hs.swap h' hne.symm
  · rintro x ⟨hxM, hxb⟩
    rcases hs.sphere_middle.subset ⟨hxM, Or.inl hxb⟩ with ⟨z, rfl⟩ | ⟨w, ⟨hw, hw1, hw2⟩, rfl⟩
    · exact Or.inl (mem_range_self _)
    · rcases le_or_gt 1 ‖w‖ with h1 | h1
      · exact Or.inl (h.collar w h1 hw ▸ mem_range_self _)
      · have hR : ‖w‖ < bandRadius (1 / 4) := by norm_num [bandRadius]; linarith
        have u1 := ((le_bandLevel_iff h.pos).1 hw1).resolve_left (not_le.2 hR)
        have u2 := ((le_bandLevel_iff h.pos).1 hw2).resolve_left (by rwa [norm_neg, not_le])
        simp only [Complex.neg_im, bandHeight] at u1 u2
        exact Or.inr (h.strip w hw (abs_le.2 ⟨by nlinarith [h.pos], by nlinarith [h.pos]⟩))
  · intro l a hla
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ hx
    rcases eq_or_ne l i with rfl | hl
    · obtain rfl : a = !b :=
        (Bool.eq_or_eq_not a b).resolve_left fun e => hla (by rw [e])
      exact hsep ((connectedComponentIn_eq (hs.subset_ball (Or.inl (Or.inl hx)))).trans
        (connectedComponentIn_side_eq l (!b) z 0))
    · have hsl : D.side l a z ∈ ⋃ l, ⋃ c, range (D.side l c) := mem_iUnion₂.2 ⟨l, a, z, rfl⟩
      have hout : D.side l a z ∉ range (D.slab i) :=
        disjoint_left.1 (D.disjoint_range hl) (mem_range_self _)
      rcases hs.sphere_middle.subset ⟨hx, Or.inr hsl⟩ with ⟨w, hw⟩ | ⟨w, ⟨hw, hw1, hw2⟩, e⟩
      · exact hout ⟨(w, height b), hw⟩
      rcases le_or_gt 1 ‖w‖ with h1 | h1
      · exact hout (e ▸ h.collar w h1 hw ▸ mem_range_self _)
      · have hR : ‖w‖ < bandRadius (1 / 4) := by norm_num [bandRadius]; linarith
        have u1 := ((le_bandLevel_iff h.pos).1 hw1).resolve_left (not_le.2 hR)
        have u2 := ((le_bandLevel_iff h.pos).1 hw2).resolve_left (by rwa [norm_neg, not_le])
        simp only [Complex.neg_im, bandHeight] at u1 u2
        exact h.strip_notMem w (by linarith)
          (abs_le.2 ⟨by nlinarith [h.pos], by nlinarith [h.pos]⟩) (e ▸ hsl)
  · rintro a (rfl | rfl)
    · refine ⟨?_, ?_⟩
      · rintro _ ⟨z, rfl⟩
        exact hD.side_fst _ z ▸ (hs.side_fst z).1
      · rw [hD.side_fst]
        exact fun hm => disjoint_left.1 hs.disjoint_fst hm (hs.side_fst 0).2
    · refine ⟨?_, ?_⟩
      · rintro _ ⟨z, rfl⟩
        exact hD.side_snd _ z ▸ (hs.side_snd z).1
      · rw [hD.side_snd]
        exact fun hm => disjoint_left.1 hs.disjoint_snd hm (hs.side_snd 0).2
  · rw [hD.cut_eq, hD.side_fst, hD.side_snd, hOc _ (hs.side_fst 0).2, hOc' _ (hs.side_snd 0).2]
    exact fun e => disjoint_left.1 hs.disjoint_outer (hs.side_fst 0).2 (e ▸ (hs.side_fst 0).2)
  · intro x hx
    have hx' : x ∈ M ∪ O ∪ O' := by rwa [← hs.split, ← hD.newBands_eq]
    rcases hx' with (hm | hm) | hm
    · exact Or.inl hm
    · refine Or.inr ⟨_, Or.inl rfl, ?_⟩
      rw [hD.side_fst, hOfst _ (hs.side_fst 0).2]
      exact hm
    · refine Or.inr ⟨_, Or.inr rfl, ?_⟩
      rw [hD.side_snd, hOsnd _ (hs.side_snd 0).2]
      exact hm
  · have := hs.fst_mem_component h hne hX l (l.2.trans_eq hD.sides_fst) l' hl
    rw [hD.side_fst, show D'.edgePoint i.castSucc l =
      rimPoint (π * (2 * ((l : ℕ) : ℝ) + 1 / 2) / D'.sides i.castSucc) from rfl,
      show (D'.sides i.castSucc : ℝ) = edgeSteps j j' by rw [hD.sides_fst]]
    exact this
  · have := hs.swap.fst_mem_component h' hne.symm hX l (l.2.trans_eq hD.sides_snd) l' hl
    rw [hD.side_snd, show D'.edgePoint (Fin.last m) l =
      rimPoint (π * (2 * ((l : ℕ) : ℝ) + 1 / 2) / D'.sides (Fin.last m)) from rfl,
      show (D'.sides (Fin.last m) : ℝ) = edgeSteps j' j by rw [hD.sides_snd]]
    exact this

end IsSplitSystem

end SkeinStructure.Guts.DiscSystem

end
