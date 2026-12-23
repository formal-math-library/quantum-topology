/-
Loops of a normal bundle piece are chains of parabolic steps and joins of strips.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Alternating.Chains
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Normal
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Regions

/-!
# Paths in a normal interval bundle piece

Let `W` be an interval bundle component of a normal fibred submanifold `C`, with path connected
regions, that holds a parabolic point.  A component of the section of `W` on a disc meets two
edges: it is the whole disc, or it holds a chord of the frontier, which has a partner on either
side across the squares of the frontier.  Along a path that starts on a strip, each section met is
then between neighbouring edges: the strip of the region before it gives a partner between
neighbours on that side.  So each region has a strip on its pair of faces and each crossing is a
step round a corner.  Hence every path of `W` between parabolic points has the ends and the word of
a chain of parabolic paths and joins.

Route: Futer–Kalfagianni–Purcell, proof of Proposition 4.18 and Lemma 5.8.  Departure: loops are
followed directly through the regions of the piece, without a spanning family, and their homotopy
classes are told by their words.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsNormalFibred.exists_chord_of_trace`: the chord of a section.
* `SkeinStructure.Guts.DiscSystem.IsNormalFibred.generated_of_path`
-/

open Set Topology Metric Filter
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
  {C W : Set X} {x₁ : X}

/-- The faces of the region of `W` round a point of the balls. -/
def regionFaces (D : DiscSystem P m) (W : Set X) (p : X) : Set (Set X) :=
  D.face '' (P ∩ connectedComponentIn (W ∩ D.cut) p)

/-- One region, one set of faces. -/
theorem regionFaces_eq {p p' : X} (h : p' ∈ connectedComponentIn (W ∩ D.cut) p) :
    D.regionFaces W p' = D.regionFaces W p := by
  rw [regionFaces, regionFaces, connectedComponentIn_eq h]

/-- A line of a slab between the heights `-1` and `1` over the section lies in the submanifold,
and so in one component. -/
theorem IsNormalFibred.slab_mem_component (hC : D.IsNormalFibred C)
    (hW : W = connectedComponentIn C x₁) {i : Fin m} {z : closedBall (0 : ℂ) 1} {t t' : ℝ}
    (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (h : D.slab i (z, t) ∈ W) : D.slab i (z, t') ∈ W := by
  have hsub : (fun u : ℝ => D.slab i (z, u)) '' Icc (-1) 1 ⊆ C := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hC.slab_mem_iff i z u (abs_le.2 hu)).2
      ((hC.slab_mem_iff i z t ht).1 ((hW ▸ connectedComponentIn_subset C x₁) h))
  subst hW
  rw [connectedComponentIn_eq h]
  exact (isPreconnected_Icc.image _ ((D.isOpenEmbedding_slab i).continuous.comp
    (continuous_const.prodMk continuous_id)).continuousOn).subset_connectedComponentIn
      ⟨t, abs_le.1 ht, rfl⟩ hsub ⟨t', abs_le.1 ht', rfl⟩

/-- The push keeps a component of the submanifold. -/
theorem IsNormalFibred.push_mem_component (hC : D.IsNormalFibred C)
    (hW : W = connectedComponentIn C x₁) {x : X} (hx : x ∈ W) (hm : x ∉ D.middle) :
    D.push x 1 ∈ W ∩ D.cut := by
  refine ⟨?_, (D.push_mem hm zero_le_one).2⟩
  by_cases h : ∀ i, x ∉ D.slab i '' {p | |p.2| < 1}
  · rwa [D.push_eq_self h]
  simp only [not_forall, not_not] at h
  obtain ⟨i, ⟨z, t⟩, ht : |t| < 1, rfl⟩ := h
  have h0 : t ≠ 0 := fun h => hm (mem_iUnion.2 ⟨i, (z, t), h, rfl⟩)
  rw [push_slab_eq_side i z h0 ht.le]
  exact hC.slab_mem_component hW ht.le (by cases decide (0 < t) <;> simp [height]) hx

/-- A chord of the frontier has a partner on each side, across the square of the frontier. -/
theorem IsNormalFibred.exists_partner (hC : D.IsNormalFibred C) (hD : D.IsPrime) {c : D.Chord}
    {q : C(I, closedBall (0 : ℂ) 1)}
    (hq : range q ⊆ D.middleTrace (frontier C) c.disc) (h0 : q 0 ∈ D.edgeArc c.disc c.fst)
    (h1 : q 1 ∈ D.edgeArc c.disc c.snd) (b : Bool) :
    ∃ (d : D.Chord) (e : Bool), Partner c b d e := by
  have hfront : ∀ s, D.side c.disc b (q s) ∈ frontier C ∩ D.cut := by
    intro s
    refine ⟨?_, (slab_mem_cut_iff _ _).2 (by cases b <;> simp [height])⟩
    have hs : D.slab c.disc (q s, 0) ∈ frontier C := hq ⟨s, rfl⟩
    have he := D.isOpenEmbedding_slab c.disc
    have hh : |height b| < 2 := by cases b <;> norm_num [height]
    rw [frontier_eq_closure_inter_closure] at hs ⊢
    have hC' : IsClosed C := hC.isFibred.1
    refine ⟨subset_closure ((hC.side_mem_iff _ b (q s)).2 (hC'.closure_eq ▸ hs.1)), ?_⟩
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    have hU' : (fun z => D.side c.disc b z) ⁻¹' U ∈ 𝓝 (q s) :=
      (continuous_side c.disc b).continuousAt.preimage_mem_nhds hU
    obtain ⟨_, ⟨⟨z, t⟩, ⟨hzU, ht⟩, rfl⟩, hnot⟩ := mem_closure_iff_nhds.1 hs.2
      (D.slab c.disc '' (((fun z => D.side c.disc b z) ⁻¹' U) ×ˢ Icc (-1 : ℝ) 1))
      (he.isOpenMap.image_mem_nhds (prod_mem_nhds hU' (Icc_mem_nhds (by norm_num) (by norm_num))))
    exact ⟨_, hzU, fun hin => hnot ((hC.slab_mem_iff _ z t (abs_le.2 ht)).2
      ((hC.side_mem_iff _ b z).1 hin))⟩
  obtain ⟨sq, w, w', hww, -, hrange, hw, hw', hP⟩ := hC.square _ (hfront 0)
  have hsub : range sq ⊆ D.cut :=
    hrange ▸ (connectedComponentIn_subset _ _).trans inter_subset_right
  have hline : ∀ s, s = 0 ∨ s = 1 → ∀ t t', D.face (sq (t, s)) = D.face (sq (t', s)) := by
    intro s hs t t'
    refine connectedComponentIn_eq ((isPreconnected_range (f := fun t => sq (t, s))
      (by fun_prop)).subset_connectedComponentIn ⟨t, rfl⟩ ?_ ⟨t', rfl⟩)
    rintro _ ⟨u, rfl⟩
    exact ⟨(hP _).2 hs, hsub ⟨_, rfl⟩⟩
  have hend : ∀ s l, q s ∈ D.edgeArc c.disc l → ∃ e : I, (e = 0 ∨ e = 1) ∧
      D.edgeFace c.disc b l = D.face (sq (0, e)) := by
    intro s l hl
    have hmem : D.side c.disc b (q s) ∈ range sq := by
      rw [hrange]
      exact (isPreconnected_range (f := fun s => D.side c.disc b (q s))
        ((continuous_side _ _).comp q.continuous)).subset_connectedComponentIn ⟨0, rfl⟩
        (range_subset_iff.2 hfront) ⟨s, rfl⟩
    obtain ⟨⟨t, e⟩, he⟩ := hmem
    have he' : e = 0 ∨ e = 1 := (hP (t, e)).1 (he ▸ (side_mem b (edgeArc_subset_edges _ _ hl)).1)
    refine ⟨e, he', ?_⟩
    rw [← hline e he' t 0, he]
    rw [← connectedComponentIn_edgePoint] at hl
    exact (face_side_eq b (edgePoint_mem_edges D _ _) hl).symm
  obtain ⟨e₀, he₀, hf₀⟩ := hend 0 _ h0
  obtain ⟨e₁, he₁, hf₁⟩ := hend 1 _ h1
  have hne : D.edgeFace c.disc b c.fst ≠ D.edgeFace c.disc b c.snd :=
    fun e => c.ne (hD.edgeFace_injective _ _ e)
  have side : ∀ (w : Fin m × Bool) (u : I), (∀ s, sq (u, s) ∈ range (D.side w.1 w.2)) →
      w ≠ (c.disc, b) → ∃ (d : D.Chord) (e : Bool), Partner c b d e := by
    rintro ⟨i, e⟩ u hu hne'
    have hedge : ∀ s, s = 0 ∨ s = 1 → ∃ l, D.face (sq (u, s)) = D.edgeFace i e l := by
      intro s hs
      obtain ⟨z, hz⟩ := hu s
      have hze : z ∈ D.edges i := (D.slab_mem_iff i (z, height e)).1 (hz ▸ (hP (u, s)).2 hs :)
      obtain ⟨l, -, -, hl⟩ :=
        exists_face_side_eq_edgeFace hze (by have := hD.two_le_sides i; omega)
      exact ⟨l, by rw [← hl e, hz]⟩
    obtain ⟨l₀, hl₀⟩ := hedge e₀ he₀
    obtain ⟨l₁, hl₁⟩ := hedge e₁ he₁
    have g₀ : D.edgeFace c.disc b c.fst = D.edgeFace i e l₀ := by
      rw [hf₀, hline e₀ he₀ 0 u, hl₀]
    have g₁ : D.edgeFace c.disc b c.snd = D.edgeFace i e l₁ := by
      rw [hf₁, hline e₁ he₁ 0 u, hl₁]
    exact ⟨⟨i, l₀, l₁, fun h => hne (by rw [g₀, g₁, h])⟩, e, hne'.symm, g₀, g₁⟩
  by_cases h : w = (c.disc, b)
  · exact side w' 1 hw' fun h' => hww (h.trans h'.symm)
  · exact side w 0 hw h

/-- The regions of the piece meet two faces at most. -/
theorem IsPrime.encard_regionFaces_le [T2Space X] (hD : D.IsPrime) (hP : IsClosed P)
    (hI : Manifold3.IsIntervalBundlePiece P W) (hWc : IsCompact W)
    (hreg : ∀ p ∈ W ∩ D.cut, IsPathConnected (connectedComponentIn (W ∩ D.cut) p))
    {p : X} (hp : p ∈ W ∩ D.cut) : (D.regionFaces W p).encard ≤ 2 := by
  refine (encard_le_encard (image_mono ?_)).trans (hD.ncard_faces_le_two hP hI hWc p)
  rintro y ⟨hyP, hy⟩
  exact ⟨hyP, ((hreg p hp).joinedIn p (mem_connectedComponentIn hp) y hy).mono
    (connectedComponentIn_subset _ _)⟩

/-- **The chord of a section**: it is between neighbouring edges or has partners on both sides,
and on either side its faces are those of the region. -/
theorem IsNormalFibred.exists_chord_of_trace (hC : D.IsNormalFibred C) (hD : D.IsPrime)
    (hW : W = connectedComponentIn C x₁)
    (hle : ∀ p ∈ W ∩ D.cut, (D.regionFaces W p).encard ≤ 2) {i : Fin m}
    {z : closedBall (0 : ℂ) 1} (hz : D.slab i (z, 0) ∈ W) :
    ∃ (j k : Fin (D.sides i)) (hjk : j ≠ k),
      (IsFacial (⟨i, j, k, hjk⟩ : D.Chord) ∨
        ∀ b, ∃ d e, Partner (⟨i, j, k, hjk⟩ : D.Chord) b d e) ∧
      ∀ b, D.regionFaces W (D.side i b z) = {D.edgeFace i b j, D.edgeFace i b k} := by
  classical
  set K := connectedComponentIn (D.middleTrace C i) z
  have hzC : z ∈ D.middleTrace C i := (hW ▸ connectedComponentIn_subset C x₁) hz
  have hside : ∀ b, D.side i b z ∈ W ∩ D.cut := fun b =>
    ⟨hC.slab_mem_component hW (by simp) (by cases b <;> simp [height]) hz,
      (slab_mem_cut_iff _ _).2 (by cases b <;> simp [height])⟩
  -- one side of the section lies in one region
  have hK : ∀ b, ∀ w ∈ K, D.side i b w ∈ connectedComponentIn (W ∩ D.cut) (D.side i b z) := by
    intro b
    have hcont := (isPreconnected_connectedComponentIn :
      IsPreconnected (connectedComponentIn (D.middleTrace C i) z)).image _
        (continuous_side (D := D) i b).continuousOn
    have hsubC : D.side i b '' K ⊆ C := by
      rintro _ ⟨w, hw, rfl⟩
      exact (hC.side_mem_iff i b w).2 (connectedComponentIn_subset _ _ hw)
    have hsubW : D.side i b '' K ⊆ W := by
      have h1 : D.side i b z ∈ connectedComponentIn C x₁ := hW ▸ (hside b).1
      have := hcont.subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hzC)) hsubC
      rwa [← connectedComponentIn_eq h1, ← hW] at this
    intro w hw
    refine hcont.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hzC))
      (subset_inter hsubW ?_) (mem_image_of_mem _ hw)
    rintro _ ⟨v, -, rfl⟩
    exact (slab_mem_cut_iff _ _).2 (by cases b <;> simp [height])
  have hmem : ∀ b l, (∃ w ∈ K, w ∈ D.edgeArc i l) →
      D.edgeFace i b l ∈ D.regionFaces W (D.side i b z) := by
    rintro b l ⟨w, hw, hl⟩
    refine ⟨_, ⟨(side_mem b (edgeArc_subset_edges i l hl)).1, hK b w hw⟩, ?_⟩
    rw [← connectedComponentIn_edgePoint] at hl
    exact face_side_eq b (edgePoint_mem_edges D i l) hl
  have hpair : ∀ j k, j ≠ k → (∃ w ∈ K, w ∈ D.edgeArc i j) → (∃ w ∈ K, w ∈ D.edgeArc i k) →
      ∀ b, D.regionFaces W (D.side i b z) = {D.edgeFace i b j, D.edgeFace i b k} := by
    intro j k hjk hj hk b
    exact ((Set.toFinite _).eq_of_subset_of_encard_le
      (insert_subset (hmem b j hj) (singleton_subset_iff.2 (hmem b k hk)))
      ((hle _ (hside b)).trans
        (encard_pair fun e => hjk (hD.edgeFace_injective i b e)).ge)).symm
  by_cases hfr : ∃ w ∈ K, w ∈ D.middleTrace (frontier C) i
  · obtain ⟨w, hw, hwf⟩ := hfr
    obtain ⟨q, -, hq, hq0, hq1, hne, -⟩ := hC.chord i w hwf
    have hqK : range q ⊆ K := by
      rw [hq]
      refine ((isPreconnected_connectedComponentIn).subset_connectedComponentIn
        (mem_connectedComponentIn hwf) ?_).trans (connectedComponentIn_eq hw).ge
      exact (connectedComponentIn_subset _ _).trans fun v hv => hC.isFibred.1.frontier_subset hv
    have hk : D.sides i ≠ 0 := by have := hD.two_le_sides i; omega
    obtain ⟨j, hj, hjc, -⟩ := exists_face_side_eq_edgeFace hq0 hk
    obtain ⟨k, hk', -, -⟩ := exists_face_side_eq_edgeFace hq1 hk
    have hjk : j ≠ k := fun e => hne (by rw [hjc, e]; exact hk')
    exact ⟨j, k, hjk, Or.inr (hC.exists_partner (c := ⟨i, j, k, hjk⟩) hD
        (hq ▸ connectedComponentIn_subset _ _) hj hk'),
      hpair j k hjk ⟨_, hqK ⟨0, rfl⟩, hj⟩ ⟨_, hqK ⟨1, rfl⟩, hk'⟩⟩
  -- otherwise the section is the whole disc, which has two edges
  · have hclosed : IsClosed (D.middleTrace C i) := hC.isFibred.1.preimage
      ((D.isOpenEmbedding_slab i).continuous.comp (continuous_id.prodMk continuous_const))
    have hint : IsOpen ((fun v => D.slab i (v, (0 : ℝ))) ⁻¹' interior C) := isOpen_interior.preimage
      ((D.isOpenEmbedding_slab i).continuous.comp (continuous_id.prodMk continuous_const))
    have : LocallyConnectedSpace (closedBall (0 : ℂ) 1) :=
      haveI := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
      inferInstance
    have hsub : K ⊆ (fun v => D.slab i (v, (0 : ℝ))) ⁻¹' interior C := fun v hv => by
      by_contra hv'
      exact hfr ⟨v, hv, subset_closure
        (connectedComponentIn_subset (D.middleTrace C i) z hv :), hv'⟩
    have hKopen : IsOpen K := by
      have e : K = connectedComponentIn ((fun v => D.slab i (v, (0 : ℝ))) ⁻¹' interior C) z :=
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hzC) hsub).antisymm
          (connectedComponentIn_mono _ fun v hv => (interior_subset hv :))
      rw [e]
      exact hint.connectedComponentIn
    have hKclosed : IsClosed K := by
      show IsClosed (connectedComponentIn (D.middleTrace C i) z)
      rw [connectedComponentIn_eq_image hzC]
      exact hclosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall 0 1).isPreconnected
    have hall : K = univ :=
      IsClopen.eq_univ ⟨hKclosed, hKopen⟩ ⟨z, mem_connectedComponentIn hzC⟩
    have h2 := hD.two_le_sides i
    have hsides : D.sides i = 2 := by
      by_contra h
      let l : ∀ n, n < 3 → Fin (D.sides i) := fun n hn => ⟨n, by omega⟩
      have hne' : l 0 (by omega) ≠ l 1 (by omega) := by simp [l]
      have := hmem true (l 2 (by omega))
        ⟨D.edgePoint i _, by rw [hall]; trivial, edgePoint_mem_edgeArc i _⟩
      rw [hpair _ _ hne' ⟨D.edgePoint i _, by rw [hall]; trivial, edgePoint_mem_edgeArc i _⟩
        ⟨D.edgePoint i _, by rw [hall]; trivial, edgePoint_mem_edgeArc i _⟩ true] at this
      rcases this with e | e <;> simpa [l] using hD.edgeFace_injective i true e
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, Or.inl (Or.inl ?_), hpair _ _ (by simp)
      ⟨D.edgePoint i _, by rw [hall]; trivial, edgePoint_mem_edgeArc i _⟩
      ⟨D.edgePoint i _, by rw [hall]; trivial, edgePoint_mem_edgeArc i _⟩⟩
    show (1 : ℕ) = (0 + 1) % D.sides i
    rw [hsides]

/-- The faces of the strip of a parabolic point of the piece are those of its region, when no
parabolic point is in the frontier. -/
theorem IsNormalFibred.stripFaces_subset_regionFaces (hC : D.IsNormalFibred C)
    (hW : W = connectedComponentIn C x₁) (hpar : Disjoint (parabolic P) (frontier C)) {u : X}
    (hu : u ∈ W ∩ D.cut) (hu' : u ∈ parabolic P) :
    D.stripFaces u ⊆ D.regionFaces W u := by
  have huC : u ∈ C := (hW ▸ connectedComponentIn_subset C x₁) hu.1
  set S := connectedComponentIn (parabolic P ∩ D.cut) u
  have hSu : u ∈ S := mem_connectedComponentIn ⟨hu', hu.2⟩
  have hSC : S ⊆ C := by
    refine (?_ : S ⊆ interior C).trans interior_subset
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
      hC.isFibred.1.isOpen_compl (disjoint_compl_right.mono_left interior_subset) ?_ ?_
    · intro v hv
      have hnf := Set.disjoint_left.1 hpar (connectedComponentIn_subset _ _ hv).1
      by_cases hvC : v ∈ C
      · exact Or.inl (by_contra fun h => hnf ⟨subset_closure hvC, h⟩)
      · exact Or.inr hvC
    · exact ⟨u, hSu, by_contra fun h =>
        Set.disjoint_left.1 hpar hu' ⟨subset_closure huC, h⟩⟩
  have hSW : S ⊆ W ∩ D.cut := fun v hv => ⟨by
    have h := isPreconnected_connectedComponentIn.subset_connectedComponentIn hSu hSC hv
    rw [hW] at hu ⊢
    rwa [← connectedComponentIn_eq hu.1] at h, (connectedComponentIn_subset _ _ hv).2⟩
  rintro F ⟨v, ⟨hv, hvP⟩, rfl⟩
  exact ⟨v, ⟨hvP, isPreconnected_connectedComponentIn.subset_connectedComponentIn hSu hSW hv⟩, rfl⟩

/-- The middle of a slab lies in the middle discs. -/
theorem slab_zero_mem_middle (i : Fin m) (z : closedBall (0 : ℂ) 1) :
    D.slab i (z, 0) ∈ D.middle :=
  mem_iUnion.2 ⟨i, mem_image_of_mem _ (show ((z, 0) : closedBall (0 : ℂ) 1 × ℝ).2 = 0 from rfl)⟩

variable [T2Space X] {S : X → X → FreeGroup (Fin m) → Prop}

/-- **A path of a normal bundle piece between parabolic points has the ends and the word of a chain
of parabolic paths and joins of strips.** -/
theorem IsNormalFibred.generated_of_path (hC : D.IsNormalFibred C) (hD : D.IsPrime)
    (hS : D.HasPairedStrips S)
    (hfacial : ∀ (c d : D.Chord) (b e : Bool), IsFacial d → Partner c b d e →
      (∃ d₀ e₀, Partner c (!b) d₀ e₀) → IsFacial c)
    (hW : W = connectedComponentIn C x₁)
    (hle : ∀ p ∈ W ∩ D.cut, (D.regionFaces W p).encard ≤ 2)
    (hpar : Disjoint (parabolic P) (frontier C)) {a a' : X} (γ : Path a a') (hγ : ∀ t, γ t ∈ W)
    (ha : a ∈ parabolic P) (ha' : a' ∈ parabolic P) (ham : a ∉ D.middle) (ha'm : a' ∉ D.middle) :
    D.Generated S a a' (D.word γ) := by
  classical
  -- at the ends the strip has the faces of the region
  have hends : ∀ u ∈ parabolic P, u ∈ W → u ∉ D.middle → D.push u 1 ∈ parabolic P ∩ D.cut ∧
      D.stripFaces (D.push u 1) = D.regionFaces W (D.push u 1) := by
    intro u hu huW hum
    have hp := hC.push_mem_component hW huW hum
    have hu' : D.push u 1 ∈ parabolic P ∩ D.cut := ⟨push_mem_parabolic hu 1, hp.2⟩
    obtain ⟨c, b, -, hc⟩ := hS.exists_flank _ hu'
    have hne : D.edgeFace c.disc b c.fst ≠ D.edgeFace c.disc b c.snd :=
      fun e => c.ne (hD.edgeFace_injective _ _ e)
    have hsub := hC.stripFaces_subset_regionFaces hW hpar hp hu'.1
    refine ⟨hu', (?_ : _ = _)⟩
    rw [hS.stripFaces_eq_pair hu' hne hc] at hsub ⊢
    exact (Set.toFinite _).eq_of_subset_of_encard_le hsub
      ((hle _ hp).trans (encard_pair hne).ge)
  let Off : I → Prop := fun t => ∃ v ∈ parabolic P ∩ D.cut,
    D.push (γ t) 1 ∈ connectedComponentIn D.cut v ∧
    D.stripFaces v = D.regionFaces W (D.push (γ t) 1) ∧
    D.Generated S a v (D.crossings.lift γ t).val
  let Mid : I → Fin m → closedBall (0 : ℂ) 1 → Prop := fun t i z =>
    ∃ zc : closedBall (0 : ℂ) 1, (∀ s : ℝ, D.slab i (zc, s) ∈ parabolic P) ∧
      (∀ b, D.stripFaces (D.side i b zc) = D.regionFaces W (D.side i b z)) ∧
      D.Generated S a (D.side i false zc)
        ((D.crossings.lift γ t).val * (D.crossings.g (some i) (γ t))⁻¹)
  let Good : I → Prop := fun t =>
    (γ t ∉ D.middle → Off t) ∧ ∀ i z, γ t = D.slab i (z, 0) → Mid t i z
  suffices hloc : IsLocallyConstant Good by
    have h0 : Good 0 := by
      refine ⟨fun _ => ?_, fun i z h => absurd ?_ ham⟩
      swap
      · rw [γ.source] at h
        exact h ▸ slab_zero_mem_middle i z
      obtain ⟨hu, hf⟩ := hends a ha (γ.source ▸ hγ 0) ham
      refine ⟨_, hu, ?_, ?_, ?_⟩
      · rw [γ.source]; exact mem_connectedComponentIn hu.2
      · rw [γ.source]; exact hf
      · rw [D.crossings.lift_zero]
        exact generated_push ha ham
    have h1 : Good 1 := (hloc.apply_eq_of_preconnectedSpace 0 1).mp h0
    obtain ⟨v, hv, hball, hf, hgen⟩ := h1.1 (by rwa [γ.target])
    obtain ⟨hu, hf'⟩ := hends a' ha' (γ.target ▸ hγ 1) ha'm
    rw [γ.target] at hball hf
    have h := (hgen.trans (hS.join v hv _ hu hball (hf.trans hf'.symm))).trans
      (generated_push ha' ha'm).symm
    rw [mul_one, inv_one, mul_one, D.crossings.lift_one] at h
    exact h
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
  by_cases hm : γ t ∈ D.middle
  swap
  · -- off the middle discs
    obtain ⟨ρ, hρ, hJ⟩ := Metric.eventually_nhds_iff.1
      (γ.continuous.continuousAt.eventually (D.isClosed_middle.isOpen_compl.mem_nhds hm))
    filter_upwards [Metric.ball_mem_nhds t hρ] with t' ht'
    have hsub : ∀ u ∈ uIcc t t', γ u ∉ D.middle := fun u hu => hJ (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht'
      rw [Subtype.dist_eq, Real.dist_eq]
      refine lt_of_le_of_lt ?_ ht'
      rcases le_total (t : ℝ) t' with h | h
      · rw [uIcc_of_le (show t ≤ t' from h)] at hu
        have h2 : (t : ℝ) ≤ u ∧ (u : ℝ) ≤ t' := hu
        rw [abs_le]; constructor <;> linarith [le_abs_self ((t' : ℝ) - t), h2.1, h2.2]
      · rw [uIcc_of_ge (show t' ≤ t from h)] at hu
        have h2 : (t' : ℝ) ≤ u ∧ (u : ℝ) ≤ t := hu
        rw [abs_le]; constructor <;> linarith [neg_abs_le ((t' : ℝ) - t), h2.1, h2.2])
    have hlift := lift_val_eq_of_forall_notMem γ hsub
    have hp := isPreconnected_uIcc.image (fun u => D.push (γ u) 1) (D.continuousOn_push.comp
      γ.continuous.continuousOn fun u (hu : u ∈ uIcc t t') => hsub u hu)
    have hsame := hp.subset_connectedComponentIn (mem_image_of_mem _ left_mem_uIcc) (by
      rintro _ ⟨u, hu, rfl⟩
      exact hC.push_mem_component hW (hγ u) (hsub u hu)) (mem_image_of_mem _ right_mem_uIcc)
    have hball := connectedComponentIn_mono (D.push (γ t) 1) (inter_subset_right (s := W)) hsame
    have hoff : Off t' ↔ Off t := by
      simp only [Off, regionFaces_eq hsame, hlift]
      refine exists_congr fun v => and_congr_right fun _ => and_congr_left fun _ => ?_
      constructor <;> intro h
      · rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hball]
        exact mem_connectedComponentIn (D.push_mem hm zero_le_one).2
      · rw [connectedComponentIn_eq h]
        exact hball
    have hno : ∀ u, γ u ∉ D.middle → ∀ i z, γ u = D.slab i (z, 0) → Mid u i z :=
      fun u hu i z h => absurd (h ▸ slab_zero_mem_middle i z) hu
    have htm := hsub t' right_mem_uIcc
    exact propext ⟨fun h => ⟨fun _ => hoff.1 (h.1 htm), hno t hm⟩,
      fun h => ⟨fun _ => hoff.2 (h.1 hm), hno t' htm⟩⟩
  · -- near a crossing
    obtain ⟨i, ⟨z, s⟩, hs, hzt⟩ := mem_iUnion.1 hm
    obtain rfl : s = 0 := hs
    have he := D.isOpenEmbedding_slab i
    have hnhds : D.slab i '' (univ ×ˢ Ioo (-1 : ℝ) 1) ∈ 𝓝 (γ t) := hzt ▸
      he.isOpenMap.image_mem_nhds (prod_mem_nhds univ_mem (Ioo_mem_nhds (by norm_num) one_pos))
    obtain ⟨ρ, hρ, hJ⟩ := Metric.eventually_nhds_iff.1
      ((γ.continuous.continuousAt.eventually hnhds).and
        (eventually_lift_eq γ (a := some i) (s := t)
          (show γ t ∈ range (D.slab i) from ⟨(z, 0), hzt⟩)))
    suffices key : ∀ t' : I, dist t' t < ρ → (Good t' ↔ Mid t i z) by
      filter_upwards [Metric.ball_mem_nhds t hρ] with t' ht'
      exact propext ((key t' ht').trans (key t (by simpa using hρ)).symm)
    intro t' ht'
    obtain ⟨⟨⟨z', h⟩, ⟨-, hh⟩, he'⟩, hlift⟩ := hJ ht'
    have hh' : |h| ≤ 1 := (abs_lt.2 hh).le
    -- the sides of the two sections lie in the same regions
    have hreg : ∀ b, D.side i b z' ∈ connectedComponentIn (W ∩ D.cut) (D.side i b z) := by
      intro b
      let π : X → closedBall (0 : ℂ) 1 := fun y =>
        if hy : ∃ p, D.slab i p = y then hy.choose.1 else z
      have hπ : ∀ p, π (D.slab i p) = p.1 := fun p => by
        have hy : ∃ p', D.slab i p' = D.slab i p := ⟨p, rfl⟩
        simp only [π, dif_pos hy, he.injective hy.choose_spec]
      have hcont : ContinuousOn π (range (D.slab i)) := by
        rintro _ ⟨p, rfl⟩
        refine ContinuousAt.continuousWithinAt ?_
        rw [ContinuousAt, ← he.map_nhds_eq p, tendsto_map'_iff, hπ]
        exact (continuous_fst.tendsto p).congr fun q => (hπ q).symm
      have hmaps : MapsTo γ (Metric.ball t ρ) (range (D.slab i)) := fun u hu => by
        obtain ⟨⟨p, -, hp⟩, -⟩ := hJ hu
        exact ⟨p, hp⟩
      have hball : IsPreconnected (Metric.ball t ρ) := by
        refine Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 ?_
        have : (Subtype.val '' Metric.ball t ρ) = Icc 0 1 ∩ Metric.ball (t : ℝ) ρ := by
          ext r
          constructor
          · rintro ⟨u, hu, rfl⟩
            exact ⟨u.2, hu⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨r, h1⟩, h2, rfl⟩
        rw [this]
        exact ((convex_Icc 0 1).inter (convex_ball _ _)).isPreconnected
      have hp := hball.image (fun u => D.side i b (π (γ u)))
        ((continuous_side i b).comp_continuousOn (hcont.comp γ.continuous.continuousOn hmaps))
      have := hp.subset_connectedComponentIn (F := W ∩ D.cut)
        (mem_image_of_mem _ (Metric.mem_ball_self hρ)) (by
          rintro _ ⟨u, hu, rfl⟩
          obtain ⟨⟨⟨w, r⟩, ⟨-, hr⟩, hw⟩, -⟩ := hJ hu
          have hwW : D.slab i (w, r) ∈ W := hw ▸ hγ u
          refine ⟨?_, (slab_mem_cut_iff _ _).2 (by cases b <;> simp [height])⟩
          simp only [← hw, hπ]
          exact hC.slab_mem_component hW (abs_lt.2 hr).le (by cases b <;> simp [height]) hwW)
        (mem_image_of_mem _ ht')
      simp only [← hzt, ← he', hπ] at this
      exact this
    have hL : (D.crossings.lift γ t').val * (D.crossings.g (some i) (γ t'))⁻¹ =
        (D.crossings.lift γ t).val * (D.crossings.g (some i) (γ t))⁻¹ := by
      rw [hlift, mul_inv_cancel_right]
    by_cases h0 : h = 0
    · subst h0
      have hmid : Mid t' i z' ↔ Mid t i z := by
        simp only [Mid, hL, fun b => regionFaces_eq (hreg b)]
      refine ⟨fun hg => hmid.1 (hg.2 i z' he'.symm), fun hg => ⟨fun hn => ?_, fun i' w hw => ?_⟩⟩
      · exact absurd (he' ▸ slab_zero_mem_middle i z') hn
      · obtain rfl : i' = i := by
          by_contra hne
          exact Set.disjoint_left.1 (D.disjoint_range hne) ⟨_, hw.symm⟩ ⟨_, he'⟩
        cases he.injective (he'.trans hw)
        exact hmid.2 hg
    · have hn : γ t' ∉ D.middle := by
        simp only [middle, mem_iUnion, not_exists]
        rintro j ⟨p, hp, e⟩
        obtain rfl : j = i := by
          by_contra hne
          exact Set.disjoint_left.1 (D.disjoint_range hne) ⟨_, e⟩ ⟨_, he'⟩
        cases he.injective (e.trans he'.symm)
        exact h0 hp
      have hpush : D.push (γ t') 1 = D.side i (decide (0 < h)) z' := by
        rw [← he', push_slab_eq_side i z' h0 hh']
      set b := decide (0 < h) with hb
      have hg : D.crossings.g (some i) (γ t') = if b then FreeGroup.of i else 1 := by
        rw [← he', crossings_g_slab]
        rcases lt_or_gt_of_ne h0 with hl | hl
        · simp [b, hl.not_ge, hl.not_gt]
        · simp [b, hl.le, hl]
      have hgood : Good t' ↔ Off t' := ⟨fun hg => hg.1 hn, fun hg => ⟨fun _ => hg,
        fun j w hw => absurd (hw ▸ slab_zero_mem_middle j w) hn⟩⟩
      rw [hgood]
      have hcut : ∀ b' w, D.side i b' w ∈ D.cut := fun b' w =>
        (slab_mem_cut_iff _ _).2 (by cases b' <;> simp [height])
      constructor
      · rintro ⟨v, hv, hvball, hvf, hgen⟩
        rw [hpush] at hvball hvf
        rw [regionFaces_eq (hreg b)] at hvf
        obtain ⟨j, k, hjk, hor, hfaces⟩ :=
          hC.exists_chord_of_trace hD hW hle (z := z) (hzt ▸ hγ t)
        have hf : IsFacial (⟨i, j, k, hjk⟩ : D.Chord) := by
          rcases hor with hf | hboth
          · exact hf
          rcases hS.isFacial_or_partner hD (c := ⟨i, j, k, hjk⟩) hv (hvf.trans (hfaces b)) with
            hf | ⟨d, e, hd, hp⟩
          · exact hf
          · exact hfacial _ d b e hd hp (hboth (!b))
        obtain ⟨zc, hzc, hzf⟩ := exists_corner hf
        have hzc' : ∀ b', D.side i b' zc ∈ parabolic P ∩ D.cut ∧
            D.stripFaces (D.side i b' zc) = D.regionFaces W (D.side i b' z) := fun b' =>
          ⟨⟨hzc _, hcut b' zc⟩, (hS.stripFaces_eq_pair ⟨hzc _, hcut b' zc⟩
            (fun e => hjk (hD.edgeFace_injective i b' e)) (hzf b')).trans (hfaces b').symm⟩
        refine ⟨zc, hzc, fun b' => (hzc' b').2, ?_⟩
        have hstep := hgen.trans (hS.join v hv _ (hzc' b).1 (by
          rw [connectedComponentIn_eq hvball]
          exact side_mem_connectedComponentIn i b z' zc) (hvf.trans (hzc' b).2.symm))
        rw [mul_one] at hstep
        rw [← hL, hg]
        clear_value b
        cases b
        · simpa using hstep
        · simpa [show FreeGroup.mk [(i, true)] = FreeGroup.of i from rfl] using
            hstep.trans (generated_side (S := S) hzc true).symm
      · rintro ⟨zc, hzc, hzf, hgen⟩
        refine ⟨D.side i b zc, ⟨hzc _, hcut b zc⟩, ?_, ?_, ?_⟩
        · rw [hpush]; exact side_mem_connectedComponentIn i b zc z'
        · rw [hpush, regionFaces_eq (hreg b)]; exact hzf b
        · rw [← hL, hg] at hgen
          clear_value b
          cases b
          · simpa using hgen
          · simpa [show FreeGroup.mk [(i, true)] = FreeGroup.of i from rfl] using
              hgen.trans (generated_side (S := S) hzc true)

end SkeinStructure.Guts.DiscSystem

end
