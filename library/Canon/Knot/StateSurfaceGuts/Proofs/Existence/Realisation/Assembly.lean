/-
The realisation is a normal fibred submanifold that realises the chords.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Annuli
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.CellPoints
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Frontier
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.TubeSegments
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realises

/-!
# The realisation realises

The trace of the realisation on a disc is the section, whose components are the cells, and the
trace of its frontier the chords of the gaps.  In the balls the frontier is made of the middles
of the walls, squares between two different sides.  A chord chooses the polygon that absorbs it
or else the cell of its two edges, and the blocks join the choices of partners.

## Main results

* `SkeinStructure.Guts.DiscSystem.isNormalFibred_realisation`.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
  {M : Mating D} {W : WallFamily M}

/-- In a closed slab the realisation is the section times the slab. -/
theorem slab_mem_realisation_iff (B : Blocks W) {i : Fin m} {z : closedBall (0 : ℂ) 1} {t : ℝ}
    (ht : |t| ≤ 1) : D.slab i (z, t) ∈ D.realisation B.block ↔ z ∈ D.sectionSet 0 i := by
  refine ⟨?_, fun hz => Or.inl (mem_iUnion.2 ⟨i, (z, t), ⟨hz, abs_le.1 ht⟩, rfl⟩)⟩
  rintro (h | h)
  · obtain ⟨j, ⟨y, s⟩, ⟨hy, -⟩, he⟩ := mem_iUnion.1 h
    obtain rfl : j = i := by
      by_contra hji
      exact disjoint_left.1 (D.disjoint_range hji) ⟨_, he⟩ ⟨_, rfl⟩
    obtain rfl : y = z := (Prod.mk.inj ((D.isOpenEmbedding_slab j).injective he)).1
    exact hy
  · obtain ⟨Φ, hΦ, h⟩ := mem_iUnion₂.1 h
    obtain ⟨b, rfl⟩ : ∃ b, t = height b := by
      rcases (abs_le.1 ht).1.eq_or_lt with e | e
      · exact ⟨false, by simp [height, ← e]⟩
      rcases (abs_le.1 ht).2.eq_or_lt with e' | e'
      · exact ⟨true, by simp [height, e']⟩
      exact absurd ⟨e, e'⟩ ((slab_mem_cut_iff i _).1 (B.block_subset hΦ h))
    obtain ⟨w, V, y, hV, -, hy, he⟩ := (B.side_mem_block_iff hΦ i b z).1 h
    obtain ⟨hw, rfl⟩ := side_inj he
    obtain rfl : w.1 = i := congrArg Prod.fst hw
    exact mem_iUnion₂.2 ⟨V, hV, hy⟩

/-- The trace of the realisation on a disc is the section. -/
theorem middleTrace_realisation (B : Blocks W) (i : Fin m) :
    D.middleTrace (D.realisation B.block) i = D.sectionSet 0 i :=
  Set.ext fun _ => slab_mem_realisation_iff B (by simp)

/-- In the balls the frontier is made of the middles of the walls. -/
theorem frontier_realisation_inter_cut (B : Blocks W)
    (hfr : frontier (D.realisation B.block) = (⋃ q : D.gaps, range fun a => W.wall q (a, 0)) ∪
      ⋃ q : D.gaps, D.slab q.1.1.1 '' (range (D.gapPoint q 0) ×ˢ Icc (-1) 1)) :
    frontier (D.realisation B.block) ∩ D.cut =
      ⋃ q : D.gaps, range fun a => W.wall q (a, 0) := by
  refine Subset.antisymm ?_ fun x hx => ⟨hfr ▸ Or.inl hx, ?_⟩
  · rintro x ⟨hx, hc⟩
    rw [hfr] at hx
    rcases hx with h | h
    · exact h
    obtain ⟨⟨⟨⟨i, b⟩, V, s⟩, hq⟩, ⟨z, t⟩, ⟨⟨u, hu⟩, ht⟩, rfl⟩ := mem_iUnion.1 h
    dsimp only at ht hu ⊢
    obtain ⟨c, rfl⟩ : ∃ c, t = height c := by
      rcases ht.1.eq_or_lt with e | e
      · exact ⟨false, by simp [height, ← e]⟩
      rcases ht.2.eq_or_lt with e' | e'
      · exact ⟨true, by simp [height, e']⟩
      exact absurd ⟨e, e'⟩ ((slab_mem_cut_iff i _).1 hc)
    refine mem_iUnion.2 ⟨⟨((i, c), V, s), hq⟩, (0, u), ?_⟩
    rw [← hu]
    show W.wall _ ((0, u), 0) = _
    rw [W.wall_left, W.width_zero]
    rfl
  · obtain ⟨q, a, rfl⟩ := mem_iUnion.1 hx
    exact connectedComponentIn_subset _ _ (W.range_wall_subset q (mem_range_self _))

/-- The edges met by the component of a cell are its edges. -/
theorem meetingEdges_realisation (hX : IsPared P) (hD : D.IsPrime) (B : Blocks W) {i : Fin m}
    {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn i) {z : closedBall (0 : ℂ) 1}
    (hz : (z : ℂ) ∈ D.cellSection i V 0) :
    D.meetingEdges (D.realisation B.block) i z = {j | (⟨i, j⟩ : Σ i, Fin (D.sides i)) ∈ V} := by
  ext j
  rw [meetingEdges, mem_ofPred_eq, middleTrace_realisation,
    connectedComponentIn_sectionSet hX hD (by simp) hV hz]
  refine ⟨?_, fun hj => ⟨D.cellPoint V ⟨i, j⟩ 0 0, ?_,
    cellPoint_mem_edgeArc (x := ⟨i, j⟩) (t := 0) (r := 0) hD hV.1 hj (by simp) (by simp)⟩⟩
  · rintro ⟨y, hy, θ, ⟨h0, h1⟩, rfl⟩
    by_contra hj
    have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
    rw [div_le_iff₀ hk] at h0
    rw [le_div_iff₀ hk] at h1
    refine rimAt_notMem_cellSection (x := ⟨i, j⟩) hD hV.1 hj hV.2 (t := 0) (by simp)
      (u := θ * D.sides i / Real.pi) ⟨?_, ?_⟩ ?_
    · rw [le_div_iff₀ Real.pi_pos]
      linarith
    · rw [div_le_iff₀ Real.pi_pos]
      linarith
    · have he : D.rimAt i (θ * D.sides i / Real.pi) = (rimPoint θ : ℂ) := by
        simp only [rimAt, rimPoint]
        congr 2
        field_simp
      rw [he]
      exact hy
  · simp only [mem_preimage, cellPoint]
    refine rimAt_mem_cellSection hD hV.1 hj rfl (by simp) ?_
    simpa using (cellWidth_bounds (D := D) (t := 0) i j.pos (by simp)).1.le

/-- The gap after a held edge is in the component of the cell. -/
theorem gapArc_subset_component (hX : IsPared P) (hD : D.IsPrime) (B : Blocks W) {i : Fin m}
    {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn i) {z : closedBall (0 : ℂ) 1}
    (hz : (z : ℂ) ∈ D.cellSection i V 0) {j : Fin (D.sides i)} (hj : D.HoldsGap V ⟨i, j⟩) :
    range (D.gapArc i j) ⊆ connectedComponentIn (D.middleTrace (D.realisation B.block) i) z := by
  rw [middleTrace_realisation, connectedComponentIn_sectionSet hX hD (by simp) hV hz]
  rintro _ ⟨u, rfl⟩
  show (D.gapArc i j u : ℂ) ∈ D.cellSection i V 0
  have h : (D.gapArc i j u : ℂ) = D.rimAt i (2 * (j : ℕ) + (1 + (u : ℝ))) := by
    simp [gapArc, rimAt, add_assoc]
  rw [h]
  obtain ⟨p₁, p₂⟩ := cellPos_bounds hD hV.1 hj.1
  obtain ⟨q₁, q₂⟩ := cellPos_bounds hD hV.1 hj.2.1
  obtain ⟨w₁, w₂⟩ := cellWidth_bounds (D := D) (t := 0) i j.pos (by simp)
  have hk : (0 : ℝ) < 1 / D.sides i := div_pos one_pos (Nat.cast_pos.2 j.pos)
  dsimp only [nextSlot] at p₁ p₂ q₁ q₂
  exact rimAt_mem_cellSection_of_holdsGap hD hV.1 hj (by simp)
    (by dsimp only; linarith [u.2.1]) (by dsimp only [nextSlot]; linarith [u.2.2])

/-- A chord of gaps, inside the disc but for its ends on two edges. -/
theorem exists_chord_gapPoint [T2Space X] (hD : D.IsPrime) (q : D.gaps) :
    ∃ c : C(I, closedBall (0 : ℂ) 1), IsEmbedding c ∧ range c = range (D.gapPoint q 0) ∧
      c 0 ∈ D.edges q.1.1.1 ∧ c 1 ∈ D.edges q.1.1.1 ∧
      c 1 ∉ connectedComponentIn (D.edges q.1.1.1) (c 0) ∧
      ∀ s, ‖(c s : ℂ)‖ = 1 → s = 0 ∨ s = 1 := by
  have hne : D.rimAt q.1.1.1 (D.gapStart q.1.2.1 0 q.1.2.2) ≠
      D.rimAt q.1.1.1 (D.gapStop q.1.2.1 0 q.1.2.2) :=
    rimAt_gapStart_ne hD q.2.1.1 q.2.2.1 (q.2.1.2 _ q.2.2.1) (by simp)
  have hc : Continuous (D.gapPoint q 0) := by
    unfold gapPoint
    exact Continuous.subtype_mk (AffineMap.lineMap_continuous.comp continuous_subtype_val) _
  have hinj : Function.Injective (D.gapPoint q 0) := fun u v h =>
    Subtype.ext (AffineMap.lineMap_injective ℝ hne (congrArg Subtype.val h))
  -- two edges of one cell
  have hends : ∀ (i : Fin m) (V : Set (Σ i, Fin (D.sides i))) (x y : Σ i, Fin (D.sides i)),
      V ∈ D.cells → x ∈ V → y ∈ V → x.1 = i → y.1 = i → y ≠ x →
      D.cellPoint V x 0 1 ∈ D.edges i ∧ D.cellPoint V y 0 (-1) ∈ D.edges i ∧
        D.cellPoint V y 0 (-1) ∉ connectedComponentIn (D.edges i) (D.cellPoint V x 0 1) := by
    rintro _ V ⟨i, f⟩ ⟨i', g⟩ hV hx hy rfl he hne
    obtain rfl : i' = i := he
    have ha : D.cellPoint V ⟨i', f⟩ 0 1 ∈ D.edgeArc i' f :=
      cellPoint_mem_edgeArc (x := ⟨i', f⟩) (t := 0) (r := 1) hD hV hx (by simp) (by simp)
    have hb : D.cellPoint V ⟨i', g⟩ 0 (-1) ∈ D.edgeArc i' g :=
      cellPoint_mem_edgeArc (x := ⟨i', g⟩) (t := 0) (r := -1) hD hV hy (by simp) (by simp)
    refine ⟨edgeArc_subset_edges _ _ ha, edgeArc_subset_edges _ _ hb, ?_⟩
    obtain ⟨j, hj, he, -⟩ :=
      exists_face_side_eq_edgeFace (edgeArc_subset_edges _ _ ha) f.pos.ne'
    obtain rfl := eq_of_mem_edgeArc ha hj
    rw [he]
    exact fun h => hne (by rw [eq_of_mem_edgeArc hb h])
  obtain ⟨hy, hye, -⟩ := cellNext_spec hD q.2.1.1 q.1.2.2
  obtain ⟨he0, he1, he01⟩ := hends q.1.1.1 q.1.2.1 _ _ q.2.1.1 q.2.2.1 hy (q.2.1.2 _ q.2.2.1)
    (q.2.1.2 _ hy) hye
  refine ⟨⟨_, hc⟩, (hc.isClosedEmbedding hinj).isEmbedding, rfl, ?_, ?_, ?_, fun s hs => ?_⟩
  · show D.gapPoint q 0 0 ∈ _
    rwa [gapPoint_zero]
  · show D.gapPoint q 0 1 ∈ _
    rwa [gapPoint_one hD]
  · show D.gapPoint q 0 1 ∉ connectedComponentIn _ (D.gapPoint q 0 0)
    rw [gapPoint_zero, gapPoint_one hD]
    exact he01
  · by_contra! hs01
    refine (mem_ball_zero_iff.1 (?_ : _ ∈ ball (0 : ℂ) 1)).ne hs
    simp only [ContinuousMap.coe_mk, gapPoint, AffineMap.lineMap_apply_module]
    exact combo_mem_ball_of_ne (mem_closedBall_zero_iff.2 (norm_rimAt _ _).le)
      (mem_closedBall_zero_iff.2 (norm_rimAt _ _).le) hne
      (sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 hs01.2))
      (unitInterval.pos_iff_ne_zero.2 hs01.1) (sub_add_cancel 1 _)

variable (D) in
/-- The cell of a chord: the polygon that absorbs it, or the cell of its two edges. -/
def IsCellOf (V : Set (Σ i, Fin (D.sides i))) (c : D.Chord) : Prop :=
  V ∈ D.cells ∧ c.ends ⊆ V ∧ (D.Absorbed c ∨ c.ends = V)

/-- A chord of the greatest set has one cell. -/
theorem IsCellOf.unique (hD : D.IsPrime) {V V' : Set (Σ i, Fin (D.sides i))} {c : D.Chord}
    (h : D.IsCellOf V c) (h' : D.IsCellOf V' c) : V = V' := by
  by_cases ha : D.Absorbed c
  · exact eq_of_absorbed hD h.1 h'.1 ha h.2.1 h'.2.1
  · exact (h.2.2.resolve_left ha).symm.trans (h'.2.2.resolve_left ha)

/-- A chord of the greatest set has a cell. -/
theorem exists_isCellOf {c : D.Chord} (hc : c ∈ D.chords) : ∃ V, D.IsCellOf V c := by
  by_cases ha : D.Absorbed c
  · obtain ⟨-, γ, n, hγ, hn⟩ := id ha
    exact ⟨_, Or.inr ⟨γ, n, hγ, rfl⟩, hn, Or.inl ha⟩
  · exact ⟨_, Or.inl ⟨c, hc, ha, rfl⟩, Subset.rfl, Or.inr rfl⟩

/-- Partners have cells in one region. -/
theorem IsCellOf.cellFaces_eq (hD : D.IsPrime) {c d : D.Chord} (hc : c ∈ D.chords)
    (hd : d ∈ D.chords) {b b' : Bool} (hp : Partner c b d b')
    {V V' : Set (Σ i, Fin (D.sides i))} (hV : D.IsCellOf V c) (hV' : D.IsCellOf V' d) :
    D.cellFaces b' V' = D.cellFaces b V := by
  by_cases ha : D.Absorbed c
  swap
  · have hda : ¬ D.Absorbed d := fun h => ha (h.of_partner hD hd hc hp.symm)
    rw [← hV.2.2.resolve_left ha, ← hV'.2.2.resolve_left hda]
    simp only [cellFaces, Chord.ends, image_pair, hp.2.1, hp.2.2]
  obtain ⟨U, hU, b'', hne, he⟩ := exists_cell_next hD hV.1 b
  -- the chord of that cell on the faces of `c` is the only partner
  obtain ⟨⟨i, f⟩, hf, hfe⟩ : D.edgeFace c.disc b c.fst ∈ D.cellFaces b'' U := by
    rw [he]
    exact ⟨_, hV.2.1 (Or.inl rfl), rfl⟩
  obtain ⟨⟨i', g⟩, hg, hge⟩ : D.edgeFace c.disc b c.snd ∈ D.cellFaces b'' U := by
    rw [he]
    exact ⟨_, hV.2.1 (Or.inr rfl), rfl⟩
  obtain rfl : i' = i := fst_eq_of_mem_cells hU hg hf
  have hfg : f ≠ g := by
    rintro rfl
    exact c.ne (hD.edgeFace_injective _ b (hfe.symm.trans hge))
  let e : D.Chord := ⟨i', f, g, hfg⟩
  have heU : e.ends ⊆ U := pair_subset hf hg
  have hpe : Partner c b e b'' := ⟨hne _ (hV.2.1 (Or.inl rfl)) _ hf, hfe.symm, hge.symm⟩
  have hside : (e.disc, b'') = (d.disc, b') := (ha.1 c (.refl c) b)
    ⟨e, mem_chords_of_ends_subset hD hU heU, hpe, rfl⟩ ⟨d, hd, hp, rfl⟩
  obtain ⟨hdisc, rfl⟩ := Prod.mk.inj hside
  obtain rfl := hD.partner_unique hp hpe hdisc
  rw [eq_of_absorbed hD hV'.1 hU (ha.of_partner hD hc hd hp) hV'.2.1 heU, he]

/-- The middle of a wall is a square between its two sides. -/
theorem exists_square_wall (W : WallFamily M) (q : D.gaps) :
    ∃ c : C(I × I, X), IsEmbedding c ∧ range c = (range fun a => W.wall q (a, 0)) ∧
      (∀ s, c (0, s) ∈ range (D.side q.1.1.1 q.1.1.2)) ∧
      (∀ s, c (1, s) ∈ range (D.side (M.mate q).1.1.1 (M.mate q).1.1.2)) ∧
      ∀ p, c p ∈ P ↔ p.2 = 0 ∨ p.2 = 1 := by
  refine ⟨⟨fun a => W.wall q (a, 0),
      (W.isEmbedding_wall q).continuous.comp (Continuous.prodMk_left 0)⟩,
    (W.isEmbedding_wall q).comp (isEmbedding_prodMkLeft 0), rfl, fun s => ?_, fun s => ?_,
    fun p => W.mem_iff q _⟩ <;> simp only [ContinuousMap.coe_mk]
  · rw [W.wall_left]
    exact mem_range_self _
  · rw [W.wall_right]
    exact mem_range_self _

/-- Mated gaps have one wall. -/
theorem range_wall_mate (W : WallFamily M) (q : D.gaps) :
    (range fun a => W.wall (M.mate q) (a, 0)) = range fun a => W.wall q (a, 0) := by
  have key : ∀ q, (range fun a => W.wall (M.mate q) (a, 0)) ⊆ range fun a => W.wall q (a, 0) := by
    rintro q _ ⟨⟨a, u⟩, rfl⟩
    exact ⟨_, (W.wall_mate q a u 0).symm⟩
  refine (key q).antisymm ?_
  conv_lhs => rw [← M.mate_mate q]
  exact key (M.mate q)

variable [T2Space X]

/-- The parts of the frontier in the balls are squares between two different sides. -/
theorem exists_square_frontier (B : Blocks W)
    (hfr : frontier (D.realisation B.block) = (⋃ q : D.gaps, range fun a => W.wall q (a, 0)) ∪
      ⋃ q : D.gaps, D.slab q.1.1.1 '' (range (D.gapPoint q 0) ×ˢ Icc (-1) 1))
    {x : X} (hx : x ∈ frontier (D.realisation B.block) ∩ D.cut) :
    ∃ (c : C(I × I, X)) (w w' : Fin m × Bool), w ≠ w' ∧ IsEmbedding c ∧
      range c = connectedComponentIn (frontier (D.realisation B.block) ∩ D.cut) x ∧
      (∀ s, c (0, s) ∈ range (D.side w.1 w.2)) ∧ (∀ s, c (1, s) ∈ range (D.side w'.1 w'.2)) ∧
      ∀ p, c p ∈ P ↔ p.2 = 0 ∨ p.2 = 1 := by
  rw [frontier_realisation_inter_cut B hfr] at hx ⊢
  obtain ⟨q, hq⟩ := mem_iUnion.1 hx
  obtain ⟨c, hc, hcr, h0, h1, hP⟩ := exists_square_wall W q
  refine ⟨c, q.1.1, (M.mate q).1.1, (M.mate_side_ne q).symm, hc, ?_, h0, h1, hP⟩
  let K : D.gaps → Set X := fun q => range fun a => W.wall q (a, 0)
  let ι := range K
  have hU : (⋃ q, K q) = ⋃ S : ι, (S : Set X) := by rw [← sUnion_range, sUnion_eq_iUnion]
  rw [hcr, hU]
  have : Finite ι := (finite_range K).to_subtype
  refine (connectedComponentIn_iUnion_eq_of_pairwise_disjoint (K := fun S : ι => (S : Set X))
    (i := ⟨K q, mem_range_self q⟩) ?_ ?_ ?_ hq).symm
  · rintro ⟨_, q', rfl⟩
    exact isConnected_range
      ((W.isEmbedding_wall q').continuous.comp (Continuous.prodMk_left 0))
  · rintro ⟨_, q', rfl⟩
    exact (isCompact_range
      ((W.isEmbedding_wall q').continuous.comp (Continuous.prodMk_left 0))).isClosed
  · rintro ⟨_, q₁, rfl⟩ ⟨_, q₂, rfl⟩ hne
    refine (W.disjoint_wall q₁ q₂ (fun h => hne (by rw [h])) fun h => hne ?_).mono
      (range_subset_iff.2 fun a => mem_range_self _) (range_subset_iff.2 fun a => mem_range_self _)
    subst h
    exact Subtype.ext (range_wall_mate W q₁).symm

/-- The trace of the frontier on a disc is made of disjoint chords between different edges. -/
theorem chords_frontier (hX : IsPared P) (hD : D.IsPrime) (B : Blocks W)
    (hfr : frontier (D.realisation B.block) = (⋃ q : D.gaps, range fun a => W.wall q (a, 0)) ∪
      ⋃ q : D.gaps, D.slab q.1.1.1 '' (range (D.gapPoint q 0) ×ˢ Icc (-1) 1)) (i : Fin m) :
    (connectedComponentIn (D.middleTrace (frontier (D.realisation B.block)) i) ''
      D.middleTrace (frontier (D.realisation B.block)) i).Finite ∧
    ∀ z ∈ D.middleTrace (frontier (D.realisation B.block)) i, ∃ q : C(I, closedBall (0 : ℂ) 1),
      IsEmbedding q ∧
      range q = connectedComponentIn (D.middleTrace (frontier (D.realisation B.block)) i) z ∧
      q 0 ∈ D.edges i ∧ q 1 ∈ D.edges i ∧ q 1 ∉ connectedComponentIn (D.edges i) (q 0) ∧
      ∀ s, ‖(q s : ℂ)‖ = 1 → s = 0 ∨ s = 1 := by
  let ι := {p : Set (Σ i, Fin (D.sides i)) × Σ i, Fin (D.sides i) // ((i, true), p) ∈ D.gaps}
  let K : ι → Set (closedBall (0 : ℂ) 1) := fun p => range (D.gapPoint ⟨((i, true), p.1), p.2⟩ 0)
  have hU : D.middleTrace (frontier (D.realisation B.block)) i = ⋃ p, K p := by
    ext z
    rw [middleTrace, mem_ofPred_eq,
      slab_mem_frontier_realisation_iff B hfr (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by simp), mem_iUnion]
    constructor
    · rintro ⟨⟨⟨⟨j, b⟩, p⟩, hq⟩, rfl, hz⟩
      exact ⟨⟨p, hq⟩, hz⟩
    · rintro ⟨p, hz⟩
      exact ⟨_, rfl, hz⟩
  have hcomp : ∀ p : ι, ∀ z ∈ K p,
      connectedComponentIn (D.middleTrace (frontier (D.realisation B.block)) i) z = K p := by
    intro p z hz
    rw [hU]
    refine connectedComponentIn_iUnion_eq_of_pairwise_disjoint (fun p' => ?_) (fun p' => ?_) ?_ hz
    · obtain ⟨c, -, hc, -⟩ := exists_chord_gapPoint hD ⟨((i, true), p'.1), p'.2⟩
      simp only [K, ← hc]
      exact isConnected_range c.continuous
    · obtain ⟨c, -, hc, -⟩ := exists_chord_gapPoint hD ⟨((i, true), p'.1), p'.2⟩
      simp only [K, ← hc]
      exact (isCompact_range c.continuous).isClosed
    · intro p₁ p₂ hne
      refine disjoint_left.2 ?_
      rintro _ ⟨u, rfl⟩ ⟨u', hu'⟩
      refine disjoint_gapPoint hX hD (q := ⟨((i, true), p₁.1), p₁.2⟩)
        (q' := ⟨((i, true), p₂.1), p₂.2⟩) rfl (by simp : |(0 : ℝ)| ≤ 1) (by simp)
        (fun h => hne (Subtype.ext (Prod.mk.inj h).1.symm)) u u' hu'.symm
  refine ⟨(finite_range K).subset ?_, fun z hz => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz' := hz
    rw [hU] at hz'
    obtain ⟨p, hp⟩ := mem_iUnion.1 hz'
    exact ⟨p, (hcomp p z hp).symm⟩
  · have hz' := hz
    rw [hU] at hz'
    obtain ⟨p, hp⟩ := mem_iUnion.1 hz'
    obtain ⟨c, h1, h2, h3⟩ := exists_chord_gapPoint hD ⟨((i, true), p.1), p.2⟩
    exact ⟨c, h1, h2.trans (hcomp p z hp).symm, h3⟩

omit [T2Space X] in
/-- The sections of one region are joined in its block. -/
theorem side_mem_region_realisation (B : Blocks W) {w w' : Fin m × Bool}
    {V V' : Set (Σ i, Fin (D.sides i))} {z z' : closedBall (0 : ℂ) 1} (hV : V ∈ D.cellsOn w.1)
    (hV' : V' ∈ D.cellsOn w'.1) (hz : (z : ℂ) ∈ D.cellSection w.1 V 0)
    (hz' : (z' : ℂ) ∈ D.cellSection w'.1 V' 0) (he : D.cellFaces w'.2 V' = D.cellFaces w.2 V) :
    D.side w'.1 w'.2 z' ∈ D.region (D.realisation B.block) (D.side w.1 w.2 z) := by
  have hΦ : D.cellFaces w.2 V ∈ D.regions := ⟨w, V, hV, rfl⟩
  exact (B.isPreconnected_block hΦ).subset_connectedComponentIn
    ((B.side_mem_block_iff hΦ _ _ _).2 ⟨w, V, z, hV, rfl, hz, rfl⟩)
    (fun x hx => (⟨Or.inr (mem_iUnion₂.2 ⟨_, hΦ, hx⟩), B.block_subset hΦ hx⟩ :
      x ∈ D.realisation B.block ∩ D.cut))
    ((B.side_mem_block_iff hΦ _ _ _).2 ⟨w', V', z', hV', he, hz', rfl⟩)

omit [T2Space X] in
/-- **The realisation realises the chords.** -/
theorem realises_realisation (hX : IsPared P) (hD : D.IsPrime) (B : Blocks W) :
    Realises D (D.realisation B.block) := by
  classical
  have hpt : ∀ {V : Set (Σ i, Fin (D.sides i))} {x : Σ i, Fin (D.sides i)}, V ∈ D.cells → x ∈ V →
      (D.cellPoint V x 0 0 : ℂ) ∈ D.cellSection x.1 V 0 := fun {V x} hV hx =>
    rimAt_mem_cellSection hD hV hx rfl (by simp)
      (by simpa using (cellWidth_bounds (D := D) (t := 0) x.1 x.2.pos (by simp)).1.le)
  have hVon : ∀ {V : Set (Σ i, Fin (D.sides i))} {x : Σ i, Fin (D.sides i)}, V ∈ D.cells → x ∈ V →
      V ∈ D.cellsOn x.1 := fun hV hx => ⟨hV, fun s hs => fst_eq_of_mem_cells hV hs hx⟩
  choose! cell hcell using fun (c : D.Chord) (hc : c ∈ D.chords) => exists_isCellOf hc
  let a : D.Chord → closedBall (0 : ℂ) 1 := fun c => D.cellPoint (cell c) ⟨c.disc, c.fst⟩ 0 0
  have hmem : ∀ c ∈ D.chords, cell c ∈ D.cellsOn c.disc ∧
      (a c : ℂ) ∈ D.cellSection c.disc (cell c) 0 := fun c hc =>
    ⟨hVon (x := ⟨c.disc, c.fst⟩) (hcell c hc).1 ((hcell c hc).2.1 (Or.inl rfl)),
      hpt (x := ⟨c.disc, c.fst⟩) (hcell c hc).1 ((hcell c hc).2.1 (Or.inl rfl))⟩
  refine ⟨a, fun c hc => ?_, fun c hc => ?_, fun c hc hfac => ?_,
    fun c hc d hd b b' hp => side_mem_region_realisation B (w := (c.disc, b)) (w' := (d.disc, b'))
      (hmem c hc).1 (hmem d hd).1 (hmem c hc).2 (hmem d hd).2
      ((hcell c hc).cellFaces_eq hD hc hd hp (hcell d hd)), fun γ hγ => ?_⟩
  · rw [meetingEdges_realisation hX hD B (hmem c hc).1 (hmem c hc).2]
    exact ⟨(hcell c hc).2.1 (Or.inl rfl), (hcell c hc).2.1 (Or.inr rfl)⟩
  · have hs := swap_mem_chords hc
    have he : cell c.swap = cell c := by
      obtain ⟨h1, h2, h3⟩ := hcell c hc
      refine (hcell _ hs).unique hD ⟨h1, by rwa [c.ends_swap], ?_⟩
      rw [c.ends_swap]
      exact h3.imp_left fun h => h.swap hc
    rw [middleTrace_realisation,
      connectedComponentIn_sectionSet hX hD (by simp) (hmem c hc).1 (hmem c hc).2]
    exact he ▸ (hmem _ hs).2
  · refine gapArc_subset_component hX hD B (hmem c hc).1 (hmem c hc).2 ?_
    have hnext : c.ends = {⟨c.disc, c.fst⟩, D.nextSlot ⟨c.disc, c.fst⟩} := by
      simp only [Chord.ends, nextSlot]
      rw [show c.snd = (⟨((c.fst : ℕ) + 1) % D.sides c.disc, Nat.mod_lt _ c.fst.pos⟩ :
        Fin (D.sides c.disc)) from Fin.ext hfac]
    obtain ⟨h1, h2, h3⟩ := hcell c hc
    rw [hnext] at h2
    refine ⟨h2 (Or.inl rfl), h2 (Or.inr rfl), ?_⟩
    rcases h3 with ha | he
    · refine Or.inr fun e he => ?_
      rcases Chord.eq_or_eq_swap_of_ends (he.trans hnext.symm) with rfl | rfl
      exacts [ha.1, (ha.swap hc).1]
    · exact Or.inl (he ▸ c.ncard_ends)
  · have hne : ∀ n, (D.slots γ n).Nonempty := fun n => nonempty_of_ncard_ne_zero (by
      rw [ncard_slots hD]
      have := hγ.2
      omega)
    choose x hx using hne
    have hon : ∀ n, D.slots γ n ∈ D.cellsOn (γ n).1 := fun n =>
      ⟨Or.inr ⟨γ, n, hγ, rfl⟩, fun s hs => fst_eq_of_mem_slots hs⟩
    let z : ℤ → closedBall (0 : ℂ) 1 := fun n => D.cellPoint (D.slots γ n) (x n) 0 0
    have hz : ∀ n, (z n : ℂ) ∈ D.cellSection (γ n).1 (D.slots γ n) 0 := fun n => by
      have h := hpt (hon n).1 (hx n)
      rwa [fst_eq_of_mem_slots (hx n)] at h
    refine ⟨z, fun n j hj => ?_, fun n => ?_, fun n j hj k hk h hjk hpure => ?_⟩
    · rw [meetingEdges_realisation hX hD B (hon n) (hz n)]
      exact ⟨j, hj, rfl⟩
    · refine side_mem_region_realisation B (w := γ n) (w' := ((γ (n + 1)).1, !(γ (n + 1)).2))
        (hon n) (hon (n + 1)) (hz n) (hz (n + 1)) ?_
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨s, hs, rfl⟩
        obtain ⟨_, ⟨e, he, rfl⟩, rfl⟩ := hs
        exact ⟨⟨_, e n⟩, ⟨_, ⟨e, he, rfl⟩, rfl⟩, he n⟩
      · rintro _ ⟨s, hs, rfl⟩
        obtain ⟨t, ht, hst⟩ := exists_slot_next hs
        exact ⟨t, ht, hst.symm⟩
    · set c : D.Chord := ⟨(γ n).1, j, k, h⟩
      have hsub : c.ends ⊆ D.slots γ n := pair_subset ⟨j, hj, rfl⟩ ⟨k, hk, rfl⟩
      have ha : D.Absorbed c := ⟨hpure, γ, n, hγ, hsub⟩
      rw [middleTrace_realisation, connectedComponentIn_sectionSet hX hD (by simp) (hon n) (hz n),
        ← (hcell c hjk).unique hD ⟨(hon n).1, hsub, Or.inl ha⟩]
      exact (hmem c hjk).2

end SkeinStructure.Guts.DiscSystem

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- **The realisation is a normal fibred submanifold that realises the chords**, and a facial
chord with several partners has its gap in the component of its two edges. -/
theorem isNormalFibred_realisation (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) {M : Mating D} {W : WallFamily M} (B : Blocks W)
    (hpiece : ∀ x ∈ D.realisation B.block,
      Manifold3.IsIntervalBundlePiece P (connectedComponentIn (D.realisation B.block) x) ∨
        Manifold3.IsSeifertPiece P (connectedComponentIn (D.realisation B.block) x)) :
    D.IsNormalFibred (D.realisation B.block) ∧ Realises D (D.realisation B.block) ∧
      ∀ c ∈ D.chords, (∃ b, ¬ (DiscSystem.partners c b).Subsingleton) →
        (c.snd : ℕ) = ((c.fst : ℕ) + 1) % D.sides c.disc → ∀ z,
        D.slab c.disc (z, 0) ∈ D.realisation B.block →
        D.meetingEdges (D.realisation B.block) c.disc z = {c.fst, c.snd} →
        range (D.gapArc c.disc c.fst) ⊆
          connectedComponentIn (D.middleTrace (D.realisation B.block) c.disc) z := by
  have := hX.t2Space
  have hfr := frontier_realisation hX hD B
  refine ⟨⟨⟨isClosed_realisation B, closure_interior_realisation hD B, hpiece,
      exists_annuli_realisation hX hP hD B hfr⟩,
      fun i z t ht => (slab_mem_realisation_iff B ht).trans
        (slab_mem_realisation_iff B (by simp)).symm,
      fun i => (chords_frontier hX hD B hfr i).1, fun i => (chords_frontier hX hD B hfr i).2,
      fun x hx => exists_square_frontier B hfr hx⟩,
    realises_realisation hX hD B, fun c hc _ hfac z hz hme => ?_⟩
  obtain ⟨V, hV, hzV⟩ := mem_iUnion₂.1 ((slab_mem_realisation_iff B (by simp)).1 hz)
  rw [meetingEdges_realisation hX hD B hV hzV] at hme
  refine gapArc_subset_component hX hD B hV hzV ?_
  have he : V = {⟨c.disc, c.fst⟩, ⟨c.disc, c.snd⟩} := by
    ext ⟨i, j⟩
    constructor
    · intro hj
      obtain rfl : i = c.disc := hV.2 _ hj
      rcases (Set.ext_iff.1 hme j).1 hj with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (h | h) <;> rw [h]
      exacts [(Set.ext_iff.1 hme c.fst).2 (Or.inl rfl), (Set.ext_iff.1 hme c.snd).2 (Or.inr rfl)]
  have hs : D.nextSlot ⟨c.disc, c.fst⟩ = ⟨c.disc, c.snd⟩ := by
    simp only [nextSlot]
    rw [show c.snd = (⟨((c.fst : ℕ) + 1) % D.sides c.disc, Nat.mod_lt _ c.fst.pos⟩ :
      Fin (D.sides c.disc)) from Fin.ext hfac]
  exact ⟨he ▸ Or.inl rfl, hs ▸ he ▸ Or.inr rfl, Or.inl (he ▸ c.ncard_ends)⟩

end SkeinStructure.Guts.DiscSystem

end
