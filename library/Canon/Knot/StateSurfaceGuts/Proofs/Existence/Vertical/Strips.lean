/-
The strips of a section between two edges of a disc.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Crossing
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Regions
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Cells
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalRim
import Canon.Lemmas.SkeinStructure.Guts.StripSquare

/-!
# Strips

A cell of the section of an interval bundle piece by a disc of a prime system meets two edges
only: its image beside the disc lies in a region of the piece, which meets two faces at most.  So
it is a strip: the unit square, with its ends on the two edges and its sides on chords of the
frontier or on gaps, the further chords in it standing upright.

## Main results

* `SkeinStructure.Guts.Chords.exists_edges`: the two edges of a cell.
* `SkeinStructure.Guts.Chords.exists_strips`: the strips of a piece.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.Chords

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
  {C R W : Set X} (K : Chords D (frontier C ∪ R))

/-- The straightened chords on a disc are segments that do not meet. -/
theorem disjoint_segment {i : Fin m} :
    Pairwise fun k l : {k // K.disc k = i} =>
      Disjoint (segment ℝ (K.endA i k) (K.endB i k)) (segment ℝ (K.endA i l) (K.endB i l)) := by
  intro k l hkl
  refine disjoint_left.2 fun z hk hl => ?_
  obtain ⟨hA, hB, hne⟩ := K.norm_end k
  obtain ⟨hA', hB', hne'⟩ := K.norm_end l
  have hk' := (setOf_chordMap_eq_zero hA hB hne).symm.subset hk
  have hl' := (setOf_chordMap_eq_zero hA' hB' hne').symm.subset hl
  set v := (K.straight i).symm ⟨z, hk'.1⟩ with hv
  have hval : (K.straight i v : ℂ) = z := by rw [hv, Homeomorph.apply_symm_apply]
  exact disjoint_left.1 (K.disjoint_chord (fun e => hkl (Subtype.ext e)) (k.2.trans l.2.symm))
    ((K.mem_chord_iff k v).2 (by rw [hval]; exact hk'.2))
    ((K.mem_chord_iff l v).2 (by rw [hval]; exact hl'.2))

/-- A chord that reaches a cell has both ends on it. -/
theorem ends_mem_cell {i : Fin m} {x : ℂ}
    (hx0 : ∀ k ∈ K.frontierChords i, chordMap (K.endA i k) (K.endB i k) x ≠ 0)
    {l : {k // K.disc k = i}} {v : closedBall (0 : ℂ) 1} (hv : v ∈ range (K.chord l.1))
    (hvx : v ∈ K.cell i x) : K.chord l.1 0 ∈ K.cell i x ∧ K.chord l.1 1 ∈ K.cell i x := by
  obtain ⟨hA, hB, hne⟩ := K.norm_end l
  have hseg : ∀ u : I, K.chord l.1 u ∈ K.cell i x := by
    intro u
    by_cases hl : l ∈ K.frontierChords i
    · have hz : ∀ w ∈ range (K.chord l.1), (K.straight i w : ℂ) ∈
          segment ℝ (K.endA i l) (K.endB i l) := fun w hw =>
        (setOf_chordMap_eq_zero hA hB hne).subset
          ⟨(K.straight i w).2, (K.mem_chord_iff l w).1 hw⟩
      exact mem_chordCell_of_chord (p := fun k : K.frontierChords i => K.endA i k.1)
        (q := fun k : K.frontierChords i => K.endB i k.1) (j := ⟨l, hl⟩) (fun k => hx0 k.1 k.2)
        (fun k => (K.norm_end k.1).1) (fun k => (K.norm_end k.1).2.1)
        (fun k => (K.norm_end k.1).2.2)
        (fun k k' h => K.disjoint_segment fun e => h (Subtype.ext e))
        hvx (hz v hv) (hz _ (mem_range_self u))
    · refine ⟨(K.straight i _).2, fun k => ?_⟩
      have hoff : ∀ w ∈ K.straight i '' range (K.chord l.1),
          chordMap (K.endA i k.1) (K.endB i k.1) w ≠ 0 := by
        rintro _ ⟨w, hw, rfl⟩ h
        exact disjoint_left.1 (K.disjoint_chord
          (fun e => hl (show l ∈ K.frontierChords i by
            rw [show l = k.1 from Subtype.ext e]
            exact k.2))
          (l.2.trans k.1.2.symm)) hw ((K.mem_chord_iff k.1 w).2 h)
      have hpos := chordMap_mul_pos ((isPreconnected_range (K.chord l.1).continuous).image _
        (K.straight i).continuous.continuousOn) hoff (mem_image_of_mem _ hv)
          (mem_image_of_mem _ (mem_range_self u))
      have h1 := hvx.2 k
      rcases (mul_pos_iff.1 hpos) with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact mul_nonneg (nonneg_of_mul_nonneg_left h1 h2) h3.le
      · exact mul_nonneg_of_nonpos_of_nonpos (nonpos_of_mul_nonneg_left h1 h2) h3.le
  exact ⟨hseg 0, hseg 1⟩

/-- An end of a chord lies inside an edge, within its interval of angles. -/
theorem exists_angle_end (hk : ∀ i, D.sides i ≠ 0) {i : Fin m} (l : {k // K.disc k = i})
    {u : I} (hu : u = 0 ∨ u = 1) :
    ∃ (j : Fin (D.sides i)) (θ : ℝ),
      θ ∈ Ioo (π * (2 * (j : ℕ)) / D.sides i) (π * (2 * (j : ℕ) + 1) / D.sides i) ∧
      K.chord l.1 u = DiscSystem.rimPoint θ ∧ K.chord l.1 u ∈ D.edgeArc i j := by
  obtain ⟨l, rfl⟩ := l
  have him := K.im_pos l u hu
  obtain ⟨j, hj⟩ := DiscSystem.exists_mem_edgeArc (D := D) (i := K.disc l)
    ⟨(K.norm_chord l u).2 hu, him.le⟩ (hk _)
  obtain ⟨θ, ⟨h0, h1⟩, hθ⟩ := id hj
  change 0 < _ at him
  rw [← hθ, DiscSystem.im_pow_rimPoint] at him
  have hk' : (D.sides (K.disc l) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hk _)
  refine ⟨j, θ, ⟨lt_of_le_of_ne h0 fun e => ?_, lt_of_le_of_ne h1 fun e => ?_⟩, hθ.symm, hj⟩
  · rw [← e, mul_div_cancel₀ _ hk', show π * (2 * ((j : ℕ) : ℝ)) = (j : ℕ) * (2 * π) by ring,
      show (((j : ℕ) : ℝ) * (2 * π)) = 0 + (j : ℕ) * (2 * π) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_zero] at him
    exact lt_irrefl _ him
  · rw [e, mul_div_cancel₀ _ hk', show π * (2 * ((j : ℕ) : ℝ) + 1) = π + (j : ℕ) * (2 * π) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi] at him
    exact lt_irrefl _ him

/-- The middle angle of an edge is the rim point of the edge. -/
theorem rimPoint_edge_mem {i : Fin m} (j : Fin (D.sides i)) :
    DiscSystem.rimPoint (π * (2 * (j : ℕ) + 1 / 2) / D.sides i) ∈ D.edgeArc i j :=
  ⟨_, ⟨by gcongr; norm_num, by gcongr; norm_num⟩, rfl⟩

variable [T2Space X]

/-- **The two edges of a cell in a bundle piece.** -/
theorem exists_edges (hP : IsClosed P) (hD : D.IsPrime)
    (hW : Manifold3.IsIntervalBundlePiece P W) (hWc : IsCompact W) {i : Fin m}
    {w : closedBall (0 : ℂ) 1}
    (hx0 : ∀ k ∈ K.frontierChords i, chordMap (K.endA i k) (K.endB i k) (K.straight i w) ≠ 0)
    (hwcell : ∀ v ∈ K.cell i (K.straight i w), D.side i true v ∈ W) :
    ∃ j k : Fin (D.sides i), (j : ℕ) < k ∧
      (∀ v ∈ K.cell i (K.straight i w), v ∈ D.edges i → v ∈ D.edgeArc i j ∨ v ∈ D.edgeArc i k) ∧
      (∃ v ∈ K.cell i (K.straight i w), v ∈ D.edgeArc i j) ∧
      ∃ v ∈ K.cell i (K.straight i w), v ∈ D.edgeArc i k := by
  classical
  set Q := K.cell i (K.straight i w) with hQdef
  have hk : ∀ i, D.sides i ≠ 0 := fun i => by have := hD.two_le_sides i; omega
  let E : Set (Fin (D.sides i)) := {j | ∃ v ∈ Q, v ∈ D.edgeArc i j}
  have hwQ : w ∈ Q := mem_chordCell_self (mem_closedBall_zero_iff.1 (K.straight i w).2)
  -- at most two, by the faces beside the disc
  have hpath : IsPathConnected (D.side i true '' Q) := by
    refine IsPathConnected.image ?_ (DiscSystem.continuous_side i true)
    have hQ : Q = (K.straight i).symm '' (Subtype.val ⁻¹' chordCell
        (fun k : K.frontierChords i => K.endA i k.1) (fun k : K.frontierChords i => K.endB i k.1)
        (K.straight i w)) := by
      rw [(K.straight i).image_symm]
      rfl
    rw [hQ]
    refine IsPathConnected.image ?_ (K.straight i).symm.continuous
    rw [IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 (show chordCell _ _ _ ⊆ closedBall (0 : ℂ) 1 from inter_subset_left)]
    exact (convex_chordCell _ _ _).isPathConnected
      ⟨_, mem_chordCell_self (mem_closedBall_zero_iff.1 (K.straight i w).2)⟩
  have hle : E.encard ≤ 2 := by
    refine le_trans ?_ (DiscSystem.IsPrime.ncard_faces_le_two hD hP hW hWc (D.side i true w))
    rw [← (DiscSystem.IsPrime.edgeFace_injective hD i true).encard_image E]
    refine encard_le_encard ?_
    rintro _ ⟨j, ⟨v, hvQ, hvj⟩, rfl⟩
    have hve := DiscSystem.edgeArc_subset_edges i j hvj
    refine ⟨D.side i true v, ⟨((DiscSystem.side_mem true hve)).1, ?_⟩, ?_⟩
    · exact (hpath.joinedIn _ ⟨w, hwQ, rfl⟩ _ ⟨v, hvQ, rfl⟩).mono (by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨hwcell u hu, DiscSystem.side_mem_cut i true u⟩)
    · obtain ⟨j', hj', -, hface⟩ := DiscSystem.exists_face_side_eq_edgeFace hve (hk i)
      rw [hface true, DiscSystem.eq_of_mem_edgeArc hvj hj']
  -- at least two
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a ≠ b ∧ a ∈ E ∧ b ∈ E := by
    by_cases h : ∃ l ∈ K.frontierChords i, ∃ v ∈ Q, v ∈ range (K.chord l.1)
    · obtain ⟨l, -, v, hvQ, hv⟩ := h
      obtain ⟨h0, h1⟩ := K.ends_mem_cell hx0 hv hvQ
      obtain ⟨a, -, -, -, ha⟩ := K.exists_angle_end hk l (u := 0) (Or.inl rfl)
      obtain ⟨b, -, -, -, hb⟩ := K.exists_angle_end hk l (u := 1) (Or.inr rfl)
      refine ⟨a, b, ?_, ⟨_, h0, ha⟩, ⟨_, h1, hb⟩⟩
      rintro rfl
      obtain ⟨l, rfl⟩ := l
      refine K.notMem_component l ((DiscSystem.isPreconnected_edgeArc (D := D) _ a
        ).subset_connectedComponentIn ha (DiscSystem.edgeArc_subset_edges _ _) hb)
    · push Not at h
      have hall : ∀ v, v ∈ Q := fun v => by
        show (K.straight i v : ℂ) ∈ chordCell (fun k : K.frontierChords i => K.endA i k.1)
          (fun k : K.frontierChords i => K.endB i k.1) (K.straight i w : ℂ)
        refine chordCell_eq_of_bordering (p := fun k : K.frontierChords i => K.endA i k.1)
          (q := fun k : K.frontierChords i => K.endB i k.1)
          (mem_closedBall_zero_iff.1 (K.straight i w).2)
          (fun k => hx0 k.1 k.2) (mem_closedBall_zero_iff.1 (K.straight i v).2) ?_
        rintro k ⟨z, hz, hz0⟩
        have he : (K.straight i ((K.straight i).symm ⟨z, hz.1⟩) : ℂ) = z := by
          rw [Homeomorph.apply_symm_apply]
        have hzQ : (K.straight i).symm ⟨z, hz.1⟩ ∈ Q := by
          show (K.straight i ((K.straight i).symm ⟨z, hz.1⟩) : ℂ) ∈
            chordCell (fun k : K.frontierChords i => K.endA i k.1)
              (fun k : K.frontierChords i => K.endB i k.1) (K.straight i w : ℂ)
          rw [he]
          exact hz
        exact absurd ((K.mem_chord_iff k.1 _).2 (by rw [he]; exact hz0)) (h k.1 k.2 _ hzQ)
      have h2 := hD.two_le_sides i
      exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff],
        ⟨_, hall _, DiscSystem.edgePoint_mem_edgeArc i _⟩,
        ⟨_, hall _, DiscSystem.edgePoint_mem_edgeArc i _⟩⟩
  have hpair : E = {a, b} := by
    refine ((toFinite ({a, b} : Set (Fin (D.sides i)))).eq_of_subset_of_encard_le
      (insert_subset ha (singleton_subset_iff.2 hb)) ?_).symm
    rw [encard_pair hab]
    exact hle
  have hmem : ∀ v ∈ Q, v ∈ D.edges i → v ∈ D.edgeArc i a ∨ v ∈ D.edgeArc i b := by
    intro v hvQ hve
    obtain ⟨j, hj⟩ := DiscSystem.exists_mem_edgeArc hve (hk i)
    rcases hpair.subset (show j ∈ E from ⟨v, hvQ, hj⟩) with rfl | rfl
    exacts [Or.inl hj, Or.inr hj]
  rcases (Fin.val_ne_of_ne hab).lt_or_gt with h | h
  · exact ⟨a, b, h, hmem, ha, hb⟩
  · exact ⟨b, a, h, fun v hv hv' => (hmem v hv hv').symm, hb, ha⟩

variable (hR : IsClosed R) (hCR : Disjoint (frontier C) R) (hcl : closure (interior C) = C)
  (hprod : ∀ i z (t : ℝ), |t| ≤ 2 → (D.slab i (z, t) ∈ C ↔ D.slab i (z, 0) ∈ C))
  (hP : IsClosed P) (hD : D.IsPrime) (hW : Manifold3.IsIntervalBundlePiece P W)
  (hWc : IsCompact W)

include hR hCR hprod hP hD hW hWc in
/-- **The strip of a cell** with its slab in a bundle piece: a square with its ends on two edges,
its sides on frontier chords or gaps and the other chords in it upright. -/
theorem exists_strip {i : Fin m} {w : closedBall (0 : ℂ) 1}
    (hw : w ∈ interior (D.middleTrace C i)) (hwn : ‖(K.straight i w : ℂ)‖ < 1)
    (hwcell : ∀ v ∈ K.cell i (K.straight i w), D.side i true v ∈ W) :
    ∃ G : C(I × I, closedBall (0 : ℂ) 1), Function.Injective G ∧
      range G = K.cell i (K.straight i w) ∧
      (∀ p, G p ∈ D.edges i ↔ p.2 = 0 ∨ p.2 = 1) ∧
      (∃ j k : Fin (D.sides i), j ≠ k ∧
        ∀ a, G (a, 0) ∈ D.edgeArc i j ∧ G (a, 1) ∈ D.edgeArc i k) ∧
      (∀ p, ‖(G p : ℂ)‖ = 1 → (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = 0 ∨ p.2 = 1) ∧
      (∀ p, D.slab i (G p, 0) ∈ frontier C → p.1 = 0 ∨ p.1 = 1) ∧
      (∀ e, e = 0 ∨ e = 1 →
        (∃ k : {k // K.disc k = i}, k ∈ K.frontierChords i ∧
          ((∀ u, G (e, u) = K.chord k.1 u) ∨
            ∀ u, G (e, u) = K.chord k.1 (unitInterval.symm u))) ∨
        ∃ j, (∀ u, G (e, u) = D.gapArc i j u) ∨
          ∀ u, G (e, u) = D.gapArc i j (unitInterval.symm u)) ∧
      ∀ k : {k // K.disc k = i}, (range (K.chord k.1) ∩ range G).Nonempty →
        k ∉ K.frontierChords i →
        ∃ a, a ≠ 0 ∧ a ≠ 1 ∧ range (K.chord k.1) = range fun u => G (a, u) := by
  classical
  have hk : ∀ i, D.sides i ≠ 0 := fun i => by have := hD.two_le_sides i; omega
  have hn : (0 : ℝ) < D.sides i := Nat.cast_pos.2 (Nat.pos_of_ne_zero (hk i))
  have hπ := Real.pi_pos
  have hx0 : ∀ k ∈ K.frontierChords i,
      chordMap (K.endA i k) (K.endB i k) (K.straight i w) ≠ 0 := fun k hk h =>
    ((K.slab_mem_frontier_iff hR hCR (by norm_num : |(0 : ℝ)| ≤ 2)).2 ⟨k, hk, h⟩).2
      (slab_mem_interior hprod hw (by norm_num))
  obtain ⟨j, k, hjk, hedge, hj, hk'⟩ := K.exists_edges hP hD hW hWc hx0 hwcell
  have hjk' : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hjk
  have hkn : ((k : ℕ) : ℝ) + 1 ≤ D.sides i := by exact_mod_cast k.isLt
  obtain ⟨A0, hA0⟩ : ∃ a, a = π * (2 * (j : ℕ)) / D.sides i := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ a, a = π * (2 * (j : ℕ) + 1) / D.sides i := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ a, a = π * (2 * (k : ℕ)) / D.sides i := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ a, a = π * (2 * (k : ℕ) + 1) / D.sides i := ⟨_, rfl⟩
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have o0 : A0 < A1 := by rw [hA0, hA1]; gcongr; linarith
  have o1 : A1 < B0 := by rw [hA1, hB0]; gcongr; linarith
  have o2 : B0 < B1 := by rw [hB0, hB1]; gcongr; linarith
  have o3 : B1 < A0 + 2 * π := by
    rw [hB1, hA0, div_add' _ _ _ hn.ne']
    gcongr
    nlinarith
  obtain ⟨G, hGi, hGr, hGedge, hGoff, hGin, hGchord, hG0, hG1⟩ :=
    exists_strip_square (p := K.endA i) (q := K.endB i) (fun l => (K.norm_end l).1)
      (fun l => (K.norm_end l).2.1) (fun l => (K.norm_end l).2.2) K.disjoint_segment
      (K.frontierChords i) hwn hx0 o0 o1 o2 o3 (by
        rintro l ⟨z, hz, hz0, -⟩
        have he : (K.straight i ((K.straight i).symm ⟨z, hz.1⟩) : ℂ) = z := by
          rw [Homeomorph.apply_symm_apply]
        have hzQ : (K.straight i).symm ⟨z, hz.1⟩ ∈ K.cell i (K.straight i w) := by
          show (K.straight i ((K.straight i).symm ⟨z, hz.1⟩) : ℂ) ∈ chordCell _ _ _
          rw [he]
          exact hz
        obtain ⟨h0, h1⟩ := K.ends_mem_cell hx0 ((K.mem_chord_iff l _).2 (by rw [he]; exact hz0))
          hzQ
        have hone : ∀ u, u = 0 ∨ u = 1 → K.chord l.1 u ∈ K.cell i (K.straight i w) → ∃ c,
            (c ∈ Ioo A0 A1 ∧ K.chord l.1 u ∈ D.edgeArc i j ∨
              c ∈ Ioo B0 B1 ∧ K.chord l.1 u ∈ D.edgeArc i k) ∧
            K.chord l.1 u = DiscSystem.rimPoint c := by
          intro u hu hQ
          obtain ⟨j', c, hc, hcu, hmem⟩ := K.exists_angle_end hk l hu
          refine ⟨c, ?_, hcu⟩
          rcases hedge _ hQ (DiscSystem.edgeArc_subset_edges _ _ hmem) with h | h <;>
            obtain rfl := DiscSystem.eq_of_mem_edgeArc hmem h
          · exact Or.inl ⟨hA0 ▸ hA1 ▸ hc, h⟩
          · exact Or.inr ⟨hB0 ▸ hB1 ▸ hc, h⟩
        obtain ⟨a, ha, hau⟩ := hone 0 (Or.inl rfl) h0
        obtain ⟨b, hb, hbu⟩ := hone 1 (Or.inr rfl) h1
        have hsame : ∀ j', K.chord l.1 0 ∈ D.edgeArc i j' → K.chord l.1 1 ∉ D.edgeArc i j' := by
          obtain ⟨l, rfl⟩ := l
          intro j' h h'
          exact K.notMem_component l ((DiscSystem.isPreconnected_edgeArc (D := D) _ j'
            ).subset_connectedComponentIn h (DiscSystem.edgeArc_subset_edges _ _) h')
        have hpa : K.endA i l = Circle.exp a := congrArg Subtype.val hau
        have hqb : K.endB i l = Circle.exp b := congrArg Subtype.val hbu
        rcases ha with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rcases hb with ⟨hb, hb'⟩ | ⟨hb, hb'⟩
        · exact absurd hb' (hsame j ha')
        · exact ⟨a, ha, b, hb, Or.inl ⟨hpa, hqb⟩⟩
        · exact ⟨b, hb, a, ha, Or.inr ⟨hqb, hpa⟩⟩
        · exact absurd hb' (hsame k ha'))
  have hball : ∀ p, G p ∈ closedBall (0 : ℂ) 1 := fun p =>
    (hGr.subset (mem_range_self p)).1
  let g : C(I × I, closedBall (0 : ℂ) 1) :=
    ⟨fun p => (K.straight i).symm ⟨G p, hball p⟩,
      (K.straight i).symm.continuous.comp (G.continuous.subtype_mk hball)⟩
  have hval : ∀ p, (K.straight i (g p) : ℂ) = G p := fun p =>
    congrArg Subtype.val ((K.straight i).apply_symm_apply ⟨G p, hball p⟩)
  have hrim : ∀ p, ‖(g p : ℂ)‖ = 1 → G p = g p := fun p h => by
    rw [← hval, K.straight_rim i _ h]
  have hrim' : ∀ p, ‖G p‖ = 1 → (g p : ℂ) = G p := fun p h => by
    have e := K.straight_rim i ⟨G p, hball p⟩ h
    exact congrArg Subtype.val ((K.straight i).symm_apply_eq.2 e.symm)
  have hrimPoint : ∀ {p c}, G p = Circle.exp c → g p = DiscSystem.rimPoint c := fun {p c} h =>
    Subtype.ext ((hrim' p (by rw [h]; exact Circle.norm_coe _)).trans h)
  have hgr : range g = K.cell i (K.straight i w) := by
    ext v
    constructor
    · rintro ⟨p, rfl⟩
      show (K.straight i (g p) : ℂ) ∈ chordCell _ _ _
      rw [hval]
      exact hGr.subset (mem_range_self p)
    · intro hv
      obtain ⟨p, hp⟩ := hGr.symm.subset hv
      exact ⟨p, (K.straight i).injective (Subtype.ext ((hval p).trans hp))⟩
  have hin : ∀ p, g p ∈ K.cell i (K.straight i w) := fun p => hgr.subset (mem_range_self p)
  have hend : ∀ s, g (s, 0) ∈ D.edgeArc i j ∧ g (s, 1) ∈ D.edgeArc i k := fun s => by
    obtain ⟨⟨c, hc, e⟩, c', hc', e'⟩ := hGedge s
    exact ⟨⟨c, hA0 ▸ hA1 ▸ hc, (hrimPoint e).symm⟩, c', hB0 ▸ hB1 ▸ hc', (hrimPoint e').symm⟩
  -- a gap side joins neighbouring edges
  have hgap : ∀ (e : I) (lo hi : ℝ), (∀ u : I, G (e, u) =
      Circle.exp (AffineMap.lineMap lo hi (u : ℝ))) → ∀ l : Fin (D.sides i), l ≠ j → l ≠ k →
      ∀ θ ∈ uIcc lo hi, DiscSystem.rimPoint θ ∉ D.edgeArc i l := by
    intro e lo hi he l hlj hlk θ hθ hmem
    rw [← segment_eq_uIcc, segment_eq_image_lineMap] at hθ
    obtain ⟨u, hu, rfl⟩ := hθ
    have := hrimPoint (he ⟨u, hu⟩)
    rcases hedge _ (hin (e, ⟨u, hu⟩)) (this ▸ DiscSystem.edgeArc_subset_edges _ _ hmem) with h | h
    · exact hlj (DiscSystem.eq_of_mem_edgeArc hmem (this ▸ h))
    · exact hlk (DiscSystem.eq_of_mem_edgeArc hmem (this ▸ h))
  refine ⟨g, fun p q h => hGi (by rw [← hval, h, hval]), hgr, fun p => ⟨fun h => ?_, ?_⟩,
    ⟨j, k, fun h => (lt_irrefl _) (h ▸ hjk), hend⟩, fun p h => ?_, fun p h => ?_, ?_, ?_⟩
  · by_contra! hn
    obtain ⟨θ, hθ, hθe⟩ : ∃ θ, θ ∈ Icc A0 A1 ∪ Icc B0 B1 ∧ DiscSystem.rimPoint θ = g p := by
      rcases hedge _ (hin p) h with ⟨θ, hθ, e⟩ | ⟨θ, hθ, e⟩
      · exact ⟨θ, Or.inl (hA0 ▸ hA1 ▸ hθ), e⟩
      · exact ⟨θ, Or.inr (hB0 ▸ hB1 ▸ hθ), e⟩
    refine hGoff p.1 p.2 hn.1 hn.2 θ hθ ?_
    rw [Prod.mk.eta, hrim p (by rw [← hθe]; exact Circle.norm_coe _), ← hθe]
    rfl
  · obtain ⟨a, u⟩ := p
    rintro (rfl | rfl)
    exacts [DiscSystem.edgeArc_subset_edges _ _ (hend a).1,
      DiscSystem.edgeArc_subset_edges _ _ (hend a).2]
  · by_contra! hn
    exact ((hGin p.1 p.2 hn.1.1 hn.1.2).2 hn.2.1 hn.2.2).ne (by rw [Prod.mk.eta, hrim p h]; exact h)
  · by_contra! hn
    obtain ⟨l, hl, hl0⟩ :=
      (K.slab_mem_frontier_iff hR hCR (by norm_num : |(0 : ℝ)| ≤ 2)).1 h
    rw [hval] at hl0
    exact (hGin p.1 p.2 hn.1 hn.2).1 l hl hl0
  · have hchord : ∀ {e : I} {l : {k // K.disc k = i}} {u u' : I},
        G (e, u) = AffineMap.lineMap (K.endA i l) (K.endB i l) (u' : ℝ) →
        g (e, u) = K.chord l.1 u' := by
      rintro e ⟨l, rfl⟩ u u' h
      exact (K.straight _).injective
        (Subtype.ext ((hval _).trans (h.trans (K.straight_chord l u').symm)))
    rintro e (rfl | rfl)
    · rcases hG0 with ⟨l, hl, h⟩ | ⟨l, hl, h⟩ | h
      · exact Or.inl ⟨l, hl, Or.inl fun u => hchord (h u)⟩
      · refine Or.inl ⟨l, hl, Or.inr fun u => hchord ?_⟩
        rw [h u, unitInterval.coe_symm_eq, AffineMap.lineMap_apply_one_sub]
      · have hj' : (j : ℕ) = 0 := by
          by_contra hne
          have hj1 : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hne
          refine hgap 0 _ _ h ⟨0, j.pos⟩ (fun h' => hne (congrArg Fin.val h'.symm))
            (fun h' => by have := congrArg Fin.val h'; simp only at this; omega)
            (π * (2 * ((0 : ℕ) : ℝ) + 1 / 2) / D.sides i) ?_ (rimPoint_edge_mem _)
          rw [uIcc_of_ge (by linarith), mem_Icc, hA0, hB1]
          constructor
          · rw [sub_le_iff_le_add, div_add' _ _ _ hn.ne']
            gcongr
            push_cast
            nlinarith
          · gcongr
            push_cast
            linarith
        have hk1 : (k : ℕ) + 1 = D.sides i := by
          by_contra hne
          have hk2 : ((k : ℕ) : ℝ) + 2 ≤ D.sides i := by
            exact_mod_cast (show (k : ℕ) + 2 ≤ D.sides i by omega)
          have hpos : D.sides i - 1 < D.sides i := by omega
          refine hgap 0 _ _ h ⟨_, hpos⟩ (fun h' => by
              have := congrArg Fin.val h'; simp only at this; omega)
            (fun h' => by have := congrArg Fin.val h'; simp only at this; omega)
            (π * (2 * ((D.sides i - 1 : ℕ) : ℝ) + 1 / 2) / D.sides i - 2 * π) ?_ ?_
          · rw [uIcc_of_ge (by linarith), mem_Icc, hA0, hB1, hj',
              Nat.cast_sub (by omega : 1 ≤ D.sides i)]
            push_cast
            constructor
            · refine sub_le_sub_right (div_le_div_of_nonneg_right ?_ hn.le) _
              nlinarith
            · rw [sub_le_iff_le_add, div_add' _ _ _ hn.ne']
              gcongr
              nlinarith
          · convert rimPoint_edge_mem (D := D) (⟨_, hpos⟩ : Fin (D.sides i)) using 1
            refine Subtype.ext ?_
            show (Circle.exp _ : ℂ) = Circle.exp _
            exact congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩)
        refine Or.inr ⟨k, Or.inr fun u => ?_⟩
        rw [hrimPoint (h u)]
        refine Subtype.ext ?_
        show (Circle.exp _ : ℂ) = Circle.exp _
        refine congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨-1, ?_⟩)
        rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul, unitInterval.coe_symm_eq,
          hA0, hB1, hj', show ((k : ℕ) : ℝ) = D.sides i - 1 from
            eq_sub_of_add_eq (by exact_mod_cast hk1)]
        push_cast
        field_simp
        ring
    · rcases hG1 with ⟨l, hl, h⟩ | ⟨l, hl, h⟩ | h
      · exact Or.inl ⟨l, hl, Or.inl fun u => hchord (h u)⟩
      · refine Or.inl ⟨l, hl, Or.inr fun u => hchord ?_⟩
        rw [h u, unitInterval.coe_symm_eq, AffineMap.lineMap_apply_one_sub]
      · have hk1 : (k : ℕ) = j + 1 := by
          by_contra hne
          have hk2 : ((j : ℕ) : ℝ) + 2 ≤ (k : ℕ) := by
            exact_mod_cast (show (j : ℕ) + 2 ≤ k by omega)
          have hlt : (j : ℕ) + 1 < D.sides i := by have := k.isLt; omega
          refine hgap 1 _ _ h ⟨_, hlt⟩ (fun h' => by
              have := congrArg Fin.val h'; simp only at this; omega)
            (fun h' => by have := congrArg Fin.val h'; simp only at this; omega)
            (π * (2 * (((j : ℕ) + 1 : ℕ) : ℝ) + 1 / 2) / D.sides i) ?_ (rimPoint_edge_mem _)
          rw [uIcc_of_le o1.le, mem_Icc, hA1, hB0]
          push_cast
          constructor <;> refine div_le_div_of_nonneg_right ?_ hn.le <;> nlinarith
        refine Or.inr ⟨j, Or.inl fun u => ?_⟩
        rw [hrimPoint (h u)]
        refine Subtype.ext ?_
        show (Circle.exp _ : ℂ) = Circle.exp _
        refine congrArg Subtype.val (congrArg Circle.exp ?_)
        rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul, hA1, hB0,
          show ((k : ℕ) : ℝ) = (j : ℕ) + 1 by exact_mod_cast hk1]
        field_simp
        ring
  · rintro l ⟨_, ⟨u, rfl⟩, p, hp⟩ hl
    obtain ⟨hA, hB, hne⟩ := K.norm_end l
    have hmem : ∀ v, v ∈ range (K.chord l.1) ↔
        (K.straight i v : ℂ) ∈ segment ℝ (K.endA i l) (K.endB i l) := fun v => by
      rw [K.mem_chord_iff, ← setOf_chordMap_eq_zero hA hB hne]
      exact ⟨fun h => ⟨(K.straight i v).2, h⟩, fun h => h.2⟩
    obtain ⟨s, hs, hseg⟩ := hGchord l ⟨p.1, p.2, by
      rw [← hval]; exact (hmem _).1 (hp ▸ mem_range_self u)⟩
    refine ⟨s, fun h => hl (hs.2 (Or.inl h)), fun h => hl (hs.2 (Or.inr h)), ?_⟩
    ext v
    rw [hmem, hseg]
    constructor
    · rintro ⟨u', hu'⟩
      exact ⟨u', (K.straight i).injective (Subtype.ext ((hval _).trans hu'))⟩
    · rintro ⟨u', rfl⟩
      exact ⟨u', (hval _).symm⟩

include hR hCR hcl hprod hP hD hW hWc in
/-- **The strips of a bundle piece** on the discs: finitely many disjoint squares that fill its
sections. -/
theorem exists_strips (hWC : W ⊆ C)
    (hWmax : ∀ L ⊆ C, IsPreconnected L → (L ∩ W).Nonempty → L ⊆ W) :
    ∃ (N : ℕ) (di : Fin N → Fin m) (G : Fin N → C(I × I, closedBall (0 : ℂ) 1)),
      (∀ s, Function.Injective (G s)) ∧
      (Pairwise fun s s' => di s = di s' → Disjoint (range (G s)) (range (G s'))) ∧
      (∀ i v, D.slab i (v, 0) ∈ W ↔ ∃ s, di s = i ∧ v ∈ range (G s)) ∧
      (∀ s p, G s p ∈ D.edges (di s) ↔ p.2 = 0 ∨ p.2 = 1) ∧
      (∀ s, ∃ j k : Fin (D.sides (di s)), j ≠ k ∧
        ∀ a, G s (a, 0) ∈ D.edgeArc (di s) j ∧ G s (a, 1) ∈ D.edgeArc (di s) k) ∧
      (∀ s p, ‖(G s p : ℂ)‖ = 1 → (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = 0 ∨ p.2 = 1) ∧
      (∀ s p, D.slab (di s) (G s p, 0) ∈ frontier C → p.1 = 0 ∨ p.1 = 1) ∧
      (∀ s e, e = 0 ∨ e = 1 →
        (∃ k, K.disc k = di s ∧ D.slab (di s) (K.chord k 0, 0) ∈ frontier C ∧
          ((∀ u, G s (e, u) = K.chord k u) ∨
            ∀ u, G s (e, u) = K.chord k (unitInterval.symm u))) ∨
        ∃ j, (∀ u, G s (e, u) = D.gapArc (di s) j u) ∨
          ∀ u, G s (e, u) = D.gapArc (di s) j (unitInterval.symm u)) ∧
      ∀ s k, K.disc k = di s → (range (K.chord k) ∩ range (G s)).Nonempty →
        D.slab (di s) (K.chord k 0, 0) ∉ frontier C →
        ∃ a, a ≠ 0 ∧ a ≠ 1 ∧ range (K.chord k) = range fun u => G s (a, u) := by
  classical
  let good : ∀ i, Set (closedBall (0 : ℂ) 1) := fun i =>
    {w | w ∈ interior (D.middleTrace C i) ∧ ‖(K.straight i w : ℂ)‖ < 1 ∧ D.slab i (w, 0) ∈ W}
  let cells : ∀ i, Set (Set (closedBall (0 : ℂ) 1)) := fun i =>
    (fun w => K.cell i (K.straight i w)) '' good i
  have hx0 : ∀ {i} {w : closedBall (0 : ℂ) 1}, w ∈ interior (D.middleTrace C i) →
      ∀ k ∈ K.frontierChords i, chordMap (K.endA i k) (K.endB i k) (K.straight i w) ≠ 0 :=
    fun hw k hk h =>
      ((K.slab_mem_frontier_iff hR hCR (by norm_num : |(0 : ℝ)| ≤ 2)).2 ⟨k, hk, h⟩).2
        (slab_mem_interior hprod hw (by norm_num))
  have : ∀ i, Finite (cells i) := fun i => ((K.finite_cells i).subset (by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, hx0 hw.1, rfl⟩)).to_subtype
  -- the slab over a cell
  have hslab : ∀ {i w}, w ∈ interior (D.middleTrace C i) →
      (∃ v ∈ K.cell i (K.straight i w), D.slab i (v, 0) ∈ W) →
      ∀ v ∈ K.cell i (K.straight i w), ∀ t : ℝ, |t| ≤ 1 → D.slab i (v, t) ∈ W := by
    intro i w hw ⟨v₀, hv₀, hv₀W⟩ v hv t ht
    let L := D.slab i '' (K.cell i (K.straight i w) ×ˢ Icc (-1 : ℝ) 1)
    have hQ : IsPreconnected (K.cell i (K.straight i w)) := by
      rw [show K.cell i (K.straight i w) = (K.straight i).symm '' (Subtype.val ⁻¹' chordCell
          (fun k : K.frontierChords i => K.endA i k.1) (fun k : K.frontierChords i => K.endB i k.1)
          (K.straight i w)) by rw [(K.straight i).image_symm]; rfl]
      refine IsPreconnected.image ?_ _ (K.straight i).symm.continuous.continuousOn
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (show chordCell _ _ _ ⊆ closedBall (0 : ℂ) 1 from inter_subset_left)]
      exact (convex_chordCell _ _ _).isPreconnected
    refine hWmax L ?_ ((hQ.prod isPreconnected_Icc).image _
      (D.isOpenEmbedding_slab i).continuous.continuousOn)
      ⟨_, ⟨(v₀, 0), ⟨hv₀, by norm_num⟩, rfl⟩, hv₀W⟩ ⟨(v, t), ⟨hv, abs_le.1 ht⟩, rfl⟩
    rintro _ ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
    exact (hprod i u s ((abs_le.2 hs).trans one_le_two)).2
      (K.cell_subset hR hCR hcl (interior_subset hw) (hx0 hw) hu)
  choose w hw hwQ using fun S : Σ i, ↥(cells i) => S.2.2
  choose G hGi hGr hGe hGj hGn hGf hGs hGc using fun S : Σ i, ↥(cells i) =>
    K.exists_strip hR hCR hprod hP hD hW hWc (hw S).1 (hw S).2.1 fun v hv =>
      hslab (hw S).1 ⟨w S, mem_chordCell_self (mem_closedBall_zero_iff.1
        (K.straight S.1 (w S)).2), (hw S).2.2⟩ v hv 1 (by norm_num)
  have hwQ' : ∀ S : Σ i, ↥(cells i), range (G S) = S.2.1 := fun S => (hGr S).trans (hwQ S)
  let e := (Finite.equivFin (Σ i, ↥(cells i))).symm
  refine ⟨_, fun s => (e s).1, fun s => G (e s), fun s => hGi _, fun s s' hne he => ?_,
    fun i v => ⟨fun hv => ?_, ?_⟩, fun s => hGe _, fun s => hGj _, fun s => hGn _,
    fun s => hGf _, fun s a ha => ?_, fun s k hk hne hF => hGc (e s) ⟨k, hk⟩ hne hF⟩
  · rw [hwQ', hwQ']
    have hne' : e s ≠ e s' := e.injective.ne hne
    change (e s).1 = (e s').1 at he
    generalize e s = S, e s' = S' at hne' he
    obtain ⟨i, Q, w, hw, rfl⟩ := S
    obtain ⟨i', Q', w', hw', rfl⟩ := S'
    obtain rfl : i = i' := he
    refine disjoint_left.2 fun u hu hu' => hne' ?_
    congr 1
    exact Subtype.ext (K.cell_eq_of_mem hR hCR hcl hprod hw.1 hw'.1 hu hu')
  · obtain ⟨w, hw, hwn, hvw⟩ := K.exists_mem_cell hR hCR hcl hprod
      (show v ∈ D.middleTrace C i from hWC hv)
    have hwW := hslab hw ⟨v, hvw, hv⟩ w
      (mem_chordCell_self (mem_closedBall_zero_iff.1 (K.straight i w).2)) 0 (by norm_num)
    let S : Σ i, ↥(cells i) := ⟨i, _, w, ⟨hw, hwn, hwW⟩, rfl⟩
    refine ⟨e.symm S, show (e (e.symm S)).1 = i by rw [e.apply_symm_apply], ?_⟩
    show v ∈ range (G (e (e.symm S)))
    rw [e.apply_symm_apply, hwQ']
    exact hvw
  · rintro ⟨s, hs, hv⟩
    rw [hwQ'] at hv
    change (e s).1 = i at hs
    generalize e s = S at hs hv
    obtain ⟨i', Q, w, hw, rfl⟩ := S
    obtain rfl : i' = i := hs
    exact hslab hw.1 ⟨w, mem_chordCell_self (mem_closedBall_zero_iff.1 (K.straight _ w).2), hw.2.2⟩
      v hv 0 (by norm_num)
  · exact (hGs (e s) a ha).imp_left fun ⟨k, hk, h⟩ => ⟨k.1, k.2, hk, h⟩

end SkeinStructure.Guts.Chords

end
