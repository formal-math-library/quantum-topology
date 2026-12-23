/-
The cells of a drawn lollipop tree below the cut.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.StateTangles

/-!
# The cells of a drawn lollipop tree

In a drawing of the two trees of an edge each loop goes round its hole from the vertex of its
leaf, and the cells of the root edge and of the two bodies hold every disc, every strip of an edge
that is not a loop and the legs of every loop, and lie in the rectangle below the cut.

## Main results

* `Canon.BHMVPlanar.IsTreeDrawing.arch`
* `Canon.BHMVPlanar.IsTreeDrawing.disc_subset_lowCells`,
  `Canon.BHMVPlanar.IsTreeDrawing.strip_subset_lowCells`,
  `Canon.BHMVPlanar.IsTreeDrawing.legs_subset_lowCells`
* `Canon.BHMVPlanar.IsTreeDrawing.lowCells_subset_lowBox`
-/

noncomputable section

open Set

namespace Canon.BHMVPlanar

variable {g nV nE : ℕ} {ends : Fin nE → Bool → Fin nV} {loop : Fin g → Fin nE}
  {slot : Fin nE → Bool → Fin 3} {X Y : Fin nV → ℝ} {η τ : ℝ}
  {strip : Fin nE → ℝ × ℝ → ℝ × ℝ} {disc : Fin nV → Set (ℝ × ℝ)}

/-- In a drawn tree the loop of each leaf goes from its vertex round the hole over it. -/
theorem arch_of_drawnTree : ∀ {T : EdgeTree nE g} {k : ℕ},
    DrawnTree ends loop X Y η τ strip T k → T.Hangs ends loop slot →
    ∀ n (hn : n < T.leaves.length),
      IsArchStrip X Y η τ strip (loop T.leaves[n]) (ends (loop T.leaves[n]) false) (k + n) ∧
        X (ends (loop T.leaves[n]) false) = 3 * ((k : ℝ) + n + 1)
  | .leaf h i, k, hd, hT, n, hn => by
    obtain rfl : n = 0 := by simpa [EdgeTree.leaves] using hn
    simp only [EdgeTree.leaves, List.getElem_cons_zero, add_zero, Nat.cast_zero, ← hT.2]
    exact ⟨hd.2, hd.1⟩
  | .node h l r, k, ⟨_, _, _, hdl, hdr⟩, ⟨_, hl, hr, _⟩, n, hn => by
    rcases lt_or_ge n l.leaves.length with hln | hln
    · simp only [EdgeTree.leaves, List.getElem_append_left hln]
      exact arch_of_drawnTree hdl hl n hln
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hln
      simp only [EdgeTree.leaves, List.length_append, Nat.add_lt_add_iff_left] at hn
      simp only [EdgeTree.leaves, List.getElem_append_right hln, Nat.add_sub_cancel_left]
      obtain ⟨h1, h2⟩ := arch_of_drawnTree hdr hr u hn
      rw [← add_assoc]
      push_cast at h2 ⊢
      exact ⟨h1, by rw [h2]; ring⟩

/-- The discs beyond the root edge of a hanging tree are cells of its body. -/
theorem disc_subset_bodyCells (hI : LollipopIncidence ends loop slot) :
    ∀ {T : EdgeTree nE g}, T.Hangs ends loop slot → ∀ {x : Fin nV},
      EdgeTree.Side ends loop T.label x → disc x ⊆ bodyCells ends loop τ strip disc T
  | .leaf h i, hT, x, hx => by
    rw [hI.side_leaf hT hx]
    exact subset_union_left
  | .node h l r, hT, x, hx => by
    rcases hI.side_node hT hx with rfl | hl | hr
    · exact subset_union_left
    · exact (disc_subset_bodyCells hI hT.2.1 hl).trans
        (subset_union_right.trans (subset_union_left.trans subset_union_right))
    · exact (disc_subset_bodyCells hI hT.2.2.1 hr).trans
        (subset_union_right.trans (subset_union_right.trans subset_union_right))

/-- The strips of the edges of a tree but that at the root are cells of its body. -/
theorem strip_subset_bodyCells : ∀ {T : EdgeTree nE g}, ∀ e ∈ T.edges,
    e ≠ T.label.1 → strip e '' stripSquare ⊆ bodyCells ends loop τ strip disc T
  | .leaf h i, e, he, hne => absurd (List.mem_singleton.1 he) hne
  | .node h l r, e, he, hne => by
    simp only [EdgeTree.edges, List.mem_cons, List.mem_append] at he
    intro q hq
    rcases he with rfl | he | he
    · exact absurd rfl hne
    · by_cases hel : e = l.label.1
      · subst hel
        exact .inr (.inl (.inl hq))
      · exact .inr (.inl (.inr (strip_subset_bodyCells e he hel hq)))
    · by_cases her : e = r.label.1
      · subst her
        exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (strip_subset_bodyCells e he her hq)))

/-- The legs of the loops at the leaves are cells of the body. -/
theorem legs_subset_bodyCells : ∀ {T : EdgeTree nE g}, ∀ i ∈ T.leaves,
    leftLegCell τ strip (loop i) ∪ rightLegCell τ strip (loop i) ⊆
      bodyCells ends loop τ strip disc T
  | .leaf h i, j, hj => by
    rw [List.mem_singleton.1 hj]
    exact subset_union_right
  | .node h l r, j, hj => by
    intro q hq
    rcases List.mem_append.1 hj with hj | hj
    · exact .inr (.inl (.inr (legs_subset_bodyCells j hj hq)))
    · exact .inr (.inr (.inr (legs_subset_bodyCells j hj hq)))

namespace IsTreeDrawing

variable {L R : EdgeTree nE g} (h : IsTreeDrawing ends loop X Y η τ strip disc L R)

include h in
/-- The loop over each hole goes round it from the vertex of its leaf. -/
theorem arch (hL : L.Hangs ends loop slot) (hR : R.Hangs ends loop slot) {π : Fin g → Fin g}
    (hπ : L.leaves ++ R.leaves = List.ofFn π) (t : Fin g) :
    IsArchStrip X Y η τ strip (loop (π t)) (ends (loop (π t)) false) t ∧
      X (ends (loop (π t)) false) = petalCentre t := by
  have hlen : L.leaves.length + R.leaves.length = g := by simpa using congrArg List.length hπ
  have ht : π t = (L.leaves ++ R.leaves)[(t : ℕ)]'(by simp [hlen]) := by simp [hπ]
  rw [ht, petalCentre]
  rcases lt_or_ge (t : ℕ) L.leaves.length with hlt | hlt
  · simp only [List.getElem_append_left hlt]
    simpa using arch_of_drawnTree h.left hL t hlt
  · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hlt
    simp only [hu, List.getElem_append_right (Nat.le_add_right _ u), Nat.add_sub_cancel_left,
      Nat.cast_add]
    exact arch_of_drawnTree h.right hR u (by omega)

/-- Every disc is in the cells below the cut. -/
theorem disc_subset_lowCells (hI : LollipopIncidence ends loop slot)
    (hL : L.Hangs ends loop slot) (hR : R.Hangs ends loop slot)
    (hLR : R.label = (L.label.1, !L.label.2)) (v : Fin nV) :
    disc v ⊆ strip L.label.1 '' stripSquare ∪
      (bodyCells ends loop τ strip disc L ∪ bodyCells ends loop τ strip disc R) := by
  rcases hI.side_or hL.label_notMem L.label.2 v with hv | hv
  · exact (disc_subset_bodyCells hI hL hv).trans (subset_union_left.trans subset_union_right)
  · exact (disc_subset_bodyCells hI hR (hLR ▸ hv)).trans
      (subset_union_right.trans subset_union_right)

/-- Every strip of an edge that is not a loop is in the cells below the cut. -/
theorem strip_subset_lowCells (hI : LollipopIncidence ends loop slot)
    (hL : L.Hangs ends loop slot) (hR : R.Hangs ends loop slot)
    (hLR : R.label = (L.label.1, !L.label.2)) {e : Fin nE} (he : e ∉ range loop) :
    strip e '' stripSquare ⊆ strip L.label.1 '' stripSquare ∪
      (bodyCells ends loop τ strip disc L ∪ bodyCells ends loop τ strip disc R) := by
  by_cases hroot : e = L.label.1
  · subst hroot
    exact subset_union_left
  rcases hI.mem_edges_or hL hR hLR he with h | h
  · exact (strip_subset_bodyCells e h hroot).trans (subset_union_left.trans subset_union_right)
  · exact (strip_subset_bodyCells e h (by rwa [hLR])).trans
      (subset_union_right.trans subset_union_right)

/-- The legs of every loop are in the cells below the cut. -/
theorem legs_subset_lowCells (hI : LollipopIncidence ends loop slot)
    (hL : L.Hangs ends loop slot) (hR : R.Hangs ends loop slot)
    (hLR : R.label = (L.label.1, !L.label.2)) (i : Fin g) :
    leftLegCell τ strip (loop i) ∪ rightLegCell τ strip (loop i) ⊆ strip L.label.1 '' stripSquare ∪
      (bodyCells ends loop τ strip disc L ∪ bodyCells ends loop τ strip disc R) := by
  rcases List.mem_append.1 (hI.mem_leaves hL hR hLR i) with h | h
  · exact (legs_subset_bodyCells i h).trans (subset_union_left.trans subset_union_right)
  · exact (legs_subset_bodyCells i h).trans (subset_union_right.trans subset_union_right)

include h in
/-- The cells below the cut lie in the rectangle below the cut. -/
theorem lowCells_subset_lowBox (hg : L.leaves.length + R.leaves.length = g) :
    strip L.label.1 '' stripSquare ∪ (bodyCells ends loop τ strip disc L ∪
      bodyCells ends loop τ strip disc R) ⊆ lowBox g := by
  have hdisc : ∀ v, ∀ q ∈ disc v, |q.1 - X v| ≤ 7 / 5 ∧ q.2 ∈ Icc (Y v - η) (Y v + η) :=
    fun v q hq => ⟨(h.disc_mem v q hq).1, (h.disc_mem v q hq).2.1⟩
  obtain ⟨-, hL2⟩ := bodyCells_subset h.height_pos h.part_mem hdisc h.left
  obtain ⟨-, hR2⟩ := bodyCells_subset h.height_pos h.part_mem hdisc h.right
  have hbot : -(19 / 10 : ℝ) ≤ Y (ends L.label.1 L.label.2) - η := by
    obtain ⟨-, h1, h2, -⟩ := h.root_mem (0, 0) ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
    linarith
  have hl : (L.leaves.length : ℝ) + R.leaves.length = g := by exact_mod_cast hg
  have h0 : (0 : ℝ) ≤ R.leaves.length := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ L.leaves.length := Nat.cast_nonneg _
  rintro q (⟨p, hp, rfl⟩ | hq | hq)
  · exact (h.root_mem p hp).1
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hL2 q hq
    push_cast at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, h4⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hR2 q hq
    rw [← h.root_level] at h3
    exact ⟨⟨by linarith, by linarith⟩, by linarith, h4⟩

end IsTreeDrawing

end Canon.BHMVPlanar

end
