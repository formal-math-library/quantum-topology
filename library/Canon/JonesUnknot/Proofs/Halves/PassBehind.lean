/-
A strand that crosses half of the arcs between two discs of a diagram.
-/
import Canon.JonesUnknot.Proofs.Halves.PassAcross

/-!
# A strand between two discs of a diagram

A knot diagram is made up of two discs, and a strand runs along the rim of the first one, always
above the arcs on the rim or always below them.  If it crosses half of the arcs, then it may cross
the other half instead.  For this it is enough that one of the two discs is grown from a crossing;
here it is the second one.

## Main result

* `RefinedNotions.JonesUnknot.draws_passed_iff`
-/

open Canon Diagram RefinedNotions.PassMove

namespace RefinedNotions.JonesUnknot

variable {X B : Disc} {p m : ℕ}

/-- A strand that crosses half of the arcs on the rim of a disc may cross the other half, if the
rest of the diagram is grown from a crossing. -/
theorem Draws.pass_right {K} (hX : X.IsWellFormed) (hB : B.IsGrown m)
    (hl : X.rim.length = 2 * (p + 1)) (hK : Draws K (X.passed true (p + 1)) B) :
    Draws K (((X.rotate (p + 1)).passed true (p + 1)).rotate (p + 2)) B := by
  have hp : p < X.rim.length := by omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, X.rim = (List.range (2 * (p + 1))).map r :=
    ⟨fun i => X.rim.getD i 0, List.ext_getElem (by simp [hl]) fun i h1 h2 => by simp [h1]⟩
  have hBl : p < (B.rotate (B.rim.length - 1)).rim.length := by
    have h1 := hK.length_rim
    rw [Disc.rim_passed hp] at h1
    simp only [List.length_cons, List.length_append, List.length_map, List.length_range] at h1
    rw [Disc.length_rim_rotate]
    omega
  obtain ⟨K', hK', D, hD, φ, ψ, ho, hKD, hh, hmin⟩ :=
    hK.exists_linkDiagram (4 * (X.size + p) + 1)
  obtain ⟨hφ, hc⟩ := (Disc.isPlaced_passed_iff hX hp).1 hh.left
  obtain ⟨χ, hχB, hχ, hc'⟩ : ∃ χ : ℕ → Fin D.numCrossings × Fin 4, (∀ d < 4 * B.size, χ d = ψ d) ∧
      (∀ i, ∀ k < 4, χ (4 * (B.size + i) + k) = φ (4 * (X.size + (p - i)) + (k + 2) % 4)) ∧
      ∀ i ≤ p, (B.rotate (B.rim.length - 1)).IsCrossedAt true
        (PD.ofUnoriented D.toUnorientedDiagram hD) χ i := hh.exists_isCrossedAt hX hp
  have ho' : D.isOutgoing (χ (4 * B.size + 3)) = true :=
    (congrArg D.isOutgoing (hχ 0 3 (by norm_num))).trans ho
  obtain ⟨rest, h⟩ := exists_isRun_of_isCrossedAt hc' ho' (numCircles_gaussDiagram_eq_one hKD)
  obtain ⟨hn, hs⟩ := isSwept_of_isCrossedAt hc' ho' (hB.rotate _) hBl
    ((hh.right.congr hχB).rotate _) h
  have hF0 : (((B.rotate (B.rim.length - 1)).rim.drop (p + 1)).map χ).reverse =
      D.edge (φ (4 * (X.size + p) + 3)) ::
        ((List.range (p + 1)).map (fun j => D.edge (φ (r (p + 1 + j)))) ++
          [D.edge (φ (4 * X.size + 1))]) := by
    have h1 : (B.rotate (B.rim.length - 1)).rim.map χ =
        ((List.range (p + 1)).map fun i => D.edge (φ (4 * (X.size + i) + 2))).reverse ++
          (D.edge (φ (4 * (X.size + p) + 3)) :: ((X.rim.drop (p + 1)).map (fun d => D.edge (φ d)) ++
            [D.edge (φ (4 * X.size + 1))])).reverse :=
      (List.map_congr_left fun d hd => hχB d ((hh.right.rotate _).rim_lt d hd)).trans
        (hh.map_rim_rotate hp)
    rw [List.map_drop, h1, List.drop_left' (by simp), List.reverse_reverse, hr, two_mul,
      List.range_add, List.map_append, List.drop_left' (by simp), List.map_map, List.map_map]
    rfl
  have hslots := fun i (hi : i ≤ p) => slots_of_isCrossedAt hc' ho' hi
  rw [hF0] at hn hs
  have hhead : ((List.range (p + 1)).map fun i =>
      (χ (4 * ((B.rotate (B.rim.length - 1)).size + i))).1).head? = some (χ (4 * B.size)).1 := by
    simp [List.range_succ_eq_map, Disc.rotate]
  have hlast : ((List.range (p + 1)).map fun i =>
      (χ (4 * ((B.rotate (B.rim.length - 1)).size + i))).1).getLast? =
        some (χ (4 * (B.size + p))).1 := by
    simp [List.range_succ, Disc.rotate]
  have hin : φ (4 * (X.size + p) + 3) = upperIn D (χ (4 * B.size)).1 :=
    (hχ 0 1 (by norm_num)).symm.trans (hslots 0 (Nat.zero_le p)).2.1
  have hout : φ (4 * X.size + 1) = upperOut D (χ (4 * (B.size + p))).1 := by
    have := (hχ p 3 (by norm_num)).symm.trans (hslots p le_rfl).1
    rwa [Nat.sub_self] at this
  replace hs := (hs.first h hhead (by rw [D.edge_edge, hin]) hn).last h hlast
    (by rw [D.edge_edge, hout]) (List.nodup_cons.1 hn).2
  replace hn := (List.nodup_append.1 (List.nodup_cons.1 hn).2).1
  set run := (List.range (p + 1)).map fun i =>
    (χ (4 * ((B.rotate (B.rim.length - 1)).size + i))).1 with hrun0
  set F := (List.range (p + 1)).map fun j => D.edge (φ (r (p + 1 + j))) with hF0
  obtain ⟨G, e, hG, hcard⟩ := exists_isOfWord_swept h hn hs.1
  suffices hKA : Draws K' (((X.rotate (p + 1)).passed true (p + 1)).rotate (p + 2)) B by
    rcases hK' with rfl | rfl
    · exact hKA
    · exact K.reverse_reverse ▸ hKA.reverse
  have hcard' : G.numArrows = D.numCrossings := by simpa [run, F] using hcard
  have hG0 : NeZero G.numArrows := ⟨hcard' ▸ (Fin.pos (φ 0).1).ne'⟩
  refine draws_of_isVirtuallyEquivalent hKD hmin (hs.2 G e hG) hcard'.le fun hpl => ?_
  have hχ0 : ∀ i ≤ p, χ (4 * (B.size + (p - i))) = D.opposite (φ (4 * (X.size + i))) :=
    fun i hi => by
      refine (hχ (p - i) 0 (by norm_num)).trans ?_
      rw [Nat.sub_sub_self hi]
      exact (hc i hi).turn 2 (by norm_num)
  have hrun : ∀ c, c ∈ run ↔ ∃ i ≤ p, (φ (4 * (X.size + i))).1 = c := fun c => by
    simp only [run, List.mem_map, List.mem_range]
    refine ⟨fun ⟨i, hi, e⟩ => ⟨p - i, by lia, ?_⟩, fun ⟨i, hi, e⟩ => ⟨p - i, by lia, ?_⟩⟩
    · have := congrArg Prod.fst (hχ0 (p - i) (by omega))
      rw [Nat.sub_sub_self (by lia)] at this
      exact this.symm.trans e
    · exact (congrArg Prod.fst (hχ0 i hi)).trans e
  have hFy : ∀ x, x ∈ F ↔ ∃ j ≤ p, D.edge (φ (r (p + 1 + j))) = x := fun x => by simp [F]
  obtain ⟨hXrun, hBrun⟩ := notMem_run hh hφ hc hrun
  obtain ⟨m1, -, m3, m4⟩ := Disc.mem_rim_passed (b := true) hr
  have hlt : ∀ i < 2 * (p + 1), r i < 4 * X.size := fun i hi => hφ.rim_lt _ (by
    rw [hr]
    exact List.mem_map_of_mem (List.mem_range.2 hi))
  have hE : ∀ d ∈ (X.passed true (p + 1)).rim, (D.edge (φ d)).1 ∉ run := fun d hd => by
    obtain ⟨b, hb, e⟩ : ∃ b < 4 * B.size, D.edge (φ d) = ψ b := hh.exists_edge hd
    exact e ▸ hBrun b hb
  have hFB : ∀ x ∈ F, ∃ b < 4 * B.size, x = ψ b := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := (hFy x).1 hx
    exact hh.exists_edge (m1 j hj)
  have hF : ∀ x ∈ F, x.1 ∉ run := fun x hx => by
    obtain ⟨b, hb, rfl⟩ := hFB x hx
    exact hBrun b hb
  have hFr : ∀ x ∈ F, (D.edge x).1 ∉ run := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := (hFy x).1 hx
    rw [D.edge_edge]
    exact hXrun _ (hlt _ (by omega))
  have hmem : ∀ j ≤ p, D.edge (φ (r (p + 1 + j))) ∈ F := fun j hj => (hFy _).2 ⟨j, hj, rfl⟩
  have hturn : ∀ s : Fin 4, s + 2 + 1 = s + 3 ∧ s + 2 + 2 = s ∧ s + 2 + 3 = s + 1 := by decide
  refine exists_areHalves_of_sweptWord h hG hh hφ hr hc hrun (fun i hi => ?_) hcard' (t := 2)
    (.inr rfl) (y := fun j => D.edge (φ (r (p + 1 + j)))) (fun j hj i hi e => ?_) hFy
    (fun j hj => .inr rfl) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) ?_ ?_
  · have h1 := (hslots (p - i) (by lia)).2.2.2
    rw [show χ (4 * ((B.rotate (B.rim.length - 1)).size + (p - i))) = _ from hχ0 i hi,
      visitOfSlot_opposite] at h1
    exact h1
  · exact hi.ne (List.inj_on_of_nodup_map hn (List.mem_range.2 (by lia))
      (List.mem_range.2 (by lia)) e)
  · rw [← edgeFun_newAt_two h hF hG (hmem j hj) (hXrun _ (hlt _ (by omega)))
      (.inl (D.edge_edge _)) (fun hm => ?_), G.edgeFun_edgeFun]
    obtain ⟨b, hb, e⟩ := hFB _ hm
    exact hh.fst_ne ((hlt _ (by lia)).trans_le (by rw [X.size_passed]; lia)) hb
      (congrArg Prod.fst e)
  · rw [(hturn _).2.1, ← edgeFun_oldAt_of_mem h hF hG (hmem j hj), G.edgeFun_edgeFun]
  · rw [(hturn _).1, (hturn _).2.2]
    refine edgeFun_newAt_one hF hG ?_
    have h1 : [j, j + 1] <:+: List.range (p + 1) :=
        List.infix_iff_getElem?.2 ⟨j, by simp; omega, fun i hi => by
          rw [List.getElem?_range (by simp at hi; lia)]
          have : i = 0 ∨ i = 1 := by simp at hi; lia
          rcases this with rfl | rfl <;> simp [add_comm]⟩
    exact h1.map fun j => D.edge (φ (r (p + 1 + j)))
  · rw [(hturn _).1, hin]
    exact edgeFun_newAt_three h hF hG (by simp [F, List.range_succ_eq_map]) hhead
      (hin ▸ hE _ m3) fun hm => hFr _ hm (by
        rw [D.edge_edge]
        exact (hrun _).2 ⟨p, le_rfl, (congrArg Prod.fst (hin.symm.trans
          ((hc p le_rfl).turn 3 (by norm_num)))).symm⟩)
  · rw [(hturn _).2.2, hout]
    exact edgeFun_newAt_last h hF hG (by simp [F, List.range_succ]) hlast
      (hout ▸ hE _ m4) fun hm => hFr _ hm (by
        rw [D.edge_edge]
        exact (hrun _).2 ⟨0, Nat.zero_le p, (congrArg Prod.fst (hout.symm.trans
          ((hc 0 (Nat.zero_le p)).turn 1 (by norm_num)))).symm⟩)

/-- **A strand that crosses half of the arcs on the rim of a disc** may cross the other half
instead, if the rest of the diagram is grown from a crossing. -/
theorem draws_passed_iff {K} (hX : X.IsWellFormed) (hB : B.IsGrown m) (h0 : 0 < p)
    (hl : X.rim.length = 2 * p) (b : Bool) :
    Draws K (X.passed b p) B ↔ Draws K (((X.rotate p).passed b p).rotate (p + 1)) B := by
  obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by lia⟩
  have key : ∀ {K} {X B : Disc}, X.IsWellFormed → B.IsGrown m → X.rim.length = 2 * (p + 1) →
      (Draws K (X.passed true (p + 1)) B ↔
        Draws K (((X.rotate (p + 1)).passed true (p + 1)).rotate (p + 2)) B) :=
    fun {K X B} hX hB hl => by
      refine ⟨fun h => h.pass_right hX hB hl, fun h => ?_⟩
      have h1 := (draws_rotate.1 h).pass_right (hX.rotate _) (hB.rotate _)
        ((X.length_rim_rotate _).trans hl)
      rw [Disc.rotate_rotate, X.rotate_eq_self (by rw [hl]; exact dvd_of_eq (by lia)),
        draws_rotate, Disc.rotate_rotate] at h1
      have h2 := h1.length_rim
      rw [Disc.length_rim_rotate, Disc.rim_passed (by omega)] at h2
      simp only [List.length_cons, List.length_append, List.length_map, List.length_range,
        List.length_drop] at h2
      rwa [B.rotate_eq_self (by rw [h2]; exact dvd_of_eq (by lia))] at h1
  cases b
  · have h := key (K := K.sphereMirror) hX.mirror hB.mirror hl
    rw [← draws_mirror_iff, X.mirror_passed, ← draws_mirror_iff (A := Disc.rotate _ _),
      Disc.mirror_rotate, Disc.mirror_passed]
    exact h
  · exact key hX hB hl

end RefinedNotions.JonesUnknot
