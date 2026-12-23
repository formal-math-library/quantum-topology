/-
The basepoint of the code at a vertex of the cube.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.ArcsDelete

/-!
# The basepoint at a vertex

At a vertex of the cube one of the two arcs is deleted at each strip of a set.  When the first arcs
are deleted first and the second ones afterwards, the basepoint that results is the one of deleting
all these crossings at once: the regions around a deleted arc lie on one region of the smaller code
except at the first square, whose halves lie off the basepoint.

## Main definitions

* `FloerAnalysis.Gadget.keptSet`: the crossings kept by a choice of arcs.

## Main results

* `FloerAnalysis.Gadget.deleteBase_keptSet`: the basepoint at a vertex.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap endColour)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ} {ι : Type*} {o : ι → Fin m × ZMod 4}
  {L k N : ι → ℕ}

/-- The crossings off the second arc of a strip. -/
def insideArc (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (L k : ℕ) : Set (Fin m) :=
  {p | ∀ i, k < i → i ≤ L → pt hc o i ≠ p}

theorem not_mem_insideArc {o : Fin m × ZMod 4} {L k : ℕ} {p : Fin m}
    (hp : p ∉ insideArc hc o L k) : ∃ i, k < i ∧ i ≤ L ∧ pt hc o i = p := by
  simpa [insideArc] using hp

/-- The first arc of the mirror of a strip is its second arc. -/
theorem outsideArc_mirror (o : Fin m × ZMod 4) {L k : ℕ} (hk : k ≤ L) :
    outsideArc (isDartCode_mirror hc) (mirrorDart hc o k) (L - k) = insideArc hc o L k := by
  ext p
  constructor
  · intro hp i h1 h2 e
    exact hp (i - k) (by omega) (by omega) (by rw [pt_mirror, Nat.add_sub_cancel' h1.le, e])
  · intro hp i h1 h2 e
    exact hp (k + i) (by omega) (by omega) (by rw [← pt_mirror, e])

/-- The crossings kept by the choice of the first arc at the strips of the set with bit `true`, of
the second at the others. -/
def keptSet (hc : IsDartCode edge circ) (o : ι → Fin m × ZMod 4) (L k : ι → ℕ) (S : Finset ι)
    (s : ι → Bool) : Set (Fin m) :=
  {p | ∀ j ∈ S, (s j = false → p ∈ outsideArc hc (o j) (k j)) ∧
    (s j = true → p ∈ insideArc hc (o j) (L j) (k j))}

theorem exists_of_notMem_keptSet {S : Finset ι} {s : ι → Bool} {p : Fin m}
    (hp : p ∉ keptSet hc o L k S s) :
    ∃ j ∈ S, (s j = false ∧ p ∉ outsideArc hc (o j) (k j)) ∨
      (s j = true ∧ p ∉ insideArc hc (o j) (L j) (k j)) := by
  by_contra hcon
  refine hp fun j hj => ⟨fun hs => ?_, fun hs => ?_⟩ <;> by_contra h'
  exacts [hcon ⟨j, hj, Or.inl ⟨hs, h'⟩⟩, hcon ⟨j, hj, Or.inr ⟨hs, h'⟩⟩]

/-- The corner opposite to an arc from a deleted crossing to a kept one lies on the other such
arc. -/
theorem IsStrip.boundary_opposite {o : Fin m × ZMod 4} {L k N : ℕ} (h : IsStrip hc o P L k N)
    {w : Fin m × ZMod 4} (hw : endColour w = false) (hp : w.1 ∉ outsideArc hc o k)
    (hq : (edge w).1 ∈ outsideArc hc o k) :
    (faceNext edge (faceNext edge w)).1 ∉ outsideArc hc o k ∧
      (edge (faceNext edge (faceNext edge w))).1 ∈ outsideArc hc o k := by
  have := h.lt_right
  have := h.lt_left
  have := h.one_le
  obtain ⟨e1, e2, e3, e4⟩ := h.faceNext_square (i := 0) h.one_le
  rcases h.boundary_cases hw hp hq with rfl | rfl
  · rw [e1, e2, corner_zero, edge_pos hc o]
    exact ⟨fun hm => hm k (by omega) le_rfl rfl, (h.mem_outsideArc (by omega)).2 (by omega)⟩
  · rw [show corner hc o k 0 = corner hc o (k + 0) 0 from rfl, e3, e4, edge_corner_two hc o]
    exact ⟨fun hm => hm 1 le_rfl (by omega) rfl, (h.mem_outsideArc h.pos_pos).2 (Or.inl rfl)⟩

variable (h : ∀ j, IsStrip hc (o j) P (L j) (k j) (N j))
  (hdist : Injective fun j => circ ((o j).1, false)) {S : Finset ι} {s : ι → Bool}

include h hdist

/-- On the circle of one strip of the set only its arc is deleted. -/
theorem mem_keptSet_iff {j : ι} (hj : j ∈ S) {p : Fin m}
    (hp : circ (p, false) = circ ((o j).1, false)) :
    p ∈ keptSet hc o L k S s ↔ (s j = false → p ∈ outsideArc hc (o j) (k j)) ∧
      (s j = true → p ∈ insideArc hc (o j) (L j) (k j)) := by
  refine ⟨fun h' => h' j hj, fun h' i _ => ?_⟩
  rcases eq_or_ne i j with rfl | hne
  · exact h'
  · obtain ⟨n, -, rfl⟩ := (h j).exists_pt_eq hp
    exact ⟨fun _ => (h i).pt_mem_outsideArc (h j) (hdist.ne hne) n,
      fun _ n' _ _ => (h i).pt_ne (h j) (hdist.ne hne) n' n⟩

variable (hK : MeetsCircles circ (keptSet hc o L k S s)) {G : Fin m × ZMod 4 → Prop}
  (hG : ∀ u : Fin m × ZMod 4, u.1 ∈ keptSet hc o L k S s →
    (G (skipNext hc (keptSet hc o L k S s) u) ↔ G u))

include hK hG

/-- At a kept crossing the lower corner joins the lines on its two sides, except in the first
squares of the strips without their second arcs. -/
theorem start_iff_of_mem (hsat : ∀ d, faceNext edge d ∈ P ↔ d ∈ P)
    (hnice : ∀ d, d ∉ P → faceNext edge (faceNext edge (faceNext edge (faceNext edge d))) = d)
    {d : Fin m × ZMod 4} (hcol : endColour d = false) (hd : d.1 ∈ keptSet hc o L k S s)
    (hex : ∀ j ∈ S, s j = true → d.1 ∉ outsideArc hc (o j) (k j) →
      (edge d).1 ∉ outsideArc hc (o j) (k j)) :
    G (start hc (keptSet hc o L k S s) (facePrev edge d)) ↔
      G (start hc (keptSet hc o L k S s) (faceNext edge d)) := by
  classical
  set K := keptSet hc o L k S s with hKdef
  have e1 : skipNext hc K (start hc K (facePrev edge d)) = d := by
    rw [skipNext, last_start hK, last_eq (by rw [facePrev, hc.edge_edge]; exact hd),
      faceNext_facePrev hc]
  suffices e2 : skipNext hc K d = start hc K (faceNext edge d) by
    rw [← hG _ (start_mem hK (facePrev edge d)), e1, ← hG d hd, e2]
  by_cases hq : (edge d).1 ∈ K
  · rw [skipNext, last_eq hq, start_of_mem (show (faceNext edge d).1 ∈ K from hq)]
  obtain ⟨j, hj, ⟨hs, hq'⟩ | ⟨hs, hq'⟩⟩ := exists_of_notMem_keptSet hq
  · obtain ⟨i, -, -, hi⟩ := not_mem_outsideArc hq'
    have hcirc : circ (d.1, false) = circ ((o j).1, false) := by
      have e := hc.circ_edge d
      rw [hcol, ← hi, (h j).circ_pt] at e
      exact e.symm
    have hsub : K ⊆ outsideArc hc (o j) (k j) := fun p hp => (hp j hj).1 hs
    have hone := (h j).isDeletable (hK.mono hsub) hsat hnice
    have hiff : ∀ p, circ (p, false) = circ ((o j).1, false) →
        (p ∈ K ↔ p ∈ outsideArc hc (o j) (k j)) := fun p hp => by
      rw [hKdef, mem_keptSet_iff h hdist hj hp]
      simp [hs]
    have hl : skipNext hc K d = skipNext hc (outsideArc hc (o j) (k j)) d := by
      rw [skipNext, skipNext, last_congr hK hone.meets hiff d hcol hcirc]
    have hm : (skipNext hc (outsideArc hc (o j) (k j)) d).1 ∈ K := by
      refine (hiff _ ?_).2 (edge_last_mem hone.meets d)
      have e := circ_far (hc := hc) (K := outsideArc hc (o j) (k j)) d
      rw [hcol] at e
      exact e.trans hcirc
    rw [hl, ← start_of_subset hone.meets hK hsub (faceNext edge d),
      ← hone.junction d hcol (hsub hd), start_of_mem hm]
  · exfalso
    obtain ⟨n, h1, h2, hn⟩ := not_mem_insideArc hq'
    have := (h j).lt_right
    have := (h j).lt_left
    rcases (h j).lower_cases ((hc.colour_edge d).trans hcol) hn with e | e
    · have ed : d = corner hc (o j) (n + 1) 2 := by
        rw [← hc.edge_edge d, e, corner_zero, edge_pos hc (o j)]
      obtain rfl : n = L j := by
        by_contra hne
        exact (hd j hj).2 hs (n + 1) (by omega) (by omega) (congrArg Prod.fst ed).symm
      refine hex j hj hs (fun hm => hm 1 le_rfl (by omega) ?_) ?_
      · rw [ed, Nat.add_comm, (h j).corner_add_period]
        rfl
      · rw [← hn, pt, (h j).period]
        exact ((h j).mem_outsideArc (h j).pos_pos).2 (Or.inl rfl)
    · obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
      have ed : d = pos hc (o j) n := by rw [← hc.edge_edge d, e, edge_corner_two hc (o j)]
      obtain rfl : n = k j := by
        by_contra hne
        exact (hd j hj).2 hs n (by omega) (by omega) (congrArg Prod.fst ed).symm
      refine hex j hj hs (fun hm => hm (k j) (by omega) le_rfl (congrArg Prod.fst ed).symm) ?_
      rw [← hn]
      have := (h j).one_le
      exact ((h j).mem_outsideArc (i := k j + 1) (by omega)).2 (Or.inr (by omega))

/-- An arc leaving a deleted second arc joins the lines on its two sides. -/
theorem start_iff_of_leaving {j : ι} (hj : j ∈ S) (hs : s j = true) {d : Fin m × ZMod 4}
    (hcol : endColour d = false) (hp : d.1 ∉ insideArc hc (o j) (L j) (k j))
    (hq : (edge d).1 ∈ keptSet hc o L k S s) :
    G (start hc (keptSet hc o L k S s) (facePrev edge d)) ↔
      G (start hc (keptSet hc o L k S s) (faceNext edge d)) := by
  classical
  set K := keptSet hc o L k S s with hKdef
  have := (h j).lt_right
  have := (h j).lt_left
  have := (h j).one_le
  have hin : ∀ i, 1 ≤ i → i ≤ k j → pt hc (o j) i ∈ K := fun i h1 h2 => by
    refine (mem_keptSet_iff h hdist hj ((h j).circ_pt i)).2
      ⟨fun hf => absurd (hs.symm.trans hf) (by decide), fun _ i' h1' h2' e => ?_⟩
    rcases h2'.eq_or_lt with rfl | h2'
    · have e0 : pt hc (o j) (L j) = pt hc (o j) 0 := by rw [pt, (h j).period]; rfl
      rw [e0] at e
      have := ((h j).pt_eq_iff (h j).pos_pos (show i < L j by omega)).1 e
      omega
    · have := ((h j).pt_eq_iff h2' (show i < L j by omega)).1 e
      omega
  have hout : ∀ i, k j < i → i ≤ L j → pt hc (o j) i ∉ K := fun i h1 h2 hm =>
    (hm j hj).2 hs i h1 h2 rfl
  have hwrap : pt hc (o j) (L j + 1) = pt hc (o j) 1 := by
    rw [Nat.add_comm, pt, (h j).pos_add_period]
    rfl
  obtain ⟨-, e2, -, e4⟩ := (h j).faceNext_square (i := 0) (h j).one_le
  obtain ⟨n, h1, h2, hn⟩ := not_mem_insideArc hp
  rcases (h j).lower_cases hcol hn with rfl | rfl
  · obtain rfl : n = L j := by
      by_contra hne
      rw [corner_zero, edge_pos hc (o j)] at hq
      exact hout (n + 1) (by omega) (by omega) hq
    have hlast : ∀ l i, i + l = L j → k j ≤ i →
        last hc K (pos hc (o j) i) = pos hc (o j) (L j) := by
      intro l
      induction l with
      | zero =>
        intro i hi _
        rw [show i = L j by omega]
        refine last_eq ?_
        rw [edge_pos hc (o j)]
        show pt hc (o j) (L j + 1) ∈ K
        rw [hwrap]
        exact hin 1 le_rfl (by omega)
      | succ l ih =>
        intro i hi hik
        rw [← ih (i + 1) (by omega) (by omega),
          show pos hc (o j) (i + 1) = (codeMap hc).east (pos hc (o j) i) from
            iterate_succ_apply' _ _ _,
          last_east hK (by rw [edge_pos hc (o j)]; exact hout _ (by omega) (by omega))]
    have hx : last hc K (facePrev edge (corner hc (o j) (L j) 0)) = corner hc (o j) 0 3 := by
      rw [← last_east hK (by rw [facePrev, hc.edge_edge]; exact hout _ h1 h2), east_eq, facePrev,
        hc.edge_edge, rotate_corner hc (o j), turn_corner hc (o j),
        ← Nat.zero_add (L j), (h j).corner_add_period, show (0 : ZMod 4) + 1 + 2 = 3 from rfl]
      refine last_eq ?_
      rw [(h j).edge_rung (Nat.zero_le _)]
      exact hin _ (by omega) le_rfl
    have hm : (start hc K (facePrev edge (corner hc (o j) (L j) 0))).1 ∈ K := start_mem hK _
    rw [← hG _ hm, skipNext, last_start hK, hx, e2, Nat.add_zero,
      ← hG (corner hc (o j) (k j) 0) (hin _ (by omega) le_rfl), skipNext, corner_zero,
      hlast (L j - k j) (k j) (by omega) le_rfl, ← corner_zero hc (o j), faceNext_corner_zero,
      start_of_mem]
    show pt hc (o j) (L j + 1) ∈ K
    rw [hwrap]
    exact hin 1 le_rfl (by omega)
  · obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
    obtain rfl : n = k j := by
      by_contra hne
      rw [edge_corner_two hc (o j)] at hq
      exact hout n (by omega) (by omega) hq
    have hlast : ∀ i, k j + 1 ≤ i → i ≤ L j →
        last hc K (corner hc (o j) i 2) = corner hc (o j) (k j + 1) 2 := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base =>
        exact fun _ => last_eq (by rw [edge_corner_two hc (o j)]; exact hin _ (by omega) le_rfl)
      | succ i hi ih =>
        intro hiL
        rw [← ih (by omega), ← last_east hK (show (edge (corner hc (o j) (i + 1) 2)).1 ∉ K by
            rw [edge_corner_two hc (o j)]; exact hout _ (by omega) (by omega)),
          east_eq, edge_corner_two hc (o j), ← corner_zero, turn_corner hc (o j)]
        rfl
    have hx : last hc K (facePrev edge (corner hc (o j) (k j + 1) 2)) =
        corner hc (o j) (k j + 1) 1 := by
      rw [← last_east hK (by rw [facePrev, hc.edge_edge]; exact hout _ h1 h2), east_eq, facePrev,
        hc.edge_edge, rotate_corner hc (o j), turn_corner hc (o j),
        show (2 : ZMod 4) + 1 + 2 = 1 from rfl]
      refine last_eq ?_
      rw [(h j).rung 1 (h j).one_le]
      exact hin 1 le_rfl (by omega)
    have h0 : pt hc (o j) 0 ∉ K := by
      have := hout (L j) (by omega) le_rfl
      rwa [pt, (h j).period] at this
    have hm : (start hc K (facePrev edge (corner hc (o j) (k j + 1) 2))).1 ∈ K := start_mem hK _
    rw [← hG _ hm, skipNext, last_start hK, hx]
    simp only [Nat.zero_add] at e4
    rw [e4, ← hG (corner hc (o j) 1 2) (hin 1 le_rfl (by omega)), skipNext,
      ← last_east hK (show (edge (corner hc (o j) 1 2)).1 ∉ K by
        rw [show edge (corner hc (o j) 1 2) = pos hc (o j) 0 from edge_corner_two hc (o j) 0]
        exact h0),
      east_eq, show edge (corner hc (o j) 1 2) = pos hc (o j) 0 from edge_corner_two hc (o j) 0,
      ← corner_zero hc (o j), turn_corner hc (o j), show (0 : ZMod 4) + 2 = 2 from rfl,
      ← (h j).corner_add_period 0 2, Nat.zero_add, hlast (L j) (by omega) le_rfl,
      faceNext_corner_two, start_of_mem]
    exact hin _ (by omega) le_rfl

/-- Across an arc between two deleted crossings. -/
theorem start_iff_of_deleted (hsat : ∀ d, faceNext edge d ∈ P ↔ d ∈ P)
    (hnice : ∀ d, d ∉ P → faceNext edge (faceNext edge (faceNext edge (faceNext edge d))) = d)
    (hzero : ∀ x ∈ P, endColour x = true → G (start hc (keptSet hc o L k S s) x))
    {d : Fin m × ZMod 4} (hcol : endColour d = false) (hp : d.1 ∉ keptSet hc o L k S s)
    (hq : (edge d).1 ∉ keptSet hc o L k S s) :
    G (start hc (keptSet hc o L k S s) (facePrev edge d)) ↔
      G (start hc (keptSet hc o L k S s) (faceNext edge d)) := by
  classical
  set K := keptSet hc o L k S s with hKdef
  induction hn : depth hc K (facePrev edge d) using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    have hx : endColour (facePrev edge d) = true := by rw [endColour_facePrev hc, hcol]; rfl
    have hx' : endColour (faceNext edge d) = true := by rw [endColour_faceNext hc, hcol]; rfl
    by_cases hP : d ∈ P
    · exact iff_of_true (hzero _ ((hsat _).1 (by rwa [faceNext_facePrev hc])) hx)
        (hzero _ ((hsat d).2 hP) hx')
    have e2 : faceNext edge (faceNext edge (faceNext edge d)) = facePrev edge d := by
      refine faceNext_injective hc.edge_edge ?_
      rw [faceNext_facePrev hc]
      exact hnice d hP
    set x := facePrev edge d
    set x' := faceNext edge d
    set d₃ := faceNext edge x' with hd₃
    have hd2 : endColour d₃ = false := by rw [hd₃, endColour_faceNext hc, hx']; rfl
    have e0 : facePrev edge d₃ = x' := facePrev_faceNext hc _
    have eopp : faceNext edge (faceNext edge d₃) = d := by rw [e2, faceNext_facePrev hc]
    by_cases hB : d₃.1 ∈ K
    · rw [← e2, iff_comm]
      nth_rw 1 [← e0]
      refine start_iff_of_mem h hdist hK hG hsat hnice hd2 hB fun j hj hs hp3 hq3 => hp ?_
      have ho := ((h j).boundary_opposite hd2 hp3 hq3).1
      rw [eopp] at ho
      obtain ⟨i, h1, h2, hi⟩ := not_mem_outsideArc ho
      have := (h j).lt_right
      refine (mem_keptSet_iff h hdist hj (hi ▸ (h j).circ_pt i)).2
        ⟨fun hf => absurd (hs.symm.trans hf) (by decide), fun _ i' h1' h2' e => ?_⟩
      rcases h2'.eq_or_lt with rfl | h2'
      · rw [← hi, pt, (h j).period] at e
        have := ((h j).pt_eq_iff (h j).pos_pos (show i < L j by omega)).1 e
        omega
      · have := ((h j).pt_eq_iff h2' (show i < L j by omega)).1 (e.trans hi.symm)
        omega
    · by_cases hA : (edge d₃).1 ∈ K
      · obtain ⟨j, hj, ⟨hs, hp3⟩ | ⟨hs, hp3⟩⟩ := exists_of_notMem_keptSet hB
        · refine absurd ?_ hq
          have ho := (h j).boundary_opposite hd2 hp3 ((hA j hj).1 hs)
          rw [eopp] at ho
          obtain ⟨i, -, -, hi⟩ := not_mem_outsideArc ho.1
          refine (mem_keptSet_iff h hdist hj ?_).2
            ⟨fun _ => ho.2, fun ht => absurd (hs.symm.trans ht) (by decide)⟩
          have e := hc.circ_edge d
          rw [hcol] at e
          rw [e, ← hi, (h j).circ_pt]
        · rw [← e2, iff_comm]
          nth_rw 1 [← e0]
          exact start_iff_of_leaving h hdist hK hG hj hs hd2 hp3 hA
      · have hA' : x.1 ∉ K := by
          rw [← e2]
          exact hA
        have e3 : edge d₃ = rotate x := by
          rw [← e2, rotate, faceNext]
          exact Prod.ext rfl (sub_add_cancel _ _).symm
        have hw : (edge (edge (turn x))).1 ∉ K := by rw [hc.edge_edge]; exact hA'
        have hB' : (edge x').1 ∉ K := hB
        have hp3 : facePrev edge (rotate x) = edge (turn x) := by
          rw [facePrev, rotate, rotate, turn, add_assoc]
          rfl
        have hn3 : faceNext edge (rotate x) = (codeMap hc).east x' := by
          rw [← e3, east_eq, turn, hd₃, faceNext, faceNext, hc.edge_edge]
          refine Prod.ext rfl ?_
          have : ∀ j : ZMod 4, j - 1 - 1 = j + 2 := by decide
          exact this _
        have hlt : depth hc K (edge (turn x)) < n := by
          have h := depth_east (hc := hc) hK hw
          rw [east_edge_turn] at h
          omega
        have h := ih _ hlt (d := rotate x) (by rw [endColour_rotate, hx]; rfl) hA'
          (by rw [← e3, hc.edge_edge]; exact hB) (by rw [hp3])
        rw [hp3, hn3, ← start_east hK hw, east_edge_turn, start_east hK hB'] at h
        exact h

omit hK hG

/-- **The basepoint at a vertex.**  Deleting the first arcs of the strips with bit `false` and then
the second arcs of the others gives the basepoint of deleting all these crossings at once. -/
theorem deleteBase_keptSet (hsat : ∀ d, faceNext edge d ∈ P ↔ d ∈ P)
    (hnice : ∀ d, d ∉ P → faceNext edge (faceNext edge (faceNext edge (faceNext edge d))) = d)
    {m₁ m₂ : ℕ} {e₁ : Fin m₁ → Fin m} {e₂ : Fin m₂ → Fin m₁} (he₁ : Injective e₁)
    (he₂ : Injective e₂) (hR₁ : MeetsCircles circ (Set.range e₁))
    (hr₁ : Set.range e₁ = outsideArcs hc o k (S.filter fun j => s j = false))
    (hR : MeetsCircles circ (Set.range (e₁ ∘ e₂)))
    (hr : Set.range (e₁ ∘ e₂) = keptSet hc o L k S s) :
    deleteBase (isDartCode_deleteEdge (hc := hc) e₁ hR₁ he₁) e₂ (deleteBase hc e₁ P) =
      deleteBase hc (e₁ ∘ e₂) P := by
  classical
  set hc₁ := isDartCode_deleteEdge (hc := hc) e₁ hR₁ he₁
  have hR₂ := meetsCircles_of_comp hR
  have he : Injective (e₁ ∘ e₂) := he₁.comp he₂
  have hsub : Set.range (e₁ ∘ e₂) ⊆ Set.range e₁ := Set.range_comp_subset_range _ _
  have hedge : deleteEdge e₂ hR₂ (hc := hc₁) = deleteEdge (e₁ ∘ e₂) hR (hc := hc) :=
    funext (deleteEdge_deleteEdge hR₁ he₁ hR₂ he₂)
  have hd₁ : IsDeletable hc (Set.range e₁) P := by
    rw [hr₁] at hR₁ ⊢
    exact isDeletable_outsideArcs h hdist hR₁ hsat hnice
  set K := Set.range (e₁ ∘ e₂) with hK
  set B := deleteBase hc (e₁ ∘ e₂) P with hB
  let G : Fin m × ZMod 4 → Prop := fun u => ∃ a, liftDart (e₁ ∘ e₂) a = u ∧ a ∈ B
  have hG : ∀ u : Fin m × ZMod 4, u.1 ∈ keptSet hc o L k S s →
      (G (skipNext hc (keptSet hc o L k S s) u) ↔ G u) := by
    intro u hu
    rw [← hr] at hu ⊢
    obtain ⟨a, rfl⟩ := exists_liftDart_eq hu
    rw [← liftDart_faceNext (hc := hc) hR]
    simp only [G, (liftDart_injective he).eq_iff, exists_eq_left]
    exact faceNext_mem_deleteBase hR he a
  have hKk : MeetsCircles circ (keptSet hc o L k S s) := hr ▸ hR
  have hzero : ∀ x ∈ P, endColour x = true → G (start hc K x) := by
    intro x hx hcol
    obtain ⟨a, ha⟩ := exists_liftDart_eq (start_mem (hc := hc) hR x)
    exact ⟨a, ha, mem_filter.2 ⟨mem_univ _, x, hx, hcol, 0, ha.symm⟩⟩
  have hwalk : ∀ (x : Fin m × ZMod 4), x ∈ P → endColour x = true → ∀ n,
      let v := (skipNext hc (Set.range e₁))^[n] (start hc (Set.range e₁) x)
      v.1 ∈ Set.range e₁ ∧ (endColour v = true → G (start hc K v)) ∧
        (endColour v = false → G (start hc K (facePrev edge v))) := by
    intro x hx hcol n
    induction n with
    | zero =>
      refine ⟨start_mem hR₁ x, fun _ => ?_, fun h0 => ?_⟩
      · show G (start hc K (start hc (Set.range e₁) x))
        rw [start_of_subset hR₁ hR hsub]
        exact hzero x hx hcol
      · exact absurd ((endColour_start x).trans hcol) (by simpa using h0)
    | succ n ih =>
      simp only [iterate_succ_apply'] at ih ⊢
      set v := (skipNext hc (Set.range e₁))^[n] (start hc (Set.range e₁) x) with hv
      obtain ⟨hv₁, hup, hlow⟩ := ih
      refine ⟨edge_last_mem hR₁ v, ?_⟩
      cases hvc : endColour v
      · have hnext := hd₁.junction v hvc hv₁
        refine ⟨fun _ => ?_, fun h0 => ?_⟩
        · rw [hnext, start_of_subset hR₁ hR hsub]
          obtain ⟨a, ha⟩ := exists_liftDart_eq hv₁
          have haB : a ∈ deleteBase hc e₁ P :=
            mem_filter.2 ⟨mem_univ _, x, hx, hcol, n, ha.symm⟩
          refine Iff.mp ?_ (hlow hvc)
          rw [hr]
          by_cases hvK : v.1 ∈ keptSet hc o L k S s
          · refine start_iff_of_mem h hdist hKk hG hsat hnice hvc hvK fun j hj hs hp hq => ?_
            refine notMem_deleteBase h (T := S.filter fun i => s i = false) (j := j)
              (fun i hi => hdist.ne ?_) he₁ hr₁ hd₁ ?_ (ha ▸ hp) (ha ▸ hq) haB
            · rintro rfl
              simp [hs] at hi
            · rw [← endColour_liftDart (e := e₁), ha, hvc]
          by_cases hvq : (edge v).1 ∈ keptSet hc o L k S s
          · obtain ⟨j, hj, ⟨hs, hp⟩ | ⟨hs, hp⟩⟩ := exists_of_notMem_keptSet hvK
            · exact absurd ((hr₁ ▸ hv₁ : v.1 ∈ outsideArcs hc o k _) j
                (mem_filter.2 ⟨hj, hs⟩)) hp
            · exact start_iff_of_leaving h hdist hKk hG hj hs hvc hp hvq
          · exact start_iff_of_deleted h hdist hKk hG hsat hnice (hr ▸ hzero) hvc hvK hvq
        · rw [hnext, endColour_start, endColour_faceNext hc, hvc] at h0
          exact absurd h0 (by decide)
      · have hl : endColour (last hc (Set.range e₁) v) = true := (endColour_last v).trans hvc
        refine ⟨fun h0 => ?_, fun _ => ?_⟩
        · rw [skipNext, endColour_faceNext hc, hl] at h0
          exact absurd h0 (by decide)
        · rw [skipNext, facePrev_faceNext hc, ← start_of_subset hR₁ hR hsub, start_last hR₁,
            start_of_subset hR₁ hR hsub]
          exact hup hvc
  ext d
  rw [mem_deleteBase_iff hR₂ he₂, hedge]
  constructor
  · rintro ⟨x₁, hx₁, hcol, a, ha, hda⟩
    obtain ⟨x, hx, hxc, n, hn⟩ := (mem_filter.1 hx₁).2
    obtain ⟨b, hb, hbB⟩ := (hwalk x hx hxc n).2.1 (by rw [hn, endColour_liftDart, hcol])
    have hab : a = b := by
      refine liftDart_injective he ?_
      rw [hb, hn, hK, ← liftDart_start hR₁ he₁ hR₂, ← ha]
      rfl
    subst hab
    obtain ⟨y, hy, hyc, a₀, ha₀, haf⟩ := (mem_deleteBase_iff hR he a).1 hbB
    refine (mem_deleteBase_iff hR he d).2 ⟨y, hy, hyc, a₀, ha₀, ?_⟩
    rwa [← CodeDarts.faceOf_eq_of_mem (isDartCode_deleteEdge (hc := hc) _ hR he).edge_edge haf]
  · intro hd
    obtain ⟨x, hx, hcol, a, ha, hda⟩ := (mem_deleteBase_iff hR he d).1 hd
    obtain ⟨x₁, hx₁⟩ := exists_liftDart_eq (start_mem (hc := hc) hR₁ x)
    refine ⟨x₁, mem_filter.2 ⟨mem_univ _, x, hx, hcol, 0, hx₁.symm⟩,
      by rw [← endColour_liftDart (e := e₁), hx₁, endColour_start, hcol], a, ?_, hda⟩
    refine liftDart_injective he₁ ?_
    show liftDart (e₁ ∘ e₂) a = _
    rw [liftDart_start hR₁ he₁ hR₂, hx₁, start_of_subset hR₁ hR hsub, ha]

end FloerAnalysis.Gadget
