/-
Deleting the first arc of a strip.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Bigons
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Strip

/-!
# A code without the first arc of a strip

A strip cuts its circle between the rungs `0` and `1` in the arc of the crossings `1, …, k` and
the other one.  Leaving out the crossings of the first arc gives the code of a resolution: the
crossing `0` is joined to the crossing `k + 1` inside the first square.  The regions of the new
code are unions of the old ones, except that the first square is cut in two.

## Main results

* `FloerAnalysis.Gadget.IsStrip.isDeletable`: the first arc may be deleted.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap endColour)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} (hc : IsDartCode edge circ) (o : Fin m × ZMod 4)

/-- The crossings outside the first arc of a strip. -/
def outsideArc (k : ℕ) : Set (Fin m) :=
  {p | ∀ i, 1 ≤ i → i ≤ k → pt hc o i ≠ p}

/-- The two corners of the first square on the side of the crossing `k`. -/
def bump (k : ℕ) (d : Fin m × ZMod 4) : ℤ :=
  if d = corner hc o 0 3 ∨ d = corner hc o k 0 then 1 else 0

/-- The functions of index one which only fail to be domains along the arcs from deleted
crossings to kept ones. -/
def flatOne (K : Set (Fin m)) (P : Finset (Fin m × ZMod 4)) (x y : Finset (Fin m)) :
    Set (Fin m × ZMod 4 → ℤ) :=
  {D | IsFlat edge K P D ∧ (∀ p, D (p, 1) + D (p, 3) - D (p, 0) - D (p, 2) =
      (if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0)) ∧ (∀ d, 0 ≤ D d) ∧
    DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) D = 4}

theorem rotate_corner (i : ℕ) (j : ZMod 4) :
    rotate (corner hc o i j) = corner hc o i (j + 1) :=
  Prod.ext rfl (add_assoc _ _ _)

theorem turn_corner (i : ℕ) (j : ZMod 4) : turn (corner hc o i j) = corner hc o i (j + 2) :=
  Prod.ext rfl (add_assoc _ _ _)

theorem edge_pos (i : ℕ) : edge (pos hc o i) = corner hc o (i + 1) 2 := by
  refine Prod.ext ?_ ?_
  · simp [corner, pt, pos_succ]
  · simp only [corner, pos_succ]
    have : ∀ l : ZMod 4, l = l + 2 + 2 := by decide
    exact this _

theorem edge_corner_two (i : ℕ) : edge (corner hc o (i + 1) 2) = pos hc o i := by
  rw [← edge_pos, hc.edge_edge]

theorem endColour_corner (h : endColour o = false) (i : ℕ) (j : ZMod 4) :
    endColour (corner hc o i j) = decide (j = 1 ∨ j = 3) := by
  have hp : endColour (pos hc o i) = false := (colour_pos hc o i).trans h
  simp only [endColour, decide_eq_false_iff_not] at hp
  have key : ∀ l j : ZMod 4, ¬ (l = 1 ∨ l = 3) →
      decide (l + j = 1 ∨ l + j = 3) = decide (j = 1 ∨ j = 3) := by decide
  exact key _ j hp

variable {hc o} {L k N : ℕ}

theorem IsStrip.mem_outsideArc (h : IsStrip hc o P L k N) {i : ℕ} (hi : i < L) :
    pt hc o i ∈ outsideArc hc o k ↔ i = 0 ∨ k < i := by
  have := h.lt_right
  constructor
  · intro hm
    by_contra hcon
    exact hm i (by omega) (by omega) rfl
  · intro hi' j h1 h2 e
    have := (h.pt_eq_iff (show j < L by omega) hi).1 e
    omega

theorem not_mem_outsideArc {p : Fin m} (hp : p ∉ outsideArc hc o k) :
    ∃ i, 1 ≤ i ∧ i ≤ k ∧ pt hc o i = p := by
  simpa [outsideArc] using hp

/-- A generator with its point outside the first arc shows that every circle meets the outside. -/
theorem IsStrip.meetsCircles (h : IsStrip hc o P L k N) {x : Finset (Fin m)}
    (hx : IsGenerator circ x) {a : ℕ} (ha : IsAt hc o L x a) (hak : a = 0 ∨ k < a) :
    MeetsCircles circ (outsideArc hc o k) := by
  intro b p
  obtain ⟨q, hq⟩ := card_eq_one.1 (hx b (circ (p, b)))
  obtain ⟨hqx, hqc⟩ := mem_filter.1 (hq.symm ▸ mem_singleton_self q)
  refine ⟨q, fun i h1 h2 e => ?_, hqc⟩
  subst e
  have := h.lt_right
  have := (ha.2 i (by omega)).1 hqx
  omega

/-- A lower corner at a deleted crossing is at one of the two arcs of the crossing. -/
theorem IsStrip.lower_cases (h : IsStrip hc o P L k N) {w : Fin m × ZMod 4}
    (hw : endColour w = false) {i : ℕ} (hi : pt hc o i = w.1) :
    w = corner hc o i 0 ∨ w = corner hc o i 2 := by
  obtain ⟨j, hj⟩ : ∃ j, w = corner hc o i j :=
    ⟨w.2 - (pos hc o i).2, Prod.ext hi.symm (add_sub_cancel _ _).symm⟩
  subst hj
  rw [endColour_corner hc o h.colour] at hw
  have key : ∀ j : ZMod 4, decide (j = 1 ∨ j = 3) = false → j = 0 ∨ j = 2 := by decide
  rcases key j hw with rfl | rfl <;> simp

/-- The two arcs from deleted crossings to kept ones. -/
theorem IsStrip.boundary_cases (h : IsStrip hc o P L k N) {w : Fin m × ZMod 4}
    (hw : endColour w = false) (hp : w.1 ∉ outsideArc hc o k)
    (hq : (edge w).1 ∈ outsideArc hc o k) :
    w = corner hc o 1 2 ∨ w = corner hc o k 0 := by
  have := h.lt_right
  have := h.one_le
  obtain ⟨i, h1, h2, hi⟩ := not_mem_outsideArc hp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rcases h.lower_cases hw hi with rfl | rfl
  · rw [corner_zero, edge_pos hc o] at hq
    have := (h.mem_outsideArc (show j + 1 + 1 < L by omega)).1 hq
    exact Or.inr (by rw [show j + 1 = k by omega])
  · rw [edge_corner_two hc o] at hq
    have := (h.mem_outsideArc (show j < L by omega)).1 hq
    exact Or.inl (by rw [show j = 0 by omega])

theorem IsStrip.edge_rung (h : IsStrip hc o P L k N) {i : ℕ} (hi : i ≤ N) :
    edge (corner hc o i 3) = corner hc o (k + i) 1 := by
  rw [← h.rung i hi, hc.edge_edge]

/-- **The first arc of a strip may be deleted.** -/
theorem IsStrip.isDeletable (h : IsStrip hc o P L k N)
    (hmeets : MeetsCircles circ (outsideArc hc o k))
    (hsat : ∀ d, faceNext edge d ∈ P ↔ d ∈ P)
    (hnice : ∀ d, d ∉ P →
      faceNext edge (faceNext edge (faceNext edge (faceNext edge d))) = d) :
    IsDeletable hc (outsideArc hc o k) P := by
  have hL := h.lt_right
  have hN := h.one_le
  have hk := h.lt_left
  have hout : ∀ i, 1 ≤ i → i ≤ k → pt hc o i ∉ outsideArc hc o k := fun i h1 h2 hm =>
    hm i h1 h2 rfl
  have hin : ∀ i, i < L → (i = 0 ∨ k < i) → pt hc o i ∈ outsideArc hc o k := fun i hi =>
    (h.mem_outsideArc hi).2
  have e1 : facePrev edge (corner hc o 1 2) = corner hc o (k + 1) 1 := by
    rw [facePrev, rotate_corner hc o]
    exact h.edge_rung hN
  have e2 : facePrev edge (corner hc o k 0) = corner hc o 0 3 := by
    rw [facePrev, rotate_corner hc o]
    exact h.rung 0 (Nat.zero_le N)
  refine ⟨hmeets, hsat, hnice, fun w hw hp hq => ?_, fun w hw hp hq => ?_,
    fun w hw hp => ?_⟩
  · rcases h.boundary_cases hw hp hq with rfl | rfl
    · rw [e1, faceNext_corner_two, h.edge_rung (Nat.zero_le N)]
      exact ⟨hin _ (by omega) (by omega), hout _ (by omega) (by omega)⟩
    · rw [e2, faceNext_corner_zero hc o, h.rung 1 hN]
      exact ⟨hin _ (by omega) (by omega), hout _ le_rfl (by omega)⟩
  · rcases h.boundary_cases hw hp hq with rfl | rfl
    · rw [e1, faceNext_corner_two, Ne, h.corner_inj (by omega) (by omega)]
      exact fun e => absurd e.2 (by decide)
    · rw [e2, faceNext_corner_zero, Ne, h.corner_inj (by omega) (by omega)]
      exact fun e => absurd e.2 (by decide)
  · by_cases hq : (edge w).1 ∈ outsideArc hc o k
    · rw [skipNext, last_eq hq, start_of_mem (show (faceNext edge w).1 ∈ _ from hq)]
    have hw' : endColour (edge w) = false := (hc.colour_edge w).trans hw
    have hback : (edge (edge w)).1 ∈ outsideArc hc o k := by rwa [hc.edge_edge]
    rw [← hc.edge_edge w]
    rcases h.boundary_cases hw' hq hback with e | e <;> rw [e]
    · have hlast : ∀ i, i ≤ k → last hc (outsideArc hc o k) (pos hc o i) = pos hc o k := by
        intro i hi
        induction hj : k - i generalizing i with
        | zero =>
          obtain rfl : i = k := by omega
          exact last_eq (by rw [edge_pos hc o]; exact hin _ (by omega) (by omega))
        | succ j ih =>
          rw [← ih (i + 1) (by omega) (by omega),
            show pos hc o (i + 1) = (codeMap hc).east (pos hc o i) from iterate_succ_apply' _ _ _,
            last_east hmeets (by rw [edge_pos hc o]; exact hout _ (by omega) (by omega))]
      rw [edge_corner_two hc o, skipNext, hlast 0 (Nat.zero_le k), ← corner_zero hc o k,
        faceNext_corner_zero, ← corner_zero hc o 0, faceNext_corner_zero, Nat.zero_add, start,
        if_neg (show (corner hc o 1 1).1 ∉ _ from hout 1 le_rfl (by omega)), turn_corner hc o,
        far_eq]
      · exact (h.edge_rung hN).symm
      · rw [show (1 : ZMod 4) + 2 = 3 from rfl, h.edge_rung hN]
        exact hin _ (by omega) (by omega)
    · have hlast : ∀ i, 1 ≤ i → i ≤ k + 1 →
          last hc (outsideArc hc o k) (corner hc o i 2) = corner hc o 1 2 := by
        intro i h1
        induction i, h1 using Nat.le_induction with
        | base =>
          exact fun _ => last_eq (by rw [edge_corner_two hc o]; exact hin _ (by omega) (by omega))
        | succ i h1 ih =>
          intro hi
          rw [← ih (by omega), ← last_east hmeets
            (show (edge (corner hc o (i + 1) 2)).1 ∉ outsideArc hc o k by
              rw [edge_corner_two hc o]; exact hout _ h1 (by omega)),
            east_eq, edge_corner_two hc o, ← corner_zero, turn_corner hc o]
          rfl
      rw [corner_zero, edge_pos hc o, skipNext, hlast (k + 1) (by omega) le_rfl, faceNext_corner_two,
        faceNext_corner_two, start,
        if_neg (show (corner hc o k 3).1 ∉ _ from hout k (by omega) le_rfl), turn_corner hc o, far_eq]
      · exact (h.rung 0 (Nat.zero_le N)).symm
      · rw [show (3 : ZMod 4) + 2 = 1 from rfl]
        have e : edge (corner hc o k 1) = corner hc o 0 3 := h.rung 0 (Nat.zero_le N)
        rw [e]
        exact hin _ (by omega) (by omega)

/-- A flat function vanishes at all corners of the basepoint. -/
theorem IsFlat.apply_of_mem {K : Set (Fin m)} {D : Fin m × ZMod 4 → ℤ}
    (hD : IsFlat edge K P D) (hd : IsDeletable hc K P) {d : Fin m × ZMod 4} (hmem : d ∈ P) :
    D d = 0 := by
  cases hcol : endColour d
  · have hp : endColour (facePrev edge d) = true := by rw [endColour_facePrev hc, hcol]; rfl
    rw [← faceNext_facePrev hc d, hD.upper _ hp]
    exact hD.zero _ ((hd.sat _).1 (by rwa [faceNext_facePrev hc])) hp
  · exact hD.zero d hmem hcol

/-- A flat function is constant on regions away from the two boundary arcs. -/
theorem IsStrip.flat_faceNext (h : IsStrip hc o P L k N) {D : Fin m × ZMod 4 → ℤ}
    (hd : IsDeletable hc (outsideArc hc o k) P) (hD : IsFlat edge (outsideArc hc o k) P D)
    {d : Fin m × ZMod 4} (h1 : d ≠ corner hc o 1 2) (h2 : d ≠ corner hc o k 0) :
    D (faceNext edge d) = D d := by
  have e := hd.fill_faceNext (hD.isKeptInvariant hd) d fun hcol hp hq =>
    absurd (h.boundary_cases hcol hp hq) (by tauto)
  rwa [hD.fill_eq hd.meets] at e

end FloerAnalysis.Gadget
