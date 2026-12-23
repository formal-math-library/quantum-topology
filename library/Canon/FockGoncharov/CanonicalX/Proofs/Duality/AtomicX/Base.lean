import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicX.ClassPieces
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.Leaves
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXStates.Leaves

/-!
# The splitting of a point whose arcs are edges

When no hole sum is negative and every leaf that joins two holes is a single edge, the numbers
of the closed leaves along the edges and the multiplicities of the arcs are a splitting.

## Main results

* `isSplit_of_straight`: the splitting.
-/

namespace ConjectureProofs.FGDuality.AtomicX

open FockGoncharov FockGoncharov.TrivalentRibbonGraph IXFlip IXStates Function

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- How many of the pieces in `P` run along an oriented edge below the position `c`. -/
def countBelow (P : Finset ((E × Bool) × ℤ)) (d : E × Bool) (c : ℤ) : ℕ :=
  (P.filter fun p => p.1 = d ∧ p.2 < c).card

/-- How many of the pieces in `P` run along an oriented edge from the position `c` on. -/
def countFrom (P : Finset ((E × Bool) × ℤ)) (d : E × Bool) (c : ℤ) : ℕ :=
  (P.filter fun p => p.1 = d ∧ c ≤ p.2).card

/-- How many of the pieces in `P` run along an oriented edge. -/
def countAlong (P : Finset ((E × Bool) × ℤ)) (d : E × Bool) : ℕ :=
  (P.filter fun p => p.1 = d).card

omit [Fintype E] in
/-- The pieces along an oriented edge are below a position or not. -/
theorem countBelow_add_countFrom (P : Finset ((E × Bool) × ℤ)) (d : E × Bool) (c : ℤ) :
    countBelow P d c + countFrom P d c = countAlong P d := by
  have h1 := Finset.card_filter_add_card_filter_not (s := P.filter fun p => p.1 = d)
    (fun p => p.2 < c)
  simp only [Finset.filter_filter, not_lt] at h1
  exact h1

/-- Above a piece of a leaf that only turns right, the leaves only turn right. -/
theorem iterate_nonneg_above {x : E → ℤ} {p q : (E × Bool) × ℤ} (hd : p.1 = q.1) (hj : q.2 ≤ p.2)
    (h : ∀ n, 0 ≤ ((leafNext Γ x)^[n] q).2) (n : ℕ) : 0 ≤ ((leafNext Γ x)^[n] p).2 := by
  suffices H : ((leafNext Γ x)^[n] p).1 = ((leafNext Γ x)^[n] q).1 ∧
      ((leafNext Γ x)^[n] q).2 ≤ ((leafNext Γ x)^[n] p).2 from (h n).trans H.2
  induction n with
  | zero => exact ⟨hd, hj⟩
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', leafNext_of_nonneg Γ x (h n),
      leafNext_of_nonneg Γ x ((h n).trans ih.2), ih.1]
    exact ⟨rfl, by simp only; linarith [ih.2]⟩

section Balance

variable {x : E → ℤ} {P : Finset ((E × Bool) × ℤ)} (hP : ∀ p, p ∈ P ↔ IsClosedPiece Γ x p)
include hP

/-- Turning right or left, the closed leaves follow each other. -/
theorem next_mem_iff (p : (E × Bool) × ℤ) : leafNext Γ x p ∈ P ↔ p ∈ P := by
  rw [hP, hP]
  refine ⟨fun h => ?_, fun h => h.iterate 1⟩
  obtain ⟨N, hN, hper⟩ := h.1
  obtain ⟨Q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have e : (leafNext Γ x)^[Q] (leafNext Γ x p) = p :=
    next_injective (XTropicalPoint.ofCoord x : XTropicalPoint Γ) (by
      show leafNext Γ x _ = leafNext Γ x p
      rw [← iterate_succ_apply' (leafNext Γ x)]
      exact hper)
  exact e ▸ (h.iterate Q)

/-- The pieces along an edge counted from its other end. -/
theorem countFrom_otherEnd (d : E × Bool) (c : ℤ) :
    countFrom P (otherEnd d) c = countBelow P d (x d.1 - c) := by
  set X : XTropicalPoint Γ := XTropicalPoint.ofCoord x
  refine Finset.card_nbij' X.rev X.rev ?_ ?_ (fun p _ => rev_rev X p) (fun p _ => rev_rev X p)
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨(hP _).2 ((hP p).1 h1).rev, by simp [XTropicalPoint.rev, h2, otherEnd_otherEnd_eq], ?_⟩
    show x p.1.1 - 1 - p.2 < x d.1 - c
    rw [show p.1.1 = d.1 by rw [h2]; rfl]
    omega
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨(hP _).2 ((hP p).1 h1).rev, by simp [XTropicalPoint.rev, h2], ?_⟩
    show c ≤ x p.1.1 - 1 - p.2
    rw [show p.1.1 = d.1 by rw [h2]]
    omega

/-- The pieces along an edge are as many from either end. -/
theorem countAlong_otherEnd (d : E × Bool) : countAlong P (otherEnd d) = countAlong P d := by
  have h1 := countBelow_add_countFrom P d (x d.1)
  have h2 := countBelow_add_countFrom P (otherEnd d) 0
  have h3 := countFrom_otherEnd hP d 0
  have h4 := countFrom_otherEnd hP (otherEnd d) (x d.1)
  rw [otherEnd_otherEnd_eq, show x (otherEnd d).1 = x d.1 from rfl] at h4
  simp only [sub_zero, sub_self] at h3 h4
  omega

/-- The pieces that turn left reach the edge on the left below its coordinate. -/
theorem countBelow_left (d : E × Bool) :
    countBelow P (Γ.left d) (x (Γ.left d).1) = countBelow P d 0 := by
  refine (Finset.card_nbij' (fun p => leafNext Γ x p) (fun q => (d, q.2 - x (Γ.left d).1))
    ?_ ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨(next_mem_iff hP p).2 h1, ?_⟩
    rw [leafNext_of_neg Γ x h3, h2]
    exact ⟨rfl, by simp only; omega⟩
  · intro q hq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hq ⊢
    obtain ⟨h1, h2, h3⟩ := hq
    refine ⟨(next_mem_iff hP _).1 ?_, trivial, by omega⟩
    rw [leafNext_of_neg Γ x (by simp only; omega)]
    simpa [← h2] using h1
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp
    simp only [leafNext_of_neg Γ x hp.2.2, hp.2.1]
    exact Prod.ext hp.2.1.symm (by simp)
  · intro q hq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hq
    show leafNext Γ x (d, q.2 - x (Γ.left d).1) = q
    rw [leafNext_of_neg Γ x (by simp only; omega)]
    exact Prod.ext hq.2.1.symm (by simp)

/-- The pieces that turn right reach the edge on the right from its coordinate on. -/
theorem countFrom_right (d : E × Bool) :
    countFrom P (Γ.right d) (x (Γ.right d).1) = countFrom P d 0 := by
  refine (Finset.card_nbij' (fun p => leafNext Γ x p) (fun q => (d, q.2 - x (Γ.right d).1))
    ?_ ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨(next_mem_iff hP p).2 h1, ?_⟩
    rw [leafNext_of_nonneg Γ x h3, h2]
    exact ⟨rfl, by simp only; omega⟩
  · intro q hq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hq ⊢
    obtain ⟨h1, h2, h3⟩ := hq
    refine ⟨(next_mem_iff hP _).1 ?_, trivial, by omega⟩
    rw [leafNext_of_nonneg Γ x (by simp only; omega)]
    simpa [← h2] using h1
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp
    simp only [leafNext_of_nonneg Γ x hp.2.2, hp.2.1]
    exact Prod.ext hp.2.1.symm (by simp)
  · intro q hq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hq
    show leafNext Γ x (d, q.2 - x (Γ.right d).1) = q
    rw [leafNext_of_nonneg Γ x (by simp only; omega)]
    exact Prod.ext hq.2.1.symm (by simp)

/-- The numbers of the closed leaves along the edges have no negative corner. -/
theorem hasNonnegCorners_countAlong :
    HasNonnegCorners Γ fun e => (countAlong P (e, false) : ℤ) := by
  have hedge : ∀ d : E × Bool, countAlong P (d.1, false) = countAlong P d := by
    rintro ⟨e, b⟩
    cases b
    · rfl
    · exact (countAlong_otherEnd hP (e, false)).symm
  intro f
  obtain ⟨d, rfl⟩ := Γ.right.surjective f
  have h1 := countFrom_right hP d
  have h2 := countBelow_left hP (otherEnd (Γ.left d))
  have e0 : Γ.left (otherEnd (Γ.left d)) = Γ.right d := by
    apply Γ.rot.injective
    rw [rot_left, otherEnd_otherEnd_eq, right_apply]
    apply Γ.rot.injective
    rw [← rot_left Γ d, Γ.rot_rot_rot]
  have e1 : Γ.rot (Γ.right d) = Γ.left d := by
    rw [right_apply, ← rot_left Γ d, Γ.rot_rot_rot]
  rw [e0] at h2
  rw [e1, rot_left]
  simp only [hedge, countAlong_otherEnd hP]
  have h3 := countBelow_add_countFrom P (Γ.right d) (x (Γ.right d).1)
  have h4 := countBelow_add_countFrom P d 0
  have h5 := countBelow_add_countFrom P (otherEnd (Γ.left d)) 0
  rw [countAlong_otherEnd hP (Γ.left d)] at h5
  omega

/-- The shear of the numbers of the closed leaves along the edges. -/
theorem shear_countAlong (e : E) : shear Γ (fun e => (countAlong P (e, false) : ℤ)) e =
    2 * ((countBelow P (e, false) (x e) : ℤ) - countBelow P (e, false) 0) := by
  have hedge : ∀ d : E × Bool, countAlong P (d.1, false) = countAlong P d := by
    rintro ⟨e, b⟩
    cases b
    · rfl
    · exact (countAlong_otherEnd hP (e, false)).symm
  have key : ∀ g : E × Bool, endShear Γ (fun e => (countAlong P (e, false) : ℤ)) g =
      (countBelow P g (x g.1) : ℤ) - countBelow P (otherEnd g) 0 := by
    intro g
    obtain ⟨d, rfl⟩ := Γ.left.surjective g
    have e0 : Γ.left (otherEnd (Γ.left d)) = Γ.right d := by
      apply Γ.rot.injective
      rw [rot_left, otherEnd_otherEnd_eq, right_apply]
      apply Γ.rot.injective
      rw [← rot_left Γ d, Γ.rot_rot_rot]
    have h1 := countFrom_right hP d
    have h2 := countBelow_left hP (otherEnd (Γ.left d))
    rw [e0] at h2
    have h3 := countBelow_left hP d
    have h4 := countBelow_add_countFrom P (Γ.right d) (x (Γ.right d).1)
    have h5 := countBelow_add_countFrom P d 0
    unfold endShear
    rw [rot_left, ← right_apply]
    simp only [hedge, countAlong_otherEnd hP]
    omega
  rw [shear_eq_endShear, key, key]
  have h1 := countFrom_otherEnd hP (e, false) 0
  have h2 := countFrom_otherEnd hP (e, false) (x e)
  have h3 := countBelow_add_countFrom P (otherEnd (e, false)) 0
  have h4 := countBelow_add_countFrom P (otherEnd (e, false)) (x e)
  simp only [sub_zero, sub_self] at h1 h2
  rw [show ((e, true) : E × Bool) = otherEnd (e, false) from rfl, otherEnd_otherEnd_eq]
  rw [show ((e, false) : E × Bool).1 = e from rfl,
    show (otherEnd (e, false) : E × Bool).1 = e from rfl] at *
  omega

end Balance

/-- **The splitting at a straight point.** -/
theorem isSplit_of_straight (l : XTropicalPoint Γ) (hD : ∀ p, 0 ≤ l.holeSum p)
    (hst : ∀ t ∈ l.initial, l.lastTime t = 0) {P : Finset ((E × Bool) × ℤ)}
    (hP : ∀ p, p ∈ P ↔ IsClosedPiece Γ l.coord p) :
    ∃ u, IsSplit Γ l.coord (fun e => (countAlong P (e, false) : ℤ)) u := by
  classical
  set v : E → ℤ := fun e =>
    (countBelow P (e, false) (l.coord e) : ℤ) - countBelow P (e, false) 0
  have hcase : ∀ e, v e = l.coord e ∨ (v e = 0 ∧ 0 ≤ l.coord e ∧ countAlong P (e, false) = 0) := by
    intro e
    by_cases hall : ∀ j, l.IsSwitch ((e, false), j) → ((e, false), j) ∈ P
    · left
      have hsplit : ∀ c c' : ℤ, c ≤ c' → (∀ j, c ≤ j → j < c' → ((e, false), j) ∈ P) →
          (countBelow P (e, false) c' : ℤ) = countBelow P (e, false) c + (c' - c) := by
        intro c c' hcc hmem
        have hU : P.filter (fun p => p.1 = (e, false) ∧ p.2 < c') =
            P.filter (fun p => p.1 = (e, false) ∧ p.2 < c) ∪
              (Finset.Ico c c').image (Prod.mk (e, false)) := by
          ext ⟨d, j⟩
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_Ico,
            Prod.mk.injEq]
          constructor
          · rintro ⟨h1, h2, h3⟩
            rcases lt_or_ge j c with h | h
            · exact Or.inl ⟨h1, h2, h⟩
            · exact Or.inr ⟨j, ⟨h, h3⟩, h2.symm, rfl⟩
          · rintro (⟨h1, h2, h3⟩ | ⟨j', ⟨h1, h2⟩, rfl, rfl⟩)
            · exact ⟨h1, h2, by omega⟩
            · exact ⟨hmem _ h1 h2, rfl, h2⟩
        unfold countBelow
        rw [hU, Finset.card_union_of_disjoint, Finset.card_image_of_injective _
          (fun a b h => (Prod.mk.inj h).2), Int.card_Ico]
        · push_cast
          omega
        · refine Finset.disjoint_left.2 fun p hp hp' => ?_
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp'
          simp only [Finset.mem_filter, Finset.mem_Ico] at hp hj
          omega
      rcases le_total 0 (l.coord e) with h | h
      · have := hsplit 0 (l.coord e) h fun j h1 h2 => hall j (Or.inl ⟨h1, h2⟩)
        simp only [v]
        omega
      · have := hsplit (l.coord e) 0 h fun j h1 h2 => hall j (Or.inr ⟨h1, h2⟩)
        simp only [v]
        omega
    · right
      push Not at hall
      obtain ⟨j, hsw, hj⟩ := hall
      set s : (E × Bool) × ℤ := ((e, false), j) with hs
      rcases mem_closed_or_exists_initial l hsw with hc | ⟨t, ht, T, hT⟩
      · exact absurd ((hP s).2 (isClosedPiece_of_isSwitch hsw ((mem_closed_iff l s).1 hc).2)) hj
      obtain ⟨-, hlast⟩ := lastTime_spec l ht
      rw [show l.lastSwitch t = l.next^[l.lastTime t] t from rfl, hst t ht] at hlast
      obtain rfl : T = 0 := by
        by_contra hT0
        refine hlast (T - 1) ?_
        simp only [iterate_zero_apply]
        rw [show T - 1 + 1 = T by omega, hT]
        exact hsw
      obtain rfl : t = s := hT
      obtain ⟨h0, h1⟩ := initial_mainLR l hD ht
      simp only [hs] at h0 h1
      have hright : ∀ q : (E × Bool) × ℤ, 0 ≤ q.2 → (∀ n, ¬ l.IsSwitch (l.next^[n + 1] q)) →
          ∀ n, 0 ≤ ((leafNext Γ l.coord)^[n] q).2 := fun q hq hquiet n =>
        ((quiet_iff_sign (l := l)).1 hquiet).elim (fun h => absurd (h 0) (not_lt.2 hq))
          fun h => h n
      have hnone : countAlong P (e, false) = 0 := by
        refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p hp hd => ?_)
        have hcp := (hP p).1 hp
        rcases le_or_gt j p.2 with hle | hlt
        · obtain ⟨n, hn⟩ := hcp.2.1
          exact absurd (iterate_nonneg_above (q := s) hd hle (hright s h0 fun n => hlast n) n)
            (not_le.2 hn)
        · obtain ⟨n, hn⟩ := hcp.rev.2.1
          refine absurd (iterate_nonneg_above (q := l.rev s) ?_ ?_ (hright (l.rev s) ?_
            ((mem_initial_iff l s).1 ht).2) n) (not_le.2 hn)
          · simp [XTropicalPoint.rev, hs, hd]
          · simp only [XTropicalPoint.rev, XTropicalPoint.ofCoord, hs, hd]
            omega
          · simp only [XTropicalPoint.rev, hs]
            omega
      refine ⟨?_, by omega, hnone⟩
      have h2 := countBelow_add_countFrom P (e, false) (l.coord e)
      have h3 := countBelow_add_countFrom P (e, false) 0
      simp only [v]
      omega
  refine ⟨l.coord - v, ?_, hasNonnegCorners_countAlong hP, fun e => ?_, fun e => ?_⟩
  · funext e
    rw [shear_countAlong hP e, sub_sub_cancel, Pi.smul_apply, smul_eq_mul]
  · rcases hcase e with h | ⟨h, h0, -⟩ <;> simp only [Pi.sub_apply, h] <;> omega
  · rcases hcase e with h | ⟨-, -, h0⟩
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h0])

end ConjectureProofs.FGDuality.AtomicX
