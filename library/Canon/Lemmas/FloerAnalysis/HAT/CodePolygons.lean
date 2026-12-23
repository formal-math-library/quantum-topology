/-
The empty bigons and squares of a nice code are its non-negative domains of index one.
-/
import Canon.Lemmas.FloerAnalysis.HAT.CodeDarts

/-!
# The polygons of a nice code are its domains of index one

In an admissible nice code a union of faces is an empty embedded bigon or square exactly when it
is the support of a non-negative domain of index one, and then the domain takes the values zero
and one only.  Both directions develop the domain from a corner into a rectangle, on the darts or
on a double cover branched in the bigon; so nothing about the topology of the surface enters.

## Main result

* `FloerAnalysis.CodeDarts.polygonCount_eq_ncard`: the count of polygons is a count of domains.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.CodeDarts

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} (hc : IsDartCode edge circ)

/-! ### A rectangle over the code -/

section Cover

variable {H : Type*} {N : DartMap H} {π : H → Fin m × ZMod 4}
  (hrot : ∀ a, π (N.rot a) = (codeMap hc).rot (π a))
  (hflip : ∀ a, π (N.flip a) = (codeMap hc).flip (π a))
  {h : H} {L n : ℕ}

include hrot hflip in
/-- Developing commutes with the projection to the code. -/
theorem map_pos (a : H) (i s : ℕ) : π (N.pos a i s) = (codeMap hc).pos (π a) i s := by
  induction s with
  | zero =>
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [DartMap.pos_succ_left, DartMap.pos_succ_left, DartMap.east_apply, hrot, hrot, hflip, ih,
        ← DartMap.east_apply]
  | succ s ih =>
    rw [DartMap.pos_succ_right, DartMap.pos_succ_right, DartMap.north_apply, hrot, hflip, hrot, ih,
      ← DartMap.north_apply]

/-- The crossings of a column lie on one circle. -/
theorem circ_column (k : Fin m × ZMod 4) (i s : ℕ) :
    circ (((codeMap hc).pos k i s).1, !endColour k) =
      circ (((codeMap hc).pos k i 0).1, !endColour k) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [DartMap.pos_succ_right]
    have h := circ_north hc ((codeMap hc).pos k i s)
    rw [show endColour ((codeMap hc).pos k i s) = endColour k from
      DartMap.colour_pos (codeMap hc) k i s] at h
    exact h.trans ih

include hrot hflip in
/-- The crossings of a row of a rectangle lie on one circle. -/
theorem circ_row (hR : N.Rectangle h L n) {i s : ℕ} (hi : i ≤ L) (hs : s ≤ n) :
    circ (((codeMap hc).pos (π h) i s).1, endColour (π h)) =
      circ (((codeMap hc).pos (π h) 0 s).1, endColour (π h)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he : (codeMap hc).east ((codeMap hc).pos (π h) i s) =
        (codeMap hc).pos (π h) (i + 1) s := by
      rw [← map_pos hc hrot hflip, ← map_pos hc hrot hflip, ← hR.east_pos i hi s hs,
        DartMap.east_apply, DartMap.east_apply, hrot, hrot, hflip]
    have h' := circ_east hc ((codeMap hc).pos (π h) i s)
    rw [he, show endColour ((codeMap hc).pos (π h) i s) = endColour (π h) from
      DartMap.colour_pos (codeMap hc) (π h) i s] at h'
    exact h'.trans (ih (Nat.le_of_succ_le hi))

include hrot in
/-- The coefficients at a vertex of a rectangle over a domain. -/
theorem apply_vertex (hR : N.Rectangle h L n) {D : Fin m × ZMod 4 → ℤ}
    (hD : ∀ a, D (π a) = N.indicator h L n a) {i s : ℕ} (hi : i ≤ L) (hs : s ≤ n) :
    D (π (N.pos h i s)) = (if i < L ∧ s < n then 1 else 0) ∧
    D ((codeMap hc).rot (π (N.pos h i s))) = (if 0 < i ∧ s < n then 1 else 0) ∧
    D ((codeMap hc).rot ((codeMap hc).rot (π (N.pos h i s)))) =
      (if 0 < i ∧ 0 < s then 1 else 0) ∧
    D ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).rot (π (N.pos h i s))))) =
      (if i < L ∧ 0 < s then 1 else 0) := by
  simp only [← hrot, hD]
  exact hR.indicator_pos hi hs

include hrot hflip in
/-- **A common point of the two generators meets no side of a developed rectangle.**  The circle
along a side carries a corner, which would be a second point of a generator on that circle. -/
theorem eq_zero_of_mem_both (hR : N.Rectangle h L n) {x y : Finset (Fin m)}
    (hx : IsGenerator circ x) (hy : IsGenerator circ y) {D : Fin m × ZMod 4 → ℤ}
    (hdom : HeegaardFloer.IsDomain edge P D x y) (hsurj : Surjective π)
    (hD : ∀ a, D (π a) = N.indicator h L n a) {p : Fin m} (hpx : p ∈ x) (hpy : p ∈ y)
    {j₁ : ZMod 4} (hp : D (p, j₁) ≠ 1) (j : ZMod 4) : D (p, j) = 0 := by
  by_contra hne
  obtain ⟨a, ha⟩ := hsurj (p, j)
  have hpos : N.indicator h L n a ≠ 0 := by rw [← hD a, ha]; exact hne
  obtain ⟨i, hi, s, hs, hat⟩ : ∃ i, i ≤ L ∧ ∃ s, s ≤ n ∧
      (codeMap hc).AtVertex (π (N.pos h i s)) (π a) := by
    rw [DartMap.indicator] at hpos
    split_ifs at hpos with hex
    swap
    · exact absurd rfl hpos
    obtain ⟨i, hi, s, hs, e | e | e | e⟩ := hex <;> subst e <;> (try simp only [hrot])
    · exact ⟨i, hi.le, s, hs.le, Or.inl rfl⟩
    · exact ⟨i + 1, hi, s, hs.le, Or.inr (Or.inl rfl)⟩
    · exact ⟨i + 1, hi, s + 1, hs, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨i, hi.le, s + 1, hs, Or.inr (Or.inr (Or.inr rfl))⟩
  have hq : (π (N.pos h i s)).1 = p := by
    have := (atVertex_iff hc _ _).1 hat
    rw [ha] at this
    exact this.symm
  -- a corner of the rectangle is in exactly one generator
  have hcorner : ∀ i' s', (i' = 0 ∨ i' = L) → (s' = 0 ∨ s' = n) →
      ¬ (((codeMap hc).pos (π h) i' s').1 ∈ x ↔ ((codeMap hc).pos (π h) i' s').1 ∈ y) := by
    intro i' s' hi' hs' hiff
    have hb := (balanced_and_defect hc hdom _).1 hiff
    obtain ⟨v0, v1, v2, v3⟩ :=
      apply_vertex hc hrot hR hD (by omega : i' ≤ L) (by omega : s' ≤ n)
    rw [← map_pos hc hrot hflip] at hb
    rw [DartMap.Balanced, v0, v1, v2, v3] at hb
    have := hR.width_pos
    have := hR.height_pos
    split_ifs at hb <;> omega
  -- and so shares no circle with `p`
  have hfar : ∀ (c : Bool) (q : Fin m), ¬ (q ∈ x ↔ q ∈ y) → circ (q, c) ≠ circ (p, c) := by
    intro c q hq' e
    rcases Classical.em (q ∈ x) with hqx | hqx
    · exact hq' (by rw [eq_of_circ_eq hx hpx hqx e]; exact iff_of_true hpx hpy)
    · have hqy : q ∈ y := by tauto
      exact hqx (by rw [eq_of_circ_eq hy hpy hqy e]; exact hpx)
  have hb := (balanced_and_defect hc hdom (π (N.pos h i s))).1
    (by rw [hq]; exact iff_of_true hpx hpy)
  obtain ⟨v0, v1, v2, v3⟩ := apply_vertex hc hrot hR hD hi hs
  rw [DartMap.Balanced, v0, v1, v2, v3] at hb
  have hnotfull : ¬ (0 < i ∧ i < L ∧ 0 < s ∧ s < n) := by
    rintro ⟨h1, h2, h3, h4⟩
    apply hp
    rcases (atVertex_iff hc (π (N.pos h i s)) (p, j₁)).2 hq.symm with e | e | e | e <;>
      simp only [e, v0, v1, v2, v3, h1, h2, h3, h4, and_self, if_true]
  rw [map_pos hc hrot hflip] at hq
  have := hR.width_pos
  have := hR.height_pos
  by_cases hside : i = 0 ∨ i = L
  · exact hfar _ _ (hcorner i 0 hside (Or.inl rfl))
      (by rw [← circ_column hc (π h) i s, hq])
  · have hs' : s = 0 ∨ s = n := by omega
    exact hfar _ _ (hcorner 0 s (Or.inl rfl) hs')
      (by rw [← circ_row hc hrot hflip hR hi hs, hq])

include hrot hflip in
/-- **A developed rectangle is connected.**  A union of circuits inside the support of the domain
that is closed under neighbours in the support and holds the first corner is the support. -/
theorem support_subset (hR : N.Rectangle h L n) {D : Fin m × ZMod 4 → ℤ}
    (hsurj : Surjective π) (hD : ∀ a, D (π a) = N.indicator h L n a)
    {S T : Finset (Fin m × ZMod 4)} (hS : ∀ d, d ∈ S ↔ D d ≠ 0) (h0 : π h ∈ T)
    (hN : ∀ d ∈ S, (d.1, d.2 + 1) ∈ T ∨ (d.1, d.2 - 1) ∈ T → d ∈ T)
    (hF : ∀ d, faceNext edge d ∈ T ↔ d ∈ T) : S ⊆ T := by
  have hM : ∀ d, (codeMap hc).next d ∈ T ↔ d ∈ T := fun d => by rw [codeMap_next]; exact hF d
  have hnext : ∀ a, π (N.next a) = (codeMap hc).next (π a) := fun a => by
    rw [DartMap.next_apply, DartMap.next_apply, hrot, hrot, hrot, hflip]
  have hsquare : ∀ i < L, ∀ s < n,
      N.next (N.pos h i s) = N.rot (N.pos h (i + 1) s) ∧
      N.next (N.rot (N.rot (N.pos h (i + 1) (s + 1)))) =
        N.rot (N.rot (N.rot (N.pos h i (s + 1)))) ∧
      N.next (N.rot (N.rot (N.rot (N.pos h i (s + 1))))) = N.pos h i s := by
    intro i hi s hs
    refine ⟨?_, ?_, ?_⟩
    · rw [DartMap.next_eq_rot_east, hR.east_pos i hi s hs.le]
    · rw [← hR.east_pos i hi (s + 1) hs]
      simp only [DartMap.next_apply, DartMap.east_apply, N.rot_four, N.flip_flip]
    · simp only [DartMap.pos_succ_right, DartMap.next_apply, DartMap.north_apply, N.rot_four,
        N.flip_flip]
  have hmemS : ∀ i < L, ∀ s < n, π (N.pos h i s) ∈ S := fun i hi s hs => by
    rw [hS, hD, (hR.indicator_pos hi.le hs.le).1, if_pos ⟨hi, hs⟩]
    exact one_ne_zero
  have hT : ∀ s < n, ∀ i < L, π (N.pos h i s) ∈ T := by
    intro s
    induction s with
    | zero =>
      intro _ i
      induction i with
      | zero => exact fun _ => h0
      | succ i ih =>
        intro hi
        have h1 := (hM _).2 (ih (Nat.lt_of_succ_lt hi))
        rw [← hnext, (hsquare i (Nat.lt_of_succ_lt hi) 0 hR.height_pos).1, hrot] at h1
        exact hN _ (hmemS _ hi _ hR.height_pos) (Or.inl h1)
    | succ s ih =>
      intro hs i hi
      have h1 : (codeMap hc).next (π (N.rot (N.rot (N.rot (N.pos h i (s + 1)))))) ∈ T := by
        rw [← hnext, (hsquare i hi s (Nat.lt_of_succ_lt hs)).2.2]
        exact ih (Nat.lt_of_succ_lt hs) i hi
      rw [hM, hrot, hrot, hrot, codeMap_rot_rot_rot] at h1
      refine hN _ (hmemS _ hi _ hs) (Or.inr ?_)
      have e3 : ∀ j : ZMod 4, j + 3 = j - 1 := by decide
      rwa [e3] at h1
  intro d hd
  obtain ⟨a, rfl⟩ := hsurj d
  rw [hS, hD, DartMap.indicator] at hd
  split_ifs at hd with hex
  swap
  · exact absurd rfl hd
  obtain ⟨i, hi, s, hs, e | e | e | e⟩ := hex <;> subst e
  · exact hT s hs i hi
  · rw [← (hsquare i hi s hs).1, hnext, hM]
    exact hT s hs i hi
  · rw [← hM, ← hnext, (hsquare i hi s hs).2.1, ← hM, ← hnext, (hsquare i hi s hs).2.2]
    exact hT s hs i hi
  · rw [← hM, ← hnext, (hsquare i hi s hs).2.2]
    exact hT s hs i hi

end Cover

/-! ### The indicator of a set of corners -/

variable {x y : Finset (Fin m)}

/-- The function that is one on a set of corners and zero elsewhere. -/
def ind (S : Finset (Fin m × ZMod 4)) (d : Fin m × ZMod 4) : ℤ :=
  if d ∈ S then 1 else 0

theorem ind_nonneg (S : Finset (Fin m × ZMod 4)) (d : Fin m × ZMod 4) : 0 ≤ ind S d := by
  unfold ind; split_ifs <;> omega

theorem ind_ne_zero {S : Finset (Fin m × ZMod 4)} {d : Fin m × ZMod 4} :
    ind S d ≠ 0 ↔ d ∈ S := by
  unfold ind; split_ifs with h <;> simp [h]

/-- At a crossing without triples and opposite pairs of corners, there is one corner exactly
when the crossing is in one of the two tuples only. -/
theorem cornerCount_eq_one_iff {S : Finset (Fin m × ZMod 4)}
    (hdom : HeegaardFloer.IsDomain edge P (ind S) x y) {p : Fin m} (h3 : cornerCount S p ≠ 3)
    (hopp : ∀ j, (p, j) ∈ S → (p, j + 2) ∈ S → (p, j + 1) ∈ S ∨ (p, j + 3) ∈ S) :
    cornerCount S p = 1 ↔ ¬ (p ∈ x ↔ p ∈ y) := by
  have key : ∀ T : Finset (ZMod 4), T.card ≠ 3 →
      (∀ j, j ∈ T → j + 2 ∈ T → j + 1 ∈ T ∨ j + 3 ∈ T) →
      (T.card = 1 ↔ (if 1 ∈ T then 1 else 0) + (if 3 ∈ T then 1 else 0) ≠
        (if 0 ∈ T then 1 else 0) + (if 2 ∈ T then (1 : ℕ) else 0)) := by decide
  have h := key (univ.filter fun j => (p, j) ∈ S) h3 fun j => by simpa using hopp j
  have hp := hdom.2.2 p
  simp only [cornerCount] at *
  simp only [mem_filter, mem_univ, true_and] at h
  simp only [ind] at hp
  rw [h]
  by_cases hx : p ∈ x <;> by_cases hy : p ∈ y <;> by_cases h0 : (p, 0) ∈ S <;>
    by_cases h1 : (p, 1) ∈ S <;> by_cases h2 : (p, 2) ∈ S <;> by_cases h3 : (p, 3) ∈ S <;>
    simp [hx, hy, h0, h1, h2, h3] at hp ⊢

/-- A sum of an indicator over the corners at the crossings with a property. -/
theorem sum_ind_filter (S : Finset (Fin m × ZMod 4)) (Q : Fin m → Prop) [DecidablePred Q]
    {_ : DecidablePred fun d : Fin m × ZMod 4 => Q d.1} :
    ∑ d with Q d.1, ind S d = ((∑ p, if Q p then cornerCount S p else 0 : ℕ) : ℤ) := by
  simp only [ind]
  rw [sum_boole, filter_filter, card_filter_prod]
  norm_cast
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : Q p <;> simp [hp, cornerCount]

/-- Four times the index of an indicator whose corners are the points in one tuple and that
avoids the common points. -/
theorem indexSum_ind {S : Finset (Fin m × ZMod 4)}
    (hone : ∀ p, cornerCount S p = 1 ↔ ¬ (p ∈ x ↔ p ∈ y))
    (hboth : ∀ p ∈ x, p ∈ y → cornerCount S p = 0) :
    DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) (ind S) =
      (((S.filter fun d => faceNext edge (faceNext edge d) = d).card +
        (univ.filter fun p => cornerCount S p = 1).card : ℕ) : ℤ) := by
  classical
  have hbigon : ∑ d with (codeMap hc).next ((codeMap hc).next d) = d, ind S d =
      ((S.filter fun d => faceNext edge (faceNext edge d) = d).card : ℤ) := by
    simp only [ind, codeMap_next]
    rw [sum_boole, filter_filter]
    norm_cast
    congr 1
    ext d
    simp [and_comm]
  rw [DartMap.indexSum]
  rw [add_assoc, Nat.cast_add]
  congr 1
  · convert hbigon
  rw [sum_ind_filter S (· ∈ x), sum_ind_filter S (· ∈ y), ← Nat.cast_add, ← sum_add_distrib,
    card_filter]
  norm_cast
  refine sum_congr rfl fun p _ => ?_
  have h1 := hone p
  have h2 := hboth p
  by_cases hx : p ∈ x <;> by_cases hy : p ∈ y <;> simp [hx, hy] at h1 h2 ⊢ <;> simp [h1, h2]

/-- A function on corners balanced at every crossing that is constant on circuits and vanishes
on the basepoint is a periodic domain. -/
theorem isDomain_empty_of_balanced {f : Fin m × ZMod 4 → ℤ}
    (hf : ∀ d, f (faceNext edge d) = f d) (hP : ∀ d ∈ P, f d = 0)
    (hb : ∀ d, (codeMap hc).Balanced f d) : HeegaardFloer.IsDomain edge P f ∅ ∅ := by
  refine ⟨hf, hP, fun p => ?_⟩
  have h := hb (p, 1)
  rw [DartMap.Balanced, codeMap_rot_rot_rot, codeMap_rot_rot, codeMap_rot,
    show (1 : ZMod 4) + 2 = 3 from by decide, show (1 : ZMod 4) + 1 = 2 from by decide,
    show (1 : ZMod 4) + 3 = 0 from by decide] at h
  simp only [notMem_empty, if_false, sub_zero]
  linarith

/-! ### From polygons to domains -/

open Classical in
include hc in
/-- A domain of squares with four units at its corners is, in an admissible code, the indicator of
the rectangle at one of them: what is left is periodic and not negative. -/
theorem exists_rectangle_of_squares (hadm : IsAdmissibleCode edge P) {D : Fin m × ZMod 4 → ℤ}
    (hdom : HeegaardFloer.IsDomain edge P D x y)
    (hS : DartMap.IsSquareDomain (codeMap hc) (fun d => ¬ (d.1 ∈ x ↔ d.1 ∈ y)) D)
    (hfour : ∑ d : Fin m × ZMod 4 with ¬ (d.1 ∈ x ↔ d.1 ∈ y), D d ≤ 4) {k : Fin m × ZMod 4}
    (hk : ¬ (k.1 ∈ x ↔ k.1 ∈ y)) (hkt : (codeMap hc).IsTip D k) :
    ∃ L n, (codeMap hc).Rectangle k L n ∧ ∀ d, D d = (codeMap hc).indicator k L n d := by
  obtain ⟨L, n, hR, hle, -, hrest, -⟩ :=
    DartMap.exists_rectangle_balanced_sub hS (by convert hfour) hk hkt
  have hper : HeegaardFloer.IsDomain edge P (D - (codeMap hc).indicator k L n) ∅ ∅ := by
    refine isDomain_empty_of_balanced hc (fun d => ?_) (fun d hd => ?_) hrest
    · rw [Pi.sub_apply, Pi.sub_apply, hdom.1, ← codeMap_next hc, hR.next_indicator]
    · have h1 := hle d
      have h2 : 0 ≤ (codeMap hc).indicator k L n d := by
        rw [DartMap.indicator]; split_ifs <;> omega
      rw [Pi.sub_apply]
      linarith [hdom.2.1 d hd]
  exact ⟨L, n, hR, fun d => sub_eq_zero.1
    (hadm _ hper (fun d => sub_nonneg.2 (hle d)) d)⟩

open Classical in
include hc in
/-- A domain with one bigon and two units at its corners is, in an admissible code, covered by the
indicator of a rectangle of the double cover cut along the bigon. -/
theorem exists_rectangle_of_bigon (hadm : IsAdmissibleCode edge P) {D : Fin m × ZMod 4 → ℤ}
    (hdom : HeegaardFloer.IsDomain edge P D x y) (hnn : ∀ d, 0 ≤ D d)
    {b : Fin m × ZMod 4} (hb : (codeMap hc).next ((codeMap hc).next b) = b) (hb0 : 0 < D b)
    (hsq : ∀ d, 0 < D d → (codeMap hc).IsSquareAt d ∨ d = b ∨ d = (codeMap hc).next b)
    (htip : ∀ d : Fin m × ZMod 4, ¬ (d.1 ∈ x ↔ d.1 ∈ y) →
      ∃ q, (codeMap hc).AtVertex d q ∧ (codeMap hc).IsTip D q)
    (htwo : ∑ d : Fin m × ZMod 4 with ¬ (d.1 ∈ x ↔ d.1 ∈ y), D d ≤ 2) {k : Fin m × ZMod 4}
    (hk : ¬ (k.1 ∈ x ↔ k.1 ∈ y)) (hkt : (codeMap hc).IsTip D k) :
    ∃ (c : Fin m × ZMod 4 → ZMod 2) (hcf : ∀ d, c ((codeMap hc).flip d) = c d) (L n : ℕ),
      DartMap.Rectangle ((codeMap hc).doubleCover c hcf) (k, 0) L n ∧
        ∀ a : (Fin m × ZMod 4) × ZMod 2,
          D a.1 = ((codeMap hc).doubleCover c hcf).indicator (k, 0) L n a := by
  have hface : (codeMap hc).IsFaceConstant D := fun d => by rw [codeMap_next, hdom.1]
  obtain ⟨c, hcf, hcsq, -⟩ := DartMap.exists_branchCut hface hb hb0 hsq hnn
  refine ⟨c, hcf, ?_⟩
  set N := (codeMap hc).doubleCover c hcf with hN
  have hS : DartMap.IsSquareDomain N (fun a => ¬ (a.1.1 ∈ x ↔ a.1.1 ∈ y)) (fun a => D a.1) :=
    ⟨fun a => hface a.1, fun a => hnn a.1, hcsq, fun _ => Iff.rfl,
      fun a ha => (balanced_and_defect hc hdom a.1).1 (not_not.1 ha), fun a ha => by
        obtain ⟨q, hq, hqt⟩ := htip a.1 ha
        have up : ∀ r, (codeMap hc).IsTip D r → N.IsTip (fun a => D a.1) (r, a.2) :=
          fun r hr => hr
        rcases hq with e | e | e | e <;> subst e
        exacts [Or.inl (up _ hqt), Or.inr (Or.inl (up _ hqt)),
          Or.inr (Or.inr (Or.inl (up _ hqt))), Or.inr (Or.inr (Or.inr (up _ hqt)))]⟩
  have hfour : ∑ a : (Fin m × ZMod 4) × ZMod 2 with ¬ (a.1.1 ∈ x ↔ a.1.1 ∈ y), D a.1 ≤ 4 := by
    rw [sum_filter, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_sum, ← sum_filter]
    push_cast
    linarith
  obtain ⟨L, n, hR, hle, -, hrest, -⟩ :=
    DartMap.exists_rectangle_balanced_sub hS (by convert hfour) (h := (k, 0)) hk hkt
  refine ⟨L, n, hR, ?_⟩
  generalize hI : N.indicator (k, 0) L n = I at hle hrest ⊢
  have hInn : ∀ a, 0 ≤ I a := fun a => by
    rw [← hI, DartMap.indicator]; split_ifs <;> omega
  have hInext : ∀ d r, I ((codeMap hc).next d, r + c d) = I (d, r) := fun d r => by
    rw [← hI]; exact hR.next_indicator (d, r)
  have hrot : ∀ a, N.rot a = ((codeMap hc).rot a.1, a.2) := fun _ => rfl
  have h2 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  have hper : HeegaardFloer.IsDomain edge P (fun d => 2 * D d - (I (d, 0) + I (d, 1))) ∅ ∅ := by
    refine isDomain_empty_of_balanced hc (fun d => ?_) (fun d hd => ?_) fun d => ?_
    · have k0 := hInext d 0
      have k1 := hInext d 1
      rw [← codeMap_next hc, hface d]
      rcases h2 (c d) with e | e <;> rw [e] at k0 k1
      · rw [add_zero] at k0 k1; rw [k0, k1]
      · rw [zero_add] at k0
        rw [show (1 : ZMod 2) + 1 = 0 from by decide] at k1
        rw [k0, k1]
        ring
    · have := hle (d, 0)
      have := hle (d, 1)
      have := hInn (d, 0)
      have := hInn (d, 1)
      have := hdom.2.1 d hd
      dsimp only at *
      omega
    · have b0 := hrest (d, 0)
      have b1 := hrest (d, 1)
      simp only [DartMap.Balanced, Pi.sub_apply, hrot] at b0 b1 ⊢
      linarith
  intro a
  obtain ⟨d, r⟩ := a
  have h1 : (0 : ℤ) = 2 * D d - (I (d, 0) + I (d, 1)) := (hadm _ hper (fun e => by
    have := hle (e, 0)
    have := hle (e, 1)
    dsimp only at *
    omega) d).symm
  have h3 := hle (d, 0)
  have h4 := hle (d, 1)
  dsimp only at h3 h4 ⊢
  rcases h2 r with rfl | rfl <;> omega

include hc in
/-- **An empty bigon or square of an admissible nice code has index one.** -/
theorem indexSum_eq_four (hnice : HasBigonSquareFaces edge P) (hadm : IsAdmissibleCode edge P)
    (hx : IsGenerator circ x) (hy : IsGenerator circ y) {S : Finset (Fin m × ZMod 4)}
    (hS : HeegaardFloer.IsEmptyPolygon edge P 1 S x y ∨
      HeegaardFloer.IsEmptyPolygon edge P 2 S x y) :
    DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) (ind S) = 4 := by
  classical
  obtain ⟨hdom, hn1, h3, hint, hchi, hopp, -⟩ : HeegaardFloer.IsDomain edge P (ind S) x y ∧
      (0 < (univ.filter fun p => cornerCount S p = 1).card ∧
        Even (univ.filter fun p => cornerCount S p = 1).card) ∧
      (∀ p, cornerCount S p ≠ 3) ∧ (∀ p, p ∈ x ∪ y → cornerCount S p ≠ 4) ∧
      IsEmbeddedDisc edge S := by
    rcases hS with ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ <;>
      exact ⟨a, ⟨by omega, by rw [b]; exact even_two_mul _⟩, c, d, e⟩
  have hclosed : ∀ d, faceNext edge d ∈ S ↔ d ∈ S := fun d => by
    rw [← ind_ne_zero, ← ind_ne_zero, hdom.1]
  have hoff : ∀ d ∈ S, d ∉ P := fun d hd hP => ind_ne_zero.2 hd (hdom.2.1 d hP)
  have heul := (euler_eq_iff hc hclosed (fun d hd => hnice d (hoff d hd)) h3 hopp).1 hchi
  have hone := fun p => cornerCount_eq_one_iff hdom (h3 p) (hopp p)
  have htip : ∀ d : Fin m × ZMod 4, ¬ (d.1 ∈ x ↔ d.1 ∈ y) →
      ∃ q, (codeMap hc).AtVertex d q ∧ (codeMap hc).IsTip (ind S) q := by
    intro d hd
    obtain ⟨j, hj⟩ := card_eq_one.1 ((hone d.1).2 hd)
    have hj' : ∀ i, (d.1, i) ∈ S ↔ i = j := fun i => by simpa using Finset.ext_iff.1 hj i
    have hne : ∀ j : ZMod 4, j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 3 ≠ j := by decide
    refine ⟨(d.1, j), (atVertex_iff hc _ _).2 rfl, ?_⟩
    rw [DartMap.IsTip, codeMap_rot_rot_rot, codeMap_rot_rot, codeMap_rot]
    simp [ind, hj', hne j]
  obtain ⟨k₀, hk₀, hk₀t⟩ : ∃ k₀ : Fin m × ZMod 4,
      ¬ (k₀.1 ∈ x ↔ k₀.1 ∈ y) ∧ (codeMap hc).IsTip (ind S) k₀ := by
    obtain ⟨p₀, hp₀⟩ := card_pos.1 hn1.1
    obtain ⟨q, hq, hqt⟩ := htip (p₀, 0) ((hone p₀).1 (mem_filter.1 hp₀).2)
    refine ⟨q, ?_, hqt⟩
    rw [(atVertex_iff hc _ _).1 hq]
    exact (hone p₀).1 (mem_filter.1 hp₀).2
  have hsum : ∑ d : Fin m × ZMod 4 with ¬ (d.1 ∈ x ↔ d.1 ∈ y), ind S d =
      ((univ.filter fun p => cornerCount S p = 1).card : ℤ) := by
    rw [sum_ind_filter S fun p => ¬ (p ∈ x ↔ p ∈ y), card_filter]
    norm_cast
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : cornerCount S p = 1
    · rw [if_pos ((hone p).1 hp), if_pos hp, hp]
    · rw [if_neg (mt (hone p).2 hp), if_neg hp]
  have hboth : ∀ p ∈ x, p ∈ y → cornerCount S p = 0 := by
    intro p hpx hpy
    obtain ⟨j₁, hj₁⟩ : ∃ j, (p, j) ∉ S := by
      by_contra! hall
      exact hint p (mem_union_left _ hpx) (by simp [cornerCount, hall])
    suffices h : ∀ j, ind S (p, j) = 0 by
      simp only [cornerCount, card_eq_zero, filter_eq_empty_iff]
      exact fun j _ hj => ind_ne_zero.2 hj (h j)
    have hj₁' : ind S (p, j₁) ≠ 1 := by simp [ind, hj₁]
    have hnext : ∀ d, (codeMap hc).next ((codeMap hc).next d) = d ↔
        faceNext edge (faceNext edge d) = d := fun d => by rw [codeMap_next, codeMap_next]
    rcases (S.filter fun d => faceNext edge (faceNext edge d) = d).eq_empty_or_nonempty with
      hB | ⟨b, hb⟩
    · have hSq : DartMap.IsSquareDomain (codeMap hc) (fun d => ¬ (d.1 ∈ x ↔ d.1 ∈ y)) (ind S) :=
        ⟨fun d => by rw [codeMap_next, hdom.1], ind_nonneg S, fun d hd =>
          (isSquareAt_or_next_next hc hnice (hoff d (ind_ne_zero.1 hd.ne'))).resolve_right
            fun e => eq_empty_iff_forall_notMem.1 hB d (mem_filter.2
              ⟨ind_ne_zero.1 hd.ne', (hnext d).1 e⟩),
          fun _ => Iff.rfl, fun d hd => (balanced_and_defect hc hdom d).1 (not_not.1 hd),
          fun d hd => by
            obtain ⟨q, hq, hqt⟩ := htip d hd
            rcases hq with e | e | e | e <;> subst e <;> simp [hqt]⟩
      obtain ⟨L, n, hR, hD⟩ :=
        exists_rectangle_of_squares hc hadm hdom hSq (by convert hsum.trans_le ?_; omega) hk₀ hk₀t
      exact eq_zero_of_mem_both hc (N := codeMap hc) (π := id) (fun _ => rfl) (fun _ => rfl) hR hx
        hy hdom surjective_id hD hpx hpy hj₁'
    · obtain ⟨hbS, hb2⟩ := mem_filter.1 hb
      obtain ⟨r, hr⟩ := hn1.2
      have hn1' := hn1.1
      have hne' : b ≠ faceNext edge b := fun e => by
        have := congrArg (codeMap hc).colour e
        rw [← codeMap_next hc, DartMap.colour_next] at this
        simp at this
      have hbmem : faceNext edge b ∈ S.filter fun d => faceNext edge (faceNext edge d) = d :=
        mem_filter.2 ⟨(hclosed b).2 hbS, by rw [hb2]⟩
      have hB2 : 2 ≤ (S.filter fun d => faceNext edge (faceNext edge d) = d).card :=
        (card_pair hne').symm.trans_le (card_le_card (by simp [insert_subset_iff, hb, hbmem]))
      have hsq : ∀ d, 0 < ind S d →
          (codeMap hc).IsSquareAt d ∨ d = b ∨ d = (codeMap hc).next b := by
        intro d hd
        have hdS := ind_ne_zero.1 hd.ne'
        rcases isSquareAt_or_next_next hc hnice (hoff d hdS) with h | h
        · exact Or.inl h
        by_contra hne
        rw [codeMap_next hc b, not_or, not_or] at hne
        have h2 := card_le_card (show ({d, b, faceNext edge b} : Finset _) ⊆
            S.filter (fun d => faceNext edge (faceNext edge d) = d) from
          insert_subset (mem_filter.2 ⟨hdS, (hnext d).1 h⟩)
            (insert_subset hb (singleton_subset_iff.2 hbmem)))
        rw [card_insert_of_notMem (by simp [hne.2.1, hne.2.2]), card_pair hne'] at h2
        omega
      obtain ⟨c, hcf, L, n, hR, hD⟩ := exists_rectangle_of_bigon hc hadm hdom (ind_nonneg S)
        ((hnext b).2 hb2) (by simp [ind, hbS]) hsq htip (by convert hsum.trans_le ?_; omega) hk₀
        hk₀t
      exact eq_zero_of_mem_both hc (N := (codeMap hc).doubleCover c hcf) (π := Prod.fst)
        (fun _ => rfl) (fun _ => rfl) hR hx hy hdom Prod.fst_surjective hD hpx hpy hj₁'
  rw [indexSum_ind hc hone hboth, heul]
  rfl

/-! ### From domains to polygons -/

include hc in
/-- **A non-negative domain of index one is the indicator of an empty bigon or square.** -/
theorem exists_polygon (hnice : HasBigonSquareFaces edge P) (hx : IsGenerator circ x)
    (hy : IsGenerator circ y)
    (hjump : ∀ (e : Bool) (f : Fin m × ZMod 4 → ℤ), (∀ d, f (faceNext edge d) = f d) →
      (∀ d ∈ P, f d = 0) → (∀ d, endColour d = e → f (edge d) = f d) → f = 0)
    {D : Fin m × ZMod 4 → ℤ} (hdom : HeegaardFloer.IsDomain edge P D x y)
    (hnn : ∀ d, 0 ≤ D d)
    (h4 : DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) D = 4) :
    ∃ S, D = ind S ∧ (HeegaardFloer.IsEmptyPolygon edge P 1 S x y ∨
      HeegaardFloer.IsEmptyPolygon edge P 2 S x y) := by
  classical
  obtain ⟨hzero, hcases⟩ := (isNiceDomain hc hnice hx hy hjump hdom hnn).rectangle_or_bigon h4
  set M := codeMap hc
  -- the rectangle over the domain and the tips at the corners
  obtain ⟨k₀, L, n, hk₀, hk₀t, ⟨H, N, π, h, hrot, hflip, hsurj, hR, hπh, hD⟩, htip⟩ :
      ∃ k₀ L n, ¬ (k₀.1 ∈ x ↔ k₀.1 ∈ y) ∧ M.IsTip D k₀ ∧
        (∃ (H : Type) (N : DartMap H) (π : H → Fin m × ZMod 4) (h : H),
          (∀ a, π (N.rot a) = M.rot (π a)) ∧ (∀ a, π (N.flip a) = M.flip (π a)) ∧
          Surjective π ∧ N.Rectangle h L n ∧ π h = k₀ ∧ ∀ a, D (π a) = N.indicator h L n a) ∧
        ∀ d : Fin m × ZMod 4, ¬ (d.1 ∈ x ↔ d.1 ∈ y) → ∃ q, q.1 = d.1 ∧ M.IsTip D q := by
    rcases hcases with ⟨h, L, n, hh, ht, hR, hD, hcor, tL, tT, tN⟩ |
      ⟨h, hh, ht, c, hcf, L, n, hR, hD, -, hcor, -, tL⟩
    · refine ⟨h, L, n, hh, ht, ⟨_, M, id, h, fun _ => rfl, fun _ => rfl, surjective_id, hR, rfl,
        congrFun hD⟩, fun d hd => ?_⟩
      obtain ⟨a, b, ha, hb, hat⟩ := (hcor d).1 hd
      have e := (atVertex_iff hc _ _).1 hat
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact ⟨_, e.symm, ht⟩
      · exact ⟨M.rot (M.rot (M.rot _)), e.symm, tN⟩
      · exact ⟨M.rot _, e.symm, tL⟩
      · exact ⟨M.rot (M.rot _), e.symm, tT⟩
    · refine ⟨h, L, n, hh, ht, ⟨_, M.doubleCover c hcf, Prod.fst, (h, 0), fun _ => rfl,
        fun _ => rfl, Prod.fst_surjective, hR, rfl, hD⟩, fun d hd => ?_⟩
      rcases (hcor d).1 hd with e | e
      · exact ⟨_, ((atVertex_iff hc _ _).1 e).symm, ht⟩
      · exact ⟨M.rot _, ((atVertex_iff hc _ _).1 e).symm, tL⟩
  set S := univ.filter fun d => D d ≠ 0
  have hDS : D = ind S := funext fun d => by
    obtain ⟨a, rfl⟩ := hsurj d
    have h01 := hD a
    rw [DartMap.indicator] at h01
    simp only [ind, S, mem_filter, mem_univ, true_and]
    split_ifs at h01 ⊢ <;> omega
  have hmem : ∀ d, d ∈ S ↔ D d ≠ 0 := fun d => by simp [S]
  refine ⟨S, hDS, ?_⟩
  rw [hDS] at hdom h4 htip hk₀t hzero
  have hC : ∀ p, ¬ (p ∈ x ↔ p ∈ y) → cornerCount S p = 1 := by
    intro p hp
    obtain ⟨q, rfl, hq⟩ := htip (p, 0) hp
    obtain ⟨q1, q2, q3, q4⟩ := hq
    rw [codeMap_rot] at q2
    rw [codeMap_rot_rot] at q3
    rw [codeMap_rot_rot_rot] at q4
    refine card_eq_one.2 ⟨q.2, Finset.ext fun i => ?_⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    have hq1 : q ∈ S := ind_ne_zero.1 (by omega)
    refine ⟨fun hi => ?_, fun hi => hi ▸ hq1⟩
    have hi' := ind_ne_zero.2 hi
    have : ∀ i j : ZMod 4, i = j ∨ i = j + 1 ∨ i = j + 2 ∨ i = j + 3 := by decide
    rcases this i q.2 with e | e | e | e
    · exact e
    all_goals exfalso; subst e; contradiction
  have hpat : ∀ p, cornerCount S p ≠ 3 ∧
      (∀ j, (p, j) ∈ S → (p, j + 2) ∈ S → (p, j + 1) ∈ S ∨ (p, j + 3) ∈ S) := by
    intro p
    have k1 : ∀ T : Finset (ZMod 4), (T.card = 1 ∨ (if 1 ∈ T then 1 else 0) +
        (if 3 ∈ T then 1 else 0) = (if 0 ∈ T then 1 else 0) + (if 2 ∈ T then (1 : ℕ) else 0)) →
        T.card ≠ 3 ∧ ∀ j, j ∈ T → j + 2 ∈ T → j + 1 ∈ T ∨ j + 3 ∈ T := by decide
    refine (k1 (univ.filter fun j => (p, j) ∈ S) ?_).imp_right fun h j => by simpa using h j
    by_cases hp : p ∈ x ↔ p ∈ y
    · right
      have h := hdom.2.2 p
      simp only [mem_filter, mem_univ, true_and]
      simp only [ind] at h
      by_cases hxp : p ∈ x <;> simp only [hxp, true_iff, false_iff] at hp <;>
        simp only [hp, hxp, if_true, if_false] at h <;> split_ifs at h ⊢ <;> omega
    · exact Or.inl (hC p hp)
  have hboth : ∀ p ∈ x, p ∈ y → cornerCount S p = 0 := fun p hpx hpy => by
    simp only [cornerCount, card_eq_zero, filter_eq_empty_iff]
    exact fun j _ hj => ind_ne_zero.2 hj (hzero (p, j) hpx hpy)
  have hone := fun p => cornerCount_eq_one_iff hdom (hpat p).1 (hpat p).2
  have hclosed : ∀ d, faceNext edge d ∈ S ↔ d ∈ S := fun d => by
    rw [← ind_ne_zero, ← ind_ne_zero, hdom.1]
  have hoff : ∀ d ∈ S, d ∉ P := fun d hd hP => ind_ne_zero.2 hd (hdom.2.1 d hP)
  have hsize : ∀ d ∈ S, (faceOf edge d).card = 2 ∨ (faceOf edge d).card = 4 :=
    fun d hd => hnice d (hoff d hd)
  rw [indexSum_ind hc hone hboth] at h4
  have h4' : (S.filter fun d => faceNext edge (faceNext edge d) = d).card +
      (univ.filter fun p => cornerCount S p = 1).card = 4 := by exact_mod_cast h4
  have hk₀S : k₀ ∈ S := ind_ne_zero.1 (by have := hk₀t.1; omega)
  have hdisc : IsEmbeddedDisc edge S := by
    refine ⟨(euler_eq_iff hc hclosed hsize (fun p => (hpat p).1) fun p => (hpat p).2).2 h4',
      fun p => (hpat p).2, k₀, hk₀S, (iterate_grow_eq_iff hk₀S).2 fun T hT hkT hgrow => ?_⟩
    obtain ⟨hN', hF'⟩ := (grow_subset_iff hc.edge_edge hclosed hT).1 hgrow
    exact hT.antisymm (support_subset hc hrot hflip hR hsurj hD hmem (hπh ▸ hkT) hN' hF')
  have hint : ∀ p, p ∈ x ∪ y → cornerCount S p ≠ 4 := by
    intro p hp
    rw [mem_union] at hp
    by_cases hiff : p ∈ x ↔ p ∈ y
    · rw [hboth p (by tauto) (by tauto)]; omega
    · rw [hC p hiff]; omega
  have heven := (four_mul_card_faces hc hclosed hsize).2
  have hpos : 0 < (univ.filter fun p => cornerCount S p = 1).card :=
    card_pos.2 ⟨k₀.1, mem_filter.2 ⟨mem_univ _, hC _ hk₀⟩⟩
  obtain ⟨r, hr⟩ := heven
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · exact Or.inr ⟨hdom, by omega, fun p => (hpat p).1, hint, hdisc⟩
  · exact Or.inl ⟨hdom, by omega, fun p => (hpat p).1, hint, hdisc⟩

/-! ### The count -/

include hc in
/-- **The count of polygons is the count of non-negative domains of index one**, for an
admissible nice code in which jumps along one family alone force a domain to vanish. -/
theorem polygonCount_eq_ncard (hnice : HasBigonSquareFaces edge P)
    (hadm : IsAdmissibleCode edge P) (hx : IsGenerator circ x) (hy : IsGenerator circ y)
    (hjump : ∀ (e : Bool) (f : Fin m × ZMod 4 → ℤ), (∀ d, f (faceNext edge d) = f d) →
      (∀ d ∈ P, f d = 0) → (∀ d, endColour d = e → f (edge d) = f d) → f = 0) :
    polygonCount edge P x y = {D : Fin m × ZMod 4 → ℤ |
      HeegaardFloer.IsDomain edge P D x y ∧ (∀ d, 0 ≤ D d) ∧
        DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) D = 4}.ncard := by
  classical
  have hface : ∀ F ⊆ faces edge P, ∀ Φ, Φ ∈ F ↔ Φ ∈ (F.biUnion id).image (faceOf edge) := by
    intro F hF Φ
    have hrep : ∀ Ψ ∈ F, ∃ d, Ψ = faceOf edge d := fun Ψ hΨ => by
      obtain ⟨d, -, hd⟩ := mem_image.1 (hF hΨ)
      exact ⟨d, hd.symm⟩
    simp only [mem_image, mem_biUnion, id]
    constructor
    · intro hΦ
      obtain ⟨d, rfl⟩ := hrep Φ hΦ
      exact ⟨d, ⟨_, hΦ, mem_faceOf_self hc.edge_edge d⟩, rfl⟩
    · rintro ⟨e, ⟨Ψ, hΨ, he⟩, rfl⟩
      obtain ⟨d, rfl⟩ := hrep Ψ hΨ
      rwa [faceOf_eq_of_mem hc.edge_edge he]
  rw [polygonCount, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun F _ => ind (F.biUnion id)) ?_ ?_ ?_
  · intro F hF
    simp only [coe_filter, Set.mem_ofPred_eq] at hF
    refine ⟨?_, ind_nonneg _, indexSum_eq_four hc hnice hadm hx hy hF.2⟩
    rcases hF.2 with h | h <;> exact h.1
  · intro F G hF hG hFG
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powerset] at hF hG
    have hU : F.biUnion id = G.biUnion id := Finset.ext fun d => by
      rw [← ind_ne_zero, congrFun hFG d, ind_ne_zero]
    exact Finset.ext fun Φ => by rw [hface F hF.1, hface G hG.1, hU]
  · rintro D ⟨hdom, hnn, h4⟩
    obtain ⟨S, rfl, hS⟩ := exists_polygon hc hnice hx hy hjump hdom hnn h4
    have hclosed : ∀ d ∈ S, faceOf edge d ⊆ S := fun d hd e he => by
      obtain ⟨k, rfl⟩ := (mem_faceOf_iff hc.edge_edge).1 he
      clear he
      induction k with
      | zero => exact hd
      | succ k ih => rwa [iterate_succ_apply', ← ind_ne_zero, hdom.1, ind_ne_zero]
    have hU : (S.image (faceOf edge)).biUnion id = S := by
      ext e
      simp only [mem_biUnion, mem_image, id]
      constructor
      · rintro ⟨Φ, ⟨d, hd, rfl⟩, he⟩
        exact hclosed d hd he
      · exact fun he => ⟨_, ⟨e, he, rfl⟩, mem_faceOf_self hc.edge_edge e⟩
    refine ⟨S.image (faceOf edge), ?_, by rw [hU]⟩
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powerset]
    refine ⟨?_, by rw [hU]; exact hS⟩
    intro Φ hΦ
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hΦ
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, fun hP =>
      ind_ne_zero.2 hd (hdom.2.1 d hP)⟩)

end FloerAnalysis.CodeDarts
