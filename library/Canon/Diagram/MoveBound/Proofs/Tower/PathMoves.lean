/-
A triangle move of a polygon under a piecewise linear map, cut along the sign regions.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.LoopMoves
import Canon.Lemmas.LowDimensionalTopology.Moves.TriangleSubdivision
import Mathlib.Data.List.GetD

/-!
# Triangle moves cut along sign regions

A component of a family of polygons is written as a list of vertices. A move of this component
across a triangle that the rest of the family avoids has count `7 ^ N` if the map is affine on
the regions cut by `N` affine functions.

## Main definitions

* `LowDimensionalTopology.Tower.listLoop`: a family with one component given by a list of vertices.

## Main results

* `LowDimensionalTopology.Tower.moves_triangle`, `LowDimensionalTopology.Tower.moves_insert_vertex`.
-/

open Set LowDimensionalTopology.Moves

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The family `P` with the component `i₀` replaced by the closed polygon through a list. -/
def listLoop (P : Loops k E) (i₀ : Fin k) (L : List E) : Loops k E where
  len := Function.update P.len i₀ (max L.length 1)
  len_pos i := by
    rcases eq_or_ne i i₀ with rfl | h
    · simp
    · simpa [h] using P.len_pos i
  pt i j := if i = i₀ then L.getD (j % (max L.length 1 : ℕ)).toNat 0 else P.pt i j
  periodic i j := by
    rcases eq_or_ne i i₀ with rfl | h
    · simp only [Function.update_self, if_true, Int.add_emod_right]
    · simpa [h] using P.periodic i j

omit [NormedSpace ℝ E] in
theorem listLoop_len (P : Loops k E) (i₀ : Fin k) {L : List E} (hL : 1 ≤ L.length) :
    (listLoop P i₀ L).len i₀ = L.length := by
  simp [listLoop, hL]

omit [NormedSpace ℝ E] in
theorem listLoop_pt_nat (P : Loops k E) (i₀ : Fin k) {L : List E} {r : ℕ} (hr : r < L.length) :
    (listLoop P i₀ L).pt i₀ r = L.getD r 0 := by
  simp only [listLoop, if_true]
  rw [max_eq_left (by omega : 1 ≤ L.length), Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr),
    Int.toNat_natCast]

omit [NormedSpace ℝ E] in
theorem getD_middle (A B : List E) (x : E) : (A ++ x :: B).getD A.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

omit [NormedSpace ℝ E] in
theorem getD_middle_succ (A B : List E) (x y : E) :
    (A ++ x :: y :: B).getD (A.length + 1) 0 = y := by
  simp [List.getD_eq_getElem?_getD]

omit [NormedSpace ℝ E] in
/-- Inserting a vertex into the list is inserting it into the polygon. -/
theorem listLoop_insert (P : Loops k E) (i₀ : Fin k) (A B : List E) (x y z : E) :
    listLoop P i₀ (A ++ x :: z :: y :: B) =
      (listLoop P i₀ (A ++ x :: y :: B)).insert i₀ A.length z := by
  set L := A ++ x :: y :: B with hL
  set L' := A ++ x :: z :: y :: B with hL'
  have hl : L.length = A.length + (B.length + 2) := by simp [hL]
  have hl' : L'.length = L.length + 1 := by simp [hL, hL']; omega
  refine Loops.ext' ?_ ?_
  · funext i
    rcases eq_or_ne i i₀ with rfl | h
    · simp [listLoop, Loops.insert]; omega
    · simp [listLoop, Loops.insert, h]
  funext i j
  rcases ne_or_eq i i₀ with h | rfl
  · simp [listLoop, Loops.insert, h]
  have hlen := listLoop_len P i (L := L) (by omega)
  simp only [Loops.insert, if_true, hlen]
  simp only [listLoop, if_true, hl',
    max_eq_left (show 1 ≤ L.length + 1 by omega), max_eq_left (show 1 ≤ L.length by omega)]
  have hpos : (0 : ℤ) < ((L.length + 1 : ℕ) : ℤ) := by positivity
  have h0 := Int.emod_nonneg (j - (A.length + 1)) hpos.ne'
  have h1 := Int.emod_lt_of_pos (j - (A.length + 1)) hpos
  have hkey : j % ((L.length + 1 : ℕ) : ℤ) = ((A.length : ℤ) + 1 +
      (j - (A.length + 1)) % ((L.length + 1 : ℕ) : ℤ)) % ((L.length + 1 : ℕ) : ℤ) := by
    rw [Int.add_emod_emod, add_sub_cancel]
  rw [hkey]
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hr] at h1 ⊢
  have hrn : r < L.length + 1 := by exact_mod_cast h1
  have hget : ∀ q, q ≤ A.length → L'.getD q 0 = L.getD q 0 := fun q hq => by
    rcases hq.lt_or_eq with hq | rfl
    · rw [hL, hL', List.getD_append _ _ _ _ hq, List.getD_append _ _ _ _ hq]
    · rw [hL, hL', getD_middle, getD_middle]
  have hget' : ∀ q, A.length + 1 ≤ q → L'.getD (q + 1) 0 = L.getD q 0 := fun q hq => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [hL, hL', List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by omega),
      show A.length + 1 + d + 1 - A.length = d + 1 + 1 by omega,
      show A.length + 1 + d - A.length = d + 1 by omega]
    simp
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp only [Nat.cast_zero, add_zero, if_true]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    show L'.getD (A.length + 1) 0 = z
    rw [hL', getD_middle_succ]
  rw [if_neg (by omega)]
  by_cases hlt : A.length + 1 + r < L.length + 1
  · rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega),
      show ((A.length : ℤ) + 1 + r).toNat = A.length + r + 1 by omega,
      show ((A.length : ℤ) + r).toNat = A.length + r by omega, hget' _ (by omega)]
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlt)
    have e1 : ((A.length : ℤ) + 1 + r) = q + 1 * ((L.length + 1 : ℕ) : ℤ) := by omega
    have e2 : ((A.length : ℤ) + r) = q + 1 * (L.length : ℤ) := by omega
    rw [e1, e2, Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega),
      Int.toNat_natCast, hget _ (by omega)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem pathSet_append {P : Type*} [AddCommGroup P] [Module ℝ P] :
    ∀ (A : List P) (x : P) (B : List P),
      pathSet (A ++ x :: B) = pathSet (A ++ [x]) ∪ pathSet (x :: B)
  | [], x, B => by simp [pathSet]
  | [w], x, B => by simp [pathSet]
  | w :: w' :: A, x, B => by
    have h := pathSet_append (w' :: A) x B
    simp only [List.cons_append, pathSet] at h ⊢
    rw [h, union_assoc]

theorem segment_subset_pathSet : ∀ (C : List E) (r : ℕ), r + 1 < C.length →
    segment ℝ (C.getD r 0) (C.getD (r + 1) 0) ⊆ pathSet C
  | [], r, h => by simp at h
  | [_], r, h => by simp at h
  | w :: w' :: C, 0, _ => by simp [pathSet]
  | w :: w' :: C, r + 1, h => by
    refine subset_union_of_subset_right ?_ _
    simpa using segment_subset_pathSet (w' :: C) r (by simpa using h)

/-- A point of the polygon of a list that is not on the edge after `A ++ [x]` is on one of the
two pieces of the list. -/
theorem listLoop_curve_mem (P : Loops k E) (i₀ : Fin k) (A B : List E) (x y f : E)
    (hf : (A ++ [x]).head? = some f) {t : ℝ}
    (ht : t ∈ Icc ((A.length : ℝ) + 1) (A.length + (A ++ x :: y :: B).length)) :
    (listLoop P i₀ (A ++ x :: y :: B)).curve i₀ t ∈
      pathSet (A ++ [x]) ∪ pathSet (y :: (B ++ [f])) := by
  set L := A ++ x :: y :: B with hL
  set Q := listLoop P i₀ L with hQ
  have hl : L.length = A.length + (B.length + 2) := by simp [hL]
  have hn : Q.len i₀ = L.length := listLoop_len P i₀ (by omega)
  have hhead : L.getD 0 0 = f := by
    cases A with
    | nil => simpa [hL] using hf
    | cons a A => simpa [hL] using hf
  have hedge : ∀ q : ℕ, q < L.length → q ≠ A.length →
      segment ℝ (L.getD q 0) (Q.pt i₀ (q + 1 : ℕ)) ⊆
        pathSet (A ++ [x]) ∪ pathSet (y :: (B ++ [f])) := by
    intro q hq hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine subset_union_of_subset_left ?_ _
      rw [hQ, listLoop_pt_nat P i₀ (by omega)]
      have h1 : ∀ i, i ≤ A.length → L.getD i 0 = (A ++ [x]).getD i 0 := fun i hi => by
        rcases hi.lt_or_eq with hi | rfl
        · rw [hL, List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hi]
        · rw [hL, getD_middle, getD_middle]
      rw [h1 q (by omega), h1 (q + 1) (by omega)]
      exact segment_subset_pathSet _ q (by simp; omega)
    · refine subset_union_of_subset_right ?_ _
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hgt
      have h1 : ∀ i, i ≤ B.length → L.getD (A.length + 1 + i) 0 = (y :: (B ++ [f])).getD i 0 :=
        fun i hi => by
        rw [hL, List.getD_append_right _ _ _ _ (by omega),
          show A.length + 1 + i - A.length = i + 1 by omega]
        simp only [List.getD_cons_succ]
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · simp
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi0
          rw [Nat.add_comm 1 j, List.getD_cons_succ, List.getD_cons_succ,
            List.getD_append _ _ _ _ (by omega)]
      have h2 : Q.pt i₀ (A.length + 1 + d + 1 : ℕ) = (y :: (B ++ [f])).getD (d + 1) 0 := by
        rcases lt_or_eq_of_le (show d + 1 ≤ B.length + 1 by omega) with hd | hd
        · rw [hQ, listLoop_pt_nat P i₀ (by omega), ← h1 (d + 1) (by omega)]
          congr 1
        · have hend : ((A.length + 1 + d + 1 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) + Q.len i₀ := by
            rw [hn]; omega
          rw [hend, Q.periodic, hQ, listLoop_pt_nat P i₀ (by omega), hhead,
            List.getD_cons_succ, show d = B.length by omega]
          simp [List.getD_eq_getElem?_getD]
      rw [h2, h1 d (by omega)]
      exact segment_subset_pathSet _ d (by simp; omega)
  have hall : ∀ q : ℕ, A.length + 1 ≤ q → q < A.length + L.length → ∀ u ∈ Icc (0 : ℝ) 1,
      Q.curve i₀ (q + u) ∈ pathSet (A ++ [x]) ∪ pathSet (y :: (B ++ [f])) := by
    intro q hq1 hq2 u hu
    have key : ∀ q' : ℕ, q' < L.length → q' ≠ A.length →
        Q.curve i₀ (q' + u) ∈ pathSet (A ++ [x]) ∪ pathSet (y :: (B ++ [f])) := by
      intro q' hq' hne
      refine hedge q' hq' hne ?_
      have := Q.curve_edge i₀ (q' : ℤ) hu
      push_cast at this
      rw [this, ← listLoop_pt_nat P i₀ hq', ← hQ]
      exact ⟨1 - u, u, by linarith [hu.2], hu.1, by ring, by push_cast; module⟩
    rcases lt_or_ge q L.length with hlt | hge
    · exact key q hlt (by omega)
    · obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [show ((L.length + q' : ℕ) : ℝ) + u = q' + u + ((1 : ℤ) : ℝ) * Q.len i₀ by
        rw [hn]; push_cast; ring, Q.curve_add_mul]
      exact key q' (by omega) (by omega)
  rcases ht.2.eq_or_lt with heq | hlt
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, A.length + L.length = q + 1 :=
      ⟨A.length + L.length - 1, by omega⟩
    have := hall q (by omega) (by omega) 1 ⟨zero_le_one, le_rfl⟩
    rwa [heq, show (A.length : ℝ) + L.length = q + 1 by exact_mod_cast hq]
  · have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
    have h1 : A.length + 1 ≤ ⌊t⌋₊ := Nat.le_floor (by push_cast; exact ht.1)
    have h2 : ⌊t⌋₊ < A.length + L.length := (Nat.floor_lt ht0).2 (by push_cast; exact hlt)
    have := hall ⌊t⌋₊ h1 h2 (t - ⌊t⌋₊)
      ⟨sub_nonneg.2 (Nat.floor_le ht0), by linarith [Nat.lt_floor_add_one t]⟩
    rwa [add_sub_cancel] at this

variable {h : E ≃ₜ E} {s : Finset (E →ᵃ[ℝ] ℝ)} {G : ℕ}

theorem CanGlue.mono {G' : ℕ} (hg : CanGlue M G k E) (hG : G ≤ G') : CanGlue M G' k E :=
  fun w hM hw u u' hu hu' => (hg w hM hw u u' hu hu').mono hG

/-- Inserting a point of an edge. -/
theorem moves_insert_vertex (hM2 : 2 ≤ M) (hg : CanGlue M G k E) (hh : IsAffineOnRegions h s)
    (P : Loops k E) (i₀ : Fin k) (A B : List E) {x y z : E} (hz : z ∈ openSegment ℝ x y) :
    Moves h s M (2 * G + 1) 1 (listLoop P i₀ (A ++ x :: y :: B))
      (listLoop P i₀ (A ++ x :: z :: y :: B)) := by
  rw [listLoop_insert P i₀ A B x y z]
  have hlen : A.length + 1 < (A ++ x :: y :: B).length := by simp
  refine Moves.of_isReparam hM2 (hg.mono (by omega)) hh ?_ (fun i => ?_) le_rfl
  · refine Loops.isReparam_insert _ i₀ _ ?_ ?_
    · rw [listLoop_len P i₀ (by omega)]; exact hlen
    · rw [listLoop_pt_nat P i₀ (by omega),
        show ((A.length : ℤ) + 1) = ((A.length + 1 : ℕ) : ℤ) by push_cast; ring,
        listLoop_pt_nat P i₀ hlen, getD_middle, getD_middle_succ]
      exact hz
  · rcases ne_or_eq i i₀ with hi | rfl
    · simp [Loops.insert, hi]
    · rw [Loops.len_insert_self]; omega

/-- **A move across a triangle that the rest avoids.** The component `i₀` runs along
`A ++ [a, b] ++ B`, and the edge from `a` to `b` becomes the two edges through `c`. -/
theorem moves_triangle [NeZero M] (hM2 : 2 ≤ M) (hg : CanGlue M G k E)
    (hh : IsAffineOnRegions h s) (P : Loops k E) (i₀ : Fin k) (A B : List E) {a b c f : E}
    (hf : (A ++ [a]).head? = some f) (habc : AffineIndependent ℝ ![a, b, c])
    (hothers : ∀ i ≠ i₀, ∀ t, P.curve i t ∉ convexHull ℝ ({a, b, c} : Set E))
    (hrest : ∀ q ∈ convexHull ℝ ({a, b, c} : Set E),
      q ∈ pathSet (A ++ [a]) ∪ pathSet (b :: (B ++ [f])) → q = a ∨ q = b) :
    Moves h s M (2 * G + 1) (7 ^ s.card) (listLoop P i₀ (A ++ a :: b :: B))
      (listLoop P i₀ (A ++ a :: c :: b :: B)) := by
  classical
  let R : ℕ → List E → List E → Prop := fun n l l' =>
    l.head? = l'.head? ∧ l.getLast? = l'.getLast? ∧ (l.head? = some a → l.getLast? = some b →
      Moves h s M (2 * G + 1) n (listLoop P i₀ (A ++ l ++ B)) (listLoop P i₀ (A ++ l' ++ B)))
  suffices hR : R (7 ^ s.card) [a, b] [a, c, b] by simpa using hR.2.2 rfl rfl
  have hends : ∀ (pre post : List E) (x y z : E),
      (pre ++ x :: y :: post).head? = (pre ++ x :: z :: y :: post).head? ∧
        (pre ++ x :: y :: post).getLast? = (pre ++ x :: z :: y :: post).getLast? :=
    fun pre post x y z => by constructor <;> simp [List.head?_append, List.getLast?_append]
  refine rel_triangle_of_subdivision R ?_ ?_ ?_ s habc ?_ ?_
  · rintro n n' l l' l'' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    exact ⟨h1.trans h1', h2.trans h2', fun ha hb =>
      (h3 ha hb).trans hh (h3' (h1 ▸ ha) (h2 ▸ hb))⟩
  · rintro n l l' ⟨h1, h2, h3⟩
    exact ⟨h1.symm, h2.symm, fun ha hb => (h3 (h1.symm ▸ ha) (h2.symm ▸ hb)).symm⟩
  · rintro n n' l l' hn ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun ha hb => (h3 ha hb).mono hn⟩
  · intro pre post x y z _ hz
    refine ⟨(hends ..).1, (hends ..).2, fun _ _ => ?_⟩
    simpa using moves_insert_vertex hM2 hg hh P i₀ (A ++ pre) (post ++ B) hz
  · intro pre post x y z hi hsub hsign hfree
    refine ⟨(hends ..).1, (hends ..).2, fun hhead hlast => ?_⟩
    have hf' : (A ++ pre ++ [x]).head? = some f := by
      cases A with
      | nil =>
        cases pre with
        | nil => simp at hhead hf ⊢; rw [hhead]; exact hf
        | cons w pre => simp at hhead hf ⊢; rw [hhead]; exact hf
      | cons w A => simpa using hf
    rw [show A ++ (pre ++ x :: y :: post) ++ B = (A ++ pre) ++ x :: y :: (post ++ B) by simp,
      show A ++ (pre ++ x :: z :: y :: post) ++ B = (A ++ pre) ++ x :: z :: y :: (post ++ B) by
        simp, listLoop_insert P i₀ (A ++ pre) (post ++ B) x y z]
    set L := (A ++ pre) ++ x :: y :: (post ++ B) with hL
    have hlen : (A ++ pre).length + 1 < L.length := by simp [hL]; omega
    have hx : (listLoop P i₀ L).pt i₀ (A ++ pre).length = x := by
      rw [listLoop_pt_nat P i₀ (by omega), hL, getD_middle]
    have hy : (listLoop P i₀ L).pt i₀ ((A ++ pre).length + 1) = y := by
      rw [show (((A ++ pre).length : ℤ) + 1) = (((A ++ pre).length + 1 : ℕ) : ℤ) by push_cast; ring,
        listLoop_pt_nat P i₀ hlen, hL, getD_middle_succ]
    have hn : (listLoop P i₀ L).len i₀ = L.length := listLoop_len P i₀ (by omega)
    refine moves_insert_of_triangle hM2 hg hh ⟨by omega, ?_, ?_, ?_⟩ ?_
    · rw [hx, hy]; exact hi
    · intro i hi' t ht
      rw [hx, hy] at ht
      refine absurd (hsub ht) ?_
      simpa [listLoop, Loops.curve, hi'] using hothers i hi' t
    · intro t ht htri
      rw [hx, hy] at htri ⊢
      rw [hn] at ht
      have hmem := listLoop_curve_mem P i₀ (A ++ pre) (post ++ B) x y f hf' ht
      set q := (listLoop P i₀ L).curve i₀ t
      have hpath : ∀ q', q' ∈ pathSet (pre ++ [x]) ∪ pathSet (y :: post) → q' ∈
          convexHull ℝ ({x, y, z} : Set E) → q' = x ∨ q' = y := fun q' h1 h2 => hfree q' h2 h1
      have hlast' : ∀ (post' : List E) (w : E), post = post'.concat w → w = b := by
        rintro post' w rfl
        rw [show pre ++ x :: y :: post'.concat w = (pre ++ x :: y :: post') ++ [w] by simp,
          List.getLast?_concat] at hlast
        exact Option.some.inj hlast
      -- the ends of the whole path are on the path
      have ha : q = a → q = x ∨ q = y := by
        intro hqa
        cases pre with
        | nil => simp at hhead; exact .inl (hqa.trans hhead.symm)
        | cons w pre =>
          refine hpath q (.inl ?_) htri
          simp at hhead
          rw [hqa, ← hhead, List.cons_append]
          cases pre <;> simp [pathSet, left_mem_segment]
      have hb : q = b → q = x ∨ q = y := by
        intro hqb
        rcases List.eq_nil_or_concat post with rfl | ⟨post, w, rfl⟩
        · simp at hlast; exact .inr (hqb.trans hlast.symm)
        · refine hpath q (.inr ?_) htri
          rw [hqb, ← hlast' post w rfl, List.concat_eq_append]
          rcases List.eq_nil_or_concat post with rfl | ⟨post, w', rfl⟩
          · simp [pathSet, right_mem_segment]
          · rw [List.concat_eq_append, show y :: (post ++ [w'] ++ [w]) = (y :: post) ++ [w', w] by
              simp, pathSet_append_pair]
            exact .inr (right_mem_segment ℝ _ _)
      have hstart : ∀ q', q' ∈ pathSet (A ++ pre ++ [x]) →
          q' ∈ pathSet (A ++ [a]) ∨ q' ∈ pathSet (pre ++ [x]) := by
        intro q' hq'
        cases pre with
        | nil => simp at hhead; subst hhead; exact .inl (by simpa using hq')
        | cons w pre =>
          simp at hhead
          subst hhead
          rw [show A ++ w :: pre ++ [x] = A ++ w :: (pre ++ [x]) by simp, pathSet_append] at hq'
          simpa using hq'
      have hend : ∀ q', q' ∈ pathSet (y :: (post ++ B ++ [f])) →
          q' ∈ pathSet (y :: post) ∨ q' ∈ pathSet (b :: (B ++ [f])) := by
        intro q' hq'
        rcases List.eq_nil_or_concat post with rfl | ⟨post, w, rfl⟩
        · simp at hlast; subst hlast; exact .inr (by simpa using hq')
        · obtain rfl := hlast' post w rfl
          rw [show y :: (post.concat w ++ B ++ [f]) = (y :: post) ++ w :: (B ++ [f]) by simp,
            pathSet_append] at hq'
          simpa using hq'
      have hkey : q = a ∨ q = b ∨ q ∈ pathSet (pre ++ [x]) ∪ pathSet (y :: post) := by
        rcases hmem with hmem | hmem
        · rcases hstart q hmem with h' | h'
          · rcases hrest q (hsub htri) (.inl h') with h'' | h''
            exacts [.inl h'', .inr (.inl h'')]
          · exact .inr (.inr (.inl h'))
        · rcases hend q hmem with h' | h'
          · exact .inr (.inr (.inr h'))
          · rcases hrest q (hsub htri) (.inr h') with h'' | h''
            exacts [.inl h'', .inr (.inl h'')]
      rcases hkey with h' | h' | h'
      · exact ha h'
      · exact hb h'
      · exact hpath q h' htri
    · rw [hx, hy]; exact hsign

end LowDimensionalTopology.Tower
