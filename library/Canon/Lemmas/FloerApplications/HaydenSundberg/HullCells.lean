/-
Hulls of integer points as cells round the edges of polygons.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.RunsAlong
import Mathlib.Analysis.Convex.Topology

/-!
# Hulls as cells

A list of integer points gives a compact convex cell of space, their hull.  Cyclic lists of such
cells, one for each polygon of a state, are cells for it if every cell lists the two ends of its
edge and the cells of edges without a common end are separated by one of some given functionals or
by the product of their first differences, which is checked by comparisons of integers.  A curve
is shown to be in a cell by coordinates along a parallelepiped or a padded segment, and a closed
curve whose break points are given piece by piece runs in such cells.

## Main definitions and results

* `FarFloer.HaydenSundberg.cellSet`, `FarFloer.HaydenSundberg.cyclicCell`,
  `FarFloer.HaydenSundberg.hullsFitB`;
* `FarFloer.HaydenSundberg.mem_cellSet_parCell`, `FarFloer.HaydenSundberg.mem_cellSet_padded`;
* `FarFloer.HaydenSundberg.cells_of_hullsFitB`,
  `FarFloer.HaydenSundberg.pair_cells_of_hullsApartB`;
* `FarFloer.HaydenSundberg.exists_runsAlong_of_pieces`,
  `FarFloer.HaydenSundberg.RunsAlong.runsIn`.
-/

open Set
open Knot.PolygonChain (Point dot diff vecProd ltB point)
open scoped InnerProductSpace

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The cell of a list of points in the unit `s`: their hull. -/
def cellSet (s : ℝ) (L : List Point) : Set E3 :=
  convexHull ℝ (point s '' {P | P ∈ L})

/-- The cell of the edge `k` in a cyclic list of cells. -/
def cyclicCell (l : List (List Point)) (k : ℤ) : List Point :=
  l.getD (k % l.length).toNat []

/-- A point of `P :: l` where the functional is largest. -/
def maxDot (w : Point) : Point → List Point → Point
  | P, [] => P
  | P, Q :: l => bif ltB (dot w P) (dot w Q) then maxDot w Q l else maxDot w P l

/-- A point of `P :: l` where the functional is least. -/
def minDot (w : Point) : Point → List Point → Point
  | P, [] => P
  | P, Q :: l => bif ltB (dot w Q) (dot w P) then minDot w Q l else minDot w P l

/-- The functional separates the cells. -/
def sepByB (w : Point) : List Point → List Point → Bool
  | P :: L, Q :: M =>
    ltB (dot w (maxDot w P L)) (dot w (minDot w Q M)) ||
      ltB (dot w (maxDot w Q M)) (dot w (minDot w P L))
  | _, _ => true

/-- The cells are separated by one of the functionals or by the product of the first
differences. -/
def hullsApartB (ws : List Point) : List Point → List Point → Bool
  | A :: B :: L, A' :: B' :: M =>
    ws.any (fun w => sepByB w (A :: B :: L) (A' :: B' :: M)) ||
      sepByB (vecProd (diff B A) (diff B' A')) (A :: B :: L) (A' :: B' :: M)
  | L, M => ws.any fun w => sepByB w L M

/-- In a list every cell is apart from those from the next but one on. -/
def skipApartB (ws : List Point) : List (List Point) → Bool
  | A :: B :: l => l.all (hullsApartB ws A) && skipApartB ws (B :: l)
  | _ => true

/-- In a cyclic list cells that are no neighbours are apart. -/
def cyclicApartB (ws : List Point) : List (List Point) → Bool
  | [] => true
  | A :: l => (l.dropLast.drop 1).all (hullsApartB ws A) && skipApartB ws l

/-- Cells of different lists are apart. -/
def listsApartB (ws : List Point) : List (List (List Point)) → Bool
  | [] => true
  | l :: L => L.all (fun l' => l.all fun A => l'.all (hullsApartB ws A)) && listsApartB ws L

/-- Two points with the same coordinates, compared by the natural numbers. -/
def samePointB (P Q : Point) : Bool :=
  !(ltB P.1 Q.1 || ltB Q.1 P.1 || ltB P.2.1 Q.2.1 || ltB Q.2.1 P.2.1 || ltB P.2.2 Q.2.2 ||
    ltB Q.2.2 P.2.2)

/-- Every cell lists the two ends of its edge, and there is one for each edge. -/
def hullsHoldB (v : List Point) (l : List (List Point)) : Bool :=
  Nat.blt 0 v.length && (v.length == l.length) &&
    (l.zip (v.zip (v.rotate 1))).all fun p =>
      p.1.any (samePointB p.2.1) && p.1.any (samePointB p.2.2)

/-- The cells fit the polygons. -/
def hullsFitB (ws : List Point) (S : List (List Point)) (Cs : List (List (List Point))) : Bool :=
  (S.length == Cs.length) && (S.zip Cs).all (fun p => hullsHoldB p.1 p.2) &&
    Cs.all (cyclicApartB ws) && listsApartB ws Cs

/-- The eight corners of the parallelepiped at `O` with the sides `A`, `B`, `C`. -/
def parCell (O A B C : Point) : List Point :=
  [O, O + A, O + B, O + A + B, O + C, O + A + C, O + B + C, O + A + B + C]

/-- The corners of the cube of half side `d` round `P`. -/
def padCorners (d : ℤ) (P : Point) : List Point :=
  parCell (P - (d, d, d)) (2 * d, 0, 0) (0, 2 * d, 0) (0, 0, 2 * d)

/-- The corners of a segment padded by `d`. -/
def paddedCell (d : ℤ) (P Q : Point) : List Point :=
  padCorners d P ++ padCorners d Q

theorem ltB_iff {a b : ℤ} : ltB a b = true ↔ a < b := by
  cases a <;> cases b <;> simp [ltB] <;> omega

theorem maxDot_mem (w : Point) : ∀ (l : List Point) (P : Point),
    ∀ R ∈ P :: l, dot w R ≤ dot w (maxDot w P l)
  | [], P, R, hR => by simp_all [maxDot]
  | Q :: l, P, R, hR => by
    have hP := maxDot_mem w l P
    have hQ := maxDot_mem w l Q
    have p₀ := hP P (by simp)
    have q₀ := hQ Q (by simp)
    cases h : ltB (dot w P) (dot w Q)
    · have hle : dot w Q ≤ dot w P := by
        rw [← not_lt, ← ltB_iff, h]
        simp
      rw [maxDot, h]
      rcases List.mem_cons.1 hR with rfl | hR
      · exact p₀
      rcases List.mem_cons.1 hR with rfl | hR
      · exact hle.trans p₀
      · exact hP R (by simp [hR])
    · rw [maxDot, h]
      rcases List.mem_cons.1 hR with rfl | hR
      · exact (ltB_iff.1 h).le.trans q₀
      rcases List.mem_cons.1 hR with rfl | hR
      · exact q₀
      · exact hQ R (by simp [hR])

theorem minDot_mem (w : Point) : ∀ (l : List Point) (P : Point),
    ∀ R ∈ P :: l, dot w (minDot w P l) ≤ dot w R
  | [], P, R, hR => by simp_all [minDot]
  | Q :: l, P, R, hR => by
    have hP := minDot_mem w l P
    have hQ := minDot_mem w l Q
    have p₀ := hP P (by simp)
    have q₀ := hQ Q (by simp)
    cases h : ltB (dot w Q) (dot w P)
    · have hle : dot w P ≤ dot w Q := by
        rw [← not_lt, ← ltB_iff, h]
        simp
      rw [minDot, h]
      rcases List.mem_cons.1 hR with rfl | hR
      · exact p₀
      rcases List.mem_cons.1 hR with rfl | hR
      · exact p₀.trans hle
      · exact hP R (by simp [hR])
    · rw [minDot, h]
      rcases List.mem_cons.1 hR with rfl | hR
      · exact q₀.trans (ltB_iff.1 h).le
      rcases List.mem_cons.1 hR with rfl | hR
      · exact q₀
      · exact hQ R (by simp [hR])

/-- A cell is compact and convex. -/
theorem isCompact_convex_cellSet (s : ℝ) (L : List Point) :
    IsCompact (cellSet s L) ∧ Convex ℝ (cellSet s L) :=
  ⟨((List.finite_toSet L).image _).isCompact_convexHull ℝ, convex_convexHull ℝ _⟩

/-- A listed point is in the cell. -/
theorem point_mem_cellSet (s : ℝ) {L : List Point} {P : Point} (h : P ∈ L) :
    point s P ∈ cellSet s L :=
  subset_convexHull ℝ _ ⟨P, h, rfl⟩

/-- More points give a larger cell. -/
theorem cellSet_mono (s : ℝ) {L M : List Point} (h : L ⊆ M) : cellSet s L ⊆ cellSet s M :=
  convexHull_mono (image_mono fun _ hP => h hP)

/-- The inner product with a point is the functional in the unit. -/
theorem inner_point (s : ℝ) (w P : Point) :
    ⟪point 1 w, point s P⟫_ℝ = s * (dot w P : ℤ) := by
  simp [point, dot, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem disjoint_of_sepByB {s : ℝ} (hs : 0 < s) {w : Point} {L M : List Point}
    (h : sepByB w L M = true) : Disjoint (cellSet s L) (cellSet s M) := by
  have key : ∀ {L M : List Point} (c : ℤ),
      (∀ P ∈ L, dot w P ≤ c) → (∀ Q ∈ M, c < dot w Q) →
      Disjoint (cellSet s L) (cellSet s M) := fun {L M} c hL hM => by
    refine Set.disjoint_left.2 fun x hx hy => ?_
    have hlin : IsLinearMap ℝ fun x : E3 => ⟪point 1 w, x⟫_ℝ :=
      ⟨fun a b => inner_add_right _ _ _, fun a b => real_inner_smul_right _ _ _⟩
    have h₁ : ⟪point 1 w, x⟫_ℝ ≤ s * c := (convexHull_min (image_subset_iff.2 fun P hP => by
      simp only [mem_preimage, mem_ofPred_eq, inner_point]
      exact mul_le_mul_of_nonneg_left (Int.cast_le.2 (hL P hP)) hs.le)
      (convex_halfSpace_le hlin _) : cellSet s L ⊆ {x | ⟪point 1 w, x⟫_ℝ ≤ s * c}) hx
    have h₂ : s * c < ⟪point 1 w, x⟫_ℝ := (convexHull_min (image_subset_iff.2 fun P hP => by
      simp only [mem_preimage, mem_ofPred_eq, inner_point]
      exact mul_lt_mul_of_pos_left (Int.cast_lt.2 (hM P hP)) hs)
      (convex_halfSpace_gt hlin _) : cellSet s M ⊆ {x | s * c < ⟪point 1 w, x⟫_ℝ}) hy
    linarith
  match L, M with
  | [], _ => simp [cellSet]
  | _ :: _, [] => simp [cellSet]
  | P :: L, Q :: M =>
    simp only [sepByB, Bool.or_eq_true, ltB_iff] at h
    rcases h with h | h
    · exact key _ (maxDot_mem w L P) fun R hR => h.trans_le (minDot_mem w M Q R hR)
    · exact (key _ (maxDot_mem w M Q) fun R hR => h.trans_le (minDot_mem w L P R hR)).symm

/-- Cells that are apart are disjoint. -/
theorem disjoint_of_hullsApartB {s : ℝ} (hs : 0 < s) {ws : List Point} {L M : List Point}
    (h : hullsApartB ws L M = true) : Disjoint (cellSet s L) (cellSet s M) := by
  unfold hullsApartB at h
  split at h
  · simp only [Bool.or_eq_true, List.any_eq_true] at h
    rcases h with ⟨w, -, h⟩ | h <;> exact disjoint_of_sepByB hs h
  · obtain ⟨w, -, h⟩ := List.any_eq_true.1 h
    exact disjoint_of_sepByB hs h

theorem samePointB_iff {P Q : Point} : samePointB P Q = true ↔ P = Q := by
  simp only [samePointB, Bool.not_eq_true', ← Bool.not_eq_true, Bool.or_eq_true, ltB_iff]
  obtain ⟨a, b, c⟩ := P
  obtain ⟨a', b', c'⟩ := Q
  simp only [Prod.mk.injEq]
  omega

theorem point_add (s : ℝ) (P Q : Point) : point s (P + Q) = point s P + point s Q := by
  ext i
  fin_cases i <;> simp [point] <;> ring

/-- **A point with coordinates along a parallelepiped is in its cell.** -/
theorem mem_cellSet_parCell (s : ℝ) (O A B C : Point) {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    point s O + a • point s A + b • point s B + c • point s C ∈ cellSet s (parCell O A B C) := by
  have hconv := (isCompact_convex_cellSet s (parCell O A B C)).2
  have mem : ∀ P ∈ parCell O A B C, point s P ∈ cellSet s (parCell O A B C) :=
    fun P hP => point_mem_cellSet s hP
  have step : ∀ {x v : E3}, x ∈ cellSet s (parCell O A B C) →
      x + v ∈ cellSet s (parCell O A B C) → ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      x + t • v ∈ cellSet s (parCell O A B C) := fun hx hxv t ht => by
    have := hconv hx hxv (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
    convert this using 1
    module
  simp only [parCell, List.forall_mem_cons, point_add] at mem
  obtain ⟨m₀, m₁, m₂, m₃, m₄, m₅, m₆, m₇, -⟩ := mem
  refine step (step (step m₀ m₁ ha) ?_ hb) ?_ hc
  · rw [add_right_comm]
    exact step m₂ (by rw [add_right_comm]; exact m₃) ha
  · rw [add_right_comm _ _ (point s C), add_right_comm _ _ (point s C)]
    refine step (step m₄ (by rw [add_right_comm]; exact m₅) ha) ?_ hb
    rw [add_right_comm]
    refine step (by rw [add_right_comm]; exact m₆) ?_ ha
    have e : point s O + point s C + point s B + point s A =
        point s O + point s A + point s B + point s C := by abel
    rw [e]
    exact m₇

/-- **A point within `d` of a segment in each coordinate is in the padded cell.** -/
theorem mem_cellSet_padded {s : ℝ} (hs : 0 ≤ s) {d : ℤ} {P Q : Point} {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {x : E3}
    (hx : ∀ i, |x i - ((1 - τ) • point s P + τ • point s Q) i| ≤ s * d) :
    x ∈ cellSet s (paddedCell d P Q) := by
  set δ := x - ((1 - τ) • point s P + τ • point s Q) with hδ
  have hd : ∀ i, |δ i| ≤ s * d := fun i => by simpa [hδ] using hx i
  have key : ∀ R, point s R + δ ∈ cellSet s (padCorners d R) := fun R => by
    rcases (mul_nonneg hs (abs_nonneg (d : ℝ))).eq_or_lt with h0 | hpos
    · have hz : δ = 0 := by
        ext i
        have := (hd i).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hs)
        rw [← h0] at this
        simpa using abs_nonpos_iff.1 this
      have hc : R - (d, d, d) ∈ padCorners d R := by simp [padCorners, parCell]
      have hp : point s R = point s (R - (d, d, d)) := by
        rcases mul_eq_zero.1 h0.symm with h | h
        · ext i
          fin_cases i <;> simp [point, h]
        · rw [abs_eq_zero, Int.cast_eq_zero] at h
          ext i
          fin_cases i <;> simp [point, h]
      rw [hz, add_zero, hp]
      exact point_mem_cellSet s hc
    · have hd0 : 0 < s * d := by
        rcases le_or_gt 0 (d : ℝ) with h | h
        · rwa [abs_of_nonneg h] at hpos
        · exact absurd ((abs_nonneg _).trans (hd 0)) (not_le.2 (mul_neg_of_pos_of_neg
            (pos_of_mul_pos_left hpos (abs_nonneg _)) h))
      have hI : ∀ i, (δ i + s * d) / (2 * (s * d)) ∈ Icc (0 : ℝ) 1 := fun i => by
        obtain ⟨h₁, h₂⟩ := abs_le.1 (hd i)
        exact ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).2 (by linarith)⟩
      have hs0 : s ≠ 0 := fun h => by simp [h] at hd0
      have hdz : (d : ℝ) ≠ 0 := fun h => by simp [h] at hd0
      refine Eq.subst (motive := fun y => y ∈ cellSet s (padCorners d R)) ?_
        (mem_cellSet_parCell s (R - (d, d, d)) (2 * d, 0, 0) (0, 2 * d, 0) (0, 0, 2 * d)
          (hI 0) (hI 1) (hI 2))
      ext i
      fin_cases i <;> simp [point] <;> field_simp <;> ring
  have := (isCompact_convex_cellSet s (paddedCell d P Q)).2
    (cellSet_mono s (List.subset_append_left _ _) (key P))
    (cellSet_mono s (List.subset_append_right _ _) (key Q)) (sub_nonneg.2 hτ.2) hτ.1
    (sub_add_cancel _ _)
  convert this using 1
  rw [hδ]
  module

variable {ws : List Point}

theorem skipApartB_getElem : ∀ {l : List (List Point)}, skipApartB ws l = true →
    ∀ {a b : ℕ} (hab : a + 2 ≤ b) (hb : b < l.length),
      hullsApartB ws l[a] l[b] = true := by
  intro l
  induction l with
  | nil => intro _ a b _ hb; simp at hb
  | cons A l ih =>
    intro h a b hab hb
    match l, a, b, hab with
    | [], _, _, _ => simp at hb; omega
    | B :: l, 0, b + 2, _ =>
      simp only [skipApartB, Bool.and_eq_true, List.all_eq_true] at h
      simpa using h.1 _ (List.getElem_mem (l := l) (n := b) (by simpa using hb))
    | B :: l, a + 1, b + 1, hab =>
      simp only [skipApartB, Bool.and_eq_true] at h
      simpa using ih h.2 (a := a) (b := b) (by omega) (by simpa using hb)

theorem cyclicApartB_getElem {l : List (List Point)} (h : cyclicApartB ws l = true) {a b : ℕ}
    (hab : a + 2 ≤ b) (hb : b < l.length) (hclose : ¬(a = 0 ∧ b + 1 = l.length)) :
    hullsApartB ws l[a] l[b] = true := by
  match l, a, b, hab with
  | [], _, _, _ => simp at hb
  | A :: l, 0, b + 2, _ =>
    simp only [cyclicApartB, Bool.and_eq_true, List.all_eq_true] at h
    have hb' : b + 1 < l.dropLast.length := by
      simp at hb hclose ⊢
      omega
    have := h.1 _ (List.getElem_mem (l := l.dropLast.drop 1) (n := b)
      (by rw [List.length_drop]; omega))
    simpa [Nat.add_comm 1 b] using this
  | A :: l, a + 1, b + 1, hab =>
    simp only [cyclicApartB, Bool.and_eq_true] at h
    simpa using skipApartB_getElem h.2 (a := a) (b := b) (by omega) (by simpa using hb)

theorem listsApartB_getD : ∀ {L : List (List (List Point))}, listsApartB ws L = true →
    ∀ {i j : ℕ}, i < j → j < L.length → ∀ A ∈ L.getD i [], ∀ B ∈ L.getD j [],
      hullsApartB ws A B = true := by
  intro L
  induction L with
  | nil => intro _ i j _ hj; simp at hj
  | cons l L ih =>
    intro h i j hij hj A hA B hB
    simp only [listsApartB, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [List.getD_cons_succ] at hB
    have hj' : j < L.length := by simpa using hj
    match i with
    | 0 =>
      rw [List.getD_cons_zero] at hA
      rw [List.getD_eq_getElem _ _ hj'] at hB
      exact h.1 _ (List.getElem_mem hj') A hA B hB
    | i + 1 =>
      rw [List.getD_cons_succ] at hA
      exact ih h.2 (by omega) hj' A hA B hB

/-- In a cyclic list that is apart, cells of edges without a common end are disjoint. -/
theorem disjoint_cellSet_of_edgesApart {s : ℝ} (hs : 0 < s) {B : List (List Point)}
    (hB : cyclicApartB ws B = true)
    {k l : ℤ} (hkl : EdgesApart B.length k l) {a b : ℕ}
    (ha : a = (k % (B.length : ℤ)).toNat) (hb : b = (l % (B.length : ℤ)).toNat)
    (hal : a < B.length) (hbl : b < B.length) : Disjoint (cellSet s B[a]) (cellSet s B[b]) := by
  have hpos : (0 : ℤ) < (B.length : ℤ) := by omega
  have hka : (a : ℤ) = k % (B.length : ℤ) :=
    ha ▸ Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hlb : (b : ℤ) = l % (B.length : ℤ) :=
    hb ▸ Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have key : ∀ z : ℤ, 2 ≤ |(b : ℤ) - a - z * B.length| := fun z => by
    have h := hkl (z + l / B.length - k / B.length)
    have e : l - k - (z + l / B.length - k / B.length) * B.length =
        (b : ℤ) - a - z * B.length := by
      linear_combination hka - hlb - Int.emod_add_mul_ediv l B.length +
        Int.emod_add_mul_ediv k B.length
    rwa [e] at h
  have k0 := key 0
  have k1 := key 1
  have k2 := key (-1)
  simp only [zero_mul, one_mul, neg_mul, le_abs] at k0 k1 k2
  clear key hka hlb ha hb hkl
  rcases Nat.lt_or_ge a b with hlt | hle
  · exact disjoint_of_hullsApartB hs
      (cyclicApartB_getElem hB (a := a) (b := b) (by omega) hbl (by omega))
  · exact (disjoint_of_hullsApartB hs
      (cyclicApartB_getElem hB (a := b) (b := a) (by omega) hal (by omega))).symm

/-- **Cells that hold a polygon hold the two ends of each edge.** -/
theorem cyclicPoint_mem_of_hullsHoldB (s : ℝ) {v : List Point} {a : List (List Point)}
    (h : hullsHoldB v a = true) (k : ℤ) :
    cyclicPoint s v k ∈ cellSet s (cyclicCell a k) ∧
      cyclicPoint s v (k + 1) ∈ cellSet s (cyclicCell a k) := by
  simp only [hullsHoldB, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, List.all_eq_true] at h
  obtain ⟨⟨hpos, hlen⟩, hh⟩ := h
  set b := (k % (v.length : ℤ)).toNat with hb
  have hbv : b < v.length := by
    have := Int.emod_lt_of_pos k (Int.natCast_pos.2 hpos)
    have := Int.emod_nonneg k (Int.natCast_ne_zero.2 hpos.ne')
    omega
  have hab : b < (a.zip (v.zip (v.rotate 1))).length := by
    simp only [List.length_zip, List.length_rotate]
    omega
  have hh2 := hh _ (List.getElem_mem hab)
  simp only [List.getElem_zip, List.getElem_rotate] at hh2
  obtain ⟨h₁, h₂⟩ := hh2
  have hnext : ((k + 1) % (v.length : ℤ)).toNat = (b + 1) % v.length := by
    have e : ((b : ℕ) : ℤ) = k % (v.length : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have : (((b + 1) % v.length : ℕ) : ℤ) = (k + 1) % (v.length : ℤ) := by
      push_cast
      rw [e, Int.emod_add_emod]
    omega
  have hcell : cyclicCell a k = a[b]'(hlen ▸ hbv) := by
    simp only [cyclicCell, ← hlen]
    exact List.getD_eq_getElem _ _ _
  simp only [List.any_eq_true, samePointB_iff, exists_eq_right'] at h₁ h₂
  refine ⟨?_, ?_⟩ <;> rw [hcell, cyclicPoint] <;> refine point_mem_cellSet s ?_
  · rwa [List.getD_eq_getElem _ _ hbv]
  · rw [hnext, List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
    exact h₂

/-- **Hulls that fit are cells for the polygons.** -/
theorem cells_of_hullsFitB {n : ℕ} {s : ℝ} (hs : 0 < s) {S : List (List Point)}
    {Cs : List (List (List Point))} (hn : S.length = n) (h : hullsFitB ws S Cs = true) :
    (∀ (i : Fin n) (k : ℤ), cellSet s (cyclicCell (Cs.getD i []) (k + (S.getD i []).length)) =
      cellSet s (cyclicCell (Cs.getD i []) k)) ∧
    (∀ (i : Fin n) (k : ℤ), IsCompact (cellSet s (cyclicCell (Cs.getD i []) k)) ∧
      Convex ℝ (cellSet s (cyclicCell (Cs.getD i []) k)) ∧
      cyclicPoint s (S.getD i []) k ∈ cellSet s (cyclicCell (Cs.getD i []) k) ∧
      cyclicPoint s (S.getD i []) (k + 1) ∈ cellSet s (cyclicCell (Cs.getD i []) k)) ∧
    ∀ (i j : Fin n) (k l : ℤ), (i ≠ j ∨ EdgesApart (S.getD i []).length k l) →
      Disjoint (cellSet s (cyclicCell (Cs.getD i []) k))
        (cellSet s (cyclicCell (Cs.getD j []) l)) := by
  simp only [hullsFitB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, hhold⟩, hcyc⟩, hlists⟩ := h
  have hold : ∀ i : Fin n, hullsHoldB (S.getD i []) (Cs.getD i []) = true := fun i => by
    have hi : (i : ℕ) < (S.zip Cs).length := by simp; omega
    have := hhold _ (List.getElem_mem hi)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    simpa using this
  have hln : ∀ i : Fin n, 0 < (S.getD i []).length ∧
      (S.getD i []).length = (Cs.getD i []).length := fun i => by
    have := hold i
    simp only [hullsHoldB, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at this
    exact this.1
  have hidx : ∀ (i : Fin n) (k : ℤ),
      (k % ((S.getD i []).length : ℤ)).toNat < (S.getD i []).length := fun i k => by
    have := Int.emod_lt_of_pos k (Int.natCast_pos.2 (hln i).1)
    have := Int.emod_nonneg k (Int.natCast_ne_zero.2 (hln i).1.ne')
    omega
  refine ⟨fun i k => ?_, fun i k => ⟨(isCompact_convex_cellSet _ _).1,
    (isCompact_convex_cellSet _ _).2, ?_⟩, fun i j k l hc => ?_⟩
  · simp only [cyclicCell, ← (hln i).2, Int.add_emod_right]
  · exact cyclicPoint_mem_of_hullsHoldB s (hold i) k
  · have hai : (k % ((S.getD i []).length : ℤ)).toNat < (Cs.getD i []).length :=
      (hln i).2 ▸ hidx i k
    have hbj : (l % ((S.getD j []).length : ℤ)).toNat < (Cs.getD j []).length :=
      (hln j).2 ▸ hidx j l
    simp only [cyclicCell, ← (hln i).2, ← (hln j).2]
    rw [List.getD_eq_getElem _ _ hai, List.getD_eq_getElem _ _ hbj]
    rcases eq_or_ne i j with rfl | hij
    · exact disjoint_cellSet_of_edgesApart hs (hcyc _ (by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _))
        ((hln i).2 ▸ hc.resolve_left fun h => h rfl) (by rw [(hln i).2]) (by rw [(hln i).2]) hai hbj
    · have hmem : ∀ (i : Fin n) {a : ℕ} (ha : a < (Cs.getD i []).length),
          (Cs.getD i [])[a] ∈ Cs.getD i [] := fun i a ha => List.getElem_mem ha
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact disjoint_of_hullsApartB hs
          (listsApartB_getD hlists hlt (by omega) _ (hmem i hai) _ (hmem j hbj))
      · exact (disjoint_of_hullsApartB hs
          (listsApartB_getD hlists hgt (by omega) _ (hmem j hbj) _ (hmem i hai))).symm

theorem cyclicVertex_eq_cyclicPoint (s : ℝ) (l : List Point) (k : ℕ) :
    cyclicVertex s l k = cyclicPoint s l k := by
  rw [cyclicVertex, cyclicPoint, show ((k : ℤ) % (l.length : ℤ)).toNat = k % l.length by omega]

/-- **Hulls that hold two polygons, the one list apart from the other, are cells for their
linking integral.** -/
theorem pair_cells_of_hullsApartB {s : ℝ} (hs : 0 < s) {A B : List Point} {ws : List Point}
    {a b : List (List Point)} (hA : hullsHoldB A a = true) (hB : hullsHoldB B b = true)
    (hab : ∀ C ∈ a, ∀ D ∈ b, hullsApartB ws C D = true) :
    (∀ k < A.length, Convex ℝ (cellSet s (cyclicCell a k)) ∧
      cyclicVertex s A k ∈ cellSet s (cyclicCell a k) ∧
      cyclicVertex s A (k + 1) ∈ cellSet s (cyclicCell a k)) ∧
    (∀ k < B.length, Convex ℝ (cellSet s (cyclicCell b k)) ∧
      cyclicVertex s B k ∈ cellSet s (cyclicCell b k) ∧
      cyclicVertex s B (k + 1) ∈ cellSet s (cyclicCell b k)) ∧
    ∀ j < A.length, ∀ k < B.length,
      Disjoint (cellSet s (cyclicCell a j)) (cellSet s (cyclicCell b k)) := by
  have hlen : ∀ {v : List Point} {c : List (List Point)}, hullsHoldB v c = true →
      ∀ j < v.length, cyclicCell c j ∈ c := fun {v c} h j hj => by
    simp only [hullsHoldB, Bool.and_eq_true, beq_iff_eq] at h
    rw [cyclicCell, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast,
      List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  simp only [cyclicVertex_eq_cyclicPoint, Nat.cast_add, Nat.cast_one]
  exact ⟨fun k _ => ⟨(isCompact_convex_cellSet _ _).2, cyclicPoint_mem_of_hullsHoldB s hA k⟩,
    fun k _ => ⟨(isCompact_convex_cellSet _ _).2, cyclicPoint_mem_of_hullsHoldB s hB k⟩,
    fun j hj k hk =>
      disjoint_of_hullsApartB hs (hab _ (hlen hA j hj) _ (hlen hB k hk))⟩

/-- The place where the piece `k` begins, the pieces having `m` intervals. -/
def pieceStart (m : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, m j

/-- The break points of the first `N` pieces in a row. -/
def pieceBreak (m : ℕ → ℕ) (g : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => g 0 0
  | N + 1, r => if r < pieceStart m N then pieceBreak m g N r else g N (r - pieceStart m N)

theorem pieceBreak_apply {m : ℕ → ℕ} {g : ℕ → ℕ → ℝ} :
    ∀ {N k a : ℕ}, k < N → a < m k → pieceBreak m g N (pieceStart m k + a) = g k a
  | N + 1, k, a, hk, ha => by
    rcases Nat.lt_or_ge k N with h | h
    · have hlt : pieceStart m k + a < pieceStart m N := by
        have := Finset.sum_range_succ m k
        have := Finset.sum_le_sum_of_subset (f := m) (Finset.range_subset_range.2 h)
        simp only [pieceStart, Nat.succ_eq_add_one] at *
        omega
      rw [pieceBreak, if_pos hlt, pieceBreak_apply h ha]
    · obtain rfl : k = N := by omega
      rw [pieceBreak, if_neg (by omega), Nat.add_sub_cancel_left]

theorem exists_piece {m : ℕ → ℕ} : ∀ {N r : ℕ}, r < pieceStart m N →
    ∃ k < N, ∃ a < m k, r = pieceStart m k + a
  | 0, r, h => by simp [pieceStart] at h
  | N + 1, r, h => by
    rcases Nat.lt_or_ge r (pieceStart m N) with h' | h'
    · obtain ⟨k, hk, a, ha, e⟩ := exists_piece h'
      exact ⟨k, by omega, a, ha, e⟩
    · refine ⟨N, by omega, r - pieceStart m N, ?_, by omega⟩
      have := Finset.sum_range_succ m N
      simp only [pieceStart] at *
      omega

/-- **A curve with break points given piece by piece runs along a polygon.**  The piece `k` has
`m k` intervals between the points `g k a`, the next piece begins where it ends and the last one
ends a period after the first begins.  The turns are asked inside the pieces and at the joins. -/
theorem exists_runsAlong_of_pieces {N : ℕ} (hN : 0 < N) {m : ℕ → ℕ} (hm : ∀ k < N, 0 < m k)
    {g : ℕ → ℕ → ℝ} (hlt : ∀ k < N, ∀ a < m k, g k a < g k (a + 1))
    (hjoin : ∀ k, k + 1 < N → g k (m k) = g (k + 1) 0)
    (hclose : g (N - 1) (m (N - 1)) = g 0 0 + 2 * Real.pi) {v : ℤ → E3} {C : ℤ → Set E3}
    (hv : ∀ k, v (k + pieceStart m N) = v k) (hC : ∀ k, C (k + pieceStart m N) = C k)
    {γ : ℝ → E3} (hγ : Function.Periodic γ (2 * Real.pi))
    (hmem : ∀ k < N, ∀ a < m k, ∀ t ∈ Icc (g k a) (g k (a + 1)),
      γ t ∈ C (pieceStart m k + a : ℕ))
    (hin : ∀ k < N, ∀ a, a + 1 < m k → ∀ z : ℤ, z = (pieceStart m k + a : ℕ) →
      ∃ w : E3, 0 < ⟪v (z + 1) - v z, w⟫_ℝ ∧ 0 < ⟪v (z + 2) - v (z + 1), w⟫_ℝ ∧
        ∀ t ∈ Icc (g k a) (g k (a + 2)), 0 < ⟪deriv γ t, w⟫_ℝ)
    (hbetween : ∀ k < N, ∀ z : ℤ, z = (pieceStart m k + (m k - 1) : ℕ) →
      ∃ w : E3, 0 < ⟪v (z + 1) - v z, w⟫_ℝ ∧ 0 < ⟪v (z + 2) - v (z + 1), w⟫_ℝ ∧
        ∀ t ∈ Icc (g k (m k - 1)) (g k (m k)) ∪
          Icc (g ((k + 1) % N) 0) (g ((k + 1) % N) 1), 0 < ⟪deriv γ t, w⟫_ℝ) :
    ∃ e : ℤ → ℝ, RunsAlong (pieceStart m N) v C e γ ∧
      ∀ k < N, ∀ a ≤ m k, e (pieceStart m k + a : ℕ) = g k a := by
  set M := pieceStart m N with hM
  have hMpos : (0 : ℤ) < (M : ℤ) := by
    have := Finset.single_le_sum (f := m) (fun j _ => Nat.zero_le (m j)) (Finset.mem_range.2 hN)
    have := hm 0 hN
    simp only [hM, pieceStart]
    omega
  let e : ℤ → ℝ := fun z =>
    pieceBreak m g N (z % (M : ℤ)).toNat + (z / (M : ℤ) : ℤ) * (2 * Real.pi)
  have hper : ∀ z, e (z + (M : ℤ)) = e z + 2 * Real.pi := fun z => by
    simp only [e, Int.add_emod_right]
    rw [show ((z : ℤ) + (M : ℤ)) / (M : ℤ) = z / (M : ℤ) + 1 by
      rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hMpos.ne']]
    push_cast
    ring
  have hsucc : ∀ k < N, ∀ a < m k, pieceStart m k + a < M := fun k hk a ha => by
    have := Finset.sum_range_succ m k
    have := Finset.sum_le_sum_of_subset (f := m) (Finset.range_subset_range.2 hk)
    simp only [hM, pieceStart, Nat.succ_eq_add_one] at *
    omega
  have hval : ∀ k < N, ∀ a < m k, e (pieceStart m k + a : ℕ) = g k a := fun k hk a ha => by
    have hr := hsucc k hk a ha
    simp only [e]
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 hr),
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 hr), Int.toNat_natCast,
      pieceBreak_apply hk ha]
    simp
  have hnext : ∀ k, pieceStart m k + m k = pieceStart m (k + 1) := fun k =>
    (Finset.sum_range_succ m k).symm
  have hend : ∀ k < N, ∀ a ≤ m k, e (pieceStart m k + a : ℕ) = g k a := by
    intro k hk a ha
    rcases ha.lt_or_eq with h | rfl
    · exact hval k hk a h
    rcases Nat.lt_or_ge (k + 1) N with h | h
    · rw [hjoin k h, hnext, ← hval (k + 1) h 0 (hm _ h)]
      simp
    · obtain rfl : k = N - 1 := by omega
      rw [hclose, hnext, Nat.sub_add_cancel hN]
      have h0 := hval 0 hN 0 (hm 0 hN)
      have := hper 0
      simp only [zero_add] at this
      simp only [pieceStart, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
        Nat.zero_add] at h0
      rw [← h0, ← this]
  have hjo : ∀ k < N, g ((k + 1) % N) 0 = g k (m k) + (if k + 1 < N then 0 else -(2 * Real.pi)) :=
    fun k hk => by
      split_ifs with h
      · rw [Nat.mod_eq_of_lt h, hjoin k h, add_zero]
      · obtain rfl : k = N - 1 := by omega
        rw [Nat.sub_add_cancel hN, Nat.mod_self, hclose]
        ring
  have hstep : ∀ z : ℤ, ∃ k < N, ∃ a < m k, ∃ q : ℤ,
      z = ((pieceStart m k + a : ℕ) : ℤ) + q * (M : ℤ) := fun z => by
    obtain ⟨k, hk, a, ha, he⟩ := exists_piece (m := m) (N := N) (r := (z % (M : ℤ)).toNat)
      (by have := Int.emod_lt_of_pos z hMpos; omega)
    refine ⟨k, hk, a, ha, z / (M : ℤ), ?_⟩
    rw [← he, Int.toNat_of_nonneg (Int.emod_nonneg _ hMpos.ne')]
    linarith [Int.emod_add_mul_ediv z M]
  have hshift : ∀ (q z : ℤ), e (z + q * (M : ℤ)) = e z + q * (2 * Real.pi) := fun q z => by
    induction q using Int.induction_on with
    | zero => simp
    | succ q ih =>
      rw [add_mul, one_mul, ← add_assoc, hper, ih]
      push_cast
      ring
    | pred q ih =>
      have := hper (z + (-(q : ℤ) - 1) * (M : ℤ))
      rw [show z + (-(q : ℤ) - 1) * (M : ℤ) + (M : ℤ) = z + -(q : ℤ) * (M : ℤ) by ring, ih] at this
      push_cast at this ⊢
      linarith
  have hderiv : Function.Periodic (deriv γ) (2 * Real.pi) := fun t => by
    rw [← deriv_comp_add_const, show (fun x => γ (x + 2 * Real.pi)) = γ from funext hγ]
  have hCi : ∀ q z, C (z + q * (M : ℤ)) = C z := fun q z => Function.Periodic.int_mul hC q z
  refine ⟨e, ⟨fun z => ?_, hper, fun z t ht => ?_, fun z => ?_⟩, hend⟩
  · obtain ⟨k, hk, a, ha, q, rfl⟩ := hstep z
    rw [show ((pieceStart m k + a : ℕ) : ℤ) + q * (M : ℤ) + 1 =
      ((pieceStart m k + (a + 1) : ℕ) : ℤ) + q * (M : ℤ) by push_cast; ring, hshift, hshift,
      hend k hk _ ha.le, hend k hk _ ha]
    linarith [hlt k hk a ha]
  · obtain ⟨k, hk, a, ha, q, rfl⟩ := hstep z
    rw [show ((pieceStart m k + a : ℕ) : ℤ) + q * (M : ℤ) + 1 =
      ((pieceStart m k + (a + 1) : ℕ) : ℤ) + q * (M : ℤ) by push_cast; ring, hshift, hshift,
      hend k hk _ ha.le, hend k hk _ ha] at ht
    rw [hCi, ← hγ.sub_int_mul_eq q]
    exact hmem k hk a ha _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · obtain ⟨k, hk, a, ha, q, rfl⟩ := hstep z
    set z₀ : ℤ := ((pieceStart m k + a : ℕ) : ℤ) with hz₀
    have hvs : ∀ c : ℤ, v (z₀ + q * (M : ℤ) + c) = v (z₀ + c) := fun c => by
      rw [add_right_comm]
      exact Function.Periodic.int_mul hv q _
    have hv0 : v (z₀ + q * (M : ℤ)) = v z₀ := Function.Periodic.int_mul hv q _
    rw [hvs, hvs, hv0, add_right_comm z₀ _ 2, hshift, hshift, hend k hk _ ha.le]
    rcases Nat.lt_or_ge (a + 1) (m k) with hlt' | hge
    · obtain ⟨w, h₁, h₂, h₃⟩ := hin k hk a hlt' z₀ rfl
      refine ⟨w, h₁, h₂, fun t ht => ?_⟩
      rw [show z₀ + 2 = ((pieceStart m k + (a + 2) : ℕ) : ℤ) by push_cast [hz₀]; ring,
        hend k hk _ hlt'] at ht
      rw [← hderiv.sub_int_mul_eq q]
      exact h₃ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · obtain rfl : a = m k - 1 := by omega
      obtain ⟨w, h₁, h₂, h₃⟩ := hbetween k hk z₀ rfl
      refine ⟨w, h₁, h₂, fun t ht => ?_⟩
      rw [← hderiv.sub_int_mul_eq q]
      rcases le_or_gt (t - q * (2 * Real.pi)) (g k (m k)) with h | h
      · exact h₃ _ (Or.inl ⟨by linarith [ht.1], h⟩)
      · have hmk := Nat.sub_add_cancel (hm k hk)
        have e₂ : e (z₀ + 2) = g ((k + 1) % N) 1 - (if k + 1 < N then 0 else -(2 * Real.pi)) := by
          split_ifs with hkN
          · rw [Nat.mod_eq_of_lt hkN, sub_zero, ← hend (k + 1) hkN 1 (hm _ hkN), ← hnext]
            congr 1
            push_cast [hz₀]
            omega
          · obtain rfl : k = N - 1 := by omega
            have e0 := hend 0 hN 1 (hm 0 hN)
            rw [Nat.sub_add_cancel hN, Nat.mod_self, ← e0, sub_neg_eq_add, ← hper]
            congr 1
            have := hnext (N - 1)
            rw [Nat.sub_add_cancel hN] at this
            have h00 : pieceStart m 0 = 0 := Finset.sum_range_zero _
            simp only [hz₀, hM, h00]
            push_cast
            omega
        rw [e₂] at ht
        have hs := hjo k hk
        rw [← sub_zero (t - q * (2 * Real.pi)), ← add_sub_cancel_right (t - q * (2 * Real.pi))
          (if k + 1 < N then 0 else -(2 * Real.pi))]
        by_cases hkN : k + 1 < N
        · rw [if_pos hkN] at hs ht ⊢
          simp only [sub_zero, add_zero] at *
          exact h₃ _ (Or.inr ⟨by linarith, by linarith [ht.2]⟩)
        · rw [if_neg hkN] at hs ht ⊢
          rw [sub_zero, show t - q * (2 * Real.pi) + -(2 * Real.pi) - -(2 * Real.pi) =
            t - q * (2 * Real.pi) + -(2 * Real.pi) + 2 * Real.pi by ring, hderiv]
          exact h₃ _ (Or.inr ⟨by linarith, by linarith [ht.2]⟩)

/-- A curve that runs along a polygon runs in its cells in the first period. -/
theorem RunsAlong.runsIn {N : ℕ} (hN : 0 < N) {v : ℤ → E3} {C : ℤ → Set E3} {e : ℤ → ℝ}
    {γ : ℝ → E3} (h : RunsAlong N v C e γ) :
    RunsIn N (fun k => C k) (fun k => e k) γ := by
  refine ⟨⟨hN, fun k _ => ?_, ?_⟩, fun k _ t ht => h.mem k t ?_⟩
  · simpa using h.lt k
  · simpa using h.periodic 0
  · simpa using ht

end FarFloer.HaydenSundberg

end
