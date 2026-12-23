/-
The polygons and cells along the carried parallels, edge by edge.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ImagePolygons

/-!
# The blocks of the image polygons

The polygon along a carried parallel and the list of its cells fall into one block for each edge of
the core: one place for an edge off the moved bore and 87 for a passage.  Here a block is described
with the height over the sheet increasing along it, and what the curves need of the vertices on the
passages is decided by comparisons of integers.

## Main definitions and results

* `FarFloer.HaydenSundberg.pieceCount`, `FarFloer.HaydenSundberg.risingVertices`,
  `FarFloer.HaydenSundberg.risingCell`.
* `FarFloer.HaydenSundberg.getD_imagePolygon`, `FarFloer.HaydenSundberg.subset_imageCells`.
* `FarFloer.HaydenSundberg.passage_facts`.
-/

open Knot.PolygonChain

namespace FarFloer.HaydenSundberg

/-- The number of places of the block of the edge `e`. -/
def pieceCount (s i : Fin 2) (e : ℕ) : ℕ :=
  if e ∈ movedPassages s i then 87 else 1

/-- The start of the edge `e` of a shifted core. -/
def edgeStart (h : ℤ) (i : Fin 2) (e : ℕ) : Point :=
  (shiftedCore h i).getD e (0, 0, 0)

/-- Its end. -/
def edgeEnd (h : ℤ) (i : Fin 2) (e : ℕ) : Point :=
  (shiftedCore h i).getD ((e + 1) % (shiftedCore h i).length) (0, 0, 0)

/-- The vertex of the polygon at a knot of a passage. -/
def knotVertex (s : Fin 2) (k : ℤ × ℤ × ℤ) : Point :=
  (fineFloor k.1 + sheetLevel s (fineCentre s + k.2.1), fineCentre s + k.2.1, k.2.2)

/-- The vertices on a passage with its ends, the height over the sheet increasing. -/
def risingVertices (s : Fin 2) (A B : Point) : List Point :=
  (if A.1 ≤ B.1 then A else B) :: (passageKnots s (passageOffset s A)).map (knotVertex s) ++
    [if A.1 ≤ B.1 then B else A]

/-- The cell of the interval `j` of a passage, counted with the height increasing. -/
def risingCell (s : Fin 2) (A B : Point) (j : ℕ) : List Point :=
  let K := passageKnots s (passageOffset s A)
  if j = 0 then
    (if A.1 ≤ B.1 then A else B) :: centreStage s (fineCeil (K.headD (0, 0, 0)).1) (K.headD 0).2 ++
      padCorners 20000 (if A.1 ≤ B.1 then A else B)
  else if j = 86 then
    (if A.1 ≤ B.1 then B else A) ::
      centreStage s (fineFloor (K.getLastD (0, 0, 0)).1) (K.getLastD 0).2 ++
      padCorners 20000 (if A.1 ≤ B.1 then B else A)
  else pieceCell s (K.getD (j - 1) 0) (K.getD j 0)

/-- The place in the rising order of the interval `a` of a passage. -/
def risingPlace (A B : Point) (a : ℕ) : ℕ :=
  if A.1 ≤ B.1 then a else 86 - a

/-- The vertices of the block of an edge, with the one after it. -/
def blockPoint (s : Fin 2) (h : ℤ) (i : Fin 2) (e a : ℕ) : Point :=
  let A := edgeStart h i e
  let B := edgeEnd h i e
  if e ∈ movedPassages s i then
    (risingVertices s A B).getD (if A.1 ≤ B.1 then a else 87 - a) (0, 0, 0)
  else if a = 0 then A else B

/-- The cells of the block of an edge, before the vertices are added. -/
def blockCell (s : Fin 2) (h : ℤ) (i : Fin 2) (e a : ℕ) : List Point :=
  let A := edgeStart h i e
  let B := edgeEnd h i e
  if e ∈ movedPassages s i then risingCell s A B (risingPlace A B a) else edgeCell A B

/-! ### The lists -/

/-- Places in a list put together from blocks. -/
theorem getD_flatMap_range {α : Type*} (f : ℕ → List α) (x : α) :
    ∀ {N k a : ℕ}, k < N → a < (f k).length →
      ((List.range N).flatMap f).getD (pieceStart (fun j => (f j).length) k + a) x =
        (f k).getD a x
  | N + 1, k, a, hk, ha => by
    have hlen : ∀ M, ((List.range M).flatMap f).length = pieceStart (fun j => (f j).length) M := by
      intro M
      induction M with
      | zero => rfl
      | succ M ih => simp [List.range_succ, pieceStart, Finset.sum_range_succ] at ih ⊢; omega
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_or_ge k N with h | h
    · have hlt : pieceStart (fun j => (f j).length) k + a <
          pieceStart (fun j => (f j).length) N := by
        have := Finset.sum_range_succ (fun j => (f j).length) k
        have := Finset.sum_le_sum_of_subset (f := fun j => (f j).length)
          (Finset.range_subset_range.2 h)
        simp only [pieceStart, Nat.succ_eq_add_one] at *
        omega
      rw [List.getD_append _ _ _ _ (hlen N ▸ hlt), getD_flatMap_range f x h ha]
    · obtain rfl : k = N := by omega
      rw [List.getD_append_right _ _ _ _ (hlen k ▸ Nat.le_add_right _ _), hlen,
        Nat.add_sub_cancel_left]

/-- A list or its reverse, read place by place. -/
theorem ite_reverse_eq_map_getD {α : Type*} (c : Prop) [Decidable c] (l : List α) (x : α) {n : ℕ}
    (hn : l.length = n) :
    (if c then l else l.reverse) =
      (List.range n).map fun a => l.getD (if c then a else n - 1 - a) x := by
  subst hn
  by_cases h : c
  · exact List.ext_getElem (by simp [h]) fun j hj _ => by simp [h] at hj; simp [h, hj]
  · refine List.ext_getElem (by simp [h]) fun j hj _ => ?_
    simp [h] at hj
    simp [h, List.getElem?_eq_getElem (show l.length - 1 - j < l.length by omega)]

/-- A passage has 86 knots. -/
theorem length_passageKnots (s : Fin 2) (d : ℤ × ℤ) : (passageKnots s d).length = 86 :=
  rfl

/-- A passage with its ends has 88 vertices. -/
theorem length_risingVertices (s : Fin 2) (A B : Point) : (risingVertices s A B).length = 88 := by
  simp [risingVertices, length_passageKnots]

/-- The blocks as they are listed. -/
theorem block_lists : ∀ s i : Fin 2, ∀ h ∈ [(-1 : ℤ), 1], ∀ e ∈ movedPassages s i,
    edgeStart h i e :: passageVertices s (edgeStart h i e) (edgeEnd h i e) ++ [edgeEnd h i e] =
        (List.range 88).map (blockPoint s h i e) ∧
      passageCells s (edgeStart h i e) (edgeEnd h i e) =
        (List.range 87).map (blockCell s h i e) := by
  intro s i h _ e he
  have hK := length_passageKnots s (passageOffset s (edgeStart h i e))
  refine ⟨?_, ?_⟩
  · have hl := length_risingVertices s (edgeStart h i e) (edgeEnd h i e)
    have e₁ : blockPoint s h i e = fun a =>
        (risingVertices s (edgeStart h i e) (edgeEnd h i e)).getD
        (if (edgeStart h i e).1 ≤ (edgeEnd h i e).1 then a else 88 - 1 - a) (0, 0, 0) :=
      funext fun a => if_pos he
    rw [e₁, ← ite_reverse_eq_map_getD _ _ _ hl]
    by_cases hle : (edgeStart h i e).1 ≤ (edgeEnd h i e).1 <;>
      simp [risingVertices, passageVertices, knotVertex, hle]
  · have e₁ : blockCell s h i e = fun a => risingCell s (edgeStart h i e) (edgeEnd h i e)
        (risingPlace (edgeStart h i e) (edgeEnd h i e) a) := funext fun a => if_pos he
    simp only [e₁, passageCells]
    rw [ite_reverse_eq_map_getD _ _ [] (n := 87) (by simp [hK])]
    refine List.map_congr_left fun a ha => ?_
    have ha : a < 87 := List.mem_range.1 ha
    have hj : (if (edgeStart h i e).1 ≤ (edgeEnd h i e).1 then a else 86 - a) < 87 := by
      split <;> omega
    rw [risingPlace]
    generalize (if (edgeStart h i e).1 ≤ (edgeEnd h i e).1 then a else 86 - a) = j at hj ⊢
    rcases j with - | k
    · simp [risingCell, Prod.mk_zero_zero]
    rcases Nat.lt_or_ge k 85 with hk | hk
    · rw [risingCell, if_neg (show ¬k + 1 = 0 by omega),
        if_neg (show ¬k + 1 = 86 by omega), List.cons_append, List.getD_cons_succ,
        List.getD_append _ _ _ _ (by simp [hK, hk]), List.getD_eq_getElem _ _ (by simp [hK, hk]),
        List.getElem_zipWith, List.getElem_tail, Nat.add_sub_cancel,
        List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    · obtain rfl : k = 85 := by omega
      simp [risingCell, hK, Prod.mk_zero_zero]

set_option maxRecDepth 100000 in
/-- The lengths: the blocks make up the polygon and its cells, and no edge is missing. -/
theorem length_blocks : ∀ s i : Fin 2, ∀ h ∈ [(-1 : ℤ), 1],
    (imagePolygon s h i).length = pieceStart (pieceCount s i) (shiftedCore h i).length ∧
      (imageCells s h i).length = pieceStart (pieceCount s i) (shiftedCore h i).length ∧
      (shiftedCore h i).length = (pairCorePolygons i).length ∧
      ∀ e ∈ movedPassages s i, e < (shiftedCore h i).length ∧
        (e + (shiftedCore h i).length - 1) % (shiftedCore h i).length ∉ movedPassages s i ∧
        (e + 1) % (shiftedCore h i).length ∉ movedPassages s i := by
  decide +kernel

/-- **The vertices of the polygon in blocks.** -/
theorem getD_imagePolygon {s i : Fin 2} {h : ℤ} (hh : h ∈ [(-1 : ℤ), 1]) {k a : ℕ}
    (hk : k < (shiftedCore h i).length) (ha : a < pieceCount s i k) :
    (imagePolygon s h i).getD (pieceStart (pieceCount s i) k + a) (0, 0, 0) =
      blockPoint s h i k a := by
  let f : ℕ → List Point := fun e => edgeStart h i e ::
    if e ∈ movedPassages s i then passageVertices s (edgeStart h i e) (edgeEnd h i e) else []
  have hf : ∀ e, (f e).length = pieceCount s i e := fun e => by
    by_cases he : e ∈ movedPassages s i
    · have := congrArg List.length (block_lists s i h hh e he).1
      simp at this
      simp [f, pieceCount, he, this]
    · simp [f, pieceCount, he]
  have e₁ : imagePolygon s h i = (List.range (shiftedCore h i).length).flatMap f := rfl
  have e₂ := getD_flatMap_range f (0, 0, 0) hk (a := a) (by rwa [hf])
  rw [show (fun j => (f j).length) = pieceCount s i from funext hf] at e₂
  rw [e₁, e₂]
  by_cases he : k ∈ movedPassages s i
  · have hl := (block_lists s i h hh k he).1
    have ha' : a < 87 := by simpa [pieceCount, he] using ha
    have hlf : a < (f k).length := by rw [hf]; exact ha
    have := congrArg (fun l => List.getD l a (0, 0, 0)) hl
    have ha88 : a < ((List.range 88).map (blockPoint s h i k)).length := by
      rw [List.length_map, List.length_range]
      omega
    simp only [List.getD_eq_getElem _ (0, 0, 0) ha88, List.getElem_map, List.getElem_range] at this
    rw [← this]
    simp only [f, if_pos he] at hlf ⊢
    exact (List.getD_append _ _ _ _ hlf).symm
  · have : a = 0 := by simp [pieceCount, he] at ha; omega
    simp [f, blockPoint, he, this]

/-- **The cells hold the cells of the blocks.** -/
theorem subset_imageCells {s i : Fin 2} {h : ℤ} (hh : h ∈ [(-1 : ℤ), 1]) {k a : ℕ}
    (hk : k < (shiftedCore h i).length) (ha : a < pieceCount s i k) :
    blockCell s h i k a ⊆ (imageCells s h i).getD (pieceStart (pieceCount s i) k + a) [] := by
  let f : ℕ → List (List Point) := fun e =>
    if e ∈ movedPassages s i then passageCells s (edgeStart h i e) (edgeEnd h i e)
    else [edgeCell (edgeStart h i e) (edgeEnd h i e)]
  have hf : ∀ e, (f e).length = pieceCount s i e := fun e => by
    by_cases he : e ∈ movedPassages s i
    · have := congrArg List.length (block_lists s i h hh e he).2
      simp at this
      simp [f, pieceCount, he, this]
    · simp [f, pieceCount, he]
  have e₁ := getD_flatMap_range f [] hk (a := a) (by rwa [hf])
  rw [show (fun j => (f j).length) = pieceCount s i from funext hf] at e₁
  have e₂ : (f k).getD a [] = blockCell s h i k a := by
    by_cases he : k ∈ movedPassages s i
    · have ha' : a < 87 := by simpa [pieceCount, he] using ha
      simp only [f, if_pos he, (block_lists s i h hh k he).2]
      simp [ha']
    · have : a = 0 := by simp [pieceCount, he] at ha; omega
      simp [f, blockCell, he, this]
  have hlt : pieceStart (pieceCount s i) k + a < (imageCells s h i).length := by
    rw [(length_blocks s i h hh).2.1]
    have := Finset.sum_range_succ (pieceCount s i) k
    have := Finset.sum_le_sum_of_subset (f := pieceCount s i)
      (Finset.range_subset_range.2 (show k + 1 ≤ (shiftedCore h i).length from hk))
    simp only [pieceStart] at *
    omega
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [imageCells, List.getElem_zipWith]
  rw [← e₂, ← e₁]
  refine List.Subset.trans ?_ (List.subset_append_left _ _)
  simp only [imageCells, List.length_zipWith] at hlt
  have hlt' : pieceStart (pieceCount s i) k + a <
      ((List.range (shiftedCore h i).length).flatMap f).length :=
    lt_of_lt_of_le hlt (min_le_left _ _)
  rw [List.getD_eq_getElem _ _ hlt']
  exact List.Subset.refl _

/-! ### The passages -/

/-- The difference in the plane of two vertices in a row. -/
def risingStep (V : List Point) (j : ℕ) : ℤ × ℤ :=
  (diff (V.getD (j + 1) (0, 0, 0)) (V.getD j (0, 0, 0))).2

set_option maxRecDepth 100000 in
/-- `passage_facts` with the vertices gone through along the list. -/
theorem passage_lists : ∀ s i : Fin 2, ∀ h ∈ [(-1 : ℤ), 1], ∀ e ∈ movedPassages s i,
    let A := edgeStart h i e
    let B := edgeEnd h i e
    let d := passageOffset s A
    let lo := if A.1 ≤ B.1 then A else B
    let hi := if A.1 ≤ B.1 then B else A
    let V := risingVertices s A B
    A.2 = B.2 ∧ A.1 ≠ B.1 ∧ A.2.1 = fineCentre s + 20000 * d.1 ∧ A.2.2 = 20000 * d.2 ∧
      |d.1| ≤ 400 ∧ |d.2| ≤ 400 ∧
      lo.1 + 80000000 ≤ sheetLevel s A.2.1 - fineUnit - 3000000 ∧
      sheetLevel s A.2.1 + fineUnit + 3000000 + 80000000 ≤ hi.1 ∧
      |B.1 - A.1| ≤ 10000000000000000 ∧
      (∀ q ∈ V.zip V.tail, (diff q.2 q.1).2 = (0, 0) → q.1.1 < q.2.1) ∧
      (∀ q ∈ V, 0 ≤ q.2.1 ∧ q.2.1 ≤ 4000 * fineUnit) ∧
      risingStep V 0 = (0, 0) ∧ risingStep V 86 = (0, 0) := by
  decide +kernel

/-- **What the curves need of the passages**: each runs along `x` at a small offset from below the
middle of the sheet to above it or back, over at most `2500000` units; on it `x` increases where
the plane point stands, and the vertices stay over the domain. -/
theorem passage_facts : ∀ s i : Fin 2, ∀ h ∈ [(-1 : ℤ), 1], ∀ e ∈ movedPassages s i,
    let A := edgeStart h i e
    let B := edgeEnd h i e
    let d := passageOffset s A
    let lo := if A.1 ≤ B.1 then A else B
    let hi := if A.1 ≤ B.1 then B else A
    let V := risingVertices s A B
    A.2 = B.2 ∧ A.1 ≠ B.1 ∧ A.2.1 = fineCentre s + 20000 * d.1 ∧ A.2.2 = 20000 * d.2 ∧
      |d.1| ≤ 400 ∧ |d.2| ≤ 400 ∧
      lo.1 + 80000000 ≤ sheetLevel s A.2.1 - fineUnit - 3000000 ∧
      sheetLevel s A.2.1 + fineUnit + 3000000 + 80000000 ≤ hi.1 ∧
      V.length = 88 ∧
      |B.1 - A.1| ≤ 10000000000000000 ∧
      (∀ j : Fin 87, risingStep V j = (0, 0) →
        (V.getD j (0, 0, 0)).1 < (V.getD (j + 1) (0, 0, 0)).1) ∧
      risingStep V 0 = (0, 0) ∧ risingStep V 86 = (0, 0) ∧
      ∀ j : Fin 88, 0 ≤ (V.getD j (0, 0, 0)).2.1 ∧ (V.getD j (0, 0, 0)).2.1 ≤ 4000 * fineUnit := by
  intro s i h hh e he
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉, fup, fdom, f₁₂, f₁₃⟩ :=
    passage_lists s i h hh e he
  have hV := length_risingVertices s (edgeStart h i e) (edgeEnd h i e)
  refine ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, hV, f₉, fun j hj => ?_, f₁₂, f₁₃, fun j => ?_⟩
  · have hm : ((risingVertices s (edgeStart h i e) (edgeEnd h i e)).getD j (0, 0, 0),
        (risingVertices s (edgeStart h i e) (edgeEnd h i e)).getD (j + 1) (0, 0, 0)) ∈
        (risingVertices s (edgeStart h i e) (edgeEnd h i e)).zip
          (risingVertices s (edgeStart h i e) (edgeEnd h i e)).tail :=
      List.mem_iff_getElem.2 ⟨j, by simp [hV], by
        simp [List.getElem?_eq_getElem (show j < (risingVertices s (edgeStart h i e)
            (edgeEnd h i e)).length by omega),
          List.getElem?_eq_getElem (show (j : ℕ) + 1 < (risingVertices s (edgeStart h i e)
            (edgeEnd h i e)).length by omega)]⟩
    exact fup _ hm hj
  · refine fdom _ ?_
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _

/-- The knots increase from above minus one to below one. -/
theorem pieceTimes_facts : pieceTimes.length = 86 ∧
    (∀ j : Fin 85, pieceTimes.getD j 0 < pieceTimes.getD (j + 1) 0) ∧
    ∀ t ∈ pieceTimes, -3931200 < t ∧ t < 3931200 := by
  decide +kernel

end FarFloer.HaydenSundberg
