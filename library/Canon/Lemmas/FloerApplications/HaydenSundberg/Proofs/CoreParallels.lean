/-
The four parallels of the two cores and their class inside the slab.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.EdgeBlocks
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.CoreCurves
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PairTopDrawing

/-!
# The parallels of the cores

The two cores pushed by the field to both sides, those on the second side run backwards, make a
link of four components.  It runs along the pushed polygons in cells round their edges, which are
apart and in the slab, so it is rounded by them within every open set that holds the least level
of the slab.

## Main definitions and results

* `FarFloer.HaydenSundberg.coreParallels`;
* `FarFloer.HaydenSundberg.isRoundedWithin_coreParallels`,
  `FarFloer.HaydenSundberg.isRoundedWithin_pairParallelDrawing`.
-/

open Set Metric Knot Knot.PolygonChain
open scoped ContDiff InnerProductSpace Pointwise Manifold

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The core of a parallel. -/
def parallelCore : Fin 4 → Fin 2 :=
  ![0, 1, 1, 0]

/-- The side of a parallel, which is also the opposite of its direction. -/
def parallelSide : Fin 4 → ℤ :=
  ![-1, -1, 1, 1]

/-- The polygons of the four parallels in the unit `1/200000`. -/
def coreParallels : List (List Point) :=
  [parallelPolygon 0 (-1), parallelPolygon 1 (-1), (parallelPolygon 1 1).reverse,
    (parallelPolygon 0 1).reverse]

/-- The polygon of a parallel. -/
theorem getD_coreParallels (j : Fin 4) : coreParallels.getD j [] =
    if parallelSide j = -1 then parallelPolygon (parallelCore j) (-1)
    else (parallelPolygon (parallelCore j) 1).reverse := by
  fin_cases j <;> rfl

/-- A parallel has as many vertices as its core. -/
theorem length_coreParallels (j : Fin 4) :
    (coreParallels.getD j []).length = (pairCorePolygons (parallelCore j)).length := by
  rw [getD_coreParallels]
  split_ifs <;> simp [parallelPolygon]

/-- The two sides. -/
theorem parallelSide_eq (j : Fin 4) : parallelSide j = -1 ∨ parallelSide j = 1 := by
  fin_cases j <;> simp [parallelSide]

/-- The vertices of a pushed list. -/
theorem point_pushed (h : ℤ) (A : Point) :
    point (1/200000) (A.1 + 13 * h, A.2.1 + 30 * h, A.2.2 + 17 * h) =
      point ((200000 : ℕ) : ℝ)⁻¹ A + (h : ℝ) • pairCoreField := by
  ext c
  fin_cases c <;> simp [pairCoreField] <;> ring

/-- **The vertices of a parallel**: forwards those of the core pushed back, backwards those pushed
forwards. -/
theorem cyclicPoint_coreParallels (j : Fin 4) (k : ℤ) :
    cyclicPoint (1/200000) (coreParallels.getD j []) k =
      coreVertex (parallelCore j) (if parallelSide j = -1 then k else -1 - k) +
        (parallelSide j : ℝ) • pairCoreField := by
  have hpos := length_pairCorePolygons_pos (parallelCore j)
  have hlen := length_coreParallels j
  obtain ⟨N, hN⟩ : ∃ N, (pairCorePolygons (parallelCore j)).length = N := ⟨_, rfl⟩
  rw [hN] at hpos hlen
  have hk₀ := Int.emod_nonneg k (show (N : ℤ) ≠ 0 by omega)
  have hk₁ := Int.emod_lt_of_pos k (show (0 : ℤ) < N by omega)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, k % (N : ℤ) = a := Int.eq_ofNat_of_zero_le hk₀
  have hal : a < N := by omega
  have hrev : (-1 - k) % (N : ℤ) = (N - 1 - a : ℕ) := by
    have hd := Int.emod_def k N
    rw [show -1 - k = ((N - 1 - a : ℕ) : ℤ) + (-1 - k / (N : ℤ)) * N by
      rw [sub_mul]; linarith [show ((N - 1 - a : ℕ) : ℤ) = N - 1 - a by omega],
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [cyclicPoint, hlen, ha, Int.toNat_natCast, getD_coreParallels, coreVertex, cyclicPoint, hN,
    parallelPolygon, parallelPolygon]
  rcases parallelSide_eq j with hs | hs <;> simp only [hs, reduceIte, reduceCtorEq]
  · rw [ha, Int.toNat_natCast, List.getD_eq_getElem _ _ (by simpa [hN] using hal),
      List.getElem_map, point_pushed, List.getD_eq_getElem _ _ (hN ▸ hal)]
  · rw [hrev, Int.toNat_natCast, List.getD_eq_getElem _ _ (by simpa [hN] using hal),
      List.getElem_reverse, List.getElem_map, point_pushed,
      List.getD_eq_getElem _ _ (by omega)]
    simp [hN]

/-- The vectors that are tried. -/
def parallelForms (A B C D : Point) : List Point :=
  [(0, 1, 0), (1, 0, 0), (0, 0, 1), (1, -3, 0), (1, 3, 0), vecProd (diff B A) (diff D C)]

/-- Two edges apart by more than their cells. -/
def CellsApart (A B C D : Point) : Prop :=
  ∃ w ∈ parallelForms A B C D,
    max (dot w A) (dot w B) + (|w.1| + |w.2.1| + |w.2.2|) < min (dot w C) (dot w D) ∨
      max (dot w C) (dot w D) + (|w.1| + |w.2.1| + |w.2.2|) < min (dot w A) (dot w B)

instance (A B C D : Point) : Decidable (CellsApart A B C D) :=
  inferInstanceAs (Decidable (∃ _ ∈ _, _))

/-- The vertex with the number `a` of a parallel. -/
def parallelEnd (j : Fin 4) (a : ℕ) : Point :=
  (coreParallels.getD j []).getD (a % (coreParallels.getD j []).length) (0, 0, 0)

/-- An edge of a parallel after the numbers of the parallel and of the edge. -/
abbrev NumberedEdge : Type := (ℕ × ℕ) × Point × Point

/-- The edges of the parallels with their numbers. -/
def parallelEdges : List NumberedEdge :=
  (List.range 4).flatMap fun j =>
    ((coreParallels.getD j []).zip ((coreParallels.getD j []).rotate 1)).zipIdx.map
      fun x => ((j, x.2), x.1)

/-- The edge number `a` of the parallel `j` is listed. -/
theorem mem_parallelEdges (j : Fin 4) (a : Fin (coreParallels.getD j []).length) :
    (((j : ℕ), (a : ℕ)), parallelEnd j a, parallelEnd j (a + 1)) ∈ parallelEdges := by
  have hpos : (a : ℕ) < (coreParallels.getD j []).length := a.2
  simp only [parallelEdges, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨j, j.2, ((parallelEnd j a, parallelEnd j (a + 1)), (a : ℕ)), ?_, rfl⟩
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  refine ⟨by simpa [List.length_zip] using hpos, ?_⟩
  simp only [List.getElem_zip, List.getElem_rotate, Prod.mk.injEq, parallelEnd]
  exact ⟨by rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
            simp only [Nat.mod_eq_of_lt hpos],
    by rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]⟩

/-- The translation of the checks on the parallels. -/
def parallelShift : ℕ := 1000000000000

/-- An edge of a parallel translated to natural coordinates. -/
def parallelNatEdge (e : NumberedEdge) : NatPoint × NatPoint :=
  (toNatPoint parallelShift e.2.1, toNatPoint parallelShift e.2.2)

/-- A box made one unit wider on every side. -/
def widerSpan (b : NatPoint × NatPoint) : NatPoint × NatPoint :=
  ((Nat.sub b.1.1 1, Nat.sub b.1.2.1 1, Nat.sub b.1.2.2 1),
    (Nat.succ b.2.1, Nat.succ b.2.2.1, Nat.succ b.2.2.2))

/-- The edges in blocks of four with their boxes; `fuel` bounds the number of blocks. -/
def parallelBlocks : ℕ → List NumberedEdge → List ((NatPoint × NatPoint) × List NumberedEdge)
  | 0, l => [(edgeSpan (l.map parallelNatEdge), l)]
  | fuel + 1, l =>
    bif (l.drop 4).isEmpty then [(edgeSpan (l.map parallelNatEdge), l)]
    else (edgeSpan ((l.take 4).map parallelNatEdge), l.take 4) :: parallelBlocks fuel (l.drop 4)

/-- Two numbered edges are neighbours of one parallel or have their cells apart. -/
def parallelPairB (e f : NumberedEdge) : Bool :=
  spansApartB (widerSpan (edgeSpan [parallelNatEdge e])) (edgeSpan [parallelNatEdge f]) ||
    (Nat.beq e.1.1 f.1.1 && (Nat.beq e.1.2 f.1.2 ||
      Nat.beq ((e.1.2 + 1) % (coreParallels.getD e.1.1 []).length) f.1.2 ||
      Nat.beq ((f.1.2 + 1) % (coreParallels.getD e.1.1 []).length) e.1.2)) ||
    decide (CellsApart e.2.1 e.2.2 f.2.1 f.2.2)

/-- The edges of two blocks are compared, the boxes first. -/
def parallelBlockPairB (A B : (NatPoint × NatPoint) × List NumberedEdge) : Bool :=
  orCase (spansApartB (widerSpan A.1) B.1) (A.2.all fun e =>
    orCase (spansApartB (widerSpan (edgeSpan [parallelNatEdge e])) B.1)
      (B.2.all (parallelPairB e)))

/-- Every two edges of the parallels are compared once, whole blocks at a time where possible. -/
def parallelsApartB : Bool :=
  let bs := parallelBlocks parallelEdges.length parallelEdges
  andCase (bs.all fun A => pairsB parallelPairB A.2) (pairsB parallelBlockPairB bs)

theorem exists_parallelBlock : ∀ {fuel : ℕ} {l : List NumberedEdge}, ∀ e ∈ l,
    ∃ B ∈ parallelBlocks fuel l, B.1 = edgeSpan (B.2.map parallelNatEdge) ∧ e ∈ B.2
  | 0, l, e, he => ⟨_, List.mem_cons_self, rfl, he⟩
  | fuel + 1, l, e, he => by
    simp only [parallelBlocks]
    cases (l.drop 4).isEmpty
    · rw [← List.take_append_drop 4 l, List.mem_append] at he
      rcases he with he | he
      · exact ⟨_, List.mem_cons_self, rfl, he⟩
      · obtain ⟨B, hB, hs, heB⟩ := exists_parallelBlock (fuel := fuel) e he
        exact ⟨B, List.mem_cons_of_mem _ hB, hs, heB⟩
    · exact ⟨_, List.mem_cons_self, rfl, he⟩

/-- A translated edge lies in the box of a list with it. -/
theorem spanHolds_parallelNatEdge {l : List NumberedEdge} {e : NumberedEdge} (he : e ∈ l) :
    SpanHolds (edgeSpan (l.map parallelNatEdge)) (toNatPoint parallelShift e.2.1) ∧
      SpanHolds (edgeSpan (l.map parallelNatEdge)) (toNatPoint parallelShift e.2.2) :=
  spanHolds_edgeSpan (parallelNatEdge e) (List.mem_map_of_mem he)

/-- Cells over disjoint boxes are apart. -/
theorem cellsApart_of_spansApartB {A B C D : Point} {b c : NatPoint × NatPoint}
    (hb : SpanHolds b (toNatPoint parallelShift A) ∧ SpanHolds b (toNatPoint parallelShift B))
    (hc : SpanHolds c (toNatPoint parallelShift C) ∧ SpanHolds c (toNatPoint parallelShift D))
    (h : spansApartB (widerSpan b) c = true) : CellsApart A B C D := by
  have key : ∀ {a c : ℤ} {u v : ℕ}, (a + parallelShift).toNat ≤ u →
      v ≤ (c + parallelShift).toNat → u + 1 < v ∨ u < v - 1 → a + 1 < c := by
    intro a c u v h₁ h₂ h₃
    omega
  simp only [spansApartB_eq, widerSpan, Bool.or_eq_true, Nat.blt_eq,
    Nat.succ_eq_add_one, Nat.sub_eq] at h
  simp only [SpanHolds, toNatPoint] at hb hc
  obtain ⟨⟨⟨a₁, A₁⟩, ⟨a₂, A₂⟩, a₃, A₃⟩, ⟨b₁, B₁⟩, ⟨b₂, B₂⟩, b₃, B₃⟩ := hb
  obtain ⟨⟨⟨c₁, C₁⟩, ⟨c₂, C₂⟩, c₃, C₃⟩, ⟨d₁, D₁⟩, ⟨d₂, D₂⟩, d₃, D₃⟩ := hc
  rcases h with h | h | h | h | h | h
  · exact ⟨(1, 0, 0), by simp [parallelForms], Or.inl (by
      have := key A₁ c₁ (Or.inl h)
      have := key A₁ d₁ (Or.inl h)
      have := key B₁ c₁ (Or.inl h)
      have := key B₁ d₁ (Or.inl h)
      simp [dot]; omega)⟩
  · exact ⟨(1, 0, 0), by simp [parallelForms], Or.inr (by
      have := key C₁ a₁ (Or.inr h)
      have := key C₁ b₁ (Or.inr h)
      have := key D₁ a₁ (Or.inr h)
      have := key D₁ b₁ (Or.inr h)
      simp [dot]; omega)⟩
  · exact ⟨(0, 1, 0), by simp [parallelForms], Or.inl (by
      have := key A₂ c₂ (Or.inl h)
      have := key A₂ d₂ (Or.inl h)
      have := key B₂ c₂ (Or.inl h)
      have := key B₂ d₂ (Or.inl h)
      simp [dot]; omega)⟩
  · exact ⟨(0, 1, 0), by simp [parallelForms], Or.inr (by
      have := key C₂ a₂ (Or.inr h)
      have := key C₂ b₂ (Or.inr h)
      have := key D₂ a₂ (Or.inr h)
      have := key D₂ b₂ (Or.inr h)
      simp [dot]; omega)⟩
  · exact ⟨(0, 0, 1), by simp [parallelForms], Or.inl (by
      have := key A₃ c₃ (Or.inl h)
      have := key A₃ d₃ (Or.inl h)
      have := key B₃ c₃ (Or.inl h)
      have := key B₃ d₃ (Or.inl h)
      simp [dot]; omega)⟩
  · exact ⟨(0, 0, 1), by simp [parallelForms], Or.inr (by
      have := key C₃ a₃ (Or.inr h)
      have := key C₃ b₃ (Or.inr h)
      have := key D₃ a₃ (Or.inr h)
      have := key D₃ b₃ (Or.inr h)
      simp [dot]; omega)⟩

/-- Edges that pass are neighbours or have their cells apart. -/
theorem neighbours_or_cellsApart {e f : NumberedEdge} (h : parallelPairB e f = true) :
    (e.1.1 = f.1.1 ∧ (e.1.2 = f.1.2 ∨
        (e.1.2 + 1) % (coreParallels.getD e.1.1 []).length = f.1.2 ∨
        (f.1.2 + 1) % (coreParallels.getD e.1.1 []).length = e.1.2)) ∨
      CellsApart e.2.1 e.2.2 f.2.1 f.2.2 := by
  simp only [parallelPairB, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h
  rcases h with (h | ⟨hij, h⟩) | h
  · exact Or.inr (cellsApart_of_spansApartB
      (spanHolds_parallelNatEdge (l := [e]) List.mem_cons_self)
      (spanHolds_parallelNatEdge (l := [f]) List.mem_cons_self) h)
  · exact Or.inl ⟨hij, or_assoc.1 h⟩
  · exact Or.inr h

set_option maxRecDepth 100000 in
/-- The blocks show the edges apart. -/
theorem parallelsApartB_eq_true : parallelsApartB = true := by
  decide +kernel

/-- Edges of the parallels without a common vertex are apart. -/
theorem coreParallels_apart : ∀ i j : Fin 4, ∀ a : Fin (coreParallels.getD i []).length,
    ∀ b : Fin (coreParallels.getD j []).length,
    i = j ∧ ((a : ℕ) = b ∨ ((a : ℕ) + 1) % (coreParallels.getD i []).length = b ∨
        ((b : ℕ) + 1) % (coreParallels.getD i []).length = a) ∨
      CellsApart (parallelEnd i a) (parallelEnd i (a + 1))
          (parallelEnd j b) (parallelEnd j (b + 1)) ∨
        CellsApart (parallelEnd j b) (parallelEnd j (b + 1))
          (parallelEnd i a) (parallelEnd i (a + 1)) := by
  intro i j a b
  obtain ⟨A, hA, hAs, haA⟩ :=
    exists_parallelBlock (fuel := parallelEdges.length) _ (mem_parallelEdges i a)
  obtain ⟨B, hB, hBs, hbB⟩ :=
    exists_parallelBlock (fuel := parallelEdges.length) _ (mem_parallelEdges j b)
  have hmeet : ∀ {X Y : (NatPoint × NatPoint) × List NumberedEdge},
      X.1 = edgeSpan (X.2.map parallelNatEdge) → Y.1 = edgeSpan (Y.2.map parallelNatEdge) →
      parallelBlockPairB X Y = true → ∀ e ∈ X.2, ∀ f ∈ Y.2,
        CellsApart e.2.1 e.2.2 f.2.1 f.2.2 ∨ parallelPairB e f = true := by
    intro X Y hX hY h e he f hf
    simp only [parallelBlockPairB, List.all_eq_true, Knot.PolygonChain.orCase_eq,
      Bool.or_eq_true] at h
    rcases h with h | h
    · rw [hX, hY] at h
      exact Or.inl (cellsApart_of_spansApartB (spanHolds_parallelNatEdge he)
        (spanHolds_parallelNatEdge hf) h)
    rcases h e he with h | h
    · rw [hY] at h
      exact Or.inl (cellsApart_of_spansApartB
        (spanHolds_parallelNatEdge (l := [e]) List.mem_cons_self)
        (spanHolds_parallelNatEdge hf) h)
    · exact Or.inr (h f hf)
  have h := parallelsApartB_eq_true
  simp only [parallelsApartB, Knot.PolygonChain.andCase_eq, Bool.and_eq_true,
    List.all_eq_true] at h
  obtain ⟨e, he⟩ : ∃ e : NumberedEdge,
    e = (((i : ℕ), (a : ℕ)), parallelEnd i a, parallelEnd i (a + 1)) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : NumberedEdge,
    f = (((j : ℕ), (b : ℕ)), parallelEnd j b, parallelEnd j (b + 1)) := ⟨_, rfl⟩
  rw [← he] at haA
  rw [← hf] at hbB
  have key : e = f ∨ parallelPairB e f = true ∨ parallelPairB f e = true ∨
      CellsApart e.2.1 e.2.2 f.2.1 f.2.2 ∨ CellsApart f.2.1 f.2.2 e.2.1 e.2.2 := by
    rcases rel_of_pairsB h.2 A hA B hB with rfl | hAB | hBA
    · rcases rel_of_pairsB (h.1 A hA) e haA f hbB with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
    · rcases hmeet hAs hBs hAB e haA f hbB with h | h
      exacts [Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inl h)]
    · rcases hmeet hBs hAs hBA f hbB e haA with h | h
      exacts [Or.inr (Or.inr (Or.inr (Or.inr h))), Or.inr (Or.inr (Or.inl h))]
  subst he hf
  rcases key with h | h | h | h | h
  · simp only [Prod.mk.injEq] at h
    exact Or.inl ⟨Fin.ext h.1.1, Or.inl h.1.2⟩
  · rcases neighbours_or_cellsApart h with ⟨hij, h⟩ | h
    · exact Or.inl ⟨Fin.ext hij, h⟩
    · exact Or.inr (Or.inl h)
  · rcases neighbours_or_cellsApart h with ⟨hij, h⟩ | h
    · obtain rfl : j = i := Fin.ext hij
      exact Or.inl ⟨rfl, h.imp Eq.symm Or.symm⟩
    · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

set_option maxRecDepth 100000 in
/-- The parallels are embedded polygons. -/
theorem embedded_coreParallels : (polyLink 4 (1/200000) coreParallels).Embedded :=
  embedded_of_validBlocksB (K := 1000000000000) (by norm_num) (by decide +kernel) rfl

/-- The cell of the edge `k` of a parallel: what is within `1/10000000` of it. -/
def parallelCell (j : Fin 4) (k : ℤ) : Set E3 :=
  segment ℝ (cyclicPoint (1/200000) (coreParallels.getD j []) k)
    (cyclicPoint (1/200000) (coreParallels.getD j []) (k + 1)) + closedBall 0 (1/10000000)

/-- The points of a cell. -/
theorem mem_parallelCell {j : Fin 4} {k : ℤ} {p : E3} : p ∈ parallelCell j k ↔
    ∃ q ∈ segment ℝ (cyclicPoint (1/200000) (coreParallels.getD j []) k)
      (cyclicPoint (1/200000) (coreParallels.getD j []) (k + 1)), ‖p - q‖ ≤ 1/10000000 := by
  simp only [parallelCell, Set.mem_add, mem_closedBall, dist_zero_right]
  exact ⟨fun ⟨q, hq, d, hd, e⟩ => ⟨q, hq, by rwa [← e, add_sub_cancel_left]⟩,
    fun ⟨q, hq, hd⟩ => ⟨q, hq, p - q, hd, add_sub_cancel _ _⟩⟩

/-- The vertices of a parallel by their numbers. -/
theorem exists_parallelEnd (j : Fin 4) (k : ℤ) :
    ∃ a < (coreParallels.getD j []).length, (a : ℤ) = k % (coreParallels.getD j []).length ∧
      cyclicPoint (1/200000) (coreParallels.getD j []) k =
        point (1/200000) (parallelEnd j a) ∧
      cyclicPoint (1/200000) (coreParallels.getD j []) (k + 1) =
        point (1/200000) (parallelEnd j (a + 1)) := by
  have hpos : 0 < (coreParallels.getD j []).length := by
    rw [length_coreParallels]
    exact length_pairCorePolygons_pos _
  set N := (coreParallels.getD j []).length with hN
  have h₀ := Int.emod_nonneg k (show (N : ℤ) ≠ 0 by omega)
  have h₁ := Int.emod_lt_of_pos k (show (0 : ℤ) < N by omega)
  refine ⟨(k % N).toNat, by omega, Int.toNat_of_nonneg h₀, ?_, ?_⟩
  · rw [cyclicPoint, parallelEnd, ← hN, Nat.mod_eq_of_lt (by omega)]
  · rw [cyclicPoint, parallelEnd, ← hN,
      ← Int.toNat_natCast (((k % (N : ℤ)).toNat + 1) % N), Int.natCast_emod, Nat.cast_add,
      Int.toNat_of_nonneg h₀, Nat.cast_one, Int.emod_add_emod]

/-- The cells of edges without a common vertex are disjoint. -/
theorem disjoint_parallelCell (i j : Fin 4) (k l : ℤ)
    (h : i ≠ j ∨ EdgesApart (coreParallels.getD i []).length k l) :
    Disjoint (parallelCell i k) (parallelCell j l) := by
  obtain ⟨a, ha, hak, hA, hB⟩ := exists_parallelEnd i k
  obtain ⟨b, hb, hbl, hC, hD⟩ := exists_parallelEnd j l
  have hsep : _ ∨ ∃ w : Point, _ := (coreParallels_apart i j ⟨a, ha⟩ ⟨b, hb⟩).imp_right
    fun h => h.elim (fun ⟨w, _, hw⟩ => ⟨w, hw⟩) fun ⟨w, _, hw⟩ => ⟨w, hw.symm⟩
  rcases hsep with ⟨rfl, hadj⟩ | ⟨w, hw⟩
  · set N := (coreParallels.getD i []).length
    have h' := h.resolve_left fun hne => hne rfl
    exfalso
    have e : ∀ z : ℤ, l - k - z * N =
        (b : ℤ) - a + (l / (N : ℤ) - k / (N : ℤ) - z) * N := fun z => by
      rw [hak, hbl, Int.emod_def, Int.emod_def]; ring
    have h0 := h' (l / (N : ℤ) - k / (N : ℤ))
    have h1 := h' (l / (N : ℤ) - k / (N : ℤ) - 1)
    have h2 := h' (l / (N : ℤ) - k / (N : ℤ) + 1)
    rw [e] at h0 h1 h2
    simp at h0 h1 h2
    rw [le_abs] at h0 h1 h2
    dsimp only at hadj
    rcases hadj with hadj | hadj | hadj
    · omega
    · rcases (Nat.succ_le_of_lt ha).lt_or_eq with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at hadj; omega
      · rw [show a + 1 = N from heq, Nat.mod_self] at hadj; omega
    · rcases (Nat.succ_le_of_lt hb).lt_or_eq with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at hadj; omega
      · rw [show b + 1 = N from heq, Nat.mod_self] at hadj; omega
  rw [Set.disjoint_left]
  intro x hx hy
  -- the form at the point, from either edge
  have bound : ∀ (i : Fin 4) (k : ℤ) (A B : Point),
      cyclicPoint (1/200000) (coreParallels.getD i []) k = point (1/200000) A →
      cyclicPoint (1/200000) (coreParallels.getD i []) (k + 1) = point (1/200000) B →
      x ∈ parallelCell i k →
      (min (dot w A) (dot w B) : ℝ) - (|w.1| + |w.2.1| + |w.2.2| : ℤ) / 2 ≤
          200000 * (w.1 * x 0 + w.2.1 * x 1 + w.2.2 * x 2) ∧
        200000 * (w.1 * x 0 + w.2.1 * x 1 + w.2.2 * x 2) ≤
          (max (dot w A) (dot w B) : ℝ) + (|w.1| + |w.2.1| + |w.2.2| : ℤ) / 2 := by
    intro i k A B hA hB hx
    obtain ⟨q, hq, hd⟩ := mem_parallelCell.1 hx
    rw [hA, hB] at hq
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hq
    obtain rfl : u = 1 - v := by linarith
    set q := (1 - v) • point (1/200000) A + v • point (1/200000) B
    have hn : ∀ (c : ℤ) (n : Fin 3), |(c : ℝ) * (x n - q n)| ≤ |(c : ℝ)| * (1/10000000) :=
      fun c n => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (le_trans (by simpa using PiLp.norm_apply_le (x - q) n) hd) (abs_nonneg _)
    obtain ⟨a₀, b₀⟩ := abs_le.1 (hn w.1 0)
    obtain ⟨a₁, b₁⟩ := abs_le.1 (hn w.2.1 1)
    obtain ⟨a₂, b₂⟩ := abs_le.1 (hn w.2.2 2)
    have e : 200000 * (w.1 * q 0 + w.2.1 * q 1 + w.2.2 * q 2) =
        (1 - v) * (dot w A : ℝ) + v * (dot w B : ℝ) := by
      simp [q, dot]
      ring
    have m₁ := mul_le_mul_of_nonneg_left (min_le_left (dot w A : ℝ) (dot w B)) hu
    have m₂ := mul_le_mul_of_nonneg_left (min_le_right (dot w A : ℝ) (dot w B)) hv
    have n₁ := mul_le_mul_of_nonneg_left (le_max_left (dot w A : ℝ) (dot w B)) hu
    have n₂ := mul_le_mul_of_nonneg_left (le_max_right (dot w A : ℝ) (dot w B)) hv
    push_cast
    constructor <;>
      linarith [abs_nonneg (w.1 : ℝ), abs_nonneg (w.2.1 : ℝ), abs_nonneg (w.2.2 : ℝ)]
  obtain ⟨l₁, u₁⟩ := bound i k _ _ hA hB hx
  obtain ⟨l₂, u₂⟩ := bound j l _ _ hC hD hy
  rcases hw with hw | hw <;>
    have hw := (Int.cast_lt (R := ℝ)).2 hw <;>
    push_cast at hw l₁ u₁ l₂ u₂ <;>
    linarith

/-- The cells are at the least level of the slab. -/
theorem slabFun_parallelCell {j : Fin 4} {k : ℤ} {p : E3} (hp : p ∈ parallelCell j k) :
    pairSheet.slabFun p = 1/2 := by
  obtain ⟨q, hq, hd⟩ := mem_parallelCell.1 hp
  rw [cyclicPoint_coreParallels, cyclicPoint_coreParallels] at hq
  -- the edge of the core and its field
  obtain ⟨m, hm⟩ : ∃ m : ℤ, q - (parallelSide j : ℝ) • pairCoreField ∈
      segment ℝ (coreVertex (parallelCore j) m) (coreVertex (parallelCore j) (m + 1)) := by
    have hq' : ∀ A B c : E3, q ∈ segment ℝ (A + c) (B + c) → q - c ∈ segment ℝ A B := by
      rintro A B c ⟨u, v, hu, hv, huv, rfl⟩
      refine ⟨u, v, hu, hv, huv, ?_⟩
      obtain rfl : u = 1 - v := by linarith
      module
    rcases parallelSide_eq j with hs | hs <;> simp only [hs, reduceIte, reduceCtorEq] at hq ⊢
    · exact ⟨k, hq' _ _ _ hq⟩
    · refine ⟨-2 - k, ?_⟩
      rw [segment_symm, show -2 - k + 1 = -1 - k by ring]
      rw [show -1 - (k + 1) = -2 - k by ring] at hq
      exact hq' _ _ _ hq
  obtain ⟨a, ha, -, he⟩ := exists_coreEnd (parallelCore j) m
  have h₀ := he 0
  have h₁ := he 1
  simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h₀ h₁
  rw [h₀, h₁, coreEnd, coreEnd, Nat.mod_eq_of_lt ha] at hm
  refine slabFun_eq_half_of_near_core ⟨a, ha⟩ ⟨_, hm, ?_⟩
  rw [sub_sub_eq_add_sub, add_sub_right_comm]
  have hν : ‖pairCoreField‖ ≤ 1/4000 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
    simp [pairCoreField, Fin.sum_univ_three]
    norm_num
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  rcases parallelSide_eq j with hs | hs <;> simp [hs] <;> linarith

/-- The curve of a parallel, directed against its side. -/
def parallelRun (j : Fin 4) (t : ℝ) : E3 :=
  pairCore (parallelCore j) (-(parallelSide j : ℝ) * t) + (parallelSide j : ℝ) • pairCoreField

/-- The velocity of a parallel. -/
theorem hasDerivAt_parallelRun (j : Fin 4) (t : ℝ) : HasDerivAt (parallelRun j)
    ((-(parallelSide j : ℝ)) • deriv (pairCore (parallelCore j)) (-(parallelSide j : ℝ) * t)) t :=
  (((((contDiff_pairCore (parallelCore j)).differentiable (by simp)) _).hasDerivAt).scomp t
    (h := fun t => -(parallelSide j : ℝ) * t) (by
      have h := (hasDerivAt_id' t).const_mul (-(parallelSide j : ℝ))
      rwa [mul_one] at h)).add_const _

/-- **The parallels of the cores are rounded by their polygons** within each open set that holds
the least level of the slab. -/
theorem isRoundedWithin_coreParallels {U : Set E3} (hU : IsOpen U)
    (hsub : ∀ p, pairSheet.slabFun p = 1/2 → p ∈ U) (L : Link 𝓘(ℝ, E3) E3 4)
    (hL : ∀ j t, L j t = pairCore (![0, 1, 1, 0] j) (![(1 : ℝ), 1, -1, -1] j * t) +
      ![(-1 : ℝ), -1, 1, 1] j • pairCoreField) :
    IsRoundedWithin U (polyLink 4 (1/200000) coreParallels) L := by
  have hrun : ∀ j, L j = parallelRun j := fun j => funext fun t => by
    rw [hL]
    fin_cases j <;> simp [parallelRun, parallelCore, parallelSide]
  obtain ⟨e, hlt, hep, hnear, -, hturn, -⟩ := exists_pairCore_breaks
  let e' : Fin 4 → ℤ → ℝ := fun j k =>
    if parallelSide j = -1 then e (parallelCore j) k else -e (parallelCore j) (-1 - k)
  have hseg : ∀ a b : E3, IsCompact (segment ℝ a b) := fun a b => by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  refine isRoundedWithin_polyLink_of_runsAlong (C := parallelCell) (e := e') embedded_coreParallels
    (fun j => by
      rw [length_coreParallels]
      generalize parallelCore j = i
      fin_cases i <;> simp [pairCorePolygons])
    (fun j k => ?_) (fun j k => ?_) disjoint_parallelCell hU
    (fun j k x hx => hsub x (slabFun_parallelCell hx)) L fun j => ?_
  · simp only [parallelCell, cyclicPoint, Int.add_emod_right]
    rw [add_right_comm, Int.add_emod_right]
  · refine ⟨(hseg _ _).add (isCompact_closedBall _ _),
      (convex_segment _ _).add (convex_closedBall _ _),
      mem_parallelCell.2 ⟨_, left_mem_segment ℝ _ _, by simp⟩,
      mem_parallelCell.2 ⟨_, right_mem_segment ℝ _ _, by simp⟩⟩
  have hlen := length_coreParallels j
  rcases parallelSide_eq j with hs | hs
  · have he : e' j = e (parallelCore j) := funext fun k => if_pos hs
    refine ⟨fun k => he ▸ hlt _ k, fun k => ?_, fun k t ht => ?_, fun k => ?_⟩
    · rw [hlen, he, hep]
    · rw [he] at ht
      obtain ⟨x, hx, hd⟩ := hnear _ k t ht
      refine mem_parallelCell.2 ⟨x + (-1 : ℝ) • pairCoreField, ?_, ?_⟩
      · obtain ⟨u, v, hu, hv, huv, rfl⟩ := hx
        refine ⟨u, v, hu, hv, huv, ?_⟩
        simp only [cyclicPoint_coreParallels, hs, reduceIte]
        obtain rfl : u = 1 - v := by linarith
        push_cast
        module
      · rw [hrun]
        simp only [parallelRun, hs]
        push_cast
        rw [neg_neg, one_mul, add_sub_add_right_eq_sub]
        exact hd
    · obtain ⟨w, -, h₁, h₂, hpos⟩ := hturn (parallelCore j) k
      refine ⟨w, ?_, ?_, fun t ht => ?_⟩
      · simp only [cyclicPoint_coreParallels, hs, reduceIte, add_sub_add_right_eq_sub]
        exact h₁
      · simp only [cyclicPoint_coreParallels, hs, reduceIte, add_sub_add_right_eq_sub]
        exact h₂
      · rw [hrun]
        rw [he] at ht
        simpa [(hasDerivAt_parallelRun j t).deriv, hs] using hpos t ht
  · have he : ∀ k, e' j k = -e (parallelCore j) (-1 - k) := fun k => if_neg (by omega)
    refine ⟨fun k => ?_, fun k => ?_, fun k t ht => ?_, fun k => ?_⟩
    · have := hlt (parallelCore j) (-2 - k)
      rw [show -2 - k + 1 = -1 - k by ring] at this
      rw [he, he, show -1 - (k + 1) = -2 - k by ring]
      linarith
    · have := hep (parallelCore j) (-1 - k - (pairCorePolygons (parallelCore j)).length)
      rw [sub_add_cancel] at this
      rw [he, he, hlen, show -1 - (k + ((pairCorePolygons (parallelCore j)).length : ℤ)) =
        -1 - k - (pairCorePolygons (parallelCore j)).length by ring]
      linarith
    · rw [he, he, show -1 - (k + 1) = -2 - k by ring] at ht
      obtain ⟨x, hx, hd⟩ := hnear (parallelCore j) (-2 - k) (-t)
        (by rw [show -2 - k + 1 = -1 - k by ring]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      refine mem_parallelCell.2 ⟨x + (1 : ℝ) • pairCoreField, ?_, ?_⟩
      · obtain ⟨u, v, hu, hv, huv, rfl⟩ := hx
        refine ⟨v, u, hv, hu, by linarith, ?_⟩
        simp only [cyclicPoint_coreParallels, hs, reduceIte, reduceCtorEq,
          show -1 - (k + 1) = -2 - k by ring, show -2 - k + 1 = -1 - k by ring]
        obtain rfl : u = 1 - v := by linarith
        push_cast
        module
      · rw [hrun]
        simp only [parallelRun, hs]
        push_cast
        rw [neg_one_mul, add_sub_add_right_eq_sub]
        exact hd
    · obtain ⟨w, -, h₁, h₂, hpos⟩ := hturn (parallelCore j) (-3 - k)
      simp only [show -3 - k + 1 = -2 - k by ring, show -3 - k + 2 = -1 - k by ring] at h₁ h₂
      refine ⟨-w, ?_, ?_, fun t ht => ?_⟩
      · simp only [cyclicPoint_coreParallels, hs, reduceIte, reduceCtorEq,
          show -1 - (k + 1) = -2 - k by ring, add_sub_add_right_eq_sub]
        rw [inner_neg_right, ← inner_neg_left, neg_sub]
        exact h₂
      · simp only [cyclicPoint_coreParallels, hs, reduceIte, reduceCtorEq,
          show -1 - (k + 1) = -2 - k by ring, show -1 - (k + 2) = -3 - k by ring,
          add_sub_add_right_eq_sub]
        rw [inner_neg_right, ← inner_neg_left, neg_sub]
        exact h₁
      · rw [hrun]
        rw [he, he, show -1 - (k + 2) = -3 - k by ring] at ht
        rw [(hasDerivAt_parallelRun j t).deriv, hs]
        push_cast
        rw [neg_one_smul, inner_neg_neg, neg_one_mul]
        refine hpos (-t) ?_
        rw [show -3 - k + 2 = -1 - k by ring]
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **The parallels of the cores are rounded in the slab by the last polygons of the run from the
neck bands.** -/
theorem isRoundedWithin_pairParallelDrawing (L : Link 𝓘(ℝ, E3) E3 4)
    (hL : ∀ j t, L j t = pairCore (![0, 1, 1, 0] j) (![(1 : ℝ), 1, -1, -1] j * t) +
      ![(-1 : ℝ), -1, 1, 1] j • pairCoreField) :
    IsRoundedWithin {p | pairSheet.slabFun p < 2}
      (polyLink 4 (1/200000) pairParallelDrawing) L := by
  refine (isRoundedWithin_coreParallels
    (isOpen_lt pairSheet_isGood.contDiff_slabFun.continuous continuous_const)
    (fun p hp => by rw [Set.mem_ofPred_eq, hp]; norm_num) L hL).of_isRotated fun i => ?_
  fin_cases i <;>
    simp only [polyLink, coreParallels, pairParallelDrawing, List.getD_cons_zero,
      List.getD_cons_succ] <;>
    exact ((List.IsRotated.forall _ _).symm).map _

end FarFloer.HaydenSundberg

end
