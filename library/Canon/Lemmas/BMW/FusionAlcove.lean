/-
The fusion graph of the orthogonal groups and the labels of Tuba and Wenzl.
-/
import Canon.BMW.RootOfUnity
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedLabels

/-!
# The fusion graph of `O(m)` and the labels of Tuba and Wenzl

The irreducible representations of `O(m)` whose weights lie in the open alcove of the root of unity
`exp (π i / ℓ)` are the vertices of its fusion graph.  The labels of Tuba and Wenzl are the diagrams
of these representations, with one exception: for `M = ℓ + 2 - m` the product of the representation
of the row `[M]` with the determinant has the hook `[M, 1 ^ (m - 2)]` as its diagram and
`TubaWenzl.extraLabel m M` as its label.  In the diagrams the edges are one box more or less, but
not between the two diagrams of `O(3)` with the largest spin; in the labels there is no exception.

* `BWMAlgebra.isAlcoveDiagram_orthogonal_iff_mem`: the diagrams with weights in the alcove.
* `BWMAlgebra.hookSwap`: the exchange of diagrams and labels.
* `BWMAlgebra.fusionAdj_orthogonal_iff`: the edges in the labels.
-/

namespace BWMAlgebra

open TubaWenzl YoungDiagram ClassicalGroup
open Supplements (IsDetProduct IsOneBoxStep)

variable {m ℓ : ℕ} {x y : YoungDiagram}

/-- A diagram with at most one box in the second column is a hook. -/
theorem eq_hookShape {a b : ℕ} (h0 : x.rowLen 0 = a + 1) (h1 : x.colLen 0 = b + 1)
    (h2 : x.colLen 1 ≤ 1) : x = hookShape a b := by
  refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ => ?_)
  rw [mem_cells, mem_cells, mem_hookShape]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [mem_iff_lt_colLen, h1]; omega
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [mem_iff_lt_rowLen, h0]; omega
  · have := x.colLen_anti 1 j hj
    rw [mem_iff_lt_colLen]; omega

/-- The alcove of `O(m)`: the diagrams within the two bounds of Tuba and Wenzl, and one hook. -/
theorem isAlcoveDiagram_orthogonal_iff_mem (hm : 3 ≤ m) (hl : m ≤ ℓ) :
    IsAlcoveDiagram (orthogonal m) ℓ x ↔
      x ∈ insert (hookShape (ℓ + 1 - m) (m - 2)) (orthogonalLabels m (ℓ + 2 - m)) := by
  have h : IsAlcoveDiagram (orthogonal m) ℓ x ↔ x.colLen 0 + x.colLen 1 ≤ m ∧
      (x.rowLen 0 + x.rowLen 1 + m ≤ ℓ + 2 ∨
        x.rowLen 0 + m = ℓ + 2 ∧ x.colLen 0 + 1 = m ∧ x.colLen 1 = 1) := by
    refine and_congr_right fun hcol => ?_
    have c0 : ∀ i, i < x.colLen 0 ↔ 0 < x.rowLen i := fun i => by
      rw [← mem_iff_lt_colLen, ← mem_iff_lt_rowLen]
    have c1 : ∀ i, i < x.colLen 1 ↔ 1 < x.rowLen i := fun i => by
      rw [← mem_iff_lt_colLen, ← mem_iff_lt_rowLen]
    have := c0 0
    have := c0 1
    have := c1 0
    have := c1 1
    have := x.rowLen_anti 0 1 (Nat.zero_le _)
    simp only [restrictedRow]
    split_ifs <;> omega
  rw [h, Set.mem_insert_iff]
  constructor
  · rintro ⟨hc, hr | hr⟩
    · exact Or.inr ⟨hc, by omega⟩
    · exact Or.inl (eq_hookShape (by omega) (by omega) (by omega))
  · rintro (rfl | ⟨hc, hr⟩)
    · simp only [rowLen_zero_hookShape, colLen_zero_hookShape, colLen_one_hookShape]
      omega
    · exact ⟨hc, Or.inl (by omega)⟩

open Classical in
/-- The exchange of the diagram of the one representation of `O(m)` in the alcove whose label is
another diagram, and of its label. -/
noncomputable def hookSwap (m ℓ : ℕ) : Equiv.Perm YoungDiagram :=
  Equiv.swap (hookShape (ℓ + 1 - m) (m - 2)) (extraLabel m (ℓ + 2 - m))

/-- The hook is exchanged for its label. -/
theorem hookSwap_hookShape :
    hookSwap m ℓ (hookShape (ℓ + 1 - m) (m - 2)) = extraLabel m (ℓ + 2 - m) := by
  classical exact Equiv.swap_apply_left _ _

/-- The exchange keeps the diagrams within the two bounds. -/
theorem hookSwap_eq_self (hm : 3 ≤ m) (hx : x ∈ orthogonalLabels m (ℓ + 2 - m)) :
    hookSwap m ℓ x = x := by
  classical
  refine Equiv.swap_apply_of_ne_of_ne ?_ fun h => extraLabel_notMem hm (h ▸ hx)
  rintro rfl
  have := hookShape_mem_orthogonalLabels.1 hx
  omega

/-- The labels are the images of the diagrams of the alcove. -/
theorem hookSwap_mem_completedLabels_iff (hm : 3 ≤ m) (hl : m < ℓ) :
    hookSwap m ℓ x ∈ completedLabels m (ℓ + 2 - m) ↔ IsAlcoveDiagram (orthogonal m) ℓ x := by
  rw [completedLabels_eq_insert hm (by omega), isAlcoveDiagram_orthogonal_iff_mem hm hl.le]
  refine or_congr ?_ ⟨fun h => ?_, fun h => (hookSwap_eq_self hm h).symm ▸ h⟩
  · rw [← hookSwap_hookShape, (hookSwap m ℓ).apply_eq_iff_eq]
  · rwa [← (hookSwap m ℓ).injective (hookSwap_eq_self hm h)]

/-- The hook is one box away from a shorter hook and, for `O(3)`, from a diagram with the largest
spin, and from no other diagram within the two bounds. -/
theorem adjacent_hook_iff (hm : 3 ≤ m) (hl : m < ℓ) (hy : y ∈ orthogonalLabels m (ℓ + 2 - m)) :
    Adjacent (hookShape (ℓ + 1 - m) (m - 2)) y ∧ ¬(orthogonal m = orthogonal 3 ∧
        restrictedRow 3 (hookShape (ℓ + 1 - m) (m - 2)) 0 = ℓ - 1 ∧ restrictedRow 3 y 0 = ℓ - 1) ↔
      y = hookShape (ℓ - m) (m - 2) := by
  rw [orthogonal_inj]
  constructor
  · rintro ⟨hadj, hne⟩
    rcases adjacent_hookShape_cases hadj with rfl | rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | h | ⟨-, -, h, h'⟩
    · have := hookShape_mem_orthogonalLabels.1 hy
      omega
    · have := hookShape_mem_orthogonalLabels.1 hy
      omega
    · rw [show ℓ + 1 - m - 1 = ℓ - m by omega]
    · have := hookShape_mem_orthogonalLabels.1 hy
      obtain rfl : m = 3 := by omega
      refine absurd ⟨rfl, ?_, ?_⟩ hne <;>
      · simp only [restrictedRow, rowLen_zero_hookShape, colLen_zero_hookShape]
        rw [if_pos (by omega)]
        omega
    · omega
    · have := colLen_add_colLen_of_hookShape_le h h'
      have := hy.1
      omega
  · rintro rfl
    constructor
    · have := adjacent_hookShape_right (ℓ - m) (m - 2)
      rw [show ℓ - m + 1 = ℓ + 1 - m by omega] at this
      exact this.symm
    · rintro ⟨rfl, -, h⟩
      simp only [restrictedRow, rowLen_zero_hookShape, colLen_zero_hookShape] at h
      rw [if_pos (by omega)] at h
      omega

/-- Two diagrams of `O(3)` within the two bounds that have the largest spin are equal, and so not
joined. -/
theorem eq_of_restrictedRow_eq_top (hx : x ∈ orthogonalLabels 3 (ℓ + 2 - 3))
    (hy : y ∈ orthogonalLabels 3 (ℓ + 2 - 3)) (hl : 3 ≤ ℓ)
    (h1 : restrictedRow 3 x 0 = ℓ - 1) (h2 : restrictedRow 3 y 0 = ℓ - 1) : x = y := by
  have top : ∀ nu : YoungDiagram, nu ∈ orthogonalLabels 3 (ℓ + 2 - 3) →
      restrictedRow 3 nu 0 = ℓ - 1 → ∀ c, c ∈ nu ↔ c.1 = 0 ∧ c.2 < ℓ - 1 := by
    rintro nu ⟨-, hr⟩ he ⟨i, j⟩
    have h0 : nu.rowLen 0 = ℓ - 1 := by
      simp only [restrictedRow] at he
      split_ifs at he <;> omega
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [mem_iff_lt_rowLen, h0]
    · have := nu.rowLen_anti 1 i hi
      rw [mem_iff_lt_rowLen]
      dsimp only
      omega
  exact YoungDiagram.ext (Finset.ext fun c => by
    rw [mem_cells, mem_cells, top _ hx h1, top _ hy h2])

/-- Two diagrams are one box apart when one column differs by one box and the others agree. -/
theorem adjacent_iff_exists_colLen : Adjacent x y ↔
    ∃ j, (∀ k, k ≠ j → x.colLen k = y.colLen k) ∧
      (y.colLen j = x.colLen j + 1 ∨ x.colLen j = y.colLen j + 1) := by
  have up : ∀ u v : YoungDiagram, u ≤ v → v.cells.card = u.cells.card + 1 →
      ∃ j, (∀ k, k ≠ j → u.colLen k = v.colLen k) ∧ v.colLen j = u.colLen j + 1 := by
    intro u v hle hc
    have hn : ¬v.cells ⊆ u.cells := fun h => by
      have := Finset.card_le_card h
      omega
    obtain ⟨⟨i, j⟩, hv, hu⟩ := Finset.not_subset.1 hn
    have he : insert (i, j) u.cells = v.cells :=
      Finset.eq_of_subset_of_card_le (Finset.insert_subset hv (cells_subset_iff.2 hle)) (by
        rw [Finset.card_insert_of_notMem hu]
        omega)
    have hmem : ∀ a b, a < v.colLen b ↔ (a = i ∧ b = j) ∨ a < u.colLen b := fun a b => by
      rw [← mem_iff_lt_colLen, ← mem_iff_lt_colLen, ← mem_cells, ← mem_cells, ← he,
        Finset.mem_insert, Prod.mk.injEq]
    have hi : ¬i < u.colLen j := by
      rwa [← mem_iff_lt_colLen, ← mem_cells]
    refine ⟨j, fun k hk => ?_, ?_⟩
    · have h1 := hmem (u.colLen k) k
      have h2 := hmem (v.colLen k) k
      omega
    · have h1 := hmem i j
      have h2 := hmem (u.colLen j) j
      have h3 := hmem (u.colLen j + 1) j
      omega
  have down : ∀ (u v : YoungDiagram) (j : ℕ), (∀ k, k ≠ j → u.colLen k = v.colLen k) →
      v.colLen j = u.colLen j + 1 → u ≤ v ∧ v.cells.card = u.cells.card + 1 := by
    intro u v j hk hj
    have he : v.cells = insert (u.colLen j, j) u.cells := by
      ext ⟨a, b⟩
      rw [Finset.mem_insert, Prod.mk.injEq, mem_cells, mem_cells, mem_iff_lt_colLen,
        mem_iff_lt_colLen]
      by_cases hb : b = j
      · subst hb
        omega
      · have := hk b hb
        omega
    have hn : (u.colLen j, j) ∉ u.cells := by
      rw [mem_cells, mem_iff_lt_colLen]
      exact lt_irrefl _
    refine ⟨cells_subset_iff.1 ?_, ?_⟩
    · rw [he]
      exact Finset.subset_insert _ _
    · rw [he, Finset.card_insert_of_notMem hn]
  constructor
  · rintro (⟨hle, hc⟩ | ⟨hle, hc⟩) <;>
    · obtain ⟨j, hk, hj⟩ := up _ _ hle (by first | exact hc | exact hc.symm)
      first
        | exact ⟨j, hk, Or.inl hj⟩
        | exact ⟨j, fun k h => (hk k h).symm, Or.inr hj⟩
  · rintro ⟨j, hk, hj | hj⟩
    · obtain ⟨hle, hc⟩ := down x y j hk hj
      first
        | exact Or.inl ⟨hle, hc⟩
        | exact Or.inr ⟨hle, hc⟩
        | exact Or.inl ⟨hle, hc.symm⟩
        | exact Or.inr ⟨hle, hc.symm⟩
    · obtain ⟨hle, hc⟩ := down y x j (fun k h => (hk k h).symm) hj
      first
        | exact Or.inr ⟨hle, hc⟩
        | exact Or.inl ⟨hle, hc⟩
        | exact Or.inr ⟨hle, hc.symm⟩
        | exact Or.inl ⟨hle, hc.symm⟩

/-- Being products of each other with the determinant is symmetric. -/
theorem isDetProduct_symm (d : IsDetProduct m x y) : IsDetProduct m y x :=
  ⟨(Nat.add_comm _ _).trans d.1, fun j => (d.2 j).symm⟩

/-- Products with the determinant keep the diagrams that are one box apart. -/
theorem adjacent_of_isDetProduct {x' y' : YoungDiagram} (dx : IsDetProduct m x x')
    (dy : IsDetProduct m y y') (h : Adjacent x y) : Adjacent x' y' := by
  obtain ⟨j, hk, hj⟩ := adjacent_iff_exists_colLen.1 h
  obtain ⟨dx0, dxs⟩ := dx
  obtain ⟨dy0, dys⟩ := dy
  refine adjacent_iff_exists_colLen.2 ⟨j, fun k hkj => ?_, ?_⟩
  · have h1 := hk k hkj
    cases k with
    | zero => omega
    | succ k =>
      have h2 := dxs k
      have h3 := dys k
      omega
  · clear hk
    cases j with
    | zero => omega
    | succ j =>
      have h2 := dxs j
      have h3 := dys j
      omega

/-- Products with the determinant keep the rows with more than one box. -/
theorem rowLen_of_isDetProduct (d : IsDetProduct m x y) (i : ℕ) :
    x.rowLen i = y.rowLen i ∨ x.rowLen i ≤ 1 ∧ y.rowLen i ≤ 1 := by
  have h : ∀ j, j + 1 < x.rowLen i ↔ j + 1 < y.rowLen i := fun j => by
    rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen, mem_iff_lt_colLen, mem_iff_lt_colLen, d.2 j]
  have h1 := h (x.rowLen i - 2)
  have h2 := h (y.rowLen i - 2)
  omega

/-- The product of a diagram within the two bounds with the determinant is within them or the
hook. -/
theorem eq_hookShape_or_mem_of_isDetProduct (hm : 3 ≤ m) (hl : m < ℓ) (d : IsDetProduct m x y)
    (hy : y ∈ orthogonalLabels m (ℓ + 2 - m)) :
    x = hookShape (ℓ + 1 - m) (m - 2) ∨ x ∈ orthogonalLabels m (ℓ + 2 - m) := by
  obtain ⟨hc, hr⟩ := hy
  have c0 : ∀ i, i < y.colLen 0 ↔ 0 < y.rowLen i := fun i => by
    rw [← mem_iff_lt_colLen, ← mem_iff_lt_rowLen]
  have c1 : ∀ i, i < x.colLen 1 ↔ 1 < x.rowLen i := fun i => by
    rw [← mem_iff_lt_colLen, ← mem_iff_lt_rowLen]
  have h0 := rowLen_of_isDetProduct d 0
  have h1 := rowLen_of_isDetProduct d 1
  have h2 := c0 0
  have h3 := c0 1
  have h4 := c1 1
  have h5 := x.rowLen_anti 0 1 (Nat.zero_le _)
  have h6 := y.colLen_anti 0 1 (Nat.zero_le _)
  have d0 : x.colLen 0 + y.colLen 0 = m := d.1
  have d1 : x.colLen 1 = y.colLen 1 := d.2 0
  by_cases hr' : x.rowLen 0 + x.rowLen 1 ≤ ℓ + 2 - m
  · exact Or.inr ⟨by omega, hr'⟩
  · exact Or.inl (eq_hookShape (by omega) (by omega) (by omega))

/-- For `O(3)` the product of the row with the largest spin with the determinant is not within the
two bounds. -/
theorem restrictedRow_ne_top_of_isDetProduct (hl : 3 < ℓ) (d : IsDetProduct 3 x y)
    (hx : x ∈ orthogonalLabels 3 (ℓ + 2 - 3)) (hy : y ∈ orthogonalLabels 3 (ℓ + 2 - 3)) :
    restrictedRow 3 x 0 ≠ ℓ - 1 := by
  intro he
  obtain ⟨-, hr⟩ := hx
  obtain ⟨-, hr'⟩ := hy
  have h0 : x.rowLen 0 = ℓ - 1 := by
    simp only [restrictedRow] at he
    split_ifs at he <;> omega
  have c0 : ∀ (z : YoungDiagram) (i : ℕ), i < z.colLen 0 ↔ 0 < z.rowLen i := fun z i => by
    rw [← mem_iff_lt_colLen, ← mem_iff_lt_rowLen]
  have h1 := rowLen_of_isDetProduct d 0
  have h2 := c0 x 1
  have h3 := c0 y 1
  have d0 : x.colLen 0 + y.colLen 0 = 3 := d.1
  clear he
  omega

/-- The product of a row with the determinant is a hook. -/
theorem isDetProduct_hookShape (hm : 3 ≤ m) (a : ℕ) :
    IsDetProduct m (hookShape a (m - 2)) (hookShape a 0) := by
  refine ⟨?_, fun j => ?_⟩
  · rw [colLen_zero_hookShape, colLen_zero_hookShape]
    omega
  · have h : ∀ i, i < (hookShape a (m - 2)).colLen (j + 1) ↔
        i < (hookShape a 0).colLen (j + 1) := fun i => by
      rw [← mem_iff_lt_colLen, ← mem_iff_lt_colLen, mem_hookShape, mem_hookShape]
      omega
    have h1 := h ((hookShape a (m - 2)).colLen (j + 1))
    have h2 := h ((hookShape a 0).colLen (j + 1))
    omega

/-- The fusion graph of `O(m)` in the diagrams: the edges are one box more or less, but not between
the two diagrams of `O(3)` with the largest spin. -/
theorem fusionAdj_orthogonal_iff_adjacent (hm : 3 ≤ m) (hl : m < ℓ) :
    FusionAdj (orthogonal m) ℓ x y ↔ IsAlcoveDiagram (orthogonal m) ℓ x ∧
      IsAlcoveDiagram (orthogonal m) ℓ y ∧ Adjacent x y ∧ ¬(orthogonal m = orthogonal 3 ∧
        restrictedRow 3 x 0 = ℓ - 1 ∧ restrictedRow 3 y 0 = ℓ - 1) := by
  have irrefl : ∀ z, ¬Adjacent z z := fun z h => by
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have key : ∀ z ∈ orthogonalLabels m (ℓ + 2 - m),
      (Adjacent (hookShape (ℓ + 1 - m) (m - 2)) z ∧ ¬(orthogonal m = orthogonal 3 ∧
        restrictedRow 3 (hookShape (ℓ + 1 - m) (m - 2)) 0 = ℓ - 1 ∧
        restrictedRow 3 z 0 = ℓ - 1)) →
      ∃ u v, IsDetProduct m (hookShape (ℓ + 1 - m) (m - 2)) u ∧ IsDetProduct m z v ∧
        u ∈ orthogonalLabels m (ℓ + 2 - m) ∧ v ∈ orthogonalLabels m (ℓ + 2 - m) ∧
        Adjacent u v := by
    intro z hz hadj
    obtain rfl := (adjacent_hook_iff hm hl hz).1 hadj
    exact ⟨hookShape (ℓ + 1 - m) 0, hookShape (ℓ - m) 0, isDetProduct_hookShape hm _,
      isDetProduct_hookShape hm _, hookShape_mem_orthogonalLabels.2 (by omega),
      hookShape_mem_orthogonalLabels.2 (by omega),
      adjacent_of_isDetProduct (isDetProduct_hookShape hm _) (isDetProduct_hookShape hm _) hadj.1⟩
  change (IsOneBoxStep (orthogonalLabels m (ℓ + 2 - m)) x y ∨
    ∃ x' y', IsDetProduct m x x' ∧ IsDetProduct m y y' ∧
      IsOneBoxStep (orthogonalLabels m (ℓ + 2 - m)) x' y') ↔ _
  constructor
  · rintro (⟨hx, hy, h⟩ | ⟨x', y', dx, dy, hx, hy, h⟩)
    · refine ⟨(isAlcoveDiagram_orthogonal_iff_mem hm hl.le).2 (Set.mem_insert_iff.2 (Or.inr hx)),
        (isAlcoveDiagram_orthogonal_iff_mem hm hl.le).2 (Set.mem_insert_iff.2 (Or.inr hy)), h, ?_⟩
      rintro ⟨h3, h1, h2⟩
      obtain rfl := orthogonal_inj.1 h3
      obtain rfl := eq_of_restrictedRow_eq_top hx hy hl.le h1 h2
      exact irrefl _ h
    · have hx' := eq_hookShape_or_mem_of_isDetProduct hm hl dx hx
      have hy' := eq_hookShape_or_mem_of_isDetProduct hm hl dy hy
      have hadj : Adjacent x y :=
        adjacent_of_isDetProduct (isDetProduct_symm dx) (isDetProduct_symm dy) h
      refine ⟨(isAlcoveDiagram_orthogonal_iff_mem hm hl.le).2 (Set.mem_insert_iff.2 hx'),
        (isAlcoveDiagram_orthogonal_iff_mem hm hl.le).2 (Set.mem_insert_iff.2 hy'), hadj, ?_⟩
      rintro ⟨h3, h1, h2⟩
      obtain rfl := orthogonal_inj.1 h3
      rcases hx' with ex | hx'
      · rcases hy' with ey | hy'
        · rw [ex, ey] at hadj
          exact irrefl _ hadj
        · exact restrictedRow_ne_top_of_isDetProduct hl dy hy' hy h2
      · exact restrictedRow_ne_top_of_isDetProduct hl dx hx' hx h1
  · rintro ⟨hx, hy, h, hne⟩
    rw [isAlcoveDiagram_orthogonal_iff_mem hm hl.le] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact absurd h (irrefl _)
      · obtain ⟨u, v, du, dv, hu, hv, huv⟩ := key y hy ⟨h, hne⟩
        exact Or.inr ⟨u, v, du, dv, hu, hv, huv⟩
    · rcases hy with rfl | hy
      · obtain ⟨u, v, du, dv, hu, hv, huv⟩ :=
          key x hx ⟨h.symm, fun ⟨h3, h1, h2⟩ => hne ⟨h3, h2, h1⟩⟩
        exact Or.inr ⟨v, u, dv, du, hv, hu, huv.symm⟩
      · exact Or.inl ⟨hx, hy, h⟩

/-- **The fusion graph of `O(m)` in the labels.**  With the hook exchanged for its label the edges
are one box more or less, without exception, in the labels of the orthogonal fusion category. -/
theorem fusionAdj_orthogonal_iff (hm : 3 ≤ m) (hl : m < ℓ) :
    FusionAdj (orthogonal m) ℓ x y ↔ hookSwap m ℓ x ∈ completedLabels m (ℓ + 2 - m) ∧
      hookSwap m ℓ y ∈ completedLabels m (ℓ + 2 - m) ∧
        Adjacent (hookSwap m ℓ x) (hookSwap m ℓ y) := by
  have irrefl : ∀ z, ¬Adjacent z z := fun z h => by
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hook : ∀ z ∈ orthogonalLabels m (ℓ + 2 - m), (Adjacent (extraLabel m (ℓ + 2 - m)) z ↔
      Adjacent (hookShape (ℓ + 1 - m) (m - 2)) z ∧ ¬(orthogonal m = orthogonal 3 ∧
        restrictedRow 3 (hookShape (ℓ + 1 - m) (m - 2)) 0 = ℓ - 1 ∧
        restrictedRow 3 z 0 = ℓ - 1)) := fun z hz => by
    rw [adjacent_hook_iff hm hl hz, show ℓ - m = ℓ + 2 - m - 2 by omega,
      ← adjacent_extraLabel_iff hm (by omega)]
    exact ⟨fun h => ⟨orthogonalLabels_subset_completedLabels _ _ hz, h⟩, And.right⟩
  rw [fusionAdj_orthogonal_iff_adjacent hm hl, hookSwap_mem_completedLabels_iff hm hl,
    hookSwap_mem_completedLabels_iff hm hl]
  refine and_congr_right fun hx => and_congr_right fun hy => ?_
  rw [isAlcoveDiagram_orthogonal_iff_mem hm hl.le] at hx hy
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · simp only [irrefl, false_and]
    · rw [hookSwap_eq_self hm hy, hookSwap_hookShape]
      exact (hook y hy).symm
  · rw [hookSwap_eq_self hm hx]
    rcases hy with rfl | hy
    · rw [hookSwap_hookShape]
      refine Iff.symm <| or_comm.trans <| (hook x hx).trans <| and_congr or_comm <| not_congr <|
        and_congr_right fun _ => and_comm
    · rw [hookSwap_eq_self hm hy]
      refine and_iff_left_of_imp fun h => ?_
      rintro ⟨h3, h1, h2⟩
      obtain rfl := orthogonal_inj.1 h3
      exact irrefl _ (eq_of_restrictedRow_eq_top hx hy hl.le h1 h2 ▸ h)

end BWMAlgebra
