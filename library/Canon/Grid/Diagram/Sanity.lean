/-
Tests for grid diagrams and the components of their links.
-/
import Canon.Grid.Diagram
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Combinatorics.Derangements.Finite

/-!
# Tests for `Grid.Diagram`

Small diagrams (the `2 × 2` unknot, the `5 × 5` trefoil, a `6 × 6` diagram of the figure-eight
knot, the `4 × 4` Hopf link and unlink), the number of grid diagrams of a given grid number, the
description of a diagram as a decoration of the squares with exactly one `O` and one `X` in every
row and column, and the components.
-/

namespace Grid

namespace Diagram

open Equiv

variable {n : ℕ}

/-! ### The structure -/

/-- There is no grid diagram of grid number one: its only square would carry both decorations. -/
theorem isEmpty_diagram_one : IsEmpty (Diagram 1) :=
  ⟨fun G => G.O_ne_X 0 (Subsingleton.elim _ _)⟩

/-- Two permutations that agree somewhere do not form a grid diagram. -/
theorem not_exists_diagram_of_apply_eq (O X : Perm (Fin n)) (i : Fin n) (h : O i = X i) :
    ¬ ∃ G : Diagram n, G.O = O ∧ G.X = X := by
  rintro ⟨G, rfl, rfl⟩
  exact G.O_ne_X i h

/-- There are two grid diagrams of grid number two. -/
theorem card_diagram_two : Fintype.card (Diagram 2) = 2 := by decide

/-- There are twelve grid diagrams of grid number three. -/
theorem card_diagram_three : Fintype.card (Diagram 3) = 12 := by decide

/-- A grid diagram is determined by its decorations. -/
theorem eq_of_decorations_eq {G H : Diagram n} (hO : G.O = H.O) (hX : G.X = H.X) : G = H := by
  cases G; cases H; simp_all

/-- A grid diagram is a permutation together with a derangement: the position of the `X`s
relative to the `O`s. -/
def equivProdDerangements (n : ℕ) : Diagram n ≃ Perm (Fin n) × derangements (Fin n) where
  toFun G := (G.O, ⟨G.O⁻¹ * G.X, fun i hi => G.O_ne_X i (by
    have : G.O (G.O⁻¹ (G.X i)) = G.O i := congrArg G.O hi
    simpa using this.symm)⟩)
  invFun p := ⟨p.1, p.1 * p.2.1, fun i h => p.2.2 i (by
    have : p.1 i = p.1 (p.2.1 i) := h
    exact (p.1.injective this).symm)⟩
  left_inv G := by apply eq_of_decorations_eq <;> simp
  right_inv p := by ext <;> simp

/-- The number of grid diagrams of grid number `n` is `n!` times the number of derangements of
`n` objects. -/
theorem card_diagram (n : ℕ) : Fintype.card (Diagram n) = n.factorial * numDerangements n := by
  rw [Fintype.card_congr (equivProdDerangements n), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fin, card_derangements_fin_eq_numDerangements]

/-- Every row of a grid diagram contains exactly one `O`. -/
theorem existsUnique_O_in_row (G : Diagram n) (j : Fin n) : ∃! i, G.O i = j :=
  ⟨G.O.symm j, by simp, fun i hi => by simp [← hi]⟩

/-- Every row of a grid diagram contains exactly one `X`. -/
theorem existsUnique_X_in_row (G : Diagram n) (j : Fin n) : ∃! i, G.X i = j :=
  ⟨G.X.symm j, by simp, fun i hi => by simp [← hi]⟩

/-- A set of squares (recorded as pairs column, row) with exactly one square in every column and
exactly one in every row is the graph of a unique permutation. -/
theorem existsUnique_perm_of_squares (s : Set (Fin n × Fin n)) (hc : ∀ i, ∃! j, (i, j) ∈ s)
    (hr : ∀ j, ∃! i, (i, j) ∈ s) : ∃! σ : Perm (Fin n), ∀ i j, (i, j) ∈ s ↔ σ i = j := by
  choose f hf hf' using hc
  have hinj : Function.Injective f := fun a b hab =>
    (hr (f a)).unique (hf a) (hab ▸ hf b)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun i j => ?_, ?_⟩
  · exact ⟨fun h => (hf' i j h).symm, fun h => h ▸ hf i⟩
  · intro σ hσ
    ext i
    exact congrArg Fin.val ((hf' i (σ i) ((hσ i (σ i)).2 rfl)))

/-- The literal description of a planar grid diagram: a decoration of the squares of the grid by
`O`s and `X`s, no square carrying both, with exactly one `O` and exactly one `X` in every column
and in every row, is the decoration of exactly one `Grid.Diagram`. -/
theorem existsUnique_diagram_of_decoration (Os Xs : Set (Fin n × Fin n))
    (hOc : ∀ i, ∃! j, (i, j) ∈ Os) (hOr : ∀ j, ∃! i, (i, j) ∈ Os)
    (hXc : ∀ i, ∃! j, (i, j) ∈ Xs) (hXr : ∀ j, ∃! i, (i, j) ∈ Xs) (hd : Disjoint Os Xs) :
    ∃! G : Diagram n, (∀ i j, (i, j) ∈ Os ↔ G.O i = j) ∧ ∀ i j, (i, j) ∈ Xs ↔ G.X i = j := by
  obtain ⟨σ, hσ, hσ'⟩ := existsUnique_perm_of_squares Os hOc hOr
  obtain ⟨τ, hτ, hτ'⟩ := existsUnique_perm_of_squares Xs hXc hXr
  refine ⟨⟨σ, τ, fun i h => ?_⟩, ⟨hσ, hτ⟩, fun G hG => ?_⟩
  · exact Set.disjoint_left.1 hd ((hσ i (σ i)).2 rfl) ((hτ i (σ i)).2 h.symm)
  · exact eq_of_decorations_eq (hσ' _ hG.1) (hτ' _ hG.2)

/-- Conversely the decoration of a grid diagram has exactly one `O` and one `X` in every column
and every row, on different squares. -/
theorem decoration_of_diagram (G : Diagram n) :
    (∀ i, ∃! j, (i, j) ∈ {p : Fin n × Fin n | G.O p.1 = p.2}) ∧
    (∀ j, ∃! i, (i, j) ∈ {p : Fin n × Fin n | G.O p.1 = p.2}) ∧
    (∀ i, ∃! j, (i, j) ∈ {p : Fin n × Fin n | G.X p.1 = p.2}) ∧
    (∀ j, ∃! i, (i, j) ∈ {p : Fin n × Fin n | G.X p.1 = p.2}) ∧
    Disjoint {p : Fin n × Fin n | G.O p.1 = p.2} {p : Fin n × Fin n | G.X p.1 = p.2} := by
  refine ⟨fun i => ⟨G.O i, rfl, fun j hj => hj.symm⟩, G.existsUnique_O_in_row,
    fun i => ⟨G.X i, rfl, fun j hj => hj.symm⟩, G.existsUnique_X_in_row, ?_⟩
  rw [Set.disjoint_left]
  rintro ⟨i, j⟩ hO hX
  exact G.O_ne_X i (hO.trans hX.symm)

/-! ### Components -/

/-- The `2 × 2` diagram of the unknot has one component. -/
theorem card_component_unknot :
    Fintype.card (mk 1 (swap 0 1) (by decide) : Diagram 2).Component = 1 := by decide

/-- The `5 × 5` diagram of the trefoil, with the `O`s on the diagonal and each `X` two rows
higher, has one component, carrying all five `O`s. -/
theorem card_component_trefoil :
    Fintype.card (mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5).Component = 1 := by decide

theorem numO_trefoil (c : (mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5).Component) :
    (mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5).numO c = 5 := by
  revert c; decide

/-- A `6 × 6` diagram of the figure-eight knot, with the `O`s in the rows `0, 1, 3, 2, 5, 4` and
the `X`s in the rows `2, 5, 0, 4, 3, 1` of the columns `0, …, 5`: it has one component, carrying
all six `O`s. -/
theorem card_component_figureEight :
    Fintype.card (mk (swap 2 3 * swap 4 5) (swap 0 2 * swap 1 5 * swap 3 4) (by decide) :
      Diagram 6).Component = 1 := by decide

theorem numO_figureEight
    (c : (mk (swap 2 3 * swap 4 5) (swap 0 2 * swap 1 5 * swap 3 4) (by decide) :
      Diagram 6).Component) :
    (mk (swap 2 3 * swap 4 5) (swap 0 2 * swap 1 5 * swap 3 4) (by decide) : Diagram 6).numO c =
      6 := by
  revert c; decide

/-- The `4 × 4` diagram of the Hopf link, with the `O`s on the diagonal and each `X` two rows
higher, has two components, with two `O`s each: columns `0, 2` and columns `1, 3`. -/
theorem card_component_hopf :
    Fintype.card (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).Component = 2 := by decide

theorem numO_hopf (c : (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).Component) :
    (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).numO c = 2 := by
  revert c; decide

theorem comp_hopf_zero_two :
    (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).comp 0 =
      (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).comp 2 := by decide

theorem comp_hopf_zero_one :
    (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).comp 0 ≠
      (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).comp 1 := by decide

theorem columns_hopf :
    (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).columns
      ((mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).comp 1) = {1, 3} := by decide

/-- The `4 × 4` diagram of the two-component unlink made of two `2 × 2` blocks: its components
are the columns `0, 1` and the columns `2, 3`. -/
theorem columns_unlink :
    (mk 1 (swap 0 1 * swap 2 3) (by decide) : Diagram 4).columns
      ((mk 1 (swap 0 1 * swap 2 3) (by decide) : Diagram 4).comp 3) = {2, 3} := by decide

theorem card_component_unlink :
    Fintype.card (mk 1 (swap 0 1 * swap 2 3) (by decide) : Diagram 4).Component = 2 := by decide

/-- Components are sets of columns, not of rows: in the diagram with `O`s in rows `0, 1, 3, 2`
and `X`s in rows `2, 3, 1, 0` of the columns `0, 1, 2, 3`, the link runs from the `O` of column
`0` (row `0`) to the `X` of that row, in column `3`; the rows `0` and `3` lie on different
components. -/
theorem columns_columnwise :
    (mk (swap 2 3) (swap 0 2 * swap 2 1 * swap 1 3) (by decide) : Diagram 4).columns
      ((mk (swap 2 3) (swap 0 2 * swap 2 1 * swap 1 3) (by decide) : Diagram 4).comp 0) =
        {0, 3} := by decide

/-- A `6 × 6` diagram with three components. -/
theorem card_component_three :
    Fintype.card (mk 1 (swap 0 1 * swap 2 3 * swap 4 5) (by decide) : Diagram 6).Component = 3 := by
  decide

/-- The empty diagram has no component. -/
theorem card_component_zero (G : Diagram 0) : Fintype.card G.Component = 0 := by
  revert G; decide

/-- The link never returns to the column it has just left: the `X` in the row of the `O` of a
column lies in another column. -/
theorem X_symm_O_ne (G : Diagram n) (i : Fin n) : G.X.symm (G.O i) ≠ i := by
  intro h
  apply G.O_ne_X i
  have := congrArg G.X h
  simpa using this

/-- Two columns lie on the same component exactly when one is reached from the other by
following the link through finitely many decorations. -/
theorem comp_eq_comp_iff_exists_pow (G : Diagram n) (i j : Fin n) :
    G.comp i = G.comp j ↔ ∃ k : ℕ, ((G.X⁻¹ * G.O) ^ k) i = j := by
  have key : G.comp i = G.comp j ↔ (G.X⁻¹ * G.O).SameCycle i j :=
    Quotient.eq (r := Equiv.Perm.SameCycle.setoid (G.X⁻¹ * G.O))
  rw [key]
  constructor
  · intro h
    exact h.exists_nat_pow_eq
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [zpow_natCast]; exact hk⟩

/-- The `X` in the row of the `O` of column `i` lies on the component of that `O`: they are joined
by a horizontal segment. -/
theorem comp_X_symm_O (G : Diagram n) (i : Fin n) : G.comp (G.X.symm (G.O i)) = G.comp i :=
  ((G.comp_eq_comp_iff_exists_pow i (G.X.symm (G.O i))).2 ⟨1, by simp⟩).symm

/-- If every point lies in the same cycle of `g` as its image under `f`, then points in the same
cycle of `f` lie in the same cycle of `g`. -/
theorem sameCycle_of_forall_sameCycle_apply {α : Type*} [Finite α] {f g : Perm α}
    (h : ∀ i, g.SameCycle i (f i)) {i j : α} (hij : f.SameCycle i j) : g.SameCycle i j := by
  obtain ⟨k, rfl⟩ := hij.exists_nat_pow_eq
  clear hij
  induction k with
  | zero => exact Perm.SameCycle.refl g i
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (h _)

/-- Exchanging the `O`s and the `X`s of one component, which reverses the orientation of that
component, gives again a grid diagram, with the same components. -/
theorem exists_exchange_component (G : Diagram n) (c : G.Component) :
    ∃ G' : Diagram n, (∀ i, G'.O i = if G.comp i = c then G.X i else G.O i) ∧
      (∀ i, G'.X i = if G.comp i = c then G.O i else G.X i) ∧
      ∀ i j, G'.comp i = G'.comp j ↔ G.comp i = G.comp j := by
  classical
  have hcomp : ∀ (H : Diagram n) (i j : Fin n), H.comp i = H.comp j ↔ H.next.SameCycle i j :=
    fun H i j => Quotient.eq (r := Equiv.Perm.SameCycle.setoid H.next)
  have hnext_apply : ∀ (H : Diagram n) (i : Fin n), H.next i = H.X.symm (H.O i) := fun _ _ => rfl
  have hcomp_next : ∀ i, G.comp (G.next i) = G.comp i := fun i => G.comp_X_symm_O i
  -- the `X` in the row of an `O` lies on the component of that `O`
  have hrow : ∀ i j, G.X i = G.O j → G.comp i = G.comp j := fun i j h => by
    have : G.next j = i := by rw [hnext_apply, ← h]; simp
    rw [← this, hcomp_next]
  let fO : Fin n → Fin n := fun i => if G.comp i = c then G.X i else G.O i
  let fX : Fin n → Fin n := fun i => if G.comp i = c then G.O i else G.X i
  have hO : Function.Injective fO := by
    intro i j hij
    simp only [fO] at hij
    split_ifs at hij with hi hj hj
    · exact G.X.injective hij
    · exact absurd ((hrow i j hij).symm.trans hi) hj
    · exact absurd ((hrow j i hij.symm).symm.trans hj) hi
    · exact G.O.injective hij
  have hX : Function.Injective fX := by
    intro i j hij
    simp only [fX] at hij
    split_ifs at hij with hi hj hj
    · exact G.O.injective hij
    · exact absurd ((hrow j i hij.symm).trans hi) hj
    · exact absurd ((hrow i j hij).trans hj) hi
    · exact G.X.injective hij
  let G' : Diagram n :=
    { O := Equiv.ofBijective fO (Finite.injective_iff_bijective.1 hO)
      X := Equiv.ofBijective fX (Finite.injective_iff_bijective.1 hX)
      O_ne_X := fun i => by
        simp only [Equiv.ofBijective_apply, fO, fX]
        split_ifs
        · exact (G.O_ne_X i).symm
        · exact G.O_ne_X i }
  have hG'O : ∀ i, G'.O i = if G.comp i = c then G.X i else G.O i := fun i => rfl
  have hG'X : ∀ i, G'.X i = if G.comp i = c then G.O i else G.X i := fun i => rfl
  -- the new link runs backwards along the component `c` and forwards along the others
  have hnext : ∀ i, G'.next i = if G.comp i = c then G.next.symm i else G.next i := by
    intro i
    rw [hnext_apply, Equiv.symm_apply_eq, hG'O, hG'X]
    by_cases hi : G.comp i = c
    · have h1 : G.comp (G.next.symm i) = c := by
        rw [← hi, ← hcomp_next (G.next.symm i), Equiv.apply_symm_apply]
      rw [if_pos hi, if_pos hi, if_pos h1]
      have : G.next (G.next.symm i) = i := Equiv.apply_symm_apply _ _
      rw [hnext_apply, Equiv.symm_apply_eq] at this
      exact this.symm
    · have h1 : ¬ G.comp (G.next i) = c := by rwa [hcomp_next]
      rw [if_neg hi, if_neg hi, if_neg h1, hnext_apply, Equiv.apply_symm_apply]
  have h1 : ∀ i, G.next.SameCycle i (G'.next i) := by
    intro i
    rw [hnext]
    split_ifs
    · exact ⟨-1, by simp⟩
    · exact ⟨1, by simp⟩
  have h2 : ∀ i, G'.next.SameCycle i (G.next i) := by
    intro i
    by_cases hi : G.comp i = c
    · have hc : G.comp (G.next i) = c := by rwa [hcomp_next]
      have : G'.next (G.next i) = i := by rw [hnext, if_pos hc, Equiv.symm_apply_apply]
      exact Perm.SameCycle.symm ⟨1, by simpa using this⟩
    · have : G'.next i = G.next i := by rw [hnext, if_neg hi]
      exact ⟨1, by simpa using this⟩
  refine ⟨G', hG'O, hG'X, fun i j => ?_⟩
  rw [hcomp, hcomp]
  exact ⟨sameCycle_of_forall_sameCycle_apply h1, sameCycle_of_forall_sameCycle_apply h2⟩

/-- Every component passes through the decorations of some column. -/
theorem exists_comp_eq (G : Diagram n) (c : G.Component) : ∃ i, G.comp i = c :=
  Quotient.exists_rep c

/-- Every component carries at least two `O`s. -/
theorem two_le_numO (G : Diagram n) (c : G.Component) : 2 ≤ G.numO c := by
  obtain ⟨i, rfl⟩ := G.exists_comp_eq c
  have h1 : i ∈ G.columns (G.comp i) := by simp [columns]
  have h2 : G.X.symm (G.O i) ∈ G.columns (G.comp i) := by
    simp [columns, comp_X_symm_O]
  have : ({i, G.X.symm (G.O i)} : Finset (Fin n)) ⊆ G.columns (G.comp i) := by
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1
    · rw [Finset.mem_singleton.1 hj]; exact h2
  calc 2 = ({i, G.X.symm (G.O i)} : Finset (Fin n)).card :=
        (Finset.card_pair (G.X_symm_O_ne i).symm).symm
    _ ≤ G.numO (G.comp i) := Finset.card_le_card this

/-- The numbers of `O`s on the components add up to the grid number. -/
theorem sum_numO (G : Diagram n) : ∑ c, G.numO c = n := by
  have h : ∑ c, G.numO c = (Finset.univ : Finset (Fin n)).card := by
    simp only [numO, columns]
    exact (Finset.card_eq_sum_card_fiberwise (f := G.comp) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  simpa using h

/-- In a diagram of a knot, where all columns lie on one component, that component carries all
`n` of the `O`s. -/
theorem numO_of_forall_comp_eq (G : Diagram n) (hG : ∀ i j, G.comp i = G.comp j)
    (c : G.Component) : G.numO c = n := by
  have hsub : ∀ c' : G.Component, c' = c := by
    intro c'
    obtain ⟨i, rfl⟩ := G.exists_comp_eq c'
    obtain ⟨j, rfl⟩ := G.exists_comp_eq c
    exact hG i j
  have h := G.sum_numO
  rwa [Finset.sum_eq_single c (fun c' _ hc' => absurd (hsub c') hc')
    (fun hc => absurd (Finset.mem_univ c) hc)] at h

/-- Every grid diagram of grid number three draws a knot, which carries all three `O`s: a
component has at least two `O`s, so there is no room for a second one. -/
theorem numO_of_gridNumber_three (G : Diagram 3) (c : G.Component) : G.numO c = 3 := by
  revert G c; decide

/-- Both grid diagrams of grid number two draw an unknot through their two `O`s. -/
theorem numO_of_gridNumber_two (G : Diagram 2) (c : G.Component) : G.numO c = 2 := by
  revert G c; decide

/-- The number of `O`s depends on the component: in the `5 × 5` diagram of the two-component
unlink made of a `2 × 2` block (columns `0, 1`) and a `3 × 3` block (columns `2, 3, 4`), the
first component carries two `O`s and the second three. -/
theorem numO_unlink_two_three :
    (mk 1 (swap 0 1 * (swap 2 3 * swap 3 4)) (by decide) : Diagram 5).numO
        ((mk 1 (swap 0 1 * (swap 2 3 * swap 3 4)) (by decide) : Diagram 5).comp 0) = 2 ∧
      (mk 1 (swap 0 1 * (swap 2 3 * swap 3 4)) (by decide) : Diagram 5).numO
        ((mk 1 (swap 0 1 * (swap 2 3 * swap 3 4)) (by decide) : Diagram 5).comp 2) = 3 := by
  decide

/-- A component carries as many `X`s as `O`s: in the diagram with the `O`s and the `X`s
exchanged, which draws the same link with all orientations reversed, the component through a
column has the same number of `O`s, the former `X`s. -/
theorem numO_exchange_decorations (G : Diagram n) (i : Fin n) :
    (mk G.X G.O fun j => (G.O_ne_X j).symm : Diagram n).numO
        ((mk G.X G.O fun j => (G.O_ne_X j).symm : Diagram n).comp i) = G.numO (G.comp i) := by
  have hnext : (mk G.X G.O fun j => (G.O_ne_X j).symm : Diagram n).next = G.next⁻¹ := by
    simp [next, mul_inv_rev]
  have key : ∀ j, (mk G.X G.O fun j => (G.O_ne_X j).symm : Diagram n).comp j =
      (mk G.X G.O fun j => (G.O_ne_X j).symm : Diagram n).comp i ↔ G.comp j = G.comp i := by
    intro j
    have h1 : (mk G.X G.O fun j => (G.O_ne_X j).symm : Diagram n).comp j =
        (mk G.X G.O fun j => (G.O_ne_X j).symm : Diagram n).comp i ↔ G.next⁻¹.SameCycle j i := by
      rw [← hnext]
      exact Quotient.eq (r := Equiv.Perm.SameCycle.setoid _)
    have h2 : G.comp j = G.comp i ↔ G.next.SameCycle j i :=
      Quotient.eq (r := Equiv.Perm.SameCycle.setoid G.next)
    rw [h1, h2, Equiv.Perm.sameCycle_inv]
  simp only [numO, columns, key]

end Diagram

end Grid
