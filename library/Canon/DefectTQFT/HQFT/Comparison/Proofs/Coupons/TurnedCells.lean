/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.RowTurn
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.SegsKernel

/-!
# A turned row in cells, and a level of coupons on turned rows

A row with all its gaps turned is the side after the left upper corner in front of the cells of its
slits, so a level of coupons carries turned rows to turned rows with the same ends, by the products
of the entries of the coupons.

## Main definitions

* `FieldTheoryResults.CouponRows.cellsOf`: the cells of some slots, and what is left over at their end.
* `FieldTheoryResults.CouponRows.turnedEnd`: the last triangle and the end of a turned row.
* `FieldTheoryResults.CouponRows.levelKernel`: the coefficients of a level of coupons.

## Main results

* `FieldTheoryResults.CouponRows.turnedRow_eq_cells`: a turned row in cells.
* `FieldTheoryResults.CouponRows.turnedRow_segsMap`: a level of coupons on turned rows.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum FieldTheoryResults.SurgeryHQFT
open DefectTQFT DefectTQFT.SurgeryHQFT

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponRows

section Labels

variable {J I₀ : Type*}

/-- What a turned gap has beside the left end after it: the sides from this end to the top and to
the bottom and the state of their triangle. -/
abbrev GapEnd (J I₀ : Type*) := J × J × I₀

/-- **The cells of some slots** after the triangle `f`, and the last such triangle. -/
def cellsOf : ∀ {a : ℕ}, GapEnd J I₀ → (Fin a → RowSlot J I₀) → List (Cell J I₀) × GapEnd J I₀
  | 0, f, _ => ([], f)
  | _ + 1, f, x =>
    let r := cellsOf ((x 0).nextUp, (x 0).nextLow, (x 0).state 3) (Fin.tail x)
    (⟨f.1, f.2.1, (x 0).upRight, (x 0).cut, (x 0).across,
      ![f.2.2, (x 0).state 0, (x 0).state 1, (x 0).state 2]⟩ :: r.1, r.2)

theorem length_cellsOf : ∀ {a : ℕ} (f : GapEnd J I₀) (x : Fin a → RowSlot J I₀),
    (cellsOf f x).1.length = a
  | 0, _, _ => rfl
  | _ + 1, _, _ => by simp [cellsOf, length_cellsOf]

theorem cellsOf_injective : ∀ {a : ℕ} (f f' : GapEnd J I₀) (x x' : Fin a → RowSlot J I₀),
    cellsOf f x = cellsOf f' x' → f = f' ∧ x = x'
  | 0, f, f', x, x', h => ⟨by simpa [cellsOf] using h, funext fun i => i.elim0⟩
  | a + 1, f, f', x, x', h => by
    simp only [cellsOf, Prod.mk.injEq, List.cons.injEq, Cell.mk.injEq] at h
    obtain ⟨⟨⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, h₇⟩, h₈⟩ := h
    obtain ⟨e, e'⟩ := cellsOf_injective _ _ _ _ (Prod.ext h₇ h₈)
    simp only [Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    have s₀ := congrFun h₆ 0
    have s₁ := congrFun h₆ 1
    have s₂ := congrFun h₆ 2
    have s₃ := congrFun h₆ 3
    simp only [Matrix.cons_val] at s₀ s₁ s₂ s₃
    refine ⟨Prod.ext h₁ (Prod.ext h₂ s₀), ?_⟩
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail x', e']
    congr 1
    have key : ∀ z z' : RowSlot J I₀, z.cut = z'.cut → z.upRight = z'.upRight →
        z.across = z'.across → z.nextUp = z'.nextUp → z.nextLow = z'.nextLow →
        (∀ i, z.state i = z'.state i) → z = z' := by
      rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ rfl rfl rfl rfl rfl h
      simp only [RowSlot.mk.injEq, true_and]
      exact funext h
    refine key _ _ h₄ h₃ h₅ e₁ e₂ fun i => ?_
    fin_cases i <;> assumption

theorem exists_cellsOf : ∀ (a : ℕ) (l : List (Cell J I₀)) (E : GapEnd J I₀), l.length = a →
    ∃ (f : GapEnd J I₀) (x : Fin a → RowSlot J I₀), cellsOf f x = (l, E)
  | 0, l, E, h => ⟨E, Fin.elim0, by rw [List.length_eq_zero_iff.1 h]; rfl⟩
  | a + 1, [], E, h => by simp at h
  | a + 1, y :: l, E, h => by
    obtain ⟨f, x, hx⟩ := exists_cellsOf a l E (Nat.succ.inj h)
    refine ⟨(y.upLeft, y.downLeft, y.state 0),
      Fin.cons ⟨y.cut, y.upRight, y.side, f.1, f.2.1,
        ![y.state 1, y.state 2, y.state 3, f.2.2]⟩ x, ?_⟩
    have hy : (![y.state 0, y.state 1, y.state 2, y.state 3] : Fin 4 → I₀) = y.state :=
      funext fun i => by fin_cases i <;> rfl
    simp only [cellsOf, Fin.cons_zero, Fin.tail_cons, Matrix.cons_val, hy]
    rw [hx]

/-- The cells of an index of a turned row and its last triangle. -/
def indexCells {a : ℕ} (q : RowIndex J I₀ a) : List (Cell J I₀) × GapEnd J I₀ :=
  cellsOf (q.1.2.1, q.1.2.2, q.2.1 1) q.2.2

variable {k : Type u} [CommSemiring k]

open scoped Classical in
/-- **The coefficient of a level of coupons between two turned rows**: the rows have the same
triangles at their two ends, and the cells are weighted by the entries of the coupons. -/
def levelKernel (K : J → List (Cell J I₀) → List (Cell J I₀) → k) {a b : ℕ}
    (q : RowIndex J I₀ a) (q' : RowIndex J I₀ b) : k :=
  if q'.1.1 = q.1.1 ∧ q'.2.1 0 = q.2.1 0 ∧ q'.2.1 2 = q.2.1 2 ∧ q'.2.1 3 = q.2.1 3 ∧
      (indexCells q').2 = (indexCells q).2 then
    K q.1.1.2 (indexCells q).1 (indexCells q').1
  else 0

end Labels

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} [DecidableEq J]
  (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] {G : Type w}
  [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hS : ∀ j, γ.component (deg j) (S j))

omit [DecidableEq J] [MonoidalLinear k C] [Preadditive C] [MonoidalPreadditive C]
  [RightRigidCategory C] in
/-- A composite in the middle of a slit and a turned gap. -/
theorem slotWith_turned_key {V U Dn P H W L U' D' M N Q Y : C} (p : V ⟶ U ⊗ Dn) (a : U ⟶ P ⊗ H)
    (b : P ⟶ W ⊗ L) (c : W ⟶ U' ⊗ D') (d : Dn ⟶ M ⊗ N) (ι : L ⊗ (H ⊗ M) ⊗ N ⟶ Q)
    (f : U' ⊗ D' ⟶ Y) :
    p ≫ ((node a (node b c (𝟙 L)) (𝟙 H) ⊗ₘ d) ⊗≫ 𝟙 ((U' ⊗ D') ⊗ L ⊗ (H ⊗ M) ⊗ N)) ≫ (f ⊗ₘ ι) =
      ((p ≫ (node a b (𝟙 H) ⊗ₘ d)) ⊗≫ 𝟙 (W ⊗ L ⊗ (H ⊗ M) ⊗ N) ≫ W ◁ ι) ≫ (c ≫ f) ▷ Q := by
  calc _ = p ≫ U ◁ d ≫
        (a ≫ (b ≫ c ▷ L) ▷ H) ▷ (M ⊗ N) ⊗≫ (U' ⊗ D') ◁ ι ≫ f ▷ Q := by
        simp only [node, tensorHom_id, tensorHom_def' _ d, tensorHom_def' f ι]
        monoidal
    _ = 𝟙 _ ⊗≫ (p ≫ U ◁ d ≫ (a ≫ b ▷ H) ▷ (M ⊗ N)) ⊗≫
          (c ▷ (L ⊗ (H ⊗ M) ⊗ N) ≫ (U' ⊗ D') ◁ ι) ≫ f ▷ Q := by monoidal
    _ = 𝟙 _ ⊗≫ (p ≫ U ◁ d ≫ (a ≫ b ▷ H) ▷ (M ⊗ N)) ⊗≫
          (W ◁ ι ≫ c ▷ Q) ≫ f ▷ Q := by rw [← whisker_exchange]
    _ = _ := by
        simp only [node, tensorHom_id, tensorHom_def' _ d]
        monoidal

omit [DecidableEq J] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **A part of a turned row in cells**, after the triangle of its first left end. -/
theorem vec012_slotsWith_turned : ∀ (ts : List (G × J × J)) (x : ℕ → RowSlot J I₀) {X : C}
    (e : ∀ u d, S u ⊗ S d ⟶ X) (v up down : J) (j : I₀),
    vec012 S S' D B B' up v down j ≫
        slotsWith S S' D B B' hR hS ts x (fun i => turnedGap S S' D B B' (x i).upRight (x i).across
          (x i).cut (x i).nextUp (x i).nextLow ((x i).state 2) ((x i).state 3)) e up down =
      cellsVector S S' D B B' hR hS ts v
        (cellsOf (up, down, j) fun i : Fin ts.length => x i).1
        fun b => vec012 S S' D B B' (cellsOf (up, down, j) fun i : Fin ts.length => x i).2.1 b
            (cellsOf (up, down, j) fun i : Fin ts.length => x i).2.2.1
            (cellsOf (up, down, j) fun i : Fin ts.length => x i).2.2.2 ≫
          e _ _
  | [], _, _, _, _, _, _, _ => rfl
  | t :: ts, x, X, e, v, up, down, j => by
    have ih := vec012_slotsWith_turned ts (fun i => x (i + 1)) e (x 0).across (x 0).nextUp
      (x 0).nextLow ((x 0).state 3)
    refine (slotWith_turned_key _ _ _ _ _ _ _).trans ?_
    exact congrArg (fun z => _ ≫ z ▷ _) ih

/-- The last triangle and the end of a turned row, from its last side. -/
def turnedEnd (r : RimLabels J) (i : I₀) (E : GapEnd J I₀) (b : J) :
    S b ⟶ (S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight :=
  vec012 S S' D B B' E.1 b E.2.1 E.2.2 ≫ rowEnd S S' D B B' r i E.1 E.2.1

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [DecidableEq G] in
/-- The end of a turned row vanishes at the sides of other degrees. -/
theorem turnedEnd_eq_zero (hL : Graded.IsLabelFamily k γ deg S) (r : RimLabels J) (i : I₀)
    (E : GapEnd J I₀) (b : J) (h : deg b ≠ deg r.topRight * deg r.rightSide * deg r.bottomRight) :
    turnedEnd S S' D B B' r i E b = 0 :=
  γ.eq_zero_of_ne h (hL.mem b) (γ.tensor_mem (γ.tensor_mem (hL.mem _) (hL.mem _)) (hL.mem _)) _

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **A turned row in cells.** -/
theorem turnedRow_eq_cells (r : RimLabels J) (ts : List (G × J × J)) (x₀ : RowSlot J I₀)
    (q : RowIndex J I₀ ts.length) :
    turnedRow S S' D B B' hR hS r ts (q.labels x₀) =
      vec102 S S' D B B' r.topLeft q.1.1.2 q.1.1.1 (q.2.1 0) ≫
        (cellsVector S S' D B B' hR hS ts q.1.1.2 (indexCells q).1
            (turnedEnd S S' D B B' r (q.2.1 3) (indexCells q).2) ⊗ₘ
          vec210 S S' D B B' r.leftSide q.1.1.1 r.bottomLeft (q.2.1 2)) := by
  have hx : (fun i : Fin ts.length => (q.labels x₀).slot i) = q.2.2 :=
    funext fun i => dif_pos i.isLt
  have h := vec012_slotsWith_turned S S' D B B' hR hS ts (q.labels x₀).slot
    (rowEnd S S' D B B' r (q.2.1 3)) q.1.1.2 q.1.2.1 q.1.2.2 (q.2.1 1)
  rw [hx] at h
  simp only [turnedRow, rowOf, rowWith, turnedGap, node, Category.assoc,
    tensorHom_comp_tensorHom, Category.id_comp]
  exact congrArg (fun z => _ ≫ (z ⊗ₘ _)) h

variable {ι : Type} (hi lo : ι → J) {M : ℕ} (inputs outputs : Fin M → List (G × ι))
  (shift : Fin M → G)
  (mc : ∀ c, slotsObj S S' R (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) (𝟙_ C) ⟶
    slotsObj S S' R (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) (𝟙_ C))
  [Fintype J] [Fintype I₀]

/-- **A level of coupons on turned rows**: they go to the turned rows with the same ends, with the
products of the entries of the coupons. -/
theorem turnedRow_segsMap [PivotalCategoryB C] (hL : Graded.IsLabelFamily k γ deg S)
    (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹) {P : Fin M → G → Prop}
    (W : Fin M → J → J → List (Cell J I₀) → List (Cell J I₀) → k)
    (hW : IsSegMatrix S S' D B B' hR hS hi lo inputs outputs shift mc P W)
    (segs : List (Fin M ⊕ (G × ι))) (r : RimLabels J)
    (hP : SegsAdmissible deg hi lo outputs shift P segs
      (deg r.topRight * deg r.rightSide * deg r.bottomRight)) (x₀ : RowSlot J I₀)
    (q : RowIndex J I₀ (dualRow hi lo (layerBottom outputs shift segs)).length) :
    turnedRow S S' D B B' hR hS r (dualRow hi lo (layerBottom outputs shift segs)) (q.labels x₀) ≫
        segsMap hi lo inputs outputs shift mc segs
          ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight) ▷ (S' r.bottomLeft ⊗ S' r.leftSide) =
      ∑ q' : RowIndex J I₀ (dualRow hi lo (layerTop inputs shift segs)).length,
        levelKernel (segsKernel inputs outputs W segs) q q' •
        turnedRow S S' D B B' hR hS r (dualRow hi lo (layerTop inputs shift segs))
          (q'.labels x₀) := by
  classical
  have hl : (indexCells q).1 ∈ cellLists J I₀ (layerBottom outputs shift segs).length :=
    mem_cellLists_of_length ((length_cellsOf _ _).trans (List.length_map _))
  have hlen : (layerTop inputs shift segs).length =
      (dualRow hi lo (layerTop inputs shift segs)).length := (List.length_map _).symm
  set ts' := dualRow hi lo (layerTop inputs shift segs)
  rw [turnedRow_eq_cells, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
    Category.comp_id, cellsVector_segsMap S S' D B B' hR hS hi lo inputs outputs shift mc hL hinv W
      hW _ (fun b hb => turnedEnd_eq_zero S S' D B B' hL r _ _ b hb) segs hP _ _ hl, hlen]
  simp only [MonoidalCategory.tensorHom_def, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
    Preadditive.sum_comp, Linear.smul_comp, Preadditive.comp_sum, Linear.comp_smul]
  -- the indices with the ends of `q`
  rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.filter fun q' : RowIndex J I₀ ts'.length =>
        q'.1.1 = q.1.1 ∧ q'.2.1 0 = q.2.1 0 ∧ q'.2.1 2 = q.2.1 2 ∧ q'.2.1 3 = q.2.1 3 ∧
          (indexCells q').2 = (indexCells q).2))
    fun q' _ hq' => by
      rw [levelKernel, if_neg (by simpa using hq')]
      exact zero_smul k _]
  refine (Finset.sum_bij (fun q' _ => (indexCells q').1) (fun q' _ =>
    mem_cellLists_of_length (length_cellsOf _ _)) (fun q' hq q'' hq' e => ?_) (fun l hl' => ?_)
    fun q' hq' => ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq hq'
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hq
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := hq'
    obtain ⟨ef, ex⟩ := cellsOf_injective _ _ _ _ (Prod.ext e (h₅.trans g₅.symm))
    simp only [Prod.mk.injEq] at ef
    refine Prod.ext (Prod.ext (h₁.trans g₁.symm) (Prod.ext ef.1 ef.2.1)) (Prod.ext ?_ ex)
    funext i
    fin_cases i
    exacts [h₂.trans g₂.symm, ef.2.2, h₃.trans g₃.symm, h₄.trans g₄.symm]
  · obtain ⟨f, x, hx⟩ := exists_cellsOf ts'.length l (indexCells q).2
      (length_of_mem_cellLists hl')
    refine ⟨((q.1.1, f.1, f.2.1), ![q.2.1 0, f.2.2, q.2.1 2, q.2.1 3], x), ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl, rfl, rfl,
        (congrArg Prod.snd hx :)⟩
    · exact congrArg Prod.fst hx
  · obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := (Finset.mem_filter.1 hq').2
    rw [levelKernel, if_pos ⟨g₁, g₂, g₃, g₄, g₅⟩, turnedRow_eq_cells, g₁, g₂, g₃, g₄, g₅,
      MonoidalCategory.tensorHom_def]

end FieldTheoryResults.CouponRows

end
