/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CollarSums
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CollarPairing

/-!
# Both collars over two sides and two layers

The collar at the bottom after the collar at the top of a matrix, each cut down to cells with
states, is one sum over the two sides to the private vertices and the two layers.

## Main definitions

* `FieldTheoryResults.CouponWeights.entryDims`: the dimensions that a matrix on cells carries.
* `FieldTheoryResults.CouponWeights.collarTerm`: a term of the two collars.

## Main results

* `FieldTheoryResults.CouponWeights.sum_collars_eq_sum_collarTerm`: the sum.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat TensorNetwork
  TensorCat.Grading.GCentre StateSum FieldTheoryResults.CouponRows

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponWeights

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) {G : Type w} [Group G] [DecidableEq G]
  {J : Type*} [Fintype J] [DecidableEq J] (S : J → C) {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]

/-- **The dimensions that a matrix on cells carries**: of the sides in the cells and of their cuts
once more, over that of the first side. -/
def entryDims (v : J) (y : List (Cell J I₀)) : k :=
  cellsDims tr S v y * (tr (S v) (𝟙 (S v)))⁻¹ * (y.map fun c => tr (S c.cut) (𝟙 (S c.cut))).prod

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [Fintype J] [DecidableEq J] [Fintype I₀] [DecidableEq I₀] [MonoidalCategory C] in
/-- The dimensions in cells. -/
theorem cellsDims_ofFn : ∀ {N : ℕ} (v : J) (f : Fin N → Cell J I₀),
    cellsDims tr S v (List.ofFn f) = ∏ j : Fin N, tr (S (leftSide v f j.castSucc)) (𝟙 _) *
      tr (S (f j).upLeft) (𝟙 _) * tr (S (f j).upRight) (𝟙 _) * tr (S (f j).downLeft) (𝟙 _)
  | 0, _, _ => by simp [cellsDims]
  | N + 1, v, f => by
    rw [List.ofFn_succ, cellsDims, cellsDims_ofFn, Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, leftSide_zero, Fin.castSucc_succ]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => by rw [leftSide_tail])

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [Fintype J] [DecidableEq J] [Fintype I₀] [DecidableEq I₀] in
/-- The dimensions that a matrix on cells carries, slot by slot. -/
theorem entryDims_ofFn {N : ℕ} (v : J) (f : Fin N → Cell J I₀) :
    entryDims tr S v (List.ofFn f) = (tr (S v) (𝟙 _))⁻¹ * ∏ j : Fin N,
      (tr (S (leftSide v f j.castSucc)) (𝟙 _) * tr (S (f j).upLeft) (𝟙 _) *
        tr (S (f j).upRight) (𝟙 _) * tr (S (f j).downLeft) (𝟙 _) * tr (S (f j).cut) (𝟙 _)) := by
  rw [entryDims, cellsDims_ofFn, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply, Finset.prod_mul_distrib]
  ring

omit [Group G] [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype I₀] [DecidableEq I₀] in
/-- Cells with states, slot by slot. -/
theorem isStateCells_ofFn (deg : J → G) (st : J → J → J → Finset I₀) (t' : J) :
    ∀ {N : ℕ} (t : Fin N → G × J × J) (v : J) (f : Fin N → Cell J I₀),
      IsStateCells deg st t' (List.ofFn t) v (List.ofFn f) ↔
        (∀ j : Fin N, IsStateCell deg st (t j) (leftSide v f j.castSucc) (f j)) ∧
          leftSide v f (Fin.last N) = t'
  | 0, _, v, _ => by simp [IsStateCells]
  | N + 1, t, v, f => by
    rw [List.ofFn_succ, List.ofFn_succ, IsStateCells, isStateCells_ofFn, Fin.forall_fin_succ,
      and_assoc]
    refine and_congr Iff.rfl (and_congr (forall_congr' fun j => ?_) ?_)
    · rw [Fin.castSucc_succ, leftSide_tail]
    · rw [leftSide_tail, Fin.succ_last]

variable {tr S} (deg : J → G) (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c))
  (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (st : J → J → J → Finset I₀) {N : ℕ}

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [MonoidalCategory C] [Group G] [DecidableEq G] [DecidableEq J] [DecidableEq I₀] in
/-- The cells of a layer have states, sheet by sheet. -/
theorem list_mem_stateLists_iff {L : Layer J I₀ N} (hL : L.Joins) (t : Fin N → G × J × J)
    (e : Bool) :
    L.list e ∈ stateLists deg st (List.ofFn t) L.first (L.sides false (Fin.last N)) ↔
      ∀ j : Fin N, IsStateCell deg st (t j) (L.sides e j.castSucc) (L.cells e j) := by
  rw [mem_stateLists, isStateCells_ofFn, and_iff_left]
  cases e
  exacts [rfl, hL.2.2]

variable (g h : G) (v t' : J) (t : Bool → Fin N → G × J × J) (x : Bool → Fin N → Cell J I₀)

/-- The rows at the new bottom. -/
def movedRow (e : Bool) (j : Fin N) : G × J × J :=
  ((t e j).1 * g, (t e j).2)

/-- A side to the private bottom and a layer of cells with states there. -/
def IsBottomState (zb : J) (L : Layer J I₀ N) : Prop :=
  deg zb = g ∧ deg L.first = deg v * deg zb ∧ L.beside false 0 ∈ st v L.first zb ∧ L.Joins ∧
    deg (L.sides false (Fin.last N)) = deg t' * g ∧
    ∀ e j, IsStateCell deg st (movedRow g t e j) (L.sides e j.castSucc) (L.cells e j)

/-- A side to the private top and a layer of cells with states above the layer `L`. -/
def IsTopState (zt : J) (L M : Layer J I₀ N) : Prop :=
  deg zt = h ∧ deg M.first = deg zt * deg L.first ∧ M.beside false 0 ∈ st zt M.first L.first ∧
    M.Joins ∧ deg (M.sides false (Fin.last N)) = h * (deg t' * g) ∧
    ∀ e j, IsStateCell deg st (movedRow g t e j) (M.sides e j.castSucc) (M.cells e j)

open scoped Classical in
/-- **A term of the two collars** at the sides `zb`, `zt` and the layers `L`, `M`. -/
def collarTerm (W : J → J → List (Cell J I₀) → List (Cell J I₀) → k) (zb zt : J)
    (L M : Layer J I₀ N) : k :=
  if IsBottomState deg st g v t' t zb L ∧ IsTopState deg st g h t' t zt L M then
    tr (S zb) (𝟙 (S zb)) * (tr (S L.first) (𝟙 (S L.first)) * (tr (S v) (𝟙 (S v)))⁻¹ *
        ∏ e, ∏ j : Fin N, bottomFactor S deg B B' hB e zb (L.sides e j.castSucc)
          (leftSide v (x e) j.castSucc) (t e j).2.2 (L.beside e j.castSucc) (x e j) (L.cells e j)
          (L.beside e j.succ) (L.corner e j)) *
      (tr (S zt) (𝟙 (S zt)) * (tr (S M.first) (𝟙 (S M.first)) *
        (tr (S L.first) (𝟙 (S L.first)))⁻¹ *
        (∏ e, ∏ j : Fin N, topFactor S deg B B' hB e zt (M.sides e j.castSucc)
          (L.sides e j.castSucc) (t e j).2.1 (M.beside e j.castSucc) (L.cells e j) (M.cells e j)
          (M.beside e j.succ) (M.corner e j)) *
        W M.first (M.sides false (Fin.last N)) (M.list false) (M.list true)))
  else 0

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- **Both collars over two sides and two layers.** -/
theorem sum_collars_eq_sum_collarTerm (hx : leftSide v (x true) (Fin.last N) = t')
    (W : J → J → List (Cell J I₀) → List (Cell J I₀) → k) :
    ∑ zb ∈ Finset.univ.filter (fun zb => deg zb = g), tr (S zb) (𝟙 (S zb)) *
        bottomCollar S deg B B' hB zb v t' (List.ofFn (t false)) (List.ofFn (t true)) st
          (keepEnd (stateMatrix st deg (deg t' * g) (List.ofFn (movedRow g t false))
            (List.ofFn (movedRow g t true)) fun i u l y =>
              ∑ zt ∈ Finset.univ.filter (fun zt => deg zt = h), tr (S zt) (𝟙 (S zt)) *
                topCollar S deg B B' hB zt i u (List.ofFn (movedRow g t false))
                  (List.ofFn (movedRow g t true)) st
                  (keepEnd (stateMatrix st deg (h * (deg t' * g))
                    (List.ofFn (movedRow g t false)) (List.ofFn (movedRow g t true)) W)) l y))
          (List.ofFn (x false)) (List.ofFn (x true)) =
      ∑ zb, ∑ zt, ∑ L : Layer J I₀ N, ∑ M : Layer J I₀ N,
        collarTerm deg B B' hB st g h v t' t x W zb zt L M := by
  classical
  have off : ∀ zb zt L M, ¬(deg zb = g ∧ deg zt = h) →
      collarTerm deg B B' hB st g h v t' t x W zb zt L M = 0 := fun zb zt L M hn =>
    if_neg fun hq => hn ⟨hq.1.1, hq.2.1⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun zb => deg zb = g))
    fun zb _ hz => Finset.sum_eq_zero fun zt _ => Finset.sum_eq_zero fun L _ =>
      Finset.sum_eq_zero fun M _ => off _ _ _ _ fun h' => hz (by simp [h'.1])]
  refine Finset.sum_congr rfl fun zb hzb => ?_
  obtain hzb : deg zb = g := (Finset.mem_filter.1 hzb).2
  rw [bottomCollar_eq_sum_layer S deg B B' hB st zb v t' t x hx, Finset.mul_sum]
  refine Eq.symm (Eq.trans Finset.sum_comm (Finset.sum_congr rfl fun L _ => ?_))
  by_cases hc : IsBottomState deg st g v t' t zb L
  swap
  · refine (Finset.sum_eq_zero fun zt _ => Finset.sum_eq_zero fun M _ =>
      if_neg fun hq => hc hq.1).trans (Eq.symm ?_)
    split_ifs with h₀
    swap
    · rw [mul_zero]
    rw [stateMatrix, if_neg fun h₁ => hc ⟨hzb, h₀.1, h₀.2.1, h₀.2.2, h₁.1, fun e => ?_⟩]
    · simp
    · cases e
      exacts [(list_mem_stateLists_iff deg st h₀.2.2 _ false).1 h₁.2.1,
        (list_mem_stateLists_iff deg st h₀.2.2 _ true).1 h₁.2.2]
  obtain ⟨-, hf, ha, hj, hu, hcells⟩ := hc
  rw [if_pos ⟨hf, ha, hj⟩, stateMatrix, if_pos ⟨hu,
    (list_mem_stateLists_iff deg st hj _ false).2 (hcells false),
    (list_mem_stateLists_iff deg st hj _ true).2 (hcells true)⟩]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun zt => deg zt = h))
    fun zt _ hz => Finset.sum_eq_zero fun M _ => off _ _ _ _ fun h' => hz (by simp [h'.2]),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun zt hzt => ?_
  obtain hzt : deg zt = h := (Finset.mem_filter.1 hzt).2
  rw [topCollar_eq_sum_layer S deg B B' hB st zt L.first (L.sides false (Fin.last N))
    (movedRow g t) L.cells hj.2.2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [collarTerm, stateMatrix]
  by_cases h₀ : deg M.first = deg zt * deg L.first ∧
      M.beside false 0 ∈ st zt M.first L.first ∧ M.Joins
  swap
  · rw [if_neg h₀, if_neg fun hq => h₀ ⟨hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩]
    simp
  by_cases h₁ : deg (M.sides false (Fin.last N)) = h * (deg t' * g) ∧
      ∀ e j, IsStateCell deg st (movedRow g t e j) (M.sides e j.castSucc) (M.cells e j)
  · rw [if_pos h₀, if_pos ⟨⟨hzb, hf, ha, hj, hu, hcells⟩, hzt, h₀.1, h₀.2.1, h₀.2.2, h₁.1, h₁.2⟩,
      if_pos ⟨h₁.1, (list_mem_stateLists_iff deg st h₀.2.2 _ false).2 (h₁.2 false),
        (list_mem_stateLists_iff deg st h₀.2.2 _ true).2 (h₁.2 true)⟩]
    simp only [movedRow]
    ring
  · rw [if_pos h₀, if_neg fun hq => h₁ ⟨hq.2.2.2.2.2.1, hq.2.2.2.2.2.2⟩,
      if_neg fun h₂ => h₁ ⟨h₂.1, fun e => ?_⟩]
    · simp
    · cases e
      exacts [(list_mem_stateLists_iff deg st h₀.2.2 _ false).1 h₂.2.1,
        (list_mem_stateLists_iff deg st h₀.2.2 _ true).1 h₂.2.2]

end FieldTheoryResults.CouponWeights

end
