/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.PushInvariance

/-!
# A layer of a collar over the two sheets of a coupon

A collar of a coupon at one of its private vertices is given by a side before the first slot, the
cells at its other end on the two sheets, the states beside their sides, and the states at the two
ends of every slit.  A sum over products along the two sheets, one factor for every slot, is one
over the layers.

## Main definitions

* `FieldTheoryResults.CouponWeights.pathSum`: products along a sheet summed over the states between slots.
* `FieldTheoryResults.CouponWeights.leftSide`: the sides between the slots.
* `FieldTheoryResults.CouponWeights.Layer`, `FieldTheoryResults.CouponWeights.Layer.Joins`: the layers.

## Main results

* `FieldTheoryResults.CouponWeights.collarSum_eq_sum_layer`: the sum over the layers.
-/

open FieldTheoryResults.CouponRows

noncomputable section

namespace FieldTheoryResults.CouponWeights

variable {k J I₀ : Type*} [Field k]

/-- The sides between cells that begin at `v`. -/
def leftSide (v : J) {N : ℕ} (f : Fin N → Cell J I₀) : Fin (N + 1) → J :=
  Fin.cases v fun j => (f j).side

@[simp]
theorem leftSide_zero (v : J) {N : ℕ} (f : Fin N → Cell J I₀) : leftSide v f 0 = v :=
  rfl

@[simp]
theorem leftSide_succ (v : J) {N : ℕ} (f : Fin N → Cell J I₀) (j : Fin N) :
    leftSide v f j.succ = (f j).side :=
  rfl

/-- Without the first cell. -/
theorem leftSide_tail (v : J) {N : ℕ} (f : Fin (N + 1) → Cell J I₀) (i : Fin (N + 1)) :
    leftSide (f 0).side (fun j => f j.succ) i = leftSide v f i.succ := by
  cases i using Fin.cases <;> rfl

/-- The last side. -/
theorem endSide_ofFn : ∀ {N : ℕ} (v : J) (f : Fin N → Cell J I₀),
    endSide v (List.ofFn f) = leftSide v f (Fin.last N)
  | 0, _, _ => rfl
  | N + 1, v, f => by
    rw [List.ofFn_succ, endSide, endSide_ofFn, leftSide_tail v f (Fin.last N)]
    rfl

variable [Fintype J] [Fintype I₀]

/-- A sum over lists of cells is one over families of cells. -/
theorem sum_cellLists_ofFn {M : Type*} [AddCommMonoid M] : ∀ (N : ℕ) (F : List (Cell J I₀) → M),
    ∑ l ∈ cellLists J I₀ N, F l = ∑ f : Fin N → Cell J I₀, F (List.ofFn f)
  | 0, F => by simp [sum_cellLists_zero]
  | N + 1, F => by
    rw [sum_cellLists_succ, ← (Fin.consEquiv fun _ => Cell J I₀).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sum_cellLists_ofFn N fun l => F (y :: l)]
    exact Finset.sum_congr rfl fun f _ => by simp [Fin.consEquiv]

variable [DecidableEq I₀]

/-- The products of `w` along `N` slots from the state `a` to the state `a'`, summed over the
states between. -/
def pathSum {N : ℕ} (w : Fin N → I₀ → I₀ → k) (a a' : I₀) : k :=
  ∑ m : Fin (N + 1) → I₀,
    if m 0 = a ∧ m (Fin.last N) = a' then ∏ j : Fin N, w j (m j.castSucc) (m j.succ) else 0

omit [Fintype J] in
theorem pathSum_zero (w : Fin 0 → I₀ → I₀ → k) (a a' : I₀) :
    pathSum w a a' = if a' = a then 1 else 0 := by
  rw [pathSum, ← (Equiv.funUnique (Fin 1) I₀).symm.sum_comp]
  simp [Equiv.funUnique, eq_comm (a := a) (b := a'), ite_and]

omit [Fintype J] in
theorem pathSum_succ {N : ℕ} (w : Fin (N + 1) → I₀ → I₀ → k) (a a' : I₀) :
    pathSum w a a' = ∑ b, w 0 a b * pathSum (fun j => w j.succ) b a' := by
  simp only [pathSum, Finset.mul_sum]
  rw [Finset.sum_comm, ← (Fin.consEquiv fun _ => I₀).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single (m 0) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  by_cases h : m (Fin.last N) = a' <;>
    simp [h, Fin.prod_univ_succ, ← Fin.succ_last]

variable (J I₀) in
/-- **A layer**: the first side, the cells on the two sheets, the states beside their sides and
those at the two ends of every slit, `true` the right one. -/
structure Layer (N : ℕ) where
  /-- The side before the first slot. -/
  first : J
  /-- The cells. -/
  cells : Bool → Fin N → Cell J I₀
  /-- The states beside the sides from the bottom to the top. -/
  beside : Bool → Fin (N + 1) → I₀
  /-- The states at the ends of the slits. -/
  corner : Bool → Fin N → Bool → I₀

/-- A layer is what it holds on either sheet. -/
def layerEquiv (N : ℕ) : J × (Fin N → Cell J I₀) × (Fin N → Cell J I₀) × (Fin (N + 1) → I₀) ×
    (Fin (N + 1) → I₀) × (Fin N → Bool → I₀) × (Fin N → Bool → I₀) ≃ Layer J I₀ N where
  toFun y := ⟨y.1, fun e => bif e then y.2.2.1 else y.2.1,
    fun e => bif e then y.2.2.2.2.1 else y.2.2.2.1,
    fun e => bif e then y.2.2.2.2.2.2 else y.2.2.2.2.2.1⟩
  invFun D := (D.first, D.cells false, D.cells true, D.beside false, D.beside true, D.corner false,
    D.corner true)
  left_inv _ := rfl
  right_inv D := by
    cases D
    simp only [Layer.mk.injEq, true_and]
    exact ⟨funext fun e => by cases e <;> rfl, funext fun e => by cases e <;> rfl,
      funext fun e => by cases e <;> rfl⟩

instance {N : ℕ} : Fintype (Layer J I₀ N) :=
  Fintype.ofEquiv _ (layerEquiv N)

namespace Layer

variable {N : ℕ} (D : Layer J I₀ N)

/-- The sides between the slots. -/
abbrev sides (e : Bool) : Fin (N + 1) → J := leftSide D.first (D.cells e)

/-- The cells of a sheet as a list. -/
abbrev list (e : Bool) : List (Cell J I₀) := List.ofFn (D.cells e)

/-- The two sheets have one side and one state at either end. -/
def Joins : Prop :=
  D.beside true 0 = D.beside false 0 ∧
    D.beside true (Fin.last N) = D.beside false (Fin.last N) ∧
      D.sides true (Fin.last N) = D.sides false (Fin.last N)

instance [DecidableEq J] : Decidable D.Joins :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end Layer

/-- The sums of the products along a sheet of factors summed over the states at the slits. -/
theorem pathSum_sum {N : ℕ} (w : Fin N → I₀ → I₀ → (Bool → I₀) → k) (a a' : I₀) :
    pathSum (fun j b b' => ∑ c, w j b b' c) a a' =
      ∑ m : Fin (N + 1) → I₀, ∑ c : Fin N → Bool → I₀,
        if m 0 = a ∧ m (Fin.last N) = a' then
          ∏ j : Fin N, w j (m j.castSucc) (m j.succ) (c j) else 0 := by
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · exact Fintype.prod_sum fun j c => w j (m j.castSucc) (m j.succ) c
  · simp

/-- **A sum along the two sheets over the layers.** -/
theorem collarSum_eq_sum_layer [DecidableEq J] {N : ℕ} (A : Finset J) (st : J → Finset I₀)
    (C : J → k) (W : J → J → List (Cell J I₀) → List (Cell J I₀) → k)
    (w : Bool → J → (Fin N → Cell J I₀) → Fin N → I₀ → I₀ → (Bool → I₀) → k)
    (P Q : J → I₀ → List (Cell J I₀) → I₀ → k)
    (hP : ∀ i a f a', P i a (List.ofFn f) a' =
      pathSum (fun j b b' => ∑ c, w false i f j b b' c) a a')
    (hQ : ∀ i a g a', Q i a (List.ofFn g) a' =
      pathSum (fun j b b' => ∑ c, w true i g j b b' c) a a') :
    ∑ i ∈ A, C i * ∑ a ∈ st i, ∑ l' ∈ cellLists J I₀ N, ∑ a', ∑ l'' ∈ cellLists J I₀ N, ∑ a'',
        P i a l' a' * keepEnd W i l' a' l'' a'' * Q i a l'' a'' =
      ∑ D : Layer J I₀ N,
        if D.first ∈ A ∧ D.beside false 0 ∈ st D.first ∧ D.Joins then
          C D.first * (∏ e, ∏ j : Fin N, w e D.first (D.cells e) j (D.beside e j.castSucc)
              (D.beside e j.succ) (D.corner e j)) *
            W D.first (D.sides false (Fin.last N)) (D.list false) (D.list true)
        else 0 := by
  classical
  let T : J → (Fin N → Cell J I₀) → (Fin N → Cell J I₀) → (Fin (N + 1) → I₀) →
      (Fin (N + 1) → I₀) → (Fin N → Bool → I₀) → (Fin N → Bool → I₀) → k := fun i f g m n c c' =>
    if n 0 = m 0 ∧ n (Fin.last N) = m (Fin.last N) ∧
        leftSide i g (Fin.last N) = leftSide i f (Fin.last N) ∧ m 0 ∈ st i then
      C i * ((∏ j : Fin N, w true i g j (n j.castSucc) (n j.succ) (c' j)) *
          ∏ j : Fin N, w false i f j (m j.castSucc) (m j.succ) (c j)) *
        W i (leftSide i f (Fin.last N)) (List.ofFn f) (List.ofFn g)
    else 0
  trans ∑ i ∈ A, ∑ f, ∑ g, ∑ m, ∑ n, ∑ c, ∑ c', T i f g m n c c'
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sum_cellLists_ofFn]
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum, hP, hQ, keepEnd, endSide_ofFn, pathSum_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm_cycle (s := st i)]
    refine Finset.sum_congr rfl fun g _ => ?_
    let F : I₀ → I₀ → I₀ → (Fin (N + 1) → I₀) → (Fin (N + 1) → I₀) → (Fin N → Bool → I₀) →
        (Fin N → Bool → I₀) → k := fun a a' a'' m n c c' =>
      C i * (((if m 0 = a ∧ m (Fin.last N) = a' then
          ∏ j : Fin N, w false i f j (m j.castSucc) (m j.succ) (c j) else 0) *
        (if a'' = a' ∧ leftSide i g (Fin.last N) = leftSide i f (Fin.last N) then
          W i (leftSide i f (Fin.last N)) (List.ofFn f) (List.ofFn g) else 0)) *
        (if n 0 = a ∧ n (Fin.last N) = a'' then
          ∏ j : Fin N, w true i g j (n j.castSucc) (n j.succ) (c' j) else 0))
    change ∑ a ∈ st i, ∑ a', ∑ a'', ∑ n, ∑ c', ∑ m, ∑ c, F a a' a'' m n c c' = _
    calc ∑ a ∈ st i, ∑ a', ∑ a'', ∑ n, ∑ c', ∑ m, ∑ c, F a a' a'' m n c c'
        = ∑ m, ∑ c, ∑ n, ∑ c', ∑ a ∈ st i, ∑ a', ∑ a'', F a a' a'' m n c c' := by
          simp only [← Finset.sum_product']
          exact Finset.sum_nbij' (fun y => (y.2.2.2.2.2.1, y.2.2.2.2.2.2, y.2.2.2.1, y.2.2.2.2.1,
              y.1, y.2.1, y.2.2.1))
            (fun y => (y.2.2.2.2.1, y.2.2.2.2.2.1, y.2.2.2.2.2.2, y.2.2.1, y.2.2.2.1, y.1, y.2.1))
            (fun y hy => by simp_all) (fun y hy => by simp_all) (fun _ _ => rfl) (fun _ _ => rfl)
            fun _ _ => rfl
      _ = ∑ m, ∑ n, ∑ c, ∑ c', T i f g m n c c' := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          simp only [F]
          refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun c' _ => ?_
          by_cases hm : m 0 ∈ st i
          swap
          · rw [show T i f g m n c c' = 0 from if_neg fun h => hm h.2.2.2]
            refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun a' _ =>
              Finset.sum_eq_zero fun a'' _ => ?_
            rw [if_neg (show ¬(m 0 = a ∧ m (Fin.last N) = a') from fun h => hm (h.1 ▸ ha))]
            simp
          rw [Finset.sum_eq_single (m 0) (fun a _ ha => by simp [Ne.symm ha]) (absurd hm),
            Finset.sum_eq_single (m (Fin.last N)) (fun a _ ha => by simp [Ne.symm ha]) (by simp),
            Finset.sum_eq_single (m (Fin.last N)) (fun a _ ha => by simp [ha]) (by simp)]
          by_cases h₁ : n 0 = m 0 <;> by_cases h₂ : n (Fin.last N) = m (Fin.last N) <;>
            by_cases h₃ : leftSide i g (Fin.last N) = leftSide i f (Fin.last N) <;>
            simp [T, hm, h₁, h₂, h₃]; ring
  trans ∑ i, ∑ f, ∑ g, ∑ m, ∑ n, ∑ c, ∑ c', if i ∈ A then T i f g m n c c' else 0
  · rw [← Finset.sum_subset (Finset.subset_univ A)
      (f := fun i => ∑ f, ∑ g, ∑ m, ∑ n, ∑ c, ∑ c', if i ∈ A then T i f g m n c c' else 0)
      fun i _ hi => by simp [hi]]
    exact Finset.sum_congr rfl fun i hi => by simp [hi]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (layerEquiv N) _ _ fun y => ?_
  simp only [T, Layer.Joins, Layer.sides, Layer.list, layerEquiv, Fintype.prod_bool,
    Equiv.coe_fn_mk, cond_true, cond_false]
  split_ifs <;> simp_all

end FieldTheoryResults.CouponWeights

end
