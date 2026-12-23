/-
The weights of a grid with blocks seen from one of its blocks.
-/
import Canon.Lemmas.Dowlin.BlockGrid
import Canon.Lemmas.Dowlin.BlockOps

/-!
# The weights seen from one block

Outside a block the weights of a grid with blocks do not depend on the choice and the value at
this block, and along its four lines they are those of the other cells, so the constants of the
block algebra are `Dowlin.BlockGrid.upperRow`, `lowerRow`, `leftCol`, `rightCol`.

## Main declarations

* `Dowlin.BlockGrid.offBlock_weightAt_congr`, `Dowlin.BlockGrid.rowProd_weightAt`,
  `Dowlin.BlockGrid.colProd_weightAt`.
* `Dowlin.BlockGrid.weightAt_point`: the four values at a block.
-/

open Finset Function Grid

namespace Dowlin

variable {A B : Type*} [CommRing A] [CommRing B] {n k : ℕ}

/-- `cornerWeight` is one off its four cells. -/
theorem cornerWeight_eq_one {z : Fin n × Fin n} (v : B × B × B × B) {x : Fin n × Fin n}
    (h : x.1 ∉ pointCols z ∨ x.2 ∉ pointRows z) : cornerWeight z v x = 1 := by
  simp only [cornerWeight]
  split_ifs <;> simp_all [pointCols, pointRows]

namespace BlockGrid

variable (G : BlockGrid A n k) (φ : A →+* B) (μ : Fin k → A) {c c' : Fin k → Bool}
  {v v' : Fin k → B} (j : Fin k)

/-- The four cells of a block. -/
theorem mem_block_iff {z x : Fin n × Fin n} :
    x ∈ ({z, (predCircle z.1, predCircle z.2), (predCircle z.1, z.2), (z.1, predCircle z.2)} :
      Finset (Fin n × Fin n)) ↔ x.1 ∈ pointCols z ∧ x.2 ∈ pointRows z := by
  simp only [pointCols, pointRows, mem_insert, mem_singleton, Prod.ext_iff]
  tauto

/-- The cells of a block have weight one. -/
theorem weight_eq_one {x : Fin n × Fin n} (h : x.1 ∈ pointCols (G.point j))
    (h' : x.2 ∈ pointRows (G.point j)) : G.weight x = 1 := by
  have := congrFun (G.weight_block j) x
  rw [offBlock, if_pos (mem_block_iff.2 ⟨h, h'⟩)] at this
  exact this.symm

/-- Another block is one in the lines of a block. -/
theorem cornerWeight_other {t : Fin k} (ht : t ≠ j) (w : B × B × B × B) {x : Fin n × Fin n}
    (hx : x.1 ∈ pointCols (G.point j) ∨ x.2 ∈ pointRows (G.point j)) :
    cornerWeight (G.point t) w x = 1 :=
  cornerWeight_eq_one w (hx.imp (fun h => disjoint_right.1 (G.cols_disjoint t j ht) h)
    fun h => disjoint_right.1 (G.rows_disjoint t j ht) h)

/-- In the lines of a block the weights are those of the block. -/
theorem weightAt_of_mem {x : Fin n × Fin n}
    (hx : x.1 ∈ pointCols (G.point j) ∨ x.2 ∈ pointRows (G.point j)) :
    G.weightAt φ μ c v x =
      φ (G.weight x) * cornerWeight (G.point j) (choiceValues (c j) (φ (μ j)) (v j)) x := by
  rw [weightAt, Pi.mul_apply, Finset.prod_apply, comp_apply,
    Fintype.prod_eq_single j fun t ht => G.cornerWeight_other j ht _ hx]

/-- In the lines of a block and outside it the weights are the given ones. -/
theorem offBlock_weightAt_of_mem {x : Fin n × Fin n}
    (hx : x.1 ∈ pointCols (G.point j) ∨ x.2 ∈ pointRows (G.point j)) :
    offBlock (G.weightAt φ μ c v) (G.point j) x = φ (G.weight x) := by
  by_cases hb : x.1 ∈ pointCols (G.point j) ∧ x.2 ∈ pointRows (G.point j)
  · rw [offBlock, if_pos (mem_block_iff.2 hb), G.weight_eq_one j hb.1 hb.2, map_one]
  · rw [offBlock, if_neg (mt mem_block_iff.1 hb), G.weightAt_of_mem φ μ j hx,
      cornerWeight_eq_one _ (not_and_or.1 hb), mul_one]

/-- Outside a block the weights do not depend on its choice and value. -/
theorem offBlock_weightAt_congr (hc : ∀ t, t ≠ j → c t = c' t) (hv : ∀ t, t ≠ j → v t = v' t) :
    offBlock (G.weightAt φ μ c v) (G.point j) = offBlock (G.weightAt φ μ c' v') (G.point j) := by
  funext x
  simp only [offBlock]
  split_ifs with hb
  · rfl
  · simp only [weightAt, Pi.mul_apply, Finset.prod_apply, comp_apply]
    refine congrArg _ (prod_congr rfl fun t _ => ?_)
    rcases eq_or_ne t j with rfl | ht
    · rw [cornerWeight_eq_one _ (not_and_or.1 (mt mem_block_iff.2 hb)),
        cornerWeight_eq_one _ (not_and_or.1 (mt mem_block_iff.2 hb))]
    · rw [hc t ht, hv t ht]

/-- The rows of a block outside it. -/
theorem rowProd_weightAt {i : Fin n} (hi : i ∈ pointRows (G.point j)) :
    rowProd (G.point j) (G.weightAt φ μ c v) i = φ (∏ x, G.weight (x, i)) := by
  rw [rowProd, map_prod]
  exact prod_congr rfl fun x _ => G.offBlock_weightAt_of_mem φ μ j (Or.inr hi)

/-- The columns of a block outside it. -/
theorem colProd_weightAt {i : Fin n} (hi : i ∈ pointCols (G.point j)) :
    colProd (G.point j) (G.weightAt φ μ c v) i = φ (∏ y, G.weight (i, y)) := by
  rw [colProd, map_prod]
  exact prod_congr rfl fun y _ => G.offBlock_weightAt_of_mem φ μ j (Or.inl hi)

/-- The four values at a block. -/
theorem weightAt_point :
    let z := G.point j
    let w := G.weightAt φ μ c v
    (w z, w (predCircle z.1, predCircle z.2), w (predCircle z.1, z.2), w (z.1, predCircle z.2)) =
      choiceValues (c j) (φ (μ j)) (v j) := by
  have h₁ := predCircle_ne G.two_le (G.point j).1
  have h₂ := predCircle_ne G.two_le (G.point j).2
  intro z w
  have hw : ∀ x : Fin n × Fin n, x.1 ∈ pointCols z → x.2 ∈ pointRows z →
      w x = cornerWeight z (choiceValues (c j) (φ (μ j)) (v j)) x := fun x h h' => by
    simp only [w, G.weightAt_of_mem φ μ j (Or.inl h), G.weight_eq_one j h h', map_one, one_mul, z]
  rw [hw _ (by simp [pointCols]) (by simp [pointRows]),
    hw _ (by simp [pointCols]) (by simp [pointRows]),
    hw _ (by simp [pointCols]) (by simp [pointRows]),
    hw _ (by simp [pointCols]) (by simp [pointRows])]
  simp [cornerWeight, z, h₁, h₂, h₁.symm, h₂.symm, Prod.ext_iff]

end BlockGrid

end Dowlin
