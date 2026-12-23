/-
The value at a block of the family of a grid, as the family of a grid with one block fewer.
-/
import Canon.Lemmas.Dowlin.BlockGridDelete
import Canon.Lemmas.Dowlin.Family.Pieces
import Canon.Lemmas.Dowlin.Family.Signs
import Canon.Lemmas.Dowlin.GridConeMatrix

/-!
# The value of a grid at a block

At the point where the family of a grid with blocks is evaluated for one choice at a block, the
weights of the chosen diagonal are constants.  Putting them into the weights of the other cells
gives a grid with one block fewer (`Dowlin.BlockGrid.absorb`) with the same lines at the other
blocks, and the value of the family at the block is the family of this grid
(`Dowlin.BlockGrid.evalAt_push_family`).

## Main declarations

* `Dowlin.BlockGrid.absorb`, `Dowlin.BlockGrid.mid_absorb`, `Dowlin.BlockGrid.slope_absorb`.
* `Dowlin.BlockGrid.evalAt_push_family`.
-/

open Finset Function Grid MvPolynomial

namespace Dowlin

namespace BlockGrid

variable {A : Type} [CommRing A] [Invertible (2 : A)] {n k m : ℕ} (G : BlockGrid A n (k + 1))
  (j : Fin (k + 1)) (v : Bool)

/-- The grid in which the block `j` has the constant weights of the choice `v` at the value
`⅟2 * G.slope j (!v)` of its variable and is no longer a block. -/
def absorb : BlockGrid A n k where
  point i := G.point (j.succAbove i)
  weight := G.weight * cornerWeight (G.point j) (choiceValues v (G.mid j) (⅟2 * G.slope j (!v)))
  two_le := G.two_le
  rows_disjoint _ _ h := G.rows_disjoint _ _ (Fin.succAbove_right_injective.ne h)
  cols_disjoint _ _ h := G.cols_disjoint _ _ (Fin.succAbove_right_injective.ne h)
  weight_block i := by
    funext x
    simp only [offBlock]
    split_ifs with hx
    · obtain ⟨h, h'⟩ := mem_block_iff.1 hx
      rw [Pi.mul_apply, G.weight_eq_one _ h h',
        G.cornerWeight_other (j.succAbove i) (Fin.succAbove_ne j i).symm _ (Or.inl h), one_mul]
    · rfl

/-- The points of the remaining blocks. -/
theorem absorb_point (i : Fin k) : (G.absorb j v).point i = G.point (j.succAbove i) :=
  rfl

/-- In the lines of another block the weights are kept. -/
theorem absorb_weight_of_mem (i : Fin k) {x : Fin n × Fin n}
    (hx : x.1 ∈ pointCols (G.point (j.succAbove i)) ∨ x.2 ∈ pointRows (G.point (j.succAbove i))) :
    (G.absorb j v).weight x = G.weight x := by
  show (G.weight * _) x = _
  rw [Pi.mul_apply, G.cornerWeight_other _ (Fin.succAbove_ne j i).symm _ hx, mul_one]

/-- The lines of the remaining blocks are kept. -/
theorem lines_absorb (i : Fin k) :
    (G.absorb j v).upperRow i = G.upperRow (j.succAbove i) ∧
    (G.absorb j v).lowerRow i = G.lowerRow (j.succAbove i) ∧
    (G.absorb j v).leftCol i = G.leftCol (j.succAbove i) ∧
    (G.absorb j v).rightCol i = G.rightCol (j.succAbove i) :=
  ⟨prod_congr rfl fun _ _ => G.absorb_weight_of_mem j v i (.inr (by simp [absorb, pointRows])),
    prod_congr rfl fun _ _ => G.absorb_weight_of_mem j v i (.inr (by simp [absorb, pointRows])),
    prod_congr rfl fun _ _ => G.absorb_weight_of_mem j v i (.inl (by simp [absorb, pointCols])),
    prod_congr rfl fun _ _ => G.absorb_weight_of_mem j v i (.inl (by simp [absorb, pointCols]))⟩

/-- The middles of the remaining blocks are kept. -/
theorem mid_absorb (i : Fin k) : (G.absorb j v).mid i = G.mid (j.succAbove i) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := G.lines_absorb j v i
  rw [mid, mid, h₁, h₂, h₃, h₄]

/-- The slopes of the remaining blocks are kept. -/
theorem slope_absorb (i : Fin k) (b : Bool) :
    (G.absorb j v).slope i b = G.slope (j.succAbove i) b := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := G.lines_absorb j v i
  cases b <;> simp [slope, h₁, h₂, h₃, h₄]

variable {G}

/-- The grid with a block absorbed has no block on the first circles. -/
theorem isInterior_absorb (hG : G.IsInterior) : (G.absorb j v).IsInterior :=
  fun i => hG (j.succAbove i)

variable {e : Fin (k + 1) → Fin m} (he : Injective e)

include he in
/-- The weights of the value at a block are those of the grid with the block absorbed. -/
theorem substVar_comp_pushWeight_absorb (c : Fin m → Bool) :
    (substVar (e j) (C (⅟2 * G.slope j (!v)))).toRingHom ∘
        G.pushWeight e (update c (e j) v) =
      (G.absorb j v).pushWeight (e ∘ j.succAbove) c := by
  have hid : (substVar (e j) (C (⅟2 * G.slope j (!v)) : MvPolynomial (Fin m) A)).toRingHom.comp C =
      C := by
    ext a
    simp
  rw [pushWeight, map_weightAt, hid, pushWeight, weightAt, weightAt, Fin.prod_univ_succAbove _ j]
  funext x
  simp only [Pi.mul_apply, Finset.prod_apply, comp_apply, absorb_point, mid_absorb, update_self,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substVar_X_self,
    update_of_ne (he.ne (Fin.succAbove_ne j _)), substVar_X_of_ne (he.ne (Fin.succAbove_ne j _))]
  simp only [absorb, Pi.mul_apply, map_mul, map_cornerWeight]
  cases v <;> simp [choiceValues, mul_assoc]

/-- **The value of the family at a block** is the family of the grid with the block absorbed. -/
theorem evalAt_push_family (S : SignAssignment n) :
    ((G.family S).push e he).evalAt ⅟2 (e j) v =
      ((G.absorb j v).family S).push (e ∘ j.succAbove)
        (he.comp Fin.succAbove_right_injective) := by
  have hmat : ∀ c, (((G.family S).push e he).evalAt ⅟2 (e j) v).mat c =
      (((G.absorb j v).family S).push (e ∘ j.succAbove)
        (he.comp Fin.succAbove_right_injective)).mat c := by
    intro c
    show ((G.family S).push e he).evalMat ⅟2 (e j) c v = _
    rw [Family.evalMat, push_family_mat, push_family_mat, G.push_slope he S j,
      show ((substVar (e j) (C (⅟2 * G.slope j (!v)))) : _ → _) =
        (substVar (e j) (C (⅟2 * G.slope j (!v)))).toRingHom from rfl,
      weightedMatrix_map, substVar_comp_pushWeight_absorb j v he c]
  obtain ⟨hω, hs⟩ := Family.omega_slope_of_mat_eq hmat
  refine Family.eq_of_data (fun c x y => by rw [hmat]) hω hs fun i x => ?_
  by_cases hi : ∃ t, e t = i
  · obtain ⟨t, rfl⟩ := hi
    rcases eq_or_ne t j with rfl | ht
    · simp only [Family.evalAt, Family.push, if_pos]
      rw [extend_apply' (f := e ∘ t.succAbove) _ _ _
        fun ⟨u, hu⟩ => Fin.succAbove_ne t u (he hu)]
    · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq ht
      simp only [Family.evalAt, Family.push, if_neg (he.ne ht), he.extend_apply]
      rw [show e (j.succAbove u) = (e ∘ j.succAbove) u from rfl,
        (he.comp Fin.succAbove_right_injective).extend_apply]
      simp only [BlockGrid.family, absorb_point, mid_absorb]
  · have hij : i ≠ e j := fun h => hi ⟨j, h.symm⟩
    simp only [Family.evalAt, Family.push, if_neg hij]
    rw [extend_apply' _ _ _ hi,
      extend_apply' (f := e ∘ j.succAbove) _ _ _ fun ⟨u, hu⟩ => hi ⟨j.succAbove u, hu⟩]

end BlockGrid

end Dowlin
