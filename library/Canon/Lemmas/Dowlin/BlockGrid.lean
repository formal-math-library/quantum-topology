/-
Weighted grids with blocks and their families of matrix factorisations.
-/
import Canon.Lemmas.Dowlin.BlockOps
import Canon.Lemmas.Dowlin.Family.Basic
import Canon.Lemmas.Dowlin.WeightedMatrix

/-!
# Weighted grids with blocks

A `Dowlin.BlockGrid` is a weighted toroidal grid with `m` lattice points, the blocks, no two of
which have a row or a column of cells in common, all cells next to a block having weight one.  For
a choice at every block the two cells of one diagonal of the block get the weights
`mid + e`, `mid - e`, with `e` a variable and `mid` half the total of the weights of the other
cells in the four lines of the block.  These weighted grids form a family of matrix factorisations
(`Dowlin.BlockGrid.family`): the square is affine in every variable, and at the value zero the
diagonal matrix that is `mid` on the states through the block and one elsewhere intertwines the
two choices.

## Main declarations

* `Dowlin.BlockGrid`, `Dowlin.BlockGrid.weightAt`.
* `Dowlin.BlockGrid.family`, `Dowlin.BlockGrid.map_family_mat`: the values of the family are
  weighted grid complexes.
-/

open Finset Function Grid

namespace Dowlin

variable {A B : Type*} [CommRing A] [CommRing B] {n m : ℕ}

/-- The two rows of cells at the lattice point `z`. -/
def pointRows (z : Fin n × Fin n) : Finset (Fin n) := {z.2, predCircle z.2}

/-- The two columns of cells at the lattice point `z`. -/
def pointCols (z : Fin n × Fin n) : Finset (Fin n) := {z.1, predCircle z.1}

/-- The weights that are `v` at the cells of the lattice point `z`, in the order north-east,
south-west, north-west, south-east, and one elsewhere. -/
def cornerWeight (z : Fin n × Fin n) (v : A × A × A × A) (x : Fin n × Fin n) : A :=
  if x = z then v.1 else if x = (predCircle z.1, predCircle z.2) then v.2.1
  else if x = (predCircle z.1, z.2) then v.2.2.1
  else if x = (z.1, predCircle z.2) then v.2.2.2 else 1

/-- A change of rings acts on `cornerWeight` through the four values. -/
theorem map_cornerWeight (φ : A →+* B) (z : Fin n × Fin n) (v : A × A × A × A)
    (x : Fin n × Fin n) : φ (cornerWeight z v x) =
      cornerWeight z (φ v.1, φ v.2.1, φ v.2.2.1, φ v.2.2.2) x := by
  simp only [cornerWeight, apply_ite φ, map_one]

/-- `cornerWeight` is one away from the four cells. -/
theorem offBlock_cornerWeight (z : Fin n × Fin n) (v : A × A × A × A) :
    offBlock (cornerWeight z v) z = fun _ => 1 := by
  funext x
  simp only [offBlock, cornerWeight, mem_insert, mem_singleton]
  split_ifs <;> simp_all

/-- The weight of a 2-chain for `cornerWeight` is a monomial in the four values. -/
theorem cellWeight_cornerWeight (hn : 2 ≤ n) (z : Fin n × Fin n) (v : A × A × A × A)
    (C : Fin n × Fin n → ℤ) : cellWeight (cornerWeight z v) C =
      v.1 ^ (blockMult z C).1.toNat * v.2.1 ^ (blockMult z C).2.1.toNat *
        v.2.2.1 ^ (blockMult z C).2.2.1.toNat * v.2.2.2 ^ (blockMult z C).2.2.2.toNat := by
  obtain ⟨a, b⟩ := z
  have ha := predCircle_ne hn a
  have hb := predCircle_ne hn b
  rw [cellWeight_eq_blockMonomial_mul _ (a, b) hn, offBlock_cornerWeight]
  simp [blockMonomial, cornerWeight, cellWeight, ha, hb, ha.symm, hb.symm]

/-- The balance of a rectangle at a lattice point: passing through it at the start counts like
one more of the north-west and south-east cells. -/
theorem balance_at_point (z : Fin n × Fin n) (r : EmptyRectB n) :
    (if r.src z.1 = z.2 then 1 else 0) + (blockMult z r.rect.chain).2.2.1.toNat +
        (blockMult z r.rect.chain).2.2.2.toNat =
      (blockMult z r.rect.chain).1.toNat + (blockMult z r.rect.chain).2.1.toNat +
        (if r.tgt z.1 = z.2 then 1 else 0) := by
  have hmem := blockMult_chain_mem z r.rect
  have h1 := @blockMult_of_src_through n z r
  have h2 := @blockMult_of_tgt_through n z r
  have h3 := @src_through_of_blockMult n z r
  have h4 := @tgt_through_of_blockMult n z r
  have h5 := @through_iff_of_blockMult_eq_zero n z r
  generalize blockMult z r.rect.chain = v at *
  simp only [blockClasses, mem_insert, mem_singleton] at hmem h1 h2 h3 h4
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    by_cases hs : r.src z.1 = z.2 <;> by_cases ht : r.tgt z.1 = z.2 <;> simp_all

/-- A weighted grid with `m` blocks. -/
structure BlockGrid (A : Type*) [CommRing A] (n m : ℕ) where
  /-- The lattice point in the middle of a block. -/
  point : Fin m → Fin n × Fin n
  /-- The weights of the cells outside the blocks. -/
  weight : Fin n × Fin n → A
  /-- There are at least two circles. -/
  two_le : 2 ≤ n
  /-- Two blocks have no row in common. -/
  rows_disjoint : ∀ t t', t ≠ t' → Disjoint (pointRows (point t)) (pointRows (point t'))
  /-- Two blocks have no column in common. -/
  cols_disjoint : ∀ t t', t ≠ t' → Disjoint (pointCols (point t)) (pointCols (point t'))
  /-- The cells of the blocks have weight one. -/
  weight_block : ∀ t, offBlock weight (point t) = weight

namespace BlockGrid

variable (G : BlockGrid A n m)

/-- The weight of the other cells of the upper row of a block. -/
def upperRow (t : Fin m) : A := ∏ x, G.weight (x, (G.point t).2)

/-- The weight of the other cells of the lower row of a block. -/
def lowerRow (t : Fin m) : A := ∏ x, G.weight (x, predCircle (G.point t).2)

/-- The weight of the other cells of the left column of a block. -/
def leftCol (t : Fin m) : A := ∏ y, G.weight (predCircle (G.point t).1, y)

/-- The weight of the other cells of the right column of a block. -/
def rightCol (t : Fin m) : A := ∏ y, G.weight ((G.point t).1, y)

/-- The derivative of the potential in the variable of a block, for the two choices. -/
def slope (t : Fin m) : Bool → A
  | false => G.upperRow t - G.lowerRow t + G.leftCol t - G.rightCol t
  | true => G.upperRow t - G.lowerRow t - G.leftCol t + G.rightCol t

/-- The four values at a block: the two on the chosen diagonal and one on the other. -/
def choiceValues (b : Bool) (μ e : B) : B × B × B × B :=
  bif b then (1, 1, μ + e, μ - e) else (μ + e, μ - e, 1, 1)

/-- The weights for the choices `c` and the values `e`, from the middles `μ`, in an algebra. -/
def weightAt (φ : A →+* B) (μ : Fin m → A) (c : Fin m → Bool) (e : Fin m → B) :
    Fin n × Fin n → B :=
  (φ ∘ G.weight) * ∏ t, cornerWeight (G.point t) (choiceValues (c t) (φ (μ t)) (e t))

/-- Changing the ring changes the values. -/
theorem map_weightAt {B' : Type*} [CommRing B'] (ψ : B →+* B') (φ : A →+* B) (μ : Fin m → A)
    (c : Fin m → Bool) (e : Fin m → B) :
    ψ ∘ G.weightAt φ μ c e = G.weightAt (ψ.comp φ) μ c (ψ ∘ e) := by
  funext x
  simp only [weightAt, comp_apply, Pi.mul_apply, Finset.prod_apply, map_mul, map_prod,
    map_cornerWeight, RingHom.comp_apply]
  congr 1
  exact prod_congr rfl fun t _ => by cases c t <;> simp [choiceValues]

/-- The weight of a 2-chain, with the block `j` apart. -/
theorem cellWeight_weightAt (φ : A →+* B) (μ : Fin m → A) (c : Fin m → Bool) (e : Fin m → B)
    (j : Fin m) (C : Fin n × Fin n → ℤ) :
    cellWeight (G.weightAt φ μ c e) C =
      cellWeight (cornerWeight (G.point j) (choiceValues (c j) (φ (μ j)) (e j))) C *
        cellWeight ((φ ∘ G.weight) * ∏ t ∈ univ.erase j,
          cornerWeight (G.point t) (choiceValues (c t) (φ (μ t)) (e t))) C := by
  rw [← cellWeight_mul, weightAt, ← mul_prod_erase univ _ (mem_univ j), mul_left_comm]

/-- A product in which at most one factor differs from one is one plus the sum of the
differences. -/
theorem prod_eq_one_add_sum {α : Type*} [Fintype α] [DecidableEq α] (f : α → B)
    (h : ∀ i j, f i ≠ 1 → f j ≠ 1 → i = j) : ∏ i, f i = 1 + ∑ i, (f i - 1) := by
  by_cases h1 : ∀ i, f i = 1
  · simp [h1]
  · push Not at h1
    obtain ⟨i, hi⟩ := h1
    have hj : ∀ j, j ≠ i → f j = 1 := fun j hj => by_contra fun hne => hj (h j i hne hi)
    rw [Fintype.prod_eq_single i hj, Fintype.sum_eq_single i fun j hj' => by simp [hj j hj']]
    ring

/-- The product of `cornerWeight` along a row. -/
theorem prod_row_cornerWeight (hn : 2 ≤ n) (z : Fin n × Fin n) (v : A × A × A × A) (i : Fin n) :
    ∏ x, cornerWeight z v (x, i) =
      if i = z.2 then v.1 * v.2.2.1 else if i = predCircle z.2 then v.2.1 * v.2.2.2 else 1 := by
  rw [← cellWeight_hAnnulus hn, cellWeight_cornerWeight hn, blockMult_hAnnulus z hn]
  split_ifs <;> simp

/-- The product of `cornerWeight` along a column. -/
theorem prod_col_cornerWeight (hn : 2 ≤ n) (z : Fin n × Fin n) (v : A × A × A × A) (i : Fin n) :
    ∏ y, cornerWeight z v (i, y) =
      if i = z.1 then v.1 * v.2.2.2
      else if i = predCircle z.1 then v.2.1 * v.2.2.1 else 1 := by
  rw [← cellWeight_vAnnulus hn, cellWeight_cornerWeight hn]
  have hb := predCircle_ne hn z.1
  simp only [blockMult, vAnnulus_finRotate_apply hn]
  by_cases h1 : i = z.1
  · subst h1; simp [hb]
  · by_cases h2 : i = predCircle z.1
    · subst h2; simp [h1, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- A sum that lives at two distinct indices. -/
theorem sum_mul_ite_two {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : b ≠ a)
    (R : α → B) (u v : B) :
    ∑ i, R i * ((if i = a then u else if i = b then v else 1) - 1) =
      R a * (u - 1) + R b * (v - 1) := by
  rw [Fintype.sum_eq_add a b hab.symm fun i hi => by simp [hi.1, hi.2]]
  simp [hab]

/-- The potential at the value zero of all variables, the same for all choices. -/
def potentialZero (μ : Fin m → A) : A :=
  potential G.weight +
    ∑ t, (μ t - 1) * (G.upperRow t + G.lowerRow t - G.leftCol t - G.rightCol t)

/-- **The potential is affine** in the variables of the blocks. -/
theorem potential_weightAt (φ : A →+* B) (μ : Fin m → A) (c : Fin m → Bool) (e : Fin m → B) :
    potential (G.weightAt φ μ c e) =
      φ (G.potentialZero μ) + ∑ t, e t * φ (G.slope t (c t)) := by
  have hn := G.two_le
  set v : Fin m → B × B × B × B := fun t => choiceValues (c t) (φ (μ t)) (e t) with hv
  have hrow : ∀ i, ∏ x, G.weightAt φ μ c e (x, i) = φ (∏ x, G.weight (x, i)) +
      ∑ t, φ (∏ x, G.weight (x, i)) * ((if i = (G.point t).2 then (v t).1 * (v t).2.2.1
        else if i = predCircle (G.point t).2 then (v t).2.1 * (v t).2.2.2 else 1) - 1) := by
    intro i
    simp only [weightAt, Pi.mul_apply, Finset.prod_apply, comp_apply, prod_mul_distrib, ← map_prod]
    rw [prod_comm]
    simp only [prod_row_cornerWeight hn]
    have key := prod_eq_one_add_sum (fun t => if i = (G.point t).2 then (v t).1 * (v t).2.2.1
        else if i = predCircle (G.point t).2 then (v t).2.1 * (v t).2.2.2 else 1)
      fun t t' ht ht' => by_contra fun hne => ?_
    · rw [key, mul_add, mul_one, mul_sum]
    have hm : ∀ s, (if i = (G.point s).2 then (v s).1 * (v s).2.2.1
        else if i = predCircle (G.point s).2 then (v s).2.1 * (v s).2.2.2 else 1) ≠ 1 →
        i ∈ pointRows (G.point s) := fun s hs => by
      simp only [pointRows, mem_insert, mem_singleton]
      by_contra hno
      push Not at hno
      exact hs (by rw [if_neg hno.1, if_neg hno.2])
    exact disjoint_left.1 (G.rows_disjoint t t' hne) (hm t ht) (hm t' ht')
  have hcol : ∀ i, ∏ y, G.weightAt φ μ c e (i, y) = φ (∏ y, G.weight (i, y)) +
      ∑ t, φ (∏ y, G.weight (i, y)) * ((if i = (G.point t).1 then (v t).1 * (v t).2.2.2
        else if i = predCircle (G.point t).1 then (v t).2.1 * (v t).2.2.1 else 1) - 1) := by
    intro i
    simp only [weightAt, Pi.mul_apply, Finset.prod_apply, comp_apply, prod_mul_distrib, ← map_prod]
    rw [prod_comm]
    simp only [prod_col_cornerWeight hn]
    have key := prod_eq_one_add_sum (fun t => if i = (G.point t).1 then (v t).1 * (v t).2.2.2
        else if i = predCircle (G.point t).1 then (v t).2.1 * (v t).2.2.1 else 1)
      fun t t' ht ht' => by_contra fun hne => ?_
    · rw [key, mul_add, mul_one, mul_sum]
    have hm : ∀ s, (if i = (G.point s).1 then (v s).1 * (v s).2.2.2
        else if i = predCircle (G.point s).1 then (v s).2.1 * (v s).2.2.1 else 1) ≠ 1 →
        i ∈ pointCols (G.point s) := fun s hs => by
      simp only [pointCols, mem_insert, mem_singleton]
      by_contra hno
      push Not at hno
      exact hs (by rw [if_neg hno.1, if_neg hno.2])
    exact disjoint_left.1 (G.cols_disjoint t t' hne) (hm t ht) (hm t' ht')
  have hpot : potential (G.weightAt φ μ c e) = φ (potential G.weight) +
      ∑ t, ((φ (G.upperRow t) * ((v t).1 * (v t).2.2.1 - 1) +
          φ (G.lowerRow t) * ((v t).2.1 * (v t).2.2.2 - 1)) -
        (φ (G.rightCol t) * ((v t).1 * (v t).2.2.2 - 1) +
          φ (G.leftCol t) * ((v t).2.1 * (v t).2.2.1 - 1))) := by
    have hr := fun t => sum_mul_ite_two (predCircle_ne hn (G.point t).2)
      (fun i => φ (∏ x, G.weight (x, i))) ((v t).1 * (v t).2.2.1) ((v t).2.1 * (v t).2.2.2)
    have hc := fun t => sum_mul_ite_two (predCircle_ne hn (G.point t).1)
      (fun i => φ (∏ y, G.weight (i, y))) ((v t).1 * (v t).2.2.2) ((v t).2.1 * (v t).2.2.1)
    simp only [potential, hrow, hcol, map_sum, map_sub]
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib,
      sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin m))),
      sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin m)))]
    simp only [hr, hc, upperRow, lowerRow, leftCol, rightCol, sum_sub_distrib, sum_add_distrib]
    ring
  rw [hpot, potentialZero, map_add, map_sum, add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  cases hc : c t <;> simp [hv, hc, choiceValues, slope] <;> ring

variable [Invertible (2 : A)]

/-- The middle of the two weights of a block: half the total of its four lines. -/
def mid (t : Fin m) : A := ⅟2 * (G.upperRow t + G.lowerRow t + G.leftCol t + G.rightCol t)

/-- The weights of the family, over polynomials in the variables of the blocks. -/
noncomputable def familyWeight (c : Fin m → Bool) : Fin n × Fin n → MvPolynomial (Fin m) A :=
  G.weightAt MvPolynomial.C G.mid c MvPolynomial.X

/-- **The family of a grid with blocks.** -/
noncomputable def family (S : SignAssignment n) : Family A m (Equiv.Perm (Fin n)) where
  mat c := weightedMatrix S (G.familyWeight c)
  omega := G.potentialZero G.mid
  slope := G.slope
  gauge j x := if x (G.point j).1 = (G.point j).2 then G.mid j else 1
  sq c := by
    rw [weightedMatrix_mul_self S G.two_le, familyWeight, potential_weightAt]
  intertwine c j := by
    refine Matrix.ext fun x y => ?_
    have hmap : ∀ b, (weightedMatrix S (G.familyWeight (update c j b))).map (substVar j 0) =
        weightedMatrix S (G.weightAt MvPolynomial.C G.mid (update c j b)
          (update MvPolynomial.X j 0)) := by
      intro b
      refine (weightedMatrix_map S (substVar j 0).toRingHom _).trans (congrArg _ ?_)
      rw [familyWeight, map_weightAt]
      congr 1
      · ext a; simp
      · funext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi, substVar_X_of_ne hi]
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hmap, hmap, weightedMatrix, weightedMatrix,
      rectMatrix_apply, rectMatrix_apply, mul_sum, sum_mul]
    refine sum_congr rfl fun r hr => ?_
    by_cases hy : r.tgt = y
    · rw [if_pos hy, if_pos hy, mul_smul_comm, smul_mul_assoc]
      congr 1
      have hx : r.src = x := (mem_filter.1 hr).2
      have hrest : ∀ b, (∏ t ∈ univ.erase j, cornerWeight (G.point t) (choiceValues
          (update c j b t) (MvPolynomial.C (G.mid t) : MvPolynomial (Fin m) A)
          (update MvPolynomial.X j 0 t))) = ∏ t ∈ univ.erase j, cornerWeight (G.point t)
            (choiceValues (c t) (MvPolynomial.C (G.mid t)) (MvPolynomial.X t)) := fun b =>
        prod_congr rfl fun t ht => by
          rw [update_of_ne (ne_of_mem_erase ht), update_of_ne (ne_of_mem_erase ht)]
      rw [cellWeight_weightAt G _ _ _ _ j, cellWeight_weightAt G _ _ _ _ j, hrest, hrest,
        cellWeight_cornerWeight G.two_le, cellWeight_cornerWeight G.two_le]
      have hb := congrArg (fun k : ℕ => (MvPolynomial.C (G.mid j) : MvPolynomial (Fin m) A) ^ k)
        (balance_at_point (G.point j) r)
      simp only [pow_add, pow_ite, pow_one, pow_zero, hx, hy] at hb
      simp only [update_self, choiceValues, cond_true, cond_false, add_zero, sub_zero, one_pow,
        one_mul, mul_one, apply_ite MvPolynomial.C, map_one]
      rw [← mul_assoc, ← mul_assoc, hb]
      ring
    · rw [if_neg hy, if_neg hy, mul_zero, zero_mul]

/-- The values of the family are weighted grid complexes. -/
theorem map_family_mat (S : SignAssignment n) (ψ : MvPolynomial (Fin m) A →+* B)
    (c : Fin m → Bool) : ((G.family S).mat c).map ψ =
      weightedMatrix S (G.weightAt (ψ.comp MvPolynomial.C) G.mid c (ψ ∘ MvPolynomial.X)) := by
  rw [show (G.family S).mat c = weightedMatrix S (G.familyWeight c) from rfl, weightedMatrix_map,
    familyWeight, map_weightAt]

end BlockGrid

end Dowlin
