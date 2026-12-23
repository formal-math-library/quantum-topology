/-
The rectangles of a weighted grid, sorted by the cells they contain at a lattice point.
-/
import Canon.Lemmas.Dowlin.WeightedComplex
import Mathlib.Data.Finset.Insert

/-!
# The four cells at a lattice point

A lattice point `c` of a toroidal grid is a corner of four cells `p`, `q`, `r`, `s` (NE, SW, NW,
SE).  The vector of multiplicities of an empty rectangle at them is one of ten
(`Grid.blockMult_chain_mem`), and it decides whether the two states of the rectangle pass through
`c` (`Grid.blockMult_of_src_through` and the lemmas after it).  The weighted boundary is the sum
of the operators `Grid.blockOp` of the ten vectors, times the monomials in the four weights
(`Grid.weightedBoundary_eq_sum_blockOp`), and the composites of these operators of given total
vector add up to scalars (`Grid.sum_blockOp_comp_blockOp`).
-/

open Finset

namespace Grid

variable {n : ℕ} {A : Type*} [CommRing A]

/-- The circle before `i`. -/
def predCircle (i : Fin n) : Fin n := (finRotate n).symm i

/-- The circle before a circle is another one, for two or more circles. -/
theorem predCircle_ne (hn : 2 ≤ n) (i : Fin n) : predCircle i ≠ i := fun h => by
  have h1 : finRotate n i ≠ i := finRotate_ne_self hn
  exact h1 (((finRotate n).symm_apply_eq.1 h).symm)

/-- An arc contains the interval after `i` but not the one before exactly if it starts at `i`. -/
theorem inArc_and_not_inArc_pred {a b : Fin n} (hab : a ≠ b) (i : Fin n) :
    InArc a b i ∧ ¬ InArc a b (predCircle i) ↔ i = a := by
  obtain ⟨j, rfl⟩ := (finRotate n).surjective i
  rw [predCircle, Equiv.symm_apply_apply]
  have hv := coe_finRotate_eq j
  unfold InArc
  split_ifs at hv <;> omega

/-- An arc contains the interval before `i` but not the one after exactly if it stops at `i`. -/
theorem not_inArc_and_inArc_pred {a b : Fin n} (hab : a ≠ b) (i : Fin n) :
    ¬ InArc a b i ∧ InArc a b (predCircle i) ↔ i = b := by
  obtain ⟨j, rfl⟩ := (finRotate n).surjective i
  rw [predCircle, Equiv.symm_apply_apply]
  have hv := coe_finRotate_eq j
  unfold InArc
  split_ifs at hv <;> omega

/-- An arc contains both intervals at `i` exactly if `i` is strictly inside it. -/
theorem inArc_and_inArc_pred {a b : Fin n} (i : Fin n) :
    InArc a b i ∧ InArc a b (predCircle i) ↔ InOpenArc a b i := by
  obtain ⟨j, rfl⟩ := (finRotate n).surjective i
  rw [predCircle, Equiv.symm_apply_apply]
  have hv := coe_finRotate_eq j
  unfold InArc InOpenArc
  split_ifs at hv <;> omega

/-- The multiplicities of a 2-chain at the cells `p`, `q`, `r`, `s` of the lattice point `c`. -/
def blockMult (c : Fin n × Fin n) (C : Fin n × Fin n → ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (C (c.1, c.2), C (predCircle c.1, predCircle c.2), C (predCircle c.1, c.2),
    C (c.1, predCircle c.2))

/-- `blockMult` is additive. -/
theorem blockMult_add (c : Fin n × Fin n) (C D : Fin n × Fin n → ℤ) :
    blockMult c (C + D) = blockMult c C + blockMult c D := rfl

/-- The ten possible vectors of multiplicities of a rectangle at the cells of a lattice point. -/
def blockClasses : Finset (ℤ × ℤ × ℤ × ℤ) :=
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 0, 1, 0),
    (0, 1, 0, 1), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 1, 1)}

/-- The multiplicities of a rectangle at the cells of a lattice point form one of the ten
vectors. -/
theorem blockMult_chain_mem (c : Fin n × Fin n) (r : RectB n) :
    blockMult c r.chain ∈ blockClasses := by
  by_cases h1 : InArc r.left r.right c.1 <;>
    by_cases h2 : InArc r.left r.right (predCircle c.1) <;>
    by_cases h3 : InArc r.bottom r.top c.2 <;>
    by_cases h4 : InArc r.bottom r.top (predCircle c.2) <;>
    simp [blockMult, blockClasses, RectB.chain, h1, h2, h3, h4]

section Support

variable {c : Fin n × Fin n} {e : EmptyRectB n}

/-- A rectangle from a state through `c` has the vector of nothing, of `p` or of `q`. -/
theorem blockMult_of_src_through (h : e.src c.1 = c.2) :
    blockMult c e.rect.chain ∈
      ({(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0)} : Finset (ℤ × ℤ × ℤ × ℤ)) := by
  have hl := inArc_and_not_inArc_pred e.rect.left_ne_right c.1
  have hr := not_inArc_and_inArc_pred e.rect.left_ne_right c.1
  have hb := inArc_and_not_inArc_pred e.rect.bottom_ne_top c.2
  have ht := not_inArc_and_inArc_pred e.rect.bottom_ne_top c.2
  have hc := inArc_and_inArc_pred (a := e.rect.left) (b := e.rect.right) c.1
  have hw := inArc_and_inArc_pred (a := e.rect.bottom) (b := e.rect.top) c.2
  have he : InOpenArc e.rect.left e.rect.right c.1 → ¬ InOpenArc e.rect.bottom e.rect.top c.2 :=
    fun h' => h ▸ e.empty c.1 h'
  have e1 : c.1 = e.rect.left ↔ c.2 = e.rect.bottom := by rw [← h, ← e.src_left, e.src.injective.eq_iff]
  have e2 : c.1 = e.rect.right ↔ c.2 = e.rect.top := by rw [← h, ← e.src_right, e.src.injective.eq_iff]
  by_cases h1 : InArc e.rect.left e.rect.right c.1 <;>
    by_cases h2 : InArc e.rect.left e.rect.right (predCircle c.1) <;>
    by_cases h3 : InArc e.rect.bottom e.rect.top c.2 <;>
    by_cases h4 : InArc e.rect.bottom e.rect.top (predCircle c.2) <;>
    simp_all [blockMult, RectB.chain]

/-- A rectangle to a state through `c` has the vector of nothing, of `r` or of `s`. -/
theorem blockMult_of_tgt_through (h : e.tgt c.1 = c.2) :
    blockMult c e.rect.chain ∈
      ({(0, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)} : Finset (ℤ × ℤ × ℤ × ℤ)) := by
  have hl := inArc_and_not_inArc_pred e.rect.left_ne_right c.1
  have hr := not_inArc_and_inArc_pred e.rect.left_ne_right c.1
  have hb := inArc_and_not_inArc_pred e.rect.bottom_ne_top c.2
  have ht := not_inArc_and_inArc_pred e.rect.bottom_ne_top c.2
  have hc := inArc_and_inArc_pred (a := e.rect.left) (b := e.rect.right) c.1
  have hw := inArc_and_inArc_pred (a := e.rect.bottom) (b := e.rect.top) c.2
  have e1 : c.1 = e.rect.left ↔ c.2 = e.rect.top := by
    rw [← h, ← e.tgt_left, e.tgt.injective.eq_iff]
  have e2 : c.1 = e.rect.right ↔ c.2 = e.rect.bottom := by
    rw [← h, ← e.tgt_right, e.tgt.injective.eq_iff]
  have he : InOpenArc e.rect.left e.rect.right c.1 → ¬ InOpenArc e.rect.bottom e.rect.top c.2 := by
    intro h'
    by_cases h5 : c.1 = e.rect.left
    · exact absurd (hc.2 h').2 (hl.2 h5).2
    · by_cases h6 : c.1 = e.rect.right
      · exact absurd (hc.2 h').1 (hr.2 h6).1
      · exact (h ▸ e.agree c.1 h5 h6).symm ▸ e.empty c.1 h'
  by_cases h1 : InArc e.rect.left e.rect.right c.1 <;>
    by_cases h2 : InArc e.rect.left e.rect.right (predCircle c.1) <;>
    by_cases h3 : InArc e.rect.bottom e.rect.top c.2 <;>
    by_cases h4 : InArc e.rect.bottom e.rect.top (predCircle c.2) <;>
    simp_all [blockMult, RectB.chain]

/-- A rectangle with the vector of `p` or of `q` starts at a state through `c`. -/
theorem src_through_of_blockMult (h : blockMult c e.rect.chain ∈
    ({(1, 0, 0, 0), (0, 1, 0, 0)} : Finset (ℤ × ℤ × ℤ × ℤ))) : e.src c.1 = c.2 := by
  have hl := inArc_and_not_inArc_pred e.rect.left_ne_right c.1
  have hr := not_inArc_and_inArc_pred e.rect.left_ne_right c.1
  have hb := inArc_and_not_inArc_pred e.rect.bottom_ne_top c.2
  have ht := not_inArc_and_inArc_pred e.rect.bottom_ne_top c.2
  have hs := e.src_left
  have hs' := e.src_right
  by_cases h1 : InArc e.rect.left e.rect.right c.1 <;>
    by_cases h2 : InArc e.rect.left e.rect.right (predCircle c.1) <;>
    by_cases h3 : InArc e.rect.bottom e.rect.top c.2 <;>
    by_cases h4 : InArc e.rect.bottom e.rect.top (predCircle c.2) <;>
    simp_all [blockMult, RectB.chain]

/-- A rectangle with the vector of `r` or of `s` stops at a state through `c`. -/
theorem tgt_through_of_blockMult (h : blockMult c e.rect.chain ∈
    ({(0, 0, 1, 0), (0, 0, 0, 1)} : Finset (ℤ × ℤ × ℤ × ℤ))) : e.tgt c.1 = c.2 := by
  have hl := inArc_and_not_inArc_pred e.rect.left_ne_right c.1
  have hr := not_inArc_and_inArc_pred e.rect.left_ne_right c.1
  have hb := inArc_and_not_inArc_pred e.rect.bottom_ne_top c.2
  have ht := not_inArc_and_inArc_pred e.rect.bottom_ne_top c.2
  have hs := e.tgt_left
  have hs' := e.tgt_right
  by_cases h1 : InArc e.rect.left e.rect.right c.1 <;>
    by_cases h2 : InArc e.rect.left e.rect.right (predCircle c.1) <;>
    by_cases h3 : InArc e.rect.bottom e.rect.top c.2 <;>
    by_cases h4 : InArc e.rect.bottom e.rect.top (predCircle c.2) <;>
    simp_all [blockMult, RectB.chain]

/-- A rectangle with no cell at `c` keeps the property of passing through `c`. -/
theorem through_iff_of_blockMult_eq_zero (h : blockMult c e.rect.chain = (0, 0, 0, 0)) :
    e.src c.1 = c.2 ↔ e.tgt c.1 = c.2 := by
  have hl := inArc_and_not_inArc_pred e.rect.left_ne_right c.1
  have hr := not_inArc_and_inArc_pred e.rect.left_ne_right c.1
  have hb := inArc_and_not_inArc_pred e.rect.bottom_ne_top c.2
  have ht := not_inArc_and_inArc_pred e.rect.bottom_ne_top c.2
  by_cases h5 : c.1 = e.rect.left
  · have hs := e.src_left
    have hs' := e.tgt_left
    by_cases h3 : InArc e.rect.bottom e.rect.top c.2 <;>
      by_cases h4 : InArc e.rect.bottom e.rect.top (predCircle c.2) <;>
      simp_all [blockMult, RectB.chain, eq_comm]
  · by_cases h6 : c.1 = e.rect.right
    · have hs := e.src_right
      have hs' := e.tgt_right
      by_cases h3 : InArc e.rect.bottom e.rect.top c.2 <;>
        by_cases h4 : InArc e.rect.bottom e.rect.top (predCircle c.2) <;>
        simp_all [blockMult, RectB.chain, eq_comm]
    · rw [e.agree c.1 h5 h6]

end Support

variable (S : SignAssignment n) (w : Fin n × Fin n → A) (c : Fin n × Fin n)

/-- The weights with those of the four cells at `c` replaced by one. -/
def offBlock : Fin n × Fin n → A := fun z =>
  if z ∈ ({c, (predCircle c.1, predCircle c.2), (predCircle c.1, c.2), (c.1, predCircle c.2)} :
    Finset (Fin n × Fin n)) then 1 else w z

/-- The monomial in the weights of the four cells at `c` with the exponent vector `m`. -/
def blockMonomial (m : ℤ × ℤ × ℤ × ℤ) : A :=
  w c ^ m.1.toNat * w (predCircle c.1, predCircle c.2) ^ m.2.1.toNat *
    w (predCircle c.1, c.2) ^ m.2.2.1.toNat * w (c.1, predCircle c.2) ^ m.2.2.2.toNat

/-- The weight of a 2-chain is its monomial at `c` times the weight of the other cells. -/
theorem cellWeight_eq_blockMonomial_mul (hn : 2 ≤ n) (C : Fin n × Fin n → ℤ) :
    cellWeight w C = blockMonomial w c (blockMult c C) * cellWeight (offBlock w c) C := by
  set u : Fin n × Fin n → A := fun z =>
    if z ∈ ({c, (predCircle c.1, predCircle c.2), (predCircle c.1, c.2), (c.1, predCircle c.2)} :
      Finset (Fin n × Fin n)) then w z else 1 with hu
  have hw : w = u * offBlock w c := by
    funext z
    simp only [hu, offBlock, Pi.mul_apply]
    split_ifs <;> simp
  conv_lhs => rw [hw, cellWeight_mul]
  congr 1
  rw [cellWeight, ← prod_subset (subset_univ ({c, (predCircle c.1, predCircle c.2),
    (predCircle c.1, c.2), (c.1, predCircle c.2)} : Finset (Fin n × Fin n))) fun z _ hz => by
      simp only [hu, hz, if_false, one_pow]]
  obtain ⟨a, b⟩ := c
  have ha := predCircle_ne hn a
  have hb := predCircle_ne hn b
  rw [prod_insert (by simp [ha.symm, hb.symm]), prod_insert (by simp [hb, ha]),
    prod_insert (by simp [ha]), prod_singleton]
  simp [hu, blockMonomial, blockMult, mul_assoc]

/-- The count of the rectangles with vector `m` at `c`, each with the weight of its other
cells. -/
noncomputable def blockOp (m : ℤ × ℤ × ℤ × ℤ) :
    (Equiv.Perm (Fin n) →₀ A) →ₗ[A] (Equiv.Perm (Fin n) →₀ A) :=
  rectCount S fun r =>
    if blockMult c r.rect.chain = m then cellWeight (offBlock w c) r.rect.chain else 0

/-- The weighted boundary is the sum of the ten operators times their monomials. -/
theorem weightedBoundary_eq_sum_blockOp (hn : 2 ≤ n) :
    weightedBoundary S w = ∑ m ∈ blockClasses, blockMonomial w c m • blockOp S w c m := by
  simp only [blockOp, ← rectCount_smul, ← rectCount_sum, weightedBoundary]
  congr 1
  funext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (blockMult_chain_mem c r.rect),
    ← cellWeight_eq_blockMonomial_mul w c hn]

/-- The scalar by which the composites with total vector `m` act: rows minus columns of that
vector. -/
def blockConst (m : ℤ × ℤ × ℤ × ℤ) : A :=
  ∑ i : Fin n, ((if blockMult c (hAnnulus i (finRotate n i)) = m then
      ∏ z, offBlock w c (z, i) else 0) -
    (if blockMult c (vAnnulus i (finRotate n i)) = m then ∏ z, offBlock w c (i, z) else 0))

/-- **The coefficients of the square of the boundary**: the composites whose vectors add up to
`m` sum to a scalar. -/
theorem sum_blockOp_comp_blockOp (hn : 2 ≤ n) (m : ℤ × ℤ × ℤ × ℤ) :
    ∑ a ∈ blockClasses, blockOp S w c (m - a) ∘ₗ blockOp S w c a =
      blockConst w c m • LinearMap.id := by
  have h := sum_rectCount_comp_rectCount S blockClasses
    (fun a r => if blockMult c r.rect.chain = a then cellWeight (offBlock w c) r.rect.chain else 0)
    (fun a r => if blockMult c r.rect.chain = m - a then
      cellWeight (offBlock w c) r.rect.chain else 0)
    (fun C => if blockMult c C = m then cellWeight (offBlock w c) C else 0)
    (fun r₁ r₂ _ => by
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq, if_pos (blockMult_chain_mem c r₁.rect)]
      simp only [juxt, blockMult_add, mul_ite, mul_zero]
      refine if_congr ?_ (cellWeight_add _ (RectB.chain_nonneg _) (RectB.chain_nonneg _)).symm rfl
      exact ⟨fun h => by rw [h, add_sub_cancel], fun h => by rw [← h, add_sub_cancel_left]⟩)
  refine h.trans ?_
  simp only [blockConst, cellWeight_hAnnulus hn, cellWeight_vAnnulus hn]

end Grid
