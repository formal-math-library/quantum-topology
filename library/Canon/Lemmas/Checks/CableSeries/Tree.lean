import Canon.ChernSimons.UnitaryPlumbing
import Canon.Lemmas.GukovManolescu.SurgeryFormula

/-!
# The plumbing tree of a cable of the trefoil

The tree has two nodes, of weights `-2` and `-1`, joined through a vertex of weight `-6`.  At the
first node hang leaves of weights `-2` and `-3`, at the second a chain of four vertices of weight
`-2`.  On paper this is the resolution graph of the plane curve singularity whose link is the
`(5, 36)`-cable of the trefoil, and the cable is the fibre over the second node.

## Main results

* `Checks.CableSeries.isNegativeDefinite_cableTree`: the tree is negative definite.
* `Checks.CableSeries.inv_linkingMatrix_cableTree`: the inverse of its linking matrix.
* `Checks.CableSeries.isNegativeDefinite_attachChain`,
  `Checks.CableSeries.isSurgeryChain_slopeChain`: the chains for the surgeries with coefficients
  `-1 / r`.

Lemma-level file: no notion of the library is defined here.
-/

open Matrix Plumbing

noncomputable section

namespace Checks.CableSeries

/-- The vertex on which each later vertex hangs; the number `9` is that of the knot. -/
def cableParent (i : ℕ) : ℕ := if i ≤ 3 then 0 else if i = 9 then 4 else i - 1

/-- The weights of the vertices. -/
def cableWeight : Fin 9 → ℤ := ![-2, -2, -3, -6, -1, -2, -2, -2, -2]

/-- The plumbing tree: the nodes are the vertices `0` and `4`. -/
def cableTree : Graph 9 where
  graph :=
    { Adj := fun x y => (y.val ≠ 0 ∧ cableParent y = x.val) ∨ (x.val ≠ 0 ∧ cableParent x = y.val)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨by decide⟩ }
  weight := cableWeight

/-- The linking matrix of the tree. -/
theorem linkingMatrix_cableTree : cableTree.linkingMatrix =
    !![-2, 1, 1, 1, 0, 0, 0, 0, 0; 1, -2, 0, 0, 0, 0, 0, 0, 0; 1, 0, -3, 0, 0, 0, 0, 0, 0;
      1, 0, 0, -6, 1, 0, 0, 0, 0; 0, 0, 0, 1, -1, 1, 0, 0, 0; 0, 0, 0, 0, 1, -2, 1, 0, 0;
      0, 0, 0, 0, 0, 1, -2, 1, 0; 0, 0, 0, 0, 0, 0, 1, -2, 1; 0, 0, 0, 0, 0, 0, 0, 1, -2] := by
  ext i j
  rw [Graph.linkingMatrix, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [cableTree, cableParent, cableWeight]

/-- The inverse of the linking matrix, up to the sign. -/
def cableInverse : Matrix (Fin 9) (Fin 9) ℤ :=
  !![6, 3, 2, 6, 30, 24, 18, 12, 6; 3, 2, 1, 3, 15, 12, 9, 6, 3; 2, 1, 1, 2, 10, 8, 6, 4, 2;
    6, 3, 2, 7, 35, 28, 21, 14, 7; 30, 15, 10, 35, 180, 144, 108, 72, 36;
    24, 12, 8, 28, 144, 116, 87, 58, 29; 18, 9, 6, 21, 108, 87, 66, 44, 22;
    12, 6, 4, 14, 72, 58, 44, 30, 15; 6, 3, 2, 7, 36, 29, 22, 15, 8]

/-- The linking matrix times its inverse. -/
theorem linkingMatrix_mul_cableInverse : cableTree.linkingMatrix * -cableInverse = 1 := by
  rw [linkingMatrix_cableTree, cableInverse]
  decide

/-- The linking matrix is unimodular. -/
theorem isUnit_det_cableTree : IsUnit cableTree.linkingMatrix.det :=
  Matrix.isUnit_det_of_right_inverse linkingMatrix_mul_cableInverse

/-- The inverse of the linking matrix. -/
theorem inv_linkingMatrix_cableTree : cableTree.linkingMatrix⁻¹ = -cableInverse :=
  Matrix.inv_eq_right_inv linkingMatrix_mul_cableInverse

/-- The degrees of the vertices. -/
theorem degree_cableTree (v : Fin 9) :
    cableTree.degree v = ![3, 1, 1, 2, 2, 2, 2, 2, 1] v := by
  have h : cableTree.graph.neighborSet v = ↑(Finset.univ.filter fun w : Fin 9 =>
      (w.val ≠ 0 ∧ cableParent w = v.val) ∨ (v.val ≠ 0 ∧ cableParent v = w.val)) := by
    ext w
    simp [cableTree]
  rw [Graph.degree, h, Set.ncard_coe_finset]
  clear h
  revert v
  decide

/-- The quadratic form of the tree as a sum of squares, node by node. -/
theorem dotProduct_cableTree (x : Fin 9 → ℚ) :
    x ⬝ᵥ cableTree.linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x =
      -(2 * (x 1 - x 0 / 2) ^ 2 + 3 * (x 2 - x 0 / 3) ^ 2 + 7 / 6 * (x 0 - 6 / 7 * x 3) ^ 2 +
        36 / 7 * (x 3 - 7 / 36 * x 4) ^ 2 + 2 * (x 8 - x 7 / 2) ^ 2 +
        3 / 2 * (x 7 - 2 / 3 * x 6) ^ 2 + 4 / 3 * (x 6 - 3 / 4 * x 5) ^ 2 +
        5 / 4 * (x 5 - 4 / 5 * x 4) ^ 2 + x 4 ^ 2 / 180) := by
  rw [linkingMatrix_cableTree]
  simp [dotProduct, mulVec, Fin.sum_univ_succ]
  ring

/-- The form is bounded by the square of the value at the second node. -/
theorem dotProduct_cableTree_le (x : Fin 9 → ℚ) :
    x ⬝ᵥ cableTree.linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ -(x 4 ^ 2 / 180) := by
  rw [dotProduct_cableTree]
  have : ∀ a b c d e f g h i : ℚ, 0 ≤ 2 * a ^ 2 + 3 * b ^ 2 + 7 / 6 * c ^ 2 + 36 / 7 * d ^ 2 +
      2 * e ^ 2 + 3 / 2 * f ^ 2 + 4 / 3 * g ^ 2 + 5 / 4 * h ^ 2 := fun a b c d e f g h i => by
    positivity
  linarith [this (x 1 - x 0 / 2) (x 2 - x 0 / 3) (x 0 - 6 / 7 * x 3) (x 3 - 7 / 36 * x 4)
    (x 8 - x 7 / 2) (x 7 - 2 / 3 * x 6) (x 6 - 3 / 4 * x 5) (x 5 - 4 / 5 * x 4) 0]

/-- The tree is negative definite. -/
theorem isNegativeDefinite_cableTree : cableTree.IsNegativeDefinite := by
  rw [Graph.IsNegativeDefinite]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simpa using congrArg (fun a : ℤ => -(a : ℚ)) (cableTree.linkingMatrix_isSymm.apply i j)
  rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_pos, dotProduct_cableTree, neg_lt_zero]
  refine lt_of_le_of_ne (by positivity) fun h => hx ?_
  have h1 := sq_nonneg (x 1 - x 0 / 2)
  have h2 := sq_nonneg (x 2 - x 0 / 3)
  have h0 := sq_nonneg (x 0 - 6 / 7 * x 3)
  have h3 := sq_nonneg (x 3 - 7 / 36 * x 4)
  have h8 := sq_nonneg (x 8 - x 7 / 2)
  have h7 := sq_nonneg (x 7 - 2 / 3 * x 6)
  have h6 := sq_nonneg (x 6 - 3 / 4 * x 5)
  have h5 := sq_nonneg (x 5 - 4 / 5 * x 4)
  have h4 := sq_nonneg (x 4)
  have e4 : x 4 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have e5 : x 5 - 4 / 5 * x 4 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have e6 : x 6 - 3 / 4 * x 5 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have e7 : x 7 - 2 / 3 * x 6 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have e8 : x 8 - x 7 / 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have e3 : x 3 - 7 / 36 * x 4 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have e0 : x 0 - 6 / 7 * x 3 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have e1 : x 1 - x 0 / 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have e2 : x 2 - x 0 / 3 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  funext i
  fin_cases i <;> simp <;> linarith

/-- The chain for the surgery with coefficient `-1 / (n + 1)`. -/
def slopeChain (n : ℕ) : Fin (n + 1) → ℤ := fun j => if j = 0 then -181 else -2

/-- The form of a chain of weights `-2`. -/
theorem sum_chainRow_two_lt : ∀ {n : ℕ} (x : ℚ) (z : Fin (n + 1) → ℚ), z ≠ 0 →
    ∑ j, z j * chainRow (fun _ => -2) x z j < x * z 0 - z 0 ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro x z hz
    have h0 : z 0 ≠ 0 := fun h => hz (funext fun j => by rw [Fin.fin_one_eq_zero j, h]; rfl)
    have hrow : chainRow (fun _ => -2) x z 0 = -2 * z 0 + x := by
      rw [chainRow, show (0 : Fin (0 + 1)).succ = Fin.last (0 + 1) from rfl, Fin.snoc_last,
        Fin.castSucc_zero, Fin.cons_zero, add_zero]
      push_cast
      rfl
    rw [Fin.sum_univ_one, hrow]
    have := pow_pos (abs_pos.2 h0) 2
    rw [sq_abs] at this
    linarith
  | succ n ih =>
    intro x z hz
    rw [Fin.sum_univ_succ, chainRow_zero_succ]
    simp only [chainRow_succ]
    have hsq := sq_nonneg (z 0 - z 1)
    by_cases ht : Fin.tail z = 0
    · have h1 : z 1 = 0 := congrFun ht 0
      have h0 : z 0 ≠ 0 := fun h => hz (funext fun j => Fin.cases h (fun i => congrFun ht i) j)
      have hs : ∑ i : Fin (n + 1), z i.succ * chainRow (Fin.tail fun _ => (-2 : ℤ)) (z 0)
          (Fin.tail z) i = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [show z i.succ = 0 from congrFun ht i, zero_mul]
      rw [hs, h1]
      have := pow_pos (abs_pos.2 h0) 2
      rw [sq_abs] at this
      push_cast
      nlinarith
    · have h := ih (z 0) (Fin.tail z) ht
      rw [show Fin.tail z 0 = z 1 from rfl] at h
      have e : ∑ i : Fin (n + 1), z i.succ * chainRow (Fin.tail fun _ => (-2 : ℤ)) (z 0)
          (Fin.tail z) i = ∑ j, Fin.tail z j * chainRow (fun _ => -2) (z 0) (Fin.tail z) j := rfl
      rw [e]
      push_cast
      nlinarith

/-- The form of the chain for the surgery with coefficient `-1 / (n + 1)`. -/
theorem sum_chainRow_slopeChain_lt {n : ℕ} (x : ℚ) {z : Fin (n + 1) → ℚ} (hz : z ≠ 0) :
    ∑ j, z j * chainRow (slopeChain n) x z j < x * z 0 - 180 * z 0 ^ 2 := by
  have h : ∑ j, z j * chainRow (slopeChain n) x z j =
      ∑ j, z j * chainRow (fun _ => -2) x z j +
        ∑ j : Fin (n + 1), if j = 0 then -179 * z 0 ^ 2 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [chainRow, slopeChain]
    split_ifs with hj
    · subst hj
      push_cast
      ring
    · ring
  rw [h, Finset.sum_ite_eq' Finset.univ (0 : Fin (n + 1)), if_pos (Finset.mem_univ _)]
  linarith [sum_chainRow_two_lt x z hz]

/-- The tree with this chain at the second node is negative definite. -/
theorem isNegativeDefinite_attachChain (n : ℕ) :
    (cableTree.attachChain 4 (slopeChain n)).IsNegativeDefinite := by
  rw [Graph.IsNegativeDefinite]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simpa using congrArg (fun a : ℤ => -(a : ℚ))
      ((cableTree.attachChain 4 (slopeChain n)).linkingMatrix_isSymm.apply i j)
  rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_pos]
  set y : Fin 9 → ℚ := fun i => x (Fin.castAdd (n + 1) i) with hy
  set z : Fin (n + 1) → ℚ := fun j => x (Fin.natAdd 9 j) with hz
  have hxy : x = Fin.append y z := funext fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hy, hz]
  have hq : x ⬝ᵥ (cableTree.attachChain 4 (slopeChain n)).linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ
      x = y ⬝ᵥ cableTree.linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ y + y 4 * z 0 +
        ∑ j, z j * chainRow (slopeChain n) (y 4) z j := by
    rw [hxy, dotProduct, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Graph.linkingMatrix_attachChain_mulVec_castAdd,
      Graph.linkingMatrix_attachChain_mulVec_natAdd, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  rw [hq]
  have h1 := dotProduct_cableTree_le y
  by_cases h0 : z = 0
  · have hy0 : y ≠ 0 := fun h => hx (by
      rw [hxy, h, h0]
      exact funext fun i => by induction i using Fin.addCases <;> simp)
    have h2 := isNegativeDefinite_cableTree.dotProduct_mulVec_pos hy0
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_pos] at h2
    simpa [h0] using h2
  · have h2 := sum_chainRow_slopeChain_lt (y 4) h0
    nlinarith [sq_nonneg (y 4 - 180 * z 0)]

/-- The continued fraction of a chain of weights `-2`. -/
theorem chainPair_replicate (j : ℕ) :
    chainPair (List.replicate j (-2)) = ((-1 : ℤ) ^ j * (j + 1), -((-1 : ℤ) ^ j * j)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ, chainPair, ih]
    ext
    · push_cast
      ring
    · push_cast
      ring

/-- The chain has the coefficient `-1 / (n + 1)` when the graph framing is `180`. -/
theorem isSurgeryChain_slopeChain (n : ℕ) :
    ChernSimons.IsSurgeryChain (-1 - (n + 1 : ℕ) * 180) (n + 1 : ℕ) (List.ofFn (slopeChain n)) := by
  have hl : List.ofFn (slopeChain n) = -181 :: List.replicate n (-2) := by
    rw [List.ofFn_succ]
    refine congrArg₂ _ rfl ?_
    rw [← List.ofFn_const]
    exact congrArg _ (funext fun i => if_neg (Fin.succ_ne_zero i))
  refine ⟨fun h => ?_, fun t ht hne _ => ?_, ?_⟩
  · have := congrArg Prod.snd h
    simp at this
    omega
  · rw [hl] at ht hne
    rcases List.suffix_cons_iff.1 ht with h | h
    · exact absurd h hne
    · obtain ⟨hlen, hrep⟩ := List.suffix_replicate_iff.1 h
      rw [hrep, chainPair_replicate]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  · rw [hl, chainPair, chainPair_replicate]
    push_cast
    ring

end Checks.CableSeries

end
