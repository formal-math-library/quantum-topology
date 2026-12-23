/-
Star-shaped plumbing graphs and the orbifold Euler number.
-/
import Canon.Lemmas.Greene.StringLattice
import Canon.Lemmas.GukovManolescu.AttachChain
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Star-shaped plumbings

The Seifert fibration over the sphere with the Seifert invariants `(b_i, a_i)` is the boundary of a
star-shaped plumbing: the centre has the weight `b = e - ∑ a_i / b_i`, where `e` is the orbifold
Euler number, and the weights along the arms are minus the entries of the continued fractions of
`b_i / a_i`.  For such graphs `e` decides whether `Plumbing.Graph.IsNegativeDefinite` holds, and
with the `b_i` it gives the order of the first homology.

## Main definitions

* `StarShaped.IsStar`: the star-shaped graphs.
* `StarShaped.euler`: the orbifold Euler number.

## Main results

* `StarShaped.isNegativeDefinite_iff`: the graph is negative definite exactly when `e < 0`.
* `StarShaped.natAbs_det_linkingMatrix`: the order of the first homology is `|b₁ ⋯ b_n e|`.
* `StarShaped.natAbs_det_eq_one_iff`: the integral homology spheres have `b₁ ⋯ b_n e = -1`.
* `StarShaped.euler_examples`: the numbers of the Brieskorn sphere `Σ(2, 3, 7)` and of the Poincaré
  sphere.
-/

open Matrix Plumbing

namespace Checks.StarShaped

variable {s : ℕ} {Γ : Graph s} {v : Fin s} {b : ℤ} {L : List (List ℤ)}

/-- A plumbing graph is **star-shaped** with centre `v`, central weight `b` and the arms `L`: linear
chains are attached to a single vertex, and the chain of the arm `k₁, …, k_m` has the weights
`-k₁, …, -k_m`, read from the centre. -/
inductive IsStar (b : ℤ) : {s : ℕ} → Graph s → Fin s → List (List ℤ) → Prop
  | point : IsStar b ⟨⊥, fun _ ↦ b⟩ (0 : Fin 1) []
  | arm {s : ℕ} {Γ : Graph s} {v : Fin s} {L : List (List ℤ)} {n : ℕ} (k : Fin (n + 1) → ℤ)
      (h : IsStar b Γ v L) :
      IsStar b (Γ.attachChain v (-k)) (Fin.castAdd (n + 1) v) (List.ofFn k :: L)

/-- The **orbifold Euler number** `e = b + ∑ a_i / b_i` of the Seifert fibration with the Seifert
invariants `b_i / a_i = k₁ - 1 / (k₂ - ⋯)`. -/
def euler (b : ℤ) (L : List (List ℤ)) : ℚ :=
  b + (L.map fun l ↦ (chainFraction l)⁻¹).sum

/-- The quadratic form of an arm, with the value `x` at the centre. -/
def armForm {n : ℕ} (k : Fin (n + 1) → ℤ) (x : ℚ) (y : Fin (n + 1) → ℚ) : ℚ :=
  x * y 0 + ∑ j, y j * chainRow (-k) x y j

/-- The form of an arm of one vertex. -/
theorem armForm_one (k : Fin 1 → ℤ) (x : ℚ) (y : Fin 1 → ℚ) :
    armForm k x y = 2 * x * y 0 - k 0 * y 0 ^ 2 := by
  have h : chainRow (-k) x y 0 = -k 0 * y 0 + x := by
    rw [chainRow, show (0 : Fin (0 + 1)).succ = Fin.last (0 + 1) from rfl, Fin.snoc_last,
      Fin.castSucc_zero, Fin.cons_zero, add_zero]
    simp
  rw [armForm, Fin.sum_univ_one, h]
  ring

/-- The form of an arm by its first vertex. -/
theorem armForm_succ {n : ℕ} (k : Fin (n + 2) → ℤ) (x : ℚ) (y : Fin (n + 2) → ℚ) :
    armForm k x y = 2 * x * y 0 - k 0 * y 0 ^ 2 + armForm (Fin.tail k) (y 0) (Fin.tail y) := by
  rw [armForm, Fin.sum_univ_succ, chainRow_zero_succ, armForm]
  simp only [chainRow_succ, Fin.tail_def, Pi.neg_apply]
  push_cast
  have h : (fun i : Fin (n + 1) ↦ -k i.succ) = -fun i : Fin (n + 1) ↦ k i.succ := rfl
  rw [h]
  simp only [Fin.succ_zero_eq_one]
  ring

/-- Completing one square. -/
theorem two_mul_sub_le {c : ℚ} (hc : 0 < c) (x y : ℚ) : 2 * x * y - c * y ^ 2 ≤ x ^ 2 * c⁻¹ := by
  have h : x ^ 2 * c⁻¹ - (2 * x * y - c * y ^ 2) = (x - c * y) ^ 2 * c⁻¹ := by
    field_simp
    ring
  have := mul_nonneg (sq_nonneg (x - c * y)) (inv_nonneg.2 hc.le)
  linarith

/-- **Completing the squares** on an arm with `k_j ≥ 2`: the form is at most `x ^ 2 a / b`, and this
value is attained. -/
theorem armForm_le {n : ℕ} {k : Fin (n + 1) → ℤ} (hk : ∀ j, 2 ≤ k j) :
    1 < chainFraction (List.ofFn k) ∧
      (∀ x y, armForm k x y ≤ x ^ 2 * (chainFraction (List.ofFn k))⁻¹) ∧
      (∀ x, ∃ y, armForm k x y = x ^ 2 * (chainFraction (List.ofFn k))⁻¹) ∧
      ∀ y, y ≠ 0 → armForm k 0 y < 0 := by
  have h2 : (2 : ℚ) ≤ k 0 := by exact_mod_cast hk 0
  induction n with
  | zero =>
    have hc : chainFraction (List.ofFn k) = k 0 := by simp [chainFraction, chainPair]
    rw [hc]
    refine ⟨by linarith, fun x y ↦ ?_, fun x ↦ ⟨fun _ ↦ x / k 0, ?_⟩, fun y hy ↦ ?_⟩
    · exact armForm_one k x y ▸ two_mul_sub_le (by linarith) _ _
    · rw [armForm_one]
      field_simp
      ring
    · have hy : 0 < y 0 ^ 2 := by
        refine sq_pos_of_ne_zero fun h ↦ hy (funext fun j ↦ ?_)
        rw [Fin.fin_one_eq_zero j, h, Pi.zero_apply]
      rw [armForm_one]
      nlinarith
  | succ n ih =>
    obtain ⟨h1, hle, hex, hneg⟩ := ih (k := Fin.tail k) (fun j ↦ hk j.succ)
      (by exact_mod_cast hk (Fin.succ 0))
    have hc : chainFraction (List.ofFn k) = k 0 - (chainFraction (List.ofFn (Fin.tail k)))⁻¹ := by
      rw [List.ofFn_succ]
      exact chainFraction_cons _ (zero_lt_one.trans h1).ne'
    have h1' := inv_lt_one_of_one_lt₀ h1
    set c := chainFraction (List.ofFn k)
    have hc1 : 1 < c := by linarith
    have hbound (x : ℚ) (y : Fin (n + 2) → ℚ) : armForm k x y ≤ 2 * x * y 0 - c * y 0 ^ 2 := by
      rw [armForm_succ, hc]
      linarith [hle (y 0) (Fin.tail y)]
    refine ⟨hc1, fun x y ↦ (hbound x y).trans (two_mul_sub_le (by linarith) _ _), fun x ↦ ?_,
      fun y hy ↦ ?_⟩
    · obtain ⟨y, hy⟩ := hex (x / c)
      refine ⟨Fin.cons (x / c) y, ?_⟩
      rw [armForm_succ, Fin.cons_zero, Fin.tail_cons, hy]
      have : (k 0 : ℚ) = c + (chainFraction (List.ofFn (Fin.tail k)))⁻¹ := by linarith
      rw [this]
      field_simp
      ring
    · by_cases h0 : y 0 = 0
      · have := hneg (Fin.tail y) fun h ↦ hy (funext (Fin.cases h0 (congrFun h)))
        rw [armForm_succ, h0]
        linarith
      · have := hbound 0 y
        have := mul_pos (show 0 < c by linarith) (sq_pos_of_ne_zero h0)
        linarith

/-- The quadratic form of a graph with a chain attached. -/
theorem dotProduct_mulVec_attachChain {n : ℕ} (Γ : Graph s) (v : Fin s) (k : Fin (n + 1) → ℤ)
    (x : Fin s → ℚ) (y : Fin (n + 1) → ℚ) :
    Fin.append x y ⬝ᵥ (Γ.attachChain v (-k)).linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ
        Fin.append x y =
      x ⬝ᵥ Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x + armForm k (x v) y := by
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Graph.linkingMatrix_attachChain_mulVec_castAdd,
    Graph.linkingMatrix_attachChain_mulVec_natAdd, mul_add, Finset.sum_add_distrib, armForm]
  simp [add_assoc]

/-- The form of a star with a rational number `t` added to the weight of the centre is negative
definite when `e + t` is negative. -/
theorem forall_lt_zero_iff (h : IsStar b Γ v L) (hL : ∀ l ∈ L, ∀ k ∈ l, 2 ≤ k) (t : ℚ) :
    (∀ x : Fin s → ℚ, x ≠ 0 →
      x ⬝ᵥ Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x + t * x v ^ 2 < 0) ↔ euler b L + t < 0 := by
  induction h generalizing t with
  | point =>
    have hM (x : Fin 1 → ℚ) : x ⬝ᵥ (⟨⊥, fun _ ↦ b⟩ : Graph 1).linkingMatrix.map
        (Int.cast : ℤ → ℚ) *ᵥ x + t * x 0 ^ 2 = (b + t) * x 0 ^ 2 := by
      simp [dotProduct, mulVec, Graph.linkingMatrix]
      ring
    simp only [hM, euler, List.map_nil, List.sum_nil, add_zero]
    refine ⟨fun h ↦ by simpa using h 1 one_ne_zero, fun h x hx ↦ mul_neg_of_neg_of_pos h ?_⟩
    refine sq_pos_of_ne_zero fun h0 ↦ hx (funext fun j ↦ ?_)
    rw [Fin.fin_one_eq_zero j, h0, Pi.zero_apply]
  | @arm s Γ v L n k h ih =>
    obtain ⟨-, hle, hex, hneg⟩ := armForm_le (k := k) fun j ↦
      hL _ List.mem_cons_self _ (List.mem_ofFn.2 ⟨j, rfl⟩)
    have hL' : ∀ l ∈ L, ∀ k ∈ l, 2 ≤ k := fun l hl ↦ hL l (List.mem_cons_of_mem _ hl)
    have he : euler b (List.ofFn k :: L) + t =
        euler b L + (t + (chainFraction (List.ofFn k))⁻¹) := by
      rw [euler, euler, List.map_cons, List.sum_cons]
      ring
    rw [he, ← ih hL']
    refine ⟨fun hq x hx ↦ ?_, fun hq z hz ↦ ?_⟩
    · obtain ⟨y, hy⟩ := hex (x v)
      have := hq (Fin.append x y) fun h0 ↦ hx (funext fun i ↦ by
        rw [← Fin.append_left x y i, h0, Pi.zero_apply, Pi.zero_apply])
      rw [dotProduct_mulVec_attachChain, hy, Fin.append_left] at this
      linarith
    · obtain ⟨x, y, rfl⟩ : ∃ x y, z = Fin.append x y :=
        ⟨_, _, (Fin.append_castAdd_natAdd (f := z)).symm⟩
      rw [dotProduct_mulVec_attachChain, Fin.append_left]
      by_cases hx : x = 0
      · have := hneg y fun hy ↦ hz (funext (Fin.addCases (by simp [hx]) (by simp [hy])))
        simpa [hx] using this
      · linarith [hq x hx, hle (x v) y]

/-- **A star-shaped plumbing is negative definite exactly when its orbifold Euler number is
negative**; the arms are the expansions with `k_j ≥ 2`. -/
theorem isNegativeDefinite_iff (h : IsStar b Γ v L) (hL : ∀ l ∈ L, ∀ k ∈ l, 2 ≤ k) :
    Γ.IsNegativeDefinite ↔ euler b L < 0 := by
  have hiff := forall_lt_zero_iff h hL 0
  rw [add_zero] at hiff
  rw [← hiff, Graph.IsNegativeDefinite, posDef_iff_dotProduct_mulVec]
  have hsymm : (-(Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, ← transpose_map,
      (Graph.linkingMatrix_isSymm Γ).eq]
  refine Iff.trans (and_iff_right hsymm) ?_
  simp [neg_mulVec]

/-- The numerator and the denominator of a continued fraction. -/
theorem chainPair_eq (l : List ℤ) : chainPair l = (Greene.num l, Greene.den l) := by
  induction l with
  | nil => simp [chainPair]
  | cons x l ih => simp [chainPair, ih, Greene.num_cons, Greene.den_cons]

/-- Minus the linking matrix of the chain of an arm. -/
def chainBlock {n : ℕ} (k : Fin (n + 1) → ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  of fun i j ↦ if i = j then (k i : ℚ) else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0

/-- Its determinant is the numerator of the continued fraction. -/
theorem det_chainBlock {n : ℕ} (k : Fin (n + 1) → ℤ) :
    (chainBlock k).det = ((chainPair (List.ofFn k)).1 : ℚ) := by
  rw [chainPair_eq, ← Greene.det_chainMatrix, Int.cast_det,
    ← det_submatrix_equiv_self (finCongr (List.length_ofFn (f := k))) (chainBlock k)]
  congr 1
  ext i j
  simp only [chainBlock, Greene.chainMatrix, submatrix_apply, of_apply, map_apply,
    EmbeddingLike.apply_eq_iff_eq, List.get_ofFn]
  split_ifs <;> first | rfl | simp_all

/-- The first entry of its inverse is the inverse of the continued fraction. -/
theorem inv_chainBlock {n : ℕ} (k : Fin (n + 1) → ℤ) :
    (chainBlock k)⁻¹ 0 0 = (chainFraction (List.ofFn k))⁻¹ := by
  have h : ((chainBlock k).submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det =
      ((chainPair (List.ofFn k)).2 : ℚ) := by
    cases n with
    | zero => simp [chainPair]
    | succ n =>
      rw [List.ofFn_succ, chainPair, ← det_chainBlock]
      congr 1
      ext i j
      simp [chainBlock]
  rw [inv_def, Ring.inverse_eq_inv', det_chainBlock, Matrix.smul_apply,
    adjugate_fin_succ_eq_det_submatrix, h, chainFraction, inv_div]
  simp [div_eq_inv_mul]

/-- The linking matrix of a graph with the chain of an arm attached, in blocks. -/
theorem submatrix_attachChain {n : ℕ} (Γ : Graph s) (v : Fin s) (k : Fin (n + 1) → ℤ) :
    (-(Γ.attachChain v (-k)).linkingMatrix.map (Int.cast : ℤ → ℚ)).submatrix finSumFinEquiv
        finSumFinEquiv =
      fromBlocks (-Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) (-single v 0 1) (-single 0 v 1)
        (chainBlock k) := by
  classical
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [Graph.linkingMatrix, Graph.adj_attachChain_castAdd_castAdd,
      Graph.weight_attachChain_castAdd]
  · simp [Graph.linkingMatrix, Graph.adj_attachChain_castAdd_natAdd, Graph.castAdd_ne_natAdd,
      single, eq_comm]
  · simp [Graph.linkingMatrix, Graph.adj_attachChain_castAdd_natAdd,
      SimpleGraph.adj_comm _ (Fin.natAdd s i), (Graph.castAdd_ne_natAdd _ _).symm, single, eq_comm,
      and_comm]
  · simp [Graph.linkingMatrix, Graph.adj_attachChain_natAdd_natAdd,
      Graph.weight_attachChain_natAdd, chainBlock]
    split_ifs <;> simp

/-- The determinant of the linking matrix of a star, with a rational number `t` added to the weight
of the centre. -/
theorem det_sub_single (h : IsStar b Γ v L) (hL : ∀ l ∈ L, ∀ k ∈ l, 2 ≤ k) (t : ℚ) :
    (-Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) - single v v t).det =
      -(euler b L + t) * (L.map fun l ↦ ((chainPair l).1 : ℚ)).prod := by
  induction h generalizing t with
  | point =>
    rw [det_fin_one]
    simp [Graph.linkingMatrix, euler]
    ring
  | @arm s Γ v L n k h ih =>
    have hc := (armForm_le (k := k) fun j ↦ hL _ List.mem_cons_self _ (List.mem_ofFn.2 ⟨j, rfl⟩)).1
    have hdet : (chainBlock k).det ≠ 0 := by
      rw [det_chainBlock]
      intro h0
      rw [chainFraction, h0, zero_div] at hc
      linarith
    have hinv := (isUnit_iff_isUnit_det _).2 (IsUnit.mk0 _ hdet)
    have := hinv.invertible
    have hblock : (-(Γ.attachChain v (-k)).linkingMatrix.map (Int.cast : ℤ → ℚ) -
          single (Fin.castAdd (n + 1) v) (Fin.castAdd (n + 1) v) t).submatrix finSumFinEquiv
          finSumFinEquiv =
        fromBlocks (-Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) - single v v t) (-single v 0 1)
          (-single 0 v 1) (chainBlock k) := by
      rw [submatrix_sub, Pi.sub_apply, Pi.sub_apply, submatrix_attachChain]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [single, (Graph.castAdd_ne_natAdd _ _)]
    have hschur : (-single v 0 1 : Matrix (Fin s) (Fin (n + 1)) ℚ) * ⅟(chainBlock k) *
        (-single 0 v 1 : Matrix (Fin (n + 1)) (Fin s) ℚ) =
          single v v (chainFraction (List.ofFn k))⁻¹ := by
      rw [← inv_chainBlock, invOf_eq_nonsing_inv, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg,
        neg_neg]
      simp
    rw [← det_submatrix_equiv_self finSumFinEquiv, hblock, det_fromBlocks₂₂, hschur, sub_sub,
      ← single_add, ih fun l hl ↦ hL l (List.mem_cons_of_mem _ hl), det_chainBlock, euler, euler,
      List.map_cons, List.map_cons, List.sum_cons, List.prod_cons]
    ring

/-- **The order of the first homology** of a star-shaped plumbing is `|b₁ ⋯ b_n e|`. -/
theorem natAbs_det_linkingMatrix (h : IsStar b Γ v L) (hL : ∀ l ∈ L, ∀ k ∈ l, 2 ≤ k) :
    (Γ.linkingMatrix.det.natAbs : ℚ) =
      |(L.map fun l ↦ ((chainPair l).1 : ℚ)).prod * euler b L| := by
  have hdet := det_sub_single h hL 0
  rw [single_zero, sub_zero, add_zero, det_neg] at hdet
  have habs := congrArg abs hdet
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, neg_mul, abs_neg, mul_comm] at habs
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
  exact habs

/-- **The Brieskorn spheres**: a negative definite star-shaped plumbing bounds an integral homology
sphere exactly when `b₁ ⋯ b_n e = -1`. -/
theorem natAbs_det_eq_one_iff (h : IsStar b Γ v L) (hL : ∀ l ∈ L, ∀ k ∈ l, 2 ≤ k)
    (hΓ : Γ.IsNegativeDefinite) :
    Γ.linkingMatrix.det.natAbs = 1 ↔
      (L.map fun l ↦ ((chainPair l).1 : ℚ)).prod * euler b L = -1 := by
  have hpos : 0 < (L.map fun l ↦ ((chainPair l).1 : ℚ)).prod := by
    refine List.prod_pos fun x hx ↦ ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    rw [chainPair_eq]
    exact_mod_cast Greene.num_pos l (hL l hl)
  have hneg := mul_neg_of_pos_of_neg hpos ((isNegativeDefinite_iff h hL).1 hΓ)
  rw [← Nat.cast_inj (R := ℚ), natAbs_det_linkingMatrix h hL, abs_of_neg hneg, Nat.cast_one,
    neg_eq_iff_eq_neg]

/-- The plumbing of the Brieskorn sphere `Σ(2, 3, 7)` has `e = -1 / 42`, that of the Poincaré sphere
`Σ(2, 3, 5)` has `e = -1 / 30`. -/
theorem euler_examples :
    euler (-1) [[2], [3], [7]] = -1 / 42 ∧ euler (-2) [[2], [2, 2], [2, 2, 2, 2]] = -1 / 30 := by
  norm_num [euler, chainFraction, chainPair]

end Checks.StarShaped
