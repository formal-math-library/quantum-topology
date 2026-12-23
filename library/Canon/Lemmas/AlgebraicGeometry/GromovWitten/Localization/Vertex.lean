/-
The vertex contributions of torus localisation as functions of the weights and of the flags.
-/
import Canon.AlgebraicGeometry.GromovWitten.Localization
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Degree
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Naturality
import Mathlib.Data.Fintype.BigOperators

/-!
# Vertex contributions

A vertex contribution times the weights `u_j` of its nodes and the degrees `ν_j` of the covers is a
function of the flag parameters `z_j = u_j / ν_j`.  It is natural in the field, symmetric in the
flags and homogeneous of degree the number of flags in the weights and the flag parameters together.
Outside the two unstable conventions it is a power of the product of the weights times the inverses
of the flag parameters times a polynomial in these inverses of degree at most `3g - 3 + m`.

## Main definitions

* `GromovWitten.vertexPolynomial`: that polynomial.

## Main results

* `GromovWitten.prod_mul_vertexContribution`: the weights and degrees times the contribution.
* `GromovWitten.map_vertex`, `GromovWitten.vertex_comp_equiv`.
* `GromovWitten.vertex_eq_polynomial`, `GromovWitten.totalDegree_vertexPolynomial_le`.
* `GromovWitten.vertex_smul`: homogeneity.
-/

noncomputable section

open Finset

namespace GromovWitten

/-! ### The three dual Hodge polynomials -/

section Ring

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The integral against three dual Hodge polynomials is a sum over triples of Chern classes. -/
theorem hodgeIntegral_prod_dualHodgePolynomial_eq_sum (g : ℕ) (d : Multiset ℕ) (w : Fin 3 → R) :
    hodgeIntegral g d (∏ i, dualHodgePolynomial g (w i)) =
      ∑ i ∈ range (g + 1), ∑ j ∈ range (g + 1), ∑ k ∈ range (g + 1),
        (-1) ^ (i + j + k) * (w 0 ^ (g - i) * w 1 ^ (g - j) * w 2 ^ (g - k)) *
          hodgeIntegral g d (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k) := by
  rw [Fin.prod_univ_three]
  simp only [dualHodgePolynomial, sum_mul, mul_sum, hodgeIntegral_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine (sum_congr rfl fun i _ => sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [← hodgeIntegral_C_mul]
  congr 1
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

omit [Algebra ℚ R] in
/-- The product of three Chern classes has the sum of their degrees. -/
theorem isWeightedHomogeneous_X_mul_X_mul_X (i j k : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (id : ℕ → ℕ)
      (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k : MvPolynomial ℕ R) (i + j + k) :=
  ((MvPolynomial.isWeightedHomogeneous_X R id i).mul
    (MvPolynomial.isWeightedHomogeneous_X R id j)).mul
      (MvPolynomial.isWeightedHomogeneous_X R id k)

/-- Above the dimension the integral against three dual Hodge polynomials vanishes. -/
theorem hodgeIntegral_prod_dualHodgePolynomial_eq_zero (g : ℕ) (d : Multiset ℕ) (w : Fin 3 → R)
    (h : 3 * g + d.card < d.sum + 3) :
    hodgeIntegral g d (∏ i, dualHodgePolynomial g (w i)) = 0 := by
  rw [hodgeIntegral_prod_dualHodgePolynomial_eq_sum]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  rw [hodgeIntegral_eq_zero g d (isWeightedHomogeneous_X_mul_X_mul_X i j k) (by omega), mul_zero]

/-- In the top degree of the classes `ψ` the Hodge classes only contribute the weights. -/
theorem hodgeIntegral_prod_dualHodgePolynomial_eq_psiIntegral {g : ℕ} {d : Multiset ℕ}
    (h : d.sum + 3 = 3 * g + d.card) (w : Fin 3 → R) :
    hodgeIntegral g d (∏ i, dualHodgePolynomial g (w i)) =
      (w 0 * w 1 * w 2) ^ g * algebraMap ℚ R (psiIntegral g d) := by
  have h0 : ∀ i j k, i + j + k ≠ 0 → hodgeIntegral g d
      (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k : MvPolynomial ℕ R) = 0 :=
    fun i j k hk => hodgeIntegral_eq_zero g d (isWeightedHomogeneous_X_mul_X_mul_X i j k) (by omega)
  rw [hodgeIntegral_prod_dualHodgePolynomial_eq_sum,
    sum_eq_single 0 (fun i _ hi => sum_eq_zero fun j _ => sum_eq_zero fun k _ => by
      rw [h0 i j k (by omega), mul_zero]) (by simp),
    sum_eq_single 0 (fun j _ hj => sum_eq_zero fun k _ => by
      rw [h0 0 j k (by omega), mul_zero]) (by simp),
    sum_eq_single 0 (fun k _ hk => by rw [h0 0 0 k (by omega), mul_zero]) (by simp),
    ← mul_one (_ * _ * MvPolynomial.X 0)]
  simp only [mul_assoc, hodgeIntegral_X_zero_mul, hodgeIntegral_one]
  simp [mul_pow, mul_assoc]

/-- **The integral against three dual Hodge polynomials is homogeneous** in the weights, of
degree `∑ d + 3 - n`. -/
theorem hodgeIntegral_prod_dualHodgePolynomial_mul (g : ℕ) (d : Multiset ℕ) (w : Fin 3 → R)
    (c : R) :
    c ^ d.card * hodgeIntegral g d (∏ i, dualHodgePolynomial g (c * w i)) =
      c ^ (d.sum + 3) * hodgeIntegral g d (∏ i, dualHodgePolynomial g (w i)) := by
  simp only [hodgeIntegral_prod_dualHodgePolynomial_eq_sum, mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [mem_range] at hi hj hk
  by_cases hdim : d.sum + (i + j + k) + 3 = 3 * g + d.card
  · have e : d.sum + 3 = (g - i) + (g - j) + (g - k) + d.card := by omega
    simp only [e, mul_pow, pow_add]
    ring
  · rw [hodgeIntegral_eq_zero g d (isWeightedHomogeneous_X_mul_X_mul_X i j k) hdim]
    simp

end Ring

/-! ### The vertex -/

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Without marked points the marked vertex contribution is the vertex contribution of lines covered
once, times their weights. -/
theorem markedVertexContribution_unmarked (g : ℕ) (w : Fin 3 → K) {m : ℕ} (z : Fin m → K) :
    markedVertexContribution g w z 0 =
      (∏ j, z j) * vertexContribution g w fun j => (z j, 1) :=
  if_pos rfl

/-- The marked vertex contribution without marked points, written out. -/
theorem vertex_eq_ite (g : ℕ) (w : Fin 3 → K) {m : ℕ} (z : Fin m → K) :
    markedVertexContribution g w z 0 =
      if g = 0 ∧ m = 1 then ∏ j, z j
      else if g = 0 ∧ m = 2 then (∏ i, w i) * (∏ j, (z j)⁻¹) / ∑ j, (z j)⁻¹
      else (∏ i, w i) ^ ((m : ℤ) - 1) *
        ∑ k : Fin m → Fin (3 * g + m + 1), (∏ j, (z j)⁻¹ ^ ((k j : ℕ) + 1)) *
          hodgeIntegral g (univ.val.map fun j => (k j : ℕ)) (∏ i, dualHodgePolynomial g (w i)) := by
  rw [markedVertexContribution_unmarked, vertexContribution]
  split_ifs
  · simp
  · rw [← mul_div_assoc, mul_left_comm, ← prod_mul_distrib]
    refine congrArg₂ _ (congrArg _ (prod_congr rfl fun j _ => ?_)) (by simp)
    rcases eq_or_ne (z j) 0 with h0 | h0
    · simp [h0]
    · field_simp
  · rw [mul_left_comm, mul_sum]
    refine congrArg _ (sum_congr rfl fun k _ => ?_)
    rw [← mul_assoc, ← prod_mul_distrib]
    refine congrArg (· * _) (prod_congr rfl fun j _ => ?_)
    rcases eq_or_ne (z j) 0 with h0 | h0
    · simp [h0]
    · rw [Nat.cast_one, one_pow, inv_pow, one_div, pow_succ (z j) ((k j : ℕ) + 1), mul_inv,
        mul_left_comm, mul_inv_cancel₀ h0, mul_one]

/-- A point at the end of one line. -/
theorem vertex_zero_one (w : Fin 3 → K) (z : Fin 1 → K) :
    markedVertexContribution 0 w z 0 = z 0 := by
  simp [markedVertexContribution_unmarked, vertexContribution]

/-- The node of two covers. -/
theorem vertex_zero_two (w : Fin 3 → K) {z : Fin 2 → K} (hz : ∀ j, z j ≠ 0) :
    markedVertexContribution 0 w z 0 = (w 0 * w 1 * w 2) / (z 0 + z 1) := by
  have h0 := hz 0
  have h1 := hz 1
  simp only [markedVertexContribution_unmarked, vertexContribution, Fin.prod_univ_three,
    Fin.prod_univ_two, Fin.sum_univ_two]
  simp
  field_simp
  ring

/-- Off the two conventions the vertex is a sum of Hodge integrals. -/
theorem vertex_eq_sum (g : ℕ) (w : Fin 3 → K) {m : ℕ} (z : Fin m → K)
    (h : g = 0 → m ≠ 1 ∧ m ≠ 2) :
    markedVertexContribution g w z 0 = (∏ i, w i) ^ ((m : ℤ) - 1) *
      ∑ k : Fin m → Fin (3 * g + m + 1), (∏ j, (z j)⁻¹ ^ ((k j : ℕ) + 1)) *
        hodgeIntegral g (univ.val.map fun j => (k j : ℕ)) (∏ i, dualHodgePolynomial g (w i)) := by
  rw [vertex_eq_ite, if_neg fun hh => (h hh.1).1 hh.2, if_neg fun hh => (h hh.1).2 hh.2]

/-- **The weights of the nodes and the degrees of the covers times the vertex contribution** depend
on the quotients of the weights by the degrees alone. -/
theorem prod_mul_vertexContribution (g : ℕ) (w : Fin 3 → K) {m : ℕ} {flag : Fin m → K × ℕ}
    (h : ∀ j, (flag j).1 ≠ 0 ∧ (flag j).2 ≠ 0) :
    (∏ j, (flag j).1 * ((flag j).2 : K)) * vertexContribution g w flag =
      markedVertexContribution g w (fun j => (flag j).1 / ((flag j).2 : K)) 0 := by
  have := algebraRat.charZero K
  have h2 : ∀ j, ((flag j).2 : K) ≠ 0 := fun j => Nat.cast_ne_zero.2 (h j).2
  by_cases h01 : g = 0 ∧ m = 1
  · obtain ⟨rfl, rfl⟩ := h01
    have b := h2 0
    rw [vertex_zero_one]
    simp [vertexContribution]
    field_simp
  by_cases h02 : g = 0 ∧ m = 2
  · obtain ⟨rfl, rfl⟩ := h02
    rw [vertex_zero_two w fun j => div_ne_zero (h j).1 (h2 j)]
    have a0 := (h 0).1
    have a1 := (h 1).1
    have b0 := h2 0
    have b1 := h2 1
    simp only [vertexContribution, Fin.prod_univ_three, Fin.prod_univ_two, Fin.sum_univ_two]
    simp
    field_simp
    ring
  rw [vertex_eq_sum g w _ fun hg => ⟨fun hm => h01 ⟨hg, hm⟩, fun hm => h02 ⟨hg, hm⟩⟩,
    vertexContribution, if_neg h01, if_neg h02, mul_left_comm, mul_sum]
  refine congrArg _ (sum_congr rfl fun k _ => ?_)
  rw [← mul_assoc, ← prod_mul_distrib]
  refine congrArg (· * _) (prod_congr rfl fun j _ => ?_)
  have a := (h j).1
  have b := h2 j
  rw [inv_div, div_pow]
  field_simp
  ring

/-- **A field homomorphism carries a vertex** to that of the images. -/
theorem map_vertexContribution {L : Type*} [Field L] [Algebra ℚ L] (φ : K →+* L) (g : ℕ)
    (w : Fin 3 → K) {m : ℕ} (flag : Fin m → K × ℕ) :
    φ (vertexContribution g w flag) =
      vertexContribution g (fun i => φ (w i)) fun j => (φ (flag j).1, (flag j).2) := by
  unfold vertexContribution
  split_ifs <;>
    simp [map_prod, map_sum, map_zpow₀, map_hodgeIntegral, map_dualHodgePolynomial]

/-- A field homomorphism carries a vertex, as a function of the flag parameters, to that of the
images. -/
theorem map_vertex {L : Type*} [Field L] [Algebra ℚ L] (φ : K →+* L) (g : ℕ)
    (w : Fin 3 → K) {m : ℕ} (z : Fin m → K) :
    φ (markedVertexContribution g w z 0) =
      markedVertexContribution g (fun i => φ (w i)) (fun j => φ (z j)) 0 := by
  rw [markedVertexContribution_unmarked, markedVertexContribution_unmarked, map_mul, map_prod,
    map_vertexContribution]

/-- **The numbering of the flags does not matter.** -/
theorem vertexContribution_comp_equiv (g : ℕ) (w : Fin 3 → K) {m m' : ℕ} (e : Fin m ≃ Fin m')
    (flag : Fin m' → K × ℕ) :
    vertexContribution g w (fun j => flag (e j)) = vertexContribution g w flag := by
  obtain rfl : m = m' := by simpa using Fintype.card_congr e
  simp only [vertexContribution, e.prod_comp fun j => (((flag j).2 : K) ^ 2)⁻¹,
    e.prod_comp fun j => ((flag j).1 ^ 2)⁻¹, e.sum_comp fun j => ((flag j).2 : K) / (flag j).1]
  congr 3
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun k => ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · exact Fintype.prod_equiv e _ _ fun j => by simp
  · refine congrArg (fun s => hodgeIntegral g s _) ?_
    conv_rhs => rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]
    simp [Function.comp_def]

/-- The numbering of the flag parameters does not matter. -/
theorem vertex_comp_equiv (g : ℕ) (w : Fin 3 → K) {m m' : ℕ} (e : Fin m ≃ Fin m')
    (z : Fin m' → K) :
    markedVertexContribution g w (fun j => z (e j)) 0 = markedVertexContribution g w z 0 := by
  rw [markedVertexContribution_unmarked, markedVertexContribution_unmarked, e.prod_comp z,
    vertexContribution_comp_equiv g w e fun j => (z j, 1)]

/-- The polynomial in the inverse flag parameters of a vertex of genus `g` with `m` flags. -/
def vertexPolynomial (g : ℕ) (w : Fin 3 → K) (m : ℕ) : MvPolynomial (Fin m) K :=
  ∑ k ∈ Fintype.piFinset fun _ : Fin m => range (3 * g + m + 1),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k)
      (hodgeIntegral g (univ.val.map k) (∏ i, dualHodgePolynomial g (w i)))

/-- **The vertex polynomial has degree at most `3g - 3 + m`.** -/
theorem totalDegree_vertexPolynomial_le (g : ℕ) (w : Fin 3 → K) (m : ℕ) :
    (vertexPolynomial g w m).totalDegree ≤ 3 * g + m - 3 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
  by_cases h : hodgeIntegral g (univ.val.map k) (∏ i, dualHodgePolynomial g (w i)) = 0
  · rw [h, map_zero, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  · rw [MvPolynomial.totalDegree_monomial _ h, Finsupp.sum_fintype _ _ fun _ => rfl]
    have : (univ.val.map k).sum = ∑ j, k j := rfl
    have hle : ¬3 * g + (univ.val.map k).card < (univ.val.map k).sum + 3 := fun hlt =>
      h (hodgeIntegral_prod_dualHodgePolynomial_eq_zero g _ w hlt)
    rw [Multiset.card_map, Finset.card_val, card_univ, Fintype.card_fin] at hle
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    omega

/-- The value of the vertex polynomial. -/
theorem eval_vertexPolynomial (g : ℕ) (w : Fin 3 → K) (m : ℕ) (x : Fin m → K) :
    MvPolynomial.eval x (vertexPolynomial g w m) =
      ∑ k : Fin m → Fin (3 * g + m + 1), (∏ j, x j ^ (k j : ℕ)) *
        hodgeIntegral g (univ.val.map fun j => (k j : ℕ))
          (∏ i, dualHodgePolynomial g (w i)) := by
  rw [vertexPolynomial, map_sum]
  refine (Finset.sum_nbij (fun k j => (k j : ℕ)) (fun k _ => ?_) (fun k _ l _ h => ?_)
    (fun k hk => ?_) fun k _ => ?_).symm
  · exact Fintype.mem_piFinset.2 fun j => mem_range.2 (k j).isLt
  · funext j
    exact Fin.ext (congrFun h j)
  · have hk' := Fintype.mem_piFinset.1 hk
    exact ⟨fun j => ⟨k j, mem_range.1 (hk' j)⟩, Finset.mem_coe.2 (mem_univ _), rfl⟩
  · rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun j => pow_zero _, mul_comm]
    simp

/-- **Off the two conventions a vertex is polynomial** in the inverse flag parameters, up to their
product and a power of the product of the weights. -/
theorem vertex_eq_polynomial (g : ℕ) (w : Fin 3 → K) {m : ℕ} (z : Fin m → K)
    (h : g = 0 → m ≠ 1 ∧ m ≠ 2) :
    markedVertexContribution g w z 0 = (∏ i, w i) ^ ((m : ℤ) - 1) * (∏ j, (z j)⁻¹) *
      MvPolynomial.eval (fun j => (z j)⁻¹) (vertexPolynomial g w m) := by
  rw [vertex_eq_sum g w z h, eval_vertexPolynomial]
  simp only [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [pow_succ, prod_mul_distrib]
  ring

/-- **A stable vertex is polynomial** in the inverse flag parameters. -/
theorem vertex_eq_polynomial_of_stable (g : ℕ) (w : Fin 3 → K) {m : ℕ}
    (z : Fin m → K) (h : 2 < 2 * g + m) :
    markedVertexContribution g w z 0 = (∏ i, w i) ^ ((m : ℤ) - 1) * (∏ j, (z j)⁻¹) *
      MvPolynomial.eval (fun j => (z j)⁻¹) (vertexPolynomial g w m) :=
  vertex_eq_polynomial g w z fun hg => ⟨by omega, by omega⟩

/-- **A vertex is homogeneous of degree the number of flags** in the weights and the flag
parameters together. -/
theorem vertex_smul (g : ℕ) (w : Fin 3 → K) {m : ℕ} (z : Fin m → K) {c : K} (hc : c ≠ 0) :
    markedVertexContribution g (fun i => c * w i) (fun j => c * z j) 0 =
      c ^ m * markedVertexContribution g w z 0 := by
  have hw : (∏ i, c * w i) = c ^ 3 * ∏ i, w i := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  by_cases h1 : g = 0 ∧ m = 1
  · obtain ⟨rfl, rfl⟩ := h1
    rw [vertex_zero_one, vertex_zero_one, pow_one]
  by_cases h2 : g = 0 ∧ m = 2
  · obtain ⟨rfl, rfl⟩ := h2
    rw [markedVertexContribution_unmarked, markedVertexContribution_unmarked]
    simp only [vertexContribution, hw, Fin.prod_univ_three, Fin.prod_univ_two, Fin.sum_univ_two]
    simp
    field_simp
  · rw [vertex_eq_sum _ _ _ fun hg => ⟨fun hm => h1 ⟨hg, hm⟩, fun hm => h2 ⟨hg, hm⟩⟩,
      vertex_eq_sum _ _ _ fun hg => ⟨fun hm => h1 ⟨hg, hm⟩, fun hm => h2 ⟨hg, hm⟩⟩, hw, mul_zpow,
      mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have e := hodgeIntegral_prod_dualHodgePolynomial_mul g (univ.val.map fun j => (k j : ℕ)) w c
    rw [Multiset.card_map, Finset.card_val, card_univ, Fintype.card_fin] at e
    have ez : (∏ j, (c * z j)⁻¹ ^ ((k j : ℕ) + 1)) =
        (c ^ ((univ.val.map fun j => (k j : ℕ)).sum + m))⁻¹ *
          ∏ j, (z j)⁻¹ ^ ((k j : ℕ) + 1) := by
      simp only [mul_inv, mul_pow, prod_mul_distrib, inv_pow]
      rw [prod_inv_distrib, prod_pow_eq_pow_sum, sum_add_distrib, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
      rfl
    have ec : (c ^ 3) ^ ((m : ℤ) - 1) = c ^ (3 * m) / c ^ 3 := by
      rw [zpow_sub₀ (pow_ne_zero _ hc), zpow_natCast, zpow_one, ← pow_mul]
    rw [ez, ec, eq_div_of_mul_eq (pow_ne_zero _ hc) ((mul_comm _ _).trans e)]
    generalize (univ.val.map fun j => (k j : ℕ)).sum = s
    field_simp
    ring

end GromovWitten
