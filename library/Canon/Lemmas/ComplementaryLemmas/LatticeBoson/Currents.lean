import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.AffineAction
import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.Classification
import Canon.Lemmas.Lie.Sl2TraceBasis

/-!
# The currents of the lattice of `sl₂`

The vertex operators of the vectors of square length two and the current of the lattice `√2 ℤ` form
the affine Lie algebra of `sl₂` at level one.
-/

open MvPolynomial VertexOperator VertexOperator.Local BosonFock
open LieAlgebra LieAlgebra.SpecialLinear LieAlgebra.Sl2Chevalley

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.LatticeBoson

section Products

variable (N : ℕ) [NeZero N]

/-- The products of two vertex operators. -/
theorem coe_ncoeff_vertexState_vertexState (i k : ℤ) (j : ℕ) :
    (ncoeff (action N 0 (vertexState N k)) (-1 - 2 * N * k * i - j) (vertexState N i) : FockSum) =
      Finsupp.single (2 * N * (i + k)) (creation (k * root N) j) := by
  have hN := two_mul_ne_zero' N
  rw [coe_ncoeff_action_vertexState, vertexState, vertexMode_single, cocycle,
    if_pos (dvd_mul_right _ _), one_smul, mul_assoc _ k (2 * N * i), Int.mul_ediv_cancel_left _ hN,
    show -(-1 - 2 * N * k * i - j) - 1 - k * (2 * N * i) = (j : ℤ) by ring, ← mul_add, expMode_one,
    intCast_div_root]

theorem ncoeff_vertexState_currentState (n : ℕ) (i : ℤ) :
    ncoeff (action N 0 (vertexState N i)) n (currentState N) =
      if n = 0 then -(i * root N : ℂ) • vertexState N i else 0 := by
  have h := vertex_current (isRepresentation_action N 0) i n (-1) (latticeAlgebra N).vacuum
  rw [← field_latticeAlgebra, (latticeAlgebra N).ncoeff_neg_one_vacuum,
    (latticeAlgebra N).ncoeff_vacuum_of_nonneg _ _ n.cast_nonneg, map_zero, zero_sub] at h
  rw [← field_latticeAlgebra, h]
  split_ifs with hn
  · rw [hn, Nat.cast_zero, zero_add, (latticeAlgebra N).ncoeff_neg_one_vacuum, neg_smul]
  · rw [(latticeAlgebra N).ncoeff_vacuum_of_nonneg _ _ (by omega), smul_zero, neg_zero]

end Products

/-- The currents of `sl₂`. -/
def current : sl (Fin 2) ℂ →ₗ[ℂ] sector 1 0 where
  toFun x := x.1 0 1 • vertexState 1 1 + x.1 1 0 • vertexState 1 (-1) +
    (x.1 0 0 * root 1) • currentState 1
  map_add' x y := by
    have h (i j) : (x + y).1 i j = x.1 i j + y.1 i j := rfl
    rw [h, h, h]
    module
  map_smul' c x := by
    have h (i j) : (c • x).1 i j = c * x.1 i j := rfl
    rw [h, h, h, RingHom.id_apply]
    module

theorem current_apply (x : sl (Fin 2) ℂ) : current x = x.1 0 1 • vertexState 1 1 +
    x.1 1 0 • vertexState 1 (-1) + (x.1 0 0 * root 1) • currentState 1 := rfl

theorem root_one_sq : root 1 ^ 2 = 2 := by
  rw [root_sq]
  norm_num

theorem val_zero_zero_lie (x y : sl (Fin 2) ℂ) :
    ⁅x, y⁆.1 0 0 = x.1 0 1 * y.1 1 0 - x.1 1 0 * y.1 0 1 := by
  change (x.1 * y.1 - y.1 * x.1) 0 0 = _
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

theorem val_zero_one_lie (x y : sl (Fin 2) ℂ) :
    ⁅x, y⁆.1 0 1 = 2 * (x.1 0 0 * y.1 0 1 - x.1 0 1 * y.1 0 0) := by
  change (x.1 * y.1 - y.1 * x.1) 0 1 = _
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    val_one_one ℂ x, val_one_one ℂ y]
  ring

theorem val_one_zero_lie (x y : sl (Fin 2) ℂ) :
    ⁅x, y⁆.1 1 0 = 2 * (x.1 1 0 * y.1 0 0 - x.1 0 0 * y.1 1 0) := by
  change (x.1 * y.1 - y.1 * x.1) 1 0 = _
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    val_one_one ℂ x, val_one_one ℂ y]
  ring

theorem ncoeff_vertexState_self (n : ℕ) {i : ℤ} (hi : i ^ 2 = 1) :
    ncoeff (action 1 0 (vertexState 1 i)) n (vertexState 1 i) = 0 := by
  have h := ncoeff_vertexState_vertexState 1 i i (n + 3)
  rwa [if_neg (by omega), show -1 - 2 * (1 : ℕ) * i * i + (n + 3 : ℕ) = (n : ℤ) by
    push_cast
    linear_combination -2 * hi] at h

theorem creation_one (q : ℂ) : creation q 1 = q • X 0 := by
  have h := creation_succ q 0
  rwa [Nat.cast_zero, zero_add, one_smul, Finset.sum_range_one, Nat.sub_self, creation_zero,
    mul_one] at h

theorem ncoeff_vertexState_neg (n : ℕ) {i : ℤ} (hi : i ^ 2 = 1) :
    ncoeff (action 1 0 (vertexState 1 i)) n (vertexState 1 (-i)) =
      if n = 0 then (i * root 1) • currentState 1
        else if n = 1 then (latticeAlgebra 1).vacuum else 0 := by
  cases n with
  | zero =>
    have h := coe_ncoeff_vertexState_vertexState 1 (-i) i 1
    rw [show -1 - 2 * (1 : ℕ) * i * -i - (1 : ℕ) = ((0 : ℕ) : ℤ) by
      push_cast
      linear_combination 2 * hi, neg_add_cancel, mul_zero, creation_one, ← Finsupp.smul_single] at h
    exact Subtype.ext h
  | succ n =>
    have h := ncoeff_vertexState_vertexState 1 (-i) i n
    rw [show -1 - 2 * (1 : ℕ) * i * -i + n = ((n + 1 : ℕ) : ℤ) by
      push_cast
      linear_combination 2 * hi, neg_add_cancel, vertexState_zero] at h
    rw [h, if_neg n.succ_ne_zero]
    exact if_congr (by omega) rfl rfl

/-- The products of the currents. -/
theorem ncoeff_current_current (x y : sl (Fin 2) ℂ) (n : ℕ) :
    ncoeff (action 1 0 (current x)) n (current y) = if n = 0 then current ⁅x, y⁆
      else if n = 1 then traceForm ℂ x y • (latticeAlgebra 1).vacuum else 0 := by
  have h1 := ncoeff_vertexState_neg n (i := 1) (by norm_num)
  have h2 := ncoeff_vertexState_neg n (i := -1) (by norm_num)
  rw [neg_neg] at h2
  simp only [current_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, h1, h2, ncoeff_vertexState_self n (i := 1) (by norm_num),
    ncoeff_vertexState_self n (i := -1) (by norm_num), ncoeff_vertexState_currentState,
    ncoeff_currentState_vertexState, ncoeff_currentState_currentState, val_zero_zero_lie,
    val_zero_one_lie, val_one_zero_lie, traceForm_apply]
  have hr := root_one_sq
  rcases n with _ | _ | n
  · simp only [if_true, Int.cast_one, Int.cast_neg, zero_ne_one, if_false]
    match_scalars
    · ring
    · linear_combination (y.1 0 1 * x.1 0 0 - y.1 0 0 * x.1 0 1) * hr
    · linear_combination (y.1 0 0 * x.1 1 0 - y.1 1 0 * x.1 0 0) * hr
  · simp only [zero_add, one_ne_zero, if_false, if_true]
    match_scalars
    linear_combination y.1 0 0 * x.1 0 0 * hr
  · simp only [if_neg (show n + 1 + 1 ≠ 0 by omega), if_neg (show n + 1 + 1 ≠ 1 by omega),
      smul_zero, add_zero]

/-- The commutators of the modes of the currents in a representation. -/
theorem lie_current {M : Type*} [AddCommGroup M] [Module ℂ M]
    {YM : sector 1 0 →ₗ[ℂ] VertexOperator ℂ M} (hM : (latticeAlgebra 1).IsRepresentation YM)
    (x y : sl (Fin 2) ℂ) (m n : ℤ) :
    ⁅ncoeff (YM (current x)) m, ncoeff (YM (current y)) n⁆ = ncoeff (YM (current ⁅x, y⁆)) (m + n) +
      if m + n = 0 then (m * traceForm ℂ x y) • (1 : Module.End ℂ M) else 0 := by
  refine LinearMap.ext fun v => ?_
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    ncoeff_ncoeff hM.2, add_sub_cancel_left, LinearMap.add_apply]
  simp only [field_latticeAlgebra, ncoeff_current_current]
  rw [finsum_eq_finsetSum_of_support_subset (s := Finset.range 2) _ fun j hj => ?_]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, if_pos rfl, if_neg one_ne_zero, if_pos rfl,
      map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply, hM.1, Ring.choose_zero_right,
      Ring.choose_one_right, one_smul, Nat.cast_zero, Nat.cast_one, sub_zero, smul_smul]
    congr 1
    split_ifs with h h' h'
    · rfl
    · omega
    · omega
    · rw [LinearMap.zero_apply, smul_zero]
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra hj2
    refine hj ?_
    dsimp only
    rw [if_neg (by omega), if_neg (by omega), map_zero, map_zero, Pi.zero_apply,
      LinearMap.zero_apply, smul_zero]

theorem current_h : current (h ℂ) = root 1 • currentState 1 := by
  simp [current_apply, val_h]

theorem current_e : current (e ℂ) = vertexState 1 1 := by
  simp [current_apply, val_e]

theorem current_f : current (f ℂ) = vertexState 1 (-1) := by
  simp [current_apply, val_f]

/-- The currents generate the chiral algebra from the vacuum. -/
theorem eq_top_of_vacuum_mem {U : Submodule ℂ (sector 1 0)} (h0 : (latticeAlgebra 1).vacuum ∈ U)
    (hU : ∀ (x : sl (Fin 2) ℂ) (n : ℤ), ∀ v ∈ U, ncoeff (action 1 0 (current x)) n v ∈ U) :
    U = ⊤ := by
  have hv (i : ℤ) : vertexState 1 i ∈ U := by
    induction i using Int.induction_on with
    | zero => rwa [vertexState_zero]
    | succ i hi =>
      have h := ncoeff_vertexState_vertexState 1 i 1 0
      rw [if_pos rfl, ← current_e] at h
      exact h ▸ hU _ _ _ hi
    | pred i hi =>
      have h := ncoeff_vertexState_vertexState 1 (-i) (-1) 0
      rw [if_pos rfl, ← current_f] at h
      exact h ▸ hU _ _ _ hi
  have h : sector 1 0 ≤ U.map (sector 1 0).subtype :=
    sector_le_of_single_one_mem (fun j hj => by
      obtain ⟨i, rfl⟩ := exists_eq_of_cast_eq_zero 1 hj
      exact ⟨_, hv i, rfl⟩) fun n x _ ⟨w, hw, hx⟩ => by
        have h := hU ((root 1)⁻¹ • Sl2Chevalley.h ℂ) n w hw
        rw [map_smul, current_h, inv_smul_smul₀ (root_ne_zero 1)] at h
        exact ⟨_, h, hx ▸ coe_ncoeff_action_currentState 1 0 n w⟩
  refine (Submodule.eq_top_iff').2 fun v => ?_
  obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (h v.2)
  rwa [← Subtype.ext hwv]

end ComplementaryLemmas.LatticeBoson
