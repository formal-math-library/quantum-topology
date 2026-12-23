import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.Representation

/-!
# Vectors of given momentum

In a representation of the chiral algebra of a lattice, a vector which the positive modes of the
current kill generates, under the oscillators and the vertex operators, a copy of a sector.
-/

open MvPolynomial VertexOperator VertexOperator.Local BosonFock

noncomputable section

namespace ComplementaryLemmas.LatticeBoson

variable {N : ℕ} [NeZero N] {M : Type*} [AddCommGroup M] [Module ℂ M]
  {YM : sector N 0 →ₗ[ℂ] VertexOperator ℂ M}

theorem vertexState_zero : vertexState N 0 = (latticeAlgebra N).vacuum :=
  Subtype.ext (congrArg (Finsupp.single · 1) (mul_zero (2 * N : ℤ)))

/-- A vector of momentum `x` which the positive modes of the current kill. -/
def HasMomentum (YM : sector N 0 →ₗ[ℂ] VertexOperator ℂ M) (x : ℂ) (v : M) : Prop :=
  ncoeff (YM (currentState N)) 0 v = x • v ∧ ∀ n : ℤ, 0 < n → ncoeff (YM (currentState N)) n v = 0

theorem HasMomentum.recursion (hM : (latticeAlgebra N).IsRepresentation YM) {x : ℂ} {v : M}
    (hv : HasMomentum YM x v) (i n : ℤ) :
    (-n - i * root N * x : ℂ) • ncoeff (YM (vertexState N i)) (n - 1) v = (i * root N : ℂ) •
      ∑ᶠ l : ℕ, ncoeff (YM (currentState N)) (-1 - l)
        (ncoeff (YM (vertexState N i)) (n + l) v) := by
  have h := vertex_derivative hM i n v
  rw [finsum_eq_single (fun l : ℕ => ncoeff (YM (vertexState N i)) (n - 1 - l)
    (ncoeff (YM (currentState N)) l v)) 0 fun l hl => by
      rw [hv.2 l (by omega), map_zero], Nat.cast_zero, sub_zero, hv.1, map_smul] at h
  rw [sub_smul, h, smul_add, smul_smul, add_sub_cancel_right]

/-- The last mode of a vertex operator which does not kill a vector of given momentum. -/
theorem HasMomentum.eq_of_forall (hM : (latticeAlgebra N).IsRepresentation YM) {x : ℂ} {v : M}
    (hv : HasMomentum YM x v) {i n : ℤ} (hn : ncoeff (YM (vertexState N i)) n v ≠ 0) :
    ∃ m, n ≤ m ∧ i * root N * x = -(m + 1 : ℤ) := by
  obtain ⟨K, hK⟩ := exists_ncoeff_eq_zero (YM (vertexState N i)) v
  obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ncoeff (YM (vertexState N i)) n v ≠ 0)
    ⟨K, fun n hn => by
      by_contra h
      exact hn (hK n (by omega))⟩ ⟨n, hn⟩
  refine ⟨m, hmax n hn, ?_⟩
  have h := hv.recursion hM i (m + 1)
  rw [finsum_eq_zero_of_forall_eq_zero fun l => ?_, smul_zero, add_sub_cancel_right] at h
  · have h' := (smul_eq_zero.1 h).resolve_right hm
    push_cast at h' ⊢
    linear_combination -h'
  · by_cases h' : ncoeff (YM (vertexState N i)) (m + 1 + l) v = 0
    · rw [h', map_zero]
    · have := hmax _ h'
      omega

/-- The momenta are multiples of the shortest one. -/
theorem HasMomentum.exists_int (hM : (latticeAlgebra N).IsRepresentation YM) {x : ℂ} {v : M}
    (hv : HasMomentum YM x v) (hv0 : v ≠ 0) : ∃ s : ℤ, x = s / root N := by
  suffices h : ∃ i ∈ ({1, -1} : Set ℤ), ∃ n, ncoeff (YM (vertexState N i)) n v ≠ 0 by
    obtain ⟨i, hi, n, hn⟩ := h
    obtain ⟨m, -, hm⟩ := hv.eq_of_forall hM hn
    rcases hi with rfl | rfl
    · refine ⟨-(m + 1), ?_⟩
      rw [eq_div_iff (root_ne_zero N)]
      push_cast at hm ⊢
      linear_combination hm
    · refine ⟨m + 1, ?_⟩
      rw [eq_div_iff (root_ne_zero N)]
      push_cast at hm ⊢
      linear_combination -hm
  by_contra! h
  have h1 : ∀ n, ncoeff (YM (vertexState N 1)) n v = 0 := h 1 (Set.mem_insert _ _)
  have h2 : ∀ n, ncoeff (YM (vertexState N (-1))) n v = 0 :=
    h (-1) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h3 := ncoeff_vertexState_vertexState N (-1) 1 0
  rw [if_pos rfl, neg_add_cancel, vertexState_zero] at h3
  have h4 := LinearMap.congr_fun (hM.1 (-1)) v
  rw [← h3, ← field_latticeAlgebra, field_ncoeff hM.2, ncoeff_product, commutatorExpansion_apply,
    expansion, expansion, finsum_eq_zero_of_forall_eq_zero fun j => by rw [h2, map_zero, smul_zero],
    finsum_eq_zero_of_forall_eq_zero fun j => by rw [h1, map_zero, smul_zero], smul_zero, sub_zero,
    if_pos rfl] at h4
  exact hv0 h4.symm

/-- The modes of a vertex operator after the last one that does not kill the vector. -/
theorem HasMomentum.vertex_eq_zero (hM : (latticeAlgebra N).IsRepresentation YM) {s : ℤ} {v : M}
    (hv : HasMomentum YM (s / root N) v) {i n : ℤ} (hn : -i * s ≤ n) :
    ncoeff (YM (vertexState N i)) n v = 0 := by
  by_contra h
  obtain ⟨m, hm, hm'⟩ := hv.eq_of_forall hM h
  rw [mul_assoc, mul_div_cancel₀ _ (root_ne_zero N)] at hm'
  have h' : i * s = -(m + 1) := by exact_mod_cast hm'
  linarith

/-- The modes of a vertex operator on a vector of given momentum are polynomials in the
oscillators. -/
theorem HasMomentum.vertex_eq (hM : (latticeAlgebra N).IsRepresentation YM) {s : ℤ} {v : M}
    (hv : HasMomentum YM (s / root N) v) {φ : Fock →ₐ[ℂ] Module.End ℂ M}
    (hφ : ∀ j : ℕ, φ (X j) = ncoeff (YM (currentState N)) (-1 - j)) (i : ℤ) (p : ℕ) :
    ncoeff (YM (vertexState N i)) (-i * s - 1 - p) v =
      φ (creation (i * root N) p) (ncoeff (YM (vertexState N i)) (-i * s - 1) v) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    cases p with
    | zero => rw [Nat.cast_zero, sub_zero, creation_zero, map_one, Module.End.one_apply]
    | succ p =>
      have h := hv.recursion hM i (-i * s - 1 - p)
      have hp : (-((-i * s - 1 - p : ℤ) : ℂ) - i * root N * (s / root N)) = (p : ℂ) + 1 := by
        rw [mul_assoc, mul_div_cancel₀ _ (root_ne_zero N)]
        push_cast
        ring
      rw [finsum_eq_finsetSum_of_support_subset (s := Finset.range (p + 1)) _ fun l hl => ?_, hp,
        show -i * s - 1 - (p : ℤ) - 1 = -i * s - 1 - (p + 1 : ℕ) by push_cast; ring] at h
      · refine smul_right_injective M (Nat.cast_add_one_ne_zero p : (p : ℂ) + 1 ≠ 0) ?_
        dsimp only
        rw [h, ← LinearMap.smul_apply, ← map_smul, creation_succ, map_smul, LinearMap.smul_apply,
          map_sum, LinearMap.sum_apply]
        congr 1
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Finset.mem_range_succ_iff] at hl
        rw [map_mul, hφ, Module.End.mul_apply, ← ih (p - l) (by omega),
          show -i * s - 1 - (p : ℤ) + l = -i * s - 1 - (p - l : ℕ) by omega]
      · rw [Finset.coe_range, Set.mem_Iio]
        by_contra hlp
        refine hl ?_
        dsimp only
        rw [hv.vertex_eq_zero hM (by omega), map_zero]

theorem vertex_current (hM : (latticeAlgebra N).IsRepresentation YM) (i m n : ℤ) (v : M) :
    ncoeff (YM (vertexState N i)) m (ncoeff (YM (currentState N)) n v) =
      ncoeff (YM (currentState N)) n (ncoeff (YM (vertexState N i)) m v) -
        (i * root N : ℂ) • ncoeff (YM (vertexState N i)) (m + n) v := by
  rw [current_vertex hM, add_comm n m, add_sub_cancel_right]

/-- The last mode of a vertex operator shifts the momentum. -/
theorem HasMomentum.vertex (hM : (latticeAlgebra N).IsRepresentation YM) {s : ℤ} {v : M}
    (hv : HasMomentum YM (s / root N) v) (i : ℤ) : HasMomentum YM ((s + 2 * N * i : ℤ) / root N)
      (ncoeff (YM (vertexState N i)) (-i * s - 1) v) := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [current_vertex hM, hv.1, map_smul, zero_add, ← add_smul, Int.cast_add, add_div,
      intCast_div_root]
  · rw [current_vertex hM, hv.2 n hn, map_zero, zero_add, hv.vertex_eq_zero hM (by omega),
      smul_zero]

/-- The last modes of two vertex operators multiply. -/
theorem HasMomentum.vertex_vertex (hM : (latticeAlgebra N).IsRepresentation YM) {s : ℤ} {v : M}
    (hv : HasMomentum YM (s / root N) v) (i k : ℤ) :
    ncoeff (YM (vertexState N k)) (-k * (s + 2 * N * i) - 1)
        (ncoeff (YM (vertexState N i)) (-i * s - 1) v) =
      ncoeff (YM (vertexState N (i + k))) (-(i + k) * s - 1) v := by
  have h := hM.2 (vertexState N k) (vertexState N i) v (-k * s) (-i * s - 1) (-1 - 2 * N * k * i)
  rw [finsum_eq_single _ 0 fun j hj => ?_, finsum_eq_single _ 0 fun j hj => ?_] at h
  · have h' := ncoeff_vertexState_vertexState N i k 0
    rw [Nat.cast_zero, add_zero, if_pos rfl] at h'
    rw [Ring.choose_zero_right, Ring.choose_zero_right, one_smul, pow_zero, one_mul, one_smul,
      Nat.cast_zero, add_zero, sub_zero, field_latticeAlgebra, h',
      hv.vertex_eq_zero hM (i := k) (by omega), map_zero, smul_zero, sub_zero] at h
    rw [show -k * (s + 2 * N * i) - 1 = -k * s + (-1 - 2 * N * k * i) by ring,
      show -(i + k) * s - 1 = -k * s + (-i * s - 1) by ring, h, sub_zero, add_zero]
  · rw [hv.vertex_eq_zero hM (i := i) (by omega), hv.vertex_eq_zero hM (i := k) (by omega),
      map_zero, map_zero, smul_zero, sub_zero, smul_zero]
  · rw [field_latticeAlgebra, ncoeff_vertexState_vertexState, if_neg hj, map_zero, map_zero,
      Pi.zero_apply, LinearMap.zero_apply, smul_zero]

/-- The oscillators act on a vector of given momentum as on the Fock space. -/
theorem HasMomentum.map_mode (hM : (latticeAlgebra N).IsRepresentation YM) {p : ℂ} {v : M}
    (hv : HasMomentum YM p v) {φ : Fock →ₐ[ℂ] Module.End ℂ M}
    (hφ : ∀ j : ℕ, φ (X j) = ncoeff (YM (currentState N)) (-1 - j)) (n : ℤ) (g : Fock) :
    φ (mode p n g) v = ncoeff (YM (currentState N)) n (φ g v) := by
  have h : ∀ (k : ℕ) (g : Fock), φ (mode p (-k - 1) g) v =
      ncoeff (YM (currentState N)) (-k - 1) (φ g v) := fun k g => by
    rw [mode_neg, mul_comm, map_mul, hφ, Module.End.mul_apply, show -(k : ℤ) - 1 = -1 - k by ring]
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [← mul_one (C a), ← smul_eq_C_mul, map_smul, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul]
    congr 1
    induction n using int_cases with
    | hneg k => exact h k 1
    | h0 => rw [mode_zero, map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply, hv.1]
    | hpos k =>
      rw [mode_pos, pderiv_one, smul_zero, map_zero, LinearMap.zero_apply, map_one,
        Module.End.one_apply, hv.2 _ (by omega)]
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | mul_X g k hg =>
    rw [← mode_neg p, mode_commutator, map_add, LinearMap.add_apply, h, h, hg,
      current_commutator hM n (-k - 1)]
    congr 1
    split_ifs
    · rw [map_smul, LinearMap.smul_apply]
    · rw [map_zero, LinearMap.zero_apply]

/-- A map which intertwines two pairs of fields on a subspace intertwines their products. -/
theorem map_commutatorExpansion {W : Type*} [AddCommGroup W] [Module ℂ W] {S : Submodule ℂ W}
    {A B : VertexOperator ℂ W} {A' B' : VertexOperator ℂ M} {f : W →ₗ[ℂ] M}
    (hA : ∀ n, ∀ x ∈ S, ncoeff A n x ∈ S) (hB : ∀ n, ∀ x ∈ S, ncoeff B n x ∈ S)
    (hfA : ∀ n, ∀ x ∈ S, f (ncoeff A n x) = ncoeff A' n (f x))
    (hfB : ∀ n, ∀ x ∈ S, f (ncoeff B n x) = ncoeff B' n (f x)) (r m n : ℤ) {x : W} (hx : x ∈ S) :
    f (commutatorExpansion A B r m n x) = commutatorExpansion A' B' r m n (f x) := by
  have h1 := map_expansion f.toAddMonoidHom (isBounded_comp A B x) r m n
  have h2 := map_expansion f.toAddMonoidHom (isBounded_comp B A x) r n m
  simp only [LinearMap.toAddMonoidHom_coe] at h1 h2
  rw [commutatorExpansion_apply, commutatorExpansion_apply, map_sub, map_zsmul, h1, h2]
  congr 3
  · ext p q
    rw [hfA _ _ (hB _ _ hx), hfB _ _ hx]
  · ext p q
    rw [hfB _ _ (hA _ _ hx), hfA _ _ hx]

end ComplementaryLemmas.LatticeBoson
