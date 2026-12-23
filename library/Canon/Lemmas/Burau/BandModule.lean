/-
The module of the Burau matrix of a product of negative band generators.
-/
import Canon.Lemmas.Burau.Basic
import Canon.Lemmas.Matrix.RankOneProduct
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The Burau matrix of a chain followed by negative bands

On `N + 1` strands let `δ` be the product of the generators and `R_0, …, R_{m-1}` inverse band
generators on intervals `[lo a, hi a)`.  The quotient of `R^(N+1)` by the image of `M - 1`, for
the Burau matrix `M` of `δ R_0 ⋯ R_{m-1}` with parameters `1` and `t`, and by the first basis
vector is the cokernel of the matrix `t V - Vᵀ`, where `V` is strictly lower triangular with the
entry `χ_a(hi b) - χ_a(lo b)` at `(a, b)` for `b < a`, and `χ_a` is the indicator of
`[lo a, hi a)`: the form of a surface made of `N + 1` discs and `N + m` bands.

## Main results

* `Burau.rep_σ_eq_rankOne`, `Burau.exists_rep_eq_band`: the matrices of the generators and of the
  negative bands are rank-one perturbations of the identity.
* `Burau.exists_rep_eq_chainBandMatrix`: `M` is the Burau matrix of a braid.
* `Burau.nonempty_quotient_chainBandMatrix_equiv`: the cokernel.
-/

open scoped Matrix

namespace Burau

variable {R : Type*} [CommRing R] {N m : ℕ}

/-- The difference of the basis vectors of two neighbouring points. -/
def stepU (k : Fin N) : Fin (N + 1) → R :=
  Pi.single k.succ 1 - Pi.single k.castSucc 1

/-- The covector of a generator. -/
def stepF (t : R) (k : Fin N) : Fin (N + 1) → R :=
  t • Pi.single k.castSucc 1 - Pi.single k.succ 1

/-- The steps between two points. -/
def stepsBetween (lo hi : Fin (N + 1)) : Finset (Fin N) :=
  Finset.univ.filter fun k => lo.val ≤ k.val ∧ k.val < hi.val

/-- The difference of the basis vectors of the ends of a band. -/
def bandU (lo hi : Fin (N + 1)) : Fin (N + 1) → R :=
  Pi.single hi 1 - Pi.single lo 1

/-- The covector of a band. -/
def bandF (t : R) (lo hi : Fin (N + 1)) : Fin (N + 1) → R :=
  ∑ k ∈ stepsBetween lo hi, stepF t k

/-- The covector of a step, applied to a vector. -/
theorem stepF_dotProduct (t : R) (k : Fin N) (v : Fin (N + 1) → R) :
    stepF t k ⬝ᵥ v = t * v k.castSucc - v k.succ := by
  simp [stepF, sub_dotProduct]

/-- The Burau matrix of a generator, with parameters `1` and `t`, as a rank-one perturbation. -/
theorem rep_σ_eq_rankOne (t : Rˣ) (k : Fin N) :
    (rep 1 t (N + 1) (Braid.BraidGroup.σ (n := N + 1) k)).val =
      1 + Matrix.vecMulVec (stepU k) (stepF (t : R) k) := by
  refine ext_mulVec fun v => ?_
  rw [rep_σ, gen_val, blockMat_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, stepF_dotProduct]
  funext j
  have hlo : (lo (n := N + 1) k) = k.castSucc := rfl
  have hhi : (hi (n := N + 1) k) = k.succ := Fin.ext rfl
  have hne : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
  simp only [blockFun, hlo, hhi, Pi.add_apply, Pi.smul_apply, stepU, Pi.sub_apply,
    Pi.single_apply, block_apply_zero_zero, block_apply_zero_one, block_apply_one_zero,
    block_apply_one_one, Units.val_one, smul_eq_mul]
  by_cases h1 : j = k.castSucc
  · subst h1
    simp [hne]
    ring
  · by_cases h2 : j = k.succ
    · subst h2
      simp [h1]
    · simp [h1, h2]

/-- The covector of a generator on its own difference vector. -/
theorem stepF_dotProduct_stepU (t : R) (k : Fin N) : stepF t k ⬝ᵥ stepU k = -1 - t := by
  rw [stepF_dotProduct]
  simp [stepU, Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne']
  ring

/-- The matrix of the inverse of a generator. -/
theorem rep_σ_inv_eq_rankOne (t : Rˣ) (k : Fin N) :
    (rep 1 t (N + 1) (Braid.BraidGroup.σ (n := N + 1) k)⁻¹).val =
      1 + ((t⁻¹ : Rˣ) : R) • Matrix.vecMulVec (stepU k) (stepF (t : R) k) := by
  rw [map_inv]
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [rep_σ_eq_rankOne, add_mul, one_mul, mul_add, mul_one, Matrix.mul_smul,
    Matrix.vecMulVec_mul_vecMulVec, stepF_dotProduct_stepU]
  set A : Matrix (Fin (N + 1)) (Fin (N + 1)) R := Matrix.vecMulVec (stepU k) (stepF (t : R) k)
  rw [Matrix.vecMulVec_smul, smul_smul]
  have ht : ((t⁻¹ : Rˣ) : R) * (t : R) = 1 := Units.inv_mul t
  change (1 + ((t⁻¹ : Rˣ) : R) • A) + (A + (((t⁻¹ : Rˣ) : R) * (-1 - (t : R))) • A) = 1
  rw [mul_sub, ht, mul_neg_one, sub_smul, neg_smul, one_smul]
  abel

/-- A negative band is a rank-one perturbation of the identity: the matrix of a conjugate of the
inverse of a generator. -/
theorem exists_rep_eq_band (t : Rˣ) {lo' hi' : Fin (N + 1)} (h : lo'.val < hi'.val) :
    ∃ γ : Braid.BraidGroup (N + 1), (rep 1 t (N + 1) γ).val =
      1 + ((t⁻¹ : Rˣ) : R) • Matrix.vecMulVec (bandU lo' hi') (bandF (t : R) lo' hi') := by
  obtain ⟨d, hd⟩ : ∃ d, hi'.val = lo'.val + 1 + d := ⟨hi'.val - (lo'.val + 1), by omega⟩
  induction d generalizing lo' with
  | zero =>
    set k : Fin N := ⟨lo'.val, by omega⟩ with hk
    refine ⟨(Braid.BraidGroup.σ (n := N + 1) k)⁻¹, ?_⟩
    have h1 : lo' = k.castSucc := Fin.ext rfl
    have h2 : hi' = k.succ := Fin.ext (by simp [hk]; omega)
    have h3 : stepsBetween lo' hi' = {k} := by
      ext j
      simp [stepsBetween, Fin.ext_iff, hk]
      omega
    rw [rep_σ_inv_eq_rankOne, bandF, h3, Finset.sum_singleton, bandU, h1, h2]
    rfl
  | succ d ih =>
    set k : Fin N := ⟨lo'.val, by omega⟩ with hk
    have h1 : lo' = k.castSucc := Fin.ext rfl
    obtain ⟨γ, hγ⟩ := ih (lo' := k.succ) (by simp [hk]; omega) (by simp [hk]; omega)
    set σk := Braid.BraidGroup.σ (n := N + 1) k with hσ
    refine ⟨σk * γ * σk⁻¹, ?_⟩
    have hins : stepsBetween lo' hi' = insert k (stepsBetween k.succ hi') := by
      ext j
      simp [stepsBetween, Fin.ext_iff, hk]
      omega
    have hnot : k ∉ stepsBetween k.succ hi' := by simp [stepsBetween]
    have hU : (rep 1 t (N + 1) σk).val *ᵥ bandU k.succ hi' = bandU lo' hi' := by
      rw [hσ, rep_σ_eq_rankOne, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
        op_smul_eq_smul, stepF_dotProduct]
      have e1 : k.castSucc ≠ hi' := by
        intro e
        have := congrArg Fin.val e
        simp [hk] at this
        omega
      have e2 : k.succ ≠ hi' := by
        intro e
        have := congrArg Fin.val e
        simp [hk] at this
        omega
      have e3 : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
      simp only [bandU, h1, stepU, Pi.sub_apply, Pi.single_apply, if_neg e1, if_neg e2, if_neg e3,
        if_true]
      simp
    have hF : Matrix.vecMul (bandF (t : R) lo' hi') (rep 1 t (N + 1) σk).val =
        bandF (t : R) k.succ hi' := by
      have hfu : bandF (t : R) lo' hi' ⬝ᵥ stepU k = -1 := by
        rw [bandF, hins, Finset.sum_insert hnot, add_dotProduct, sum_dotProduct]
        have hk1 : k.val + 1 < N := by
          have := hi'.isLt
          simp only [hk]
          omega
        rw [stepF_dotProduct_stepU, Finset.sum_eq_single_of_mem (⟨k.val + 1, hk1⟩ : Fin N)]
        · rw [stepF_dotProduct]
          simp [stepU, Fin.ext_iff, Pi.single_apply, show ¬ k.val + 1 + 1 = k.val by omega]
        · simp [stepsBetween, hk]
          omega
        · intro j hj hne
          simp [stepsBetween] at hj
          rw [stepF_dotProduct]
          have : k.val + 1 < j.val := by
            rcases Nat.lt_or_ge (k.val + 1) j.val with h' | h'
            · exact h'
            · exact absurd (Fin.ext (by simp; omega)) hne
          simp [stepU, Fin.ext_iff, Pi.single_apply]
          simp only [show j.val ≠ k.val + 1 by omega, show j.val ≠ k.val by omega, if_false]
          simp
          omega
      rw [hσ, rep_σ_eq_rankOne, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_vecMulVec,
        hfu, bandF, hins, Finset.sum_insert hnot, bandF, neg_one_smul]
      abel
    have hF' : Matrix.vecMul (bandF (t : R) k.succ hi') (rep 1 t (N + 1) σk⁻¹).val =
        bandF (t : R) lo' hi' := by
      rw [← hF, Matrix.vecMul_vecMul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
        Units.val_one, Matrix.vecMul_one]
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hγ, mul_add, mul_one, add_mul,
      ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hU, hF']

variable (t : Rˣ) (lo' hi' : Fin m → Fin (N + 1))

/-- The Burau matrix of the chain followed by the negative bands. -/
def chainBandMatrix : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.rankOneProduct (Fin.addCases stepU fun a => bandU (lo' a) (hi' a))
    (Fin.addCases (stepF (t : R)) fun a => bandF (t : R) (lo' a) (hi' a))
    (Fin.addCases (fun _ : Fin N => (1 : Rˣ)) fun _ : Fin m => t⁻¹)

/-- The chain followed by the negative bands is a braid. -/
theorem exists_rep_eq_chainBandMatrix (h : ∀ a, (lo' a).val < (hi' a).val) :
    ∃ γ : Braid.BraidGroup (N + 1), (rep 1 t (N + 1) γ).val = chainBandMatrix t lo' hi' := by
  have key : ∀ l : Fin (N + m), ∃ γ : Braid.BraidGroup (N + 1), (rep 1 t (N + 1) γ).val =
      1 + ((Fin.addCases (fun _ : Fin N => (1 : Rˣ)) (fun _ : Fin m => t⁻¹) l : Rˣ) : R) •
        Matrix.vecMulVec
          (Fin.addCases (motive := fun _ => Fin (N + 1) → R) stepU
            (fun a => bandU (lo' a) (hi' a)) l)
          (Fin.addCases (motive := fun _ => Fin (N + 1) → R) (stepF (t : R))
            (fun a => bandF (t : R) (lo' a) (hi' a)) l) := by
    intro l
    induction l using Fin.addCases with
    | left k => exact ⟨_, by simpa using rep_σ_eq_rankOne t k⟩
    | right a => simpa using exists_rep_eq_band t (h a)
  choose γ hγ using key
  refine ⟨(List.ofFn γ).prod, ?_⟩
  rw [map_list_prod, ← Units.coeHom_apply, map_list_prod, List.map_map, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext hγ))

/-- The entry `χ_a(hi b) - χ_a(lo b)`. -/
def crossing (a b : Fin m) : ℤ :=
  (if (lo' a).val ≤ (hi' b).val ∧ (hi' b).val < (hi' a).val then 1 else 0) -
    if (lo' a).val ≤ (lo' b).val ∧ (lo' b).val < (hi' a).val then 1 else 0

/-- The form of the surface of the chain and the bands. -/
def bandForm : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun a b => if b < a then crossing lo' hi' a b else 0

/-- The bands' equations minus the sums of the equations of the steps below them. -/
def bandDefect : (Fin (N + m) → R) →ₗ[R] Fin m → R where
  toFun c a :=
    Matrix.triangularSystem (Fin.addCases stepU fun a => bandU (lo' a) (hi' a))
        (Fin.addCases (stepF (t : R)) fun a => bandF (t : R) (lo' a) (hi' a))
        (Fin.addCases (fun _ : Fin N => (1 : Rˣ)) fun _ : Fin m => t⁻¹) c (Fin.natAdd N a) -
      ∑ k ∈ stepsBetween (lo' a) (hi' a),
        Matrix.triangularSystem (Fin.addCases stepU fun a => bandU (lo' a) (hi' a))
          (Fin.addCases (stepF (t : R)) fun a => bandF (t : R) (lo' a) (hi' a))
          (Fin.addCases (fun _ : Fin N => (1 : Rˣ)) fun _ : Fin m => t⁻¹) c (Fin.castAdd m k)
  map_add' c d := by
    funext a
    simp only [Pi.add_apply, Matrix.triangularSystem, mul_add, ite_add_zero,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  map_smul' r c := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.triangularSystem, mul_sub,
      Finset.mul_sum, mul_ite, mul_zero, mul_left_comm r]

/-- The coefficients of the chain in a vector, modulo the first basis vector. -/
def chainCoeff : (Fin (N + 1) → R) →ₗ[R] Fin N → R where
  toFun p k := ∑ j ∈ Finset.univ.filter (fun j => k.val < j.val), p j
  map_add' p q := by funext k; simp [Finset.sum_add_distrib]
  map_smul' r p := by funext k; simp [Finset.mul_sum]

/-- The chain coefficients of a difference of two basis vectors. -/
theorem chainCoeff_bandU (l h : Fin (N + 1)) (hlh : l.val ≤ h.val) (k : Fin N) :
    chainCoeff (bandU (R := R) l h) k = if l.val ≤ k.val ∧ k.val < h.val then 1 else 0 := by
  simp only [chainCoeff, LinearMap.coe_mk, AddHom.coe_mk, bandU, Pi.sub_apply,
    Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> first | (exfalso; omega) | simp

/-- The chain coefficients recover a vector up to the first coordinate. -/
theorem sub_sum_chainCoeff_mem (p : Fin (N + 1) → R) :
    p - ∑ k, chainCoeff p k • stepU k ∈ Submodule.span R {Pi.single (0 : Fin (N + 1)) (1 : R)} := by
  rw [Submodule.mem_span_singleton]
  set r := p - ∑ k, chainCoeff p k • stepU k with hr
  refine ⟨r 0, funext fun j => ?_⟩
  induction j using Fin.cases with
  | zero => simp
  | succ j =>
    have hz : r j.succ = 0 := by
      rw [hr, Pi.sub_apply, Finset.sum_apply, sub_eq_zero]
      simp only [Pi.smul_apply, stepU, Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_sub,
        mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Fin.succ_inj, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      have hs : (∑ l : Fin N, if j.succ = l.castSucc then chainCoeff p l else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => j.val + 1 < i.val), p i := by
        by_cases hj : j.val + 1 < N
        · rw [Finset.sum_eq_single (⟨j.val + 1, hj⟩ : Fin N)]
          · rw [if_pos (show j.succ = (⟨j.val + 1, hj⟩ : Fin N).castSucc from Fin.ext rfl)]
            rfl
          · intro l _ hl
            rw [if_neg]
            intro e
            exact hl (Fin.ext (by have := congrArg Fin.val e; simp at this; simp; omega))
          · simp
        · rw [Finset.sum_eq_zero fun l _ => if_neg fun e => by
            have he := congrArg Fin.val e; simp at he; have := l.isLt; omega,
            Finset.sum_eq_zero fun i hi => by
              simp at hi; have := i.isLt; omega]
      rw [hs]
      have hsplit : Finset.univ.filter (fun i : Fin (N + 1) => j.val < i.val) =
          insert j.succ (Finset.univ.filter fun i : Fin (N + 1) => j.val + 1 < i.val) := by
        ext i; simp [Fin.ext_iff]; omega
      change p j.succ = (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => j.val < i.val), p i) - _
      rw [hsplit, Finset.sum_insert (by simp), add_sub_cancel_right]
    simp [hz, Fin.succ_ne_zero]

/-- The equations of the cycles: the form of the surface. -/
theorem bandDefect_cycle (h : ∀ a, (lo' a).val < (hi' a).val) (cb : Fin m → R) :
    bandDefect t lo' hi' (Fin.addCases (fun k => -∑ b, cb b *
        if (lo' b).val ≤ k.val ∧ k.val < (hi' b).val then 1 else 0) cb) =
      ((t : R) • (bandForm lo' hi').map (Int.cast : ℤ → R) -
        (bandForm lo' hi')ᵀ.map (Int.cast : ℤ → R)) *ᵥ cb := by
  set D : Fin N → Fin m → R := fun k b =>
    (if k.val = (hi' b).val then 1 else 0) - if k.val = (lo' b).val then 1 else 0 with hD
  set E : Fin N → Fin m → R := fun k b =>
    (if k.val + 1 = (hi' b).val then 1 else 0) - if k.val + 1 = (lo' b).val then 1 else 0 with hE
  have hfb : ∀ k b, stepF (t : R) k ⬝ᵥ bandU (lo' b) (hi' b) = t * D k b - E k b := by
    intro k b
    rw [stepF_dotProduct]
    simp [bandU, hD, hE, Pi.single_apply, Fin.ext_iff]
  set χ : Fin N → Fin m → R := fun k b =>
    if (lo' b).val ≤ k.val ∧ k.val < (hi' b).val then 1 else 0 with hχ
  -- the equation of a step
  have hstep : ∀ k : Fin N,
      Matrix.triangularSystem (Fin.addCases stepU fun a => bandU (lo' a) (hi' a))
        (Fin.addCases (stepF (t : R)) fun a => bandF (t : R) (lo' a) (hi' a))
        (Fin.addCases (fun _ : Fin N => (1 : Rˣ)) fun _ : Fin m => t⁻¹)
        (Fin.addCases (fun k => -∑ b, cb b * χ k b) cb) (Fin.castAdd m k) =
      -∑ b, cb b * (t * D k b) := by
    intro k
    have hlt : ∀ l : Fin N, (Fin.castAdd m k < Fin.castAdd m l) ↔ k.val < l.val := fun l => Iff.rfl
    have hlt' : ∀ b : Fin m, Fin.castAdd m k < Fin.natAdd N b := fun b => by
      simp [Fin.lt_def]; omega
    rw [Matrix.triangularSystem, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, hlt, hlt', if_true, inv_one, Units.val_one,
      one_mul, hfb]
    have hnext : (∑ l : Fin N, if k.val < l.val then
        (stepF (t : R) k ⬝ᵥ stepU l) * -∑ b, cb b * χ l b else 0) =
        -∑ b, cb b * (χ k b - E k b) := by
      have hterm : ∀ l : Fin N, (if k.val < l.val then
          (stepF (t : R) k ⬝ᵥ stepU l) * -∑ b, cb b * χ l b else 0) =
          if k.val + 1 = l.val then -∑ b, cb b * χ l b else 0 := by
        intro l
        rw [stepF_dotProduct]
        by_cases hl : k.val + 1 = l.val
        · simp [stepU, Fin.ext_iff, Pi.single_apply, hl,
            show k.val < l.val by omega, show ¬ k.val = l.val + 1 by omega,
            show ¬ k.val = l.val by omega]
        · by_cases hkl : k.val < l.val
          · simp [stepU, Fin.ext_iff, hkl, hl,
              show ¬ k.val = l.val + 1 by omega, show ¬ k.val = l.val by omega]
          · simp [hkl, hl]
      rw [Finset.sum_congr rfl fun l _ => hterm l]
      by_cases hk : k.val + 1 < N
      · rw [Finset.sum_eq_single (⟨k.val + 1, hk⟩ : Fin N)]
        · rw [if_pos rfl]
          refine congrArg Neg.neg (Finset.sum_congr rfl fun b _ => congrArg (cb b * ·) ?_)
          have := h b
          simp only [hχ, hE]
          split_ifs <;> first | (exfalso; omega) | simp
        · intro l _ hl
          exact if_neg fun e => hl (Fin.ext e.symm)
        · simp
      · rw [Finset.sum_eq_zero fun l _ => if_neg fun e => hk (by
          have := l.isLt; omega), eq_comm, neg_eq_zero]
        refine Finset.sum_eq_zero fun b _ => ?_
        have := h b
        have := (hi' b).isLt
        have := k.isLt
        simp only [hχ, hE]
        split_ifs <;> first | (exfalso; omega) | simp
    rw [hnext]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_comm _ (cb _)]
    abel
  -- the sums over the steps below a band
  have hDsum : ∀ a b, ∑ k ∈ stepsBetween (lo' a) (hi' a), D k b = (crossing lo' hi' a b : R) := by
    intro a b
    have key : ∀ x : Fin (N + 1), (∑ k ∈ stepsBetween (lo' a) (hi' a),
        if k.val = x.val then (1 : R) else 0) =
        if (lo' a).val ≤ x.val ∧ x.val < (hi' a).val then 1 else 0 := by
      intro x
      split_ifs with hx
      · have hxN : x.val < N := by have := (hi' a).isLt; omega
        rw [Finset.sum_eq_single (⟨x.val, hxN⟩ : Fin N)]
        · simp
        · exact fun k _ hk => if_neg fun e => hk (Fin.ext e)
        · exact fun hn => absurd (by simp [stepsBetween, hx]) hn
      · refine Finset.sum_eq_zero fun k hk => if_neg fun e => hx ?_
        simp [stepsBetween] at hk
        omega
    simp only [hD, Finset.sum_sub_distrib, key, crossing]
    push_cast
    rfl
  have hEsum : ∀ a b, ∑ k ∈ stepsBetween (lo' a) (hi' a), E k b =
      -(crossing lo' hi' b a : R) := by
    intro a b
    have key : ∀ x : Fin (N + 1), (∑ k ∈ stepsBetween (lo' a) (hi' a),
        if k.val + 1 = x.val then (1 : R) else 0) =
        if (lo' a).val < x.val ∧ x.val ≤ (hi' a).val then 1 else 0 := by
      intro x
      split_ifs with hx
      · have hxN : x.val - 1 < N := by have := (hi' a).isLt; omega
        rw [Finset.sum_eq_single (⟨x.val - 1, hxN⟩ : Fin N)]
        · rw [if_pos (by simp; omega)]
        · exact fun k _ hk => if_neg fun e => hk (Fin.ext (by simp; omega))
        · exact fun hn => absurd (by simp [stepsBetween]; omega) hn
      · refine Finset.sum_eq_zero fun k hk => if_neg fun e => hx ?_
        simp [stepsBetween] at hk
        omega
    simp only [hE, Finset.sum_sub_distrib, key, crossing]
    have := h a
    have := h b
    push_cast
    split_ifs <;> first | (exfalso; omega) | simp
  funext a
  simp only [bandDefect, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_congr rfl fun k _ => hstep k, Finset.sum_neg_distrib, Finset.sum_comm,
    Matrix.triangularSystem, Fin.sum_univ_add]
  have hno : ∀ l : Fin N, ¬ Fin.natAdd N a < Fin.castAdd m l := fun l => by
    simp [Fin.lt_def]; omega
  have hyes : ∀ b : Fin m, Fin.natAdd N a < Fin.natAdd N b ↔ a < b := fun b => by simp
  simp only [Fin.addCases_left, Fin.addCases_right, hno, hyes, if_false, Finset.sum_const_zero,
    zero_add, inv_inv, bandF, sum_dotProduct, hfb, ← Finset.mul_sum, hDsum, hEsum,
    Finset.sum_sub_distrib]
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.transpose_apply, bandForm, Matrix.of_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib]
  have hdiag : crossing lo' hi' a a = -1 := by
    have := h a
    simp [crossing, this]
  rw [sub_neg_eq_add, ← Finset.sum_sub_distrib]
  have e : ∀ b, (cb b * ((t : R) * (crossing lo' hi' a b : R))) -
      (if a < b then ((t : R) * (crossing lo' hi' a b : R) + (crossing lo' hi' b a : R)) * cb b
        else 0) +
      (if a = b then (t : R) * cb b else 0) =
      (t : R) * ((if b < a then crossing lo' hi' a b else 0 : ℤ) : R) * cb b -
        ((if a < b then crossing lo' hi' b a else 0 : ℤ) : R) * cb b := by
    intro b
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp [hab, hab.ne, hab.not_gt]; ring
    · simp [hdiag]; ring
    · simp [hab, hab.not_gt, hab.ne']; ring
  rw [← Finset.sum_congr rfl fun b _ => e b, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, if_pos (Finset.mem_univ a)]
  ring_nf
  simp only [mul_comm (cb _)]
  abel

/-- The quotient by the image of `M - 1` and by the first basis vector is the cokernel of the
form of the surface. -/
theorem nonempty_quotient_chainBandMatrix_equiv (h : ∀ a, (lo' a).val < (hi' a).val) :
    Nonempty (((Fin (N + 1) → R) ⧸
      (LinearMap.range (chainBandMatrix t lo' hi' - 1).mulVecLin ⊔
        Submodule.span R {Pi.single (0 : Fin (N + 1)) (1 : R)})) ≃ₗ[R]
      (Fin m → R) ⧸ LinearMap.range ((t : R) • (bandForm lo' hi').map (Int.cast : ℤ → R) -
        (bandForm lo' hi')ᵀ.map (Int.cast : ℤ → R)).mulVecLin) := by
  set W := (t : R) • (bandForm lo' hi').map (Int.cast : ℤ → R) -
    (bandForm lo' hi')ᵀ.map (Int.cast : ℤ → R) with hW
  set u : Fin (N + m) → Fin (N + 1) → R := Fin.addCases stepU fun a => bandU (lo' a) (hi' a)
    with hu
  set f : Fin (N + m) → Fin (N + 1) → R :=
    Fin.addCases (stepF (t : R)) fun a => bandF (t : R) (lo' a) (hi' a) with hf
  set s : Fin (N + m) → Rˣ := Fin.addCases (fun _ : Fin N => (1 : Rˣ)) fun _ : Fin m => t⁻¹
    with hs
  -- the chain part of a vector, as coefficients of the steps
  let lift : (Fin (N + 1) → R) →ₗ[R] Fin (N + m) → R :=
    { toFun := fun p => Fin.addCases (chainCoeff p) 0
      map_add' := fun p q => by
        funext l; induction l using Fin.addCases <;> simp
      map_smul' := fun r p => by
        funext l; induction l using Fin.addCases <;> simp }
  let cyc : (Fin m → R) → Fin (N + m) → R := fun cb => Fin.addCases (fun k => -∑ b, cb b *
    if (lo' b).val ≤ k.val ∧ k.val < (hi' b).val then 1 else 0) cb
  set Φ : (Fin (N + 1) → R) →ₗ[R] (Fin m → R) ⧸ LinearMap.range W.mulVecLin :=
    (LinearMap.range W.mulVecLin).mkQ ∘ₗ bandDefect t lo' hi' ∘ₗ lift with hΦ
  have hsum : ∀ c : Fin (N + m) → R,
      c = lift (∑ l, c l • u l) + cyc (fun b => c (Fin.natAdd N b)) := by
    intro c
    funext l
    induction l using Fin.addCases with
    | left k =>
      simp only [lift, cyc, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Fin.addCases_left,
        map_sum, map_add, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_add, hu,
        Fin.addCases_right]
      have h1 : ∀ l : Fin N, chainCoeff (stepU l : Fin (N + 1) → R) k = if k = l then 1 else 0 := by
        intro l
        refine (chainCoeff_bandU l.castSucc l.succ (by simp) k).trans ?_
        simp only [Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
        split_ifs <;> first | rfl | (exfalso; omega)
      simp only [h1, chainCoeff_bandU _ _ (h _).le, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      abel
    | right a => simp [lift, cyc]
  have hdefect : ∀ c : Fin (N + m) → R,
      bandDefect t lo' hi' c = bandDefect t lo' hi' (lift (∑ l, c l • u l)) +
        W *ᵥ (fun b => c (Fin.natAdd N b)) := by
    intro c
    conv_lhs => rw [hsum c, map_add]
    rw [hW, ← bandDefect_cycle t lo' hi' h]
  have hd : ∀ c a, bandDefect t lo' hi' c a = Matrix.triangularSystem u f s c (Fin.natAdd N a) -
      ∑ k ∈ stepsBetween (lo' a) (hi' a),
        Matrix.triangularSystem u f s c (Fin.castAdd m k) := fun _ _ => rfl
  have hker : LinearMap.ker Φ =
      LinearMap.range (chainBandMatrix t lo' hi' - 1).mulVecLin ⊔
        Submodule.span R {Pi.single (0 : Fin (N + 1)) (1 : R)} := by
    apply le_antisymm
    · intro p hp
      obtain ⟨cb, hcb⟩ := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hp)
      set c := lift p - cyc cb with hc
      have hc0 : bandDefect t lo' hi' c = 0 := by
        rw [hc, map_sub, bandDefect_cycle t lo' hi' h, sub_eq_zero]
        exact hcb.symm
      set q : Fin (N + 1) → R := ∑ l, c l • u l with hq
      have hchain : chainCoeff q = chainCoeff p := by
        funext k
        have hcn : (fun b => c (Fin.natAdd N b)) = -cb := funext fun b => by simp [hc, lift, cyc]
        have h2 := congrFun (hsum c) (Fin.castAdd m k)
        rw [hcn, ← hq] at h2
        simp [hc, lift, cyc] at h2
        have h3 : (∑ x, if (lo' x).val ≤ k.val ∧ k.val < (hi' x).val then -cb x else 0) =
            -∑ x, if (lo' x).val ≤ k.val ∧ k.val < (hi' x).val then cb x else 0 := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        linear_combination -h2 + h3
      refine Submodule.mem_sup.2 ⟨q, ?_, p - q, ?_, add_sub_cancel _ _⟩
      · rw [chainBandMatrix, Matrix.mem_range_rankOneProduct_sub_one_iff]
        -- solve the equations of the steps; those of the bands follow
        let g : ℕ → R := fun k => if hk : k < N then
          Matrix.triangularSystem u f s c (Fin.castAdd m ⟨k, hk⟩) else 0
        let x : ℕ → R := fun j =>
          Nat.rec (motive := fun _ => R) 0 (fun k xk => (t : R) * xk - g k) j
        refine ⟨fun j => x j.val, c, fun l => ?_, rfl⟩
        have hx : ∀ k : Fin N, stepF (t : R) k ⬝ᵥ (fun j => x j.val) =
            Matrix.triangularSystem u f s c (Fin.castAdd m k) := by
          intro k
          rw [stepF_dotProduct]
          change (t : R) * x k.val - ((t : R) * x k.val - g k.val) = _
          simp [g]
          rfl
        induction l using Fin.addCases with
        | left k => rw [Fin.addCases_left, hx]
        | right a =>
          rw [Fin.addCases_right, bandF, sum_dotProduct, Finset.sum_congr rfl fun k _ => hx k,
            ← sub_eq_zero, ← hd, hc0]
          rfl
      · have h1 := sub_sum_chainCoeff_mem (R := R) p
        have h2 := sub_sum_chainCoeff_mem (R := R) q
        rw [hchain] at h2
        simpa using Submodule.sub_mem _ h1 h2
    · refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
      · intro p hp
        rw [chainBandMatrix, Matrix.mem_range_rankOneProduct_sub_one_iff] at hp
        obtain ⟨x, c, hc, rfl⟩ := hp
        refine LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2
          ⟨-fun b => c (Fin.natAdd N b), ?_⟩)
        have h0 : bandDefect t lo' hi' c = 0 := by
          funext a
          simp only [hd, hu, hf, hs, hc]
          simp only [Fin.addCases_left, Fin.addCases_right, bandF, sum_dotProduct, sub_self,
            Pi.zero_apply]
        rw [hdefect c] at h0
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg]
        exact (eq_neg_of_add_eq_zero_left h0).symm
      · have h0 : lift (Pi.single (0 : Fin (N + 1)) (1 : R)) = 0 := by
          funext l
          induction l using Fin.addCases <;> simp [lift, chainCoeff]
        simp [hΦ, h0]
  have hsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨c, hc, -⟩ := Matrix.existsUnique_triangularSystem_eq u f s
      (Fin.addCases (0 : Fin N → R) y)
    refine ⟨∑ l, c l • u l, (Submodule.Quotient.eq _).2 ⟨-fun b => c (Fin.natAdd N b), ?_⟩⟩
    have hy : bandDefect t lo' hi' c = y := by
      funext a
      simp [hd, hc]
    rw [hdefect c] at hy
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg, ← hy]
    simp
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (Φ.quotKerEquivOfSurjective hsurj)⟩

end Burau
