/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing
import Canon.Lemmas.KTheory.ProjectiveTwisting
import Canon.Lemmas.KTheory.TwistingFibre
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Module

/-!
# Thom classes of representations with spinors

For a representation of `G` on a real vector space `V` of even dimension `2m` with a positive
quadratic form and an irreducible module of spinors, the Thom class is the difference of the
graph projection of Clifford multiplication and the projection on the odd spinors, in the
equivariant `K`-group with compact supports of `V`.

## Main definitions

* `KTheory.SpinorModule G V q`: a module of spinors with a compatible action of `G`.
* `KTheory.SpinorModule.thomClass`: its Thom class.
* `KTheory.CompactOperatorBundle.scalarPairing`: the pairing of a twisting with no twisting.
-/

noncomputable section

open Topology Matrix Filter

namespace KTheory

/-- A **module of spinors** of rank `2^m` for a real representation `V` of `G` of dimension
`2 * m` with a quadratic form `q`: a space `ℂ^(2^m)` with a continuous unitary representation, a
grading that the group preserves, and an equivariant Clifford multiplication by odd self-adjoint
matrices with `c(v)² = q(v)`.  The space is finite-dimensional and the form is positive
definite; being also continuous and going to infinity at infinity, it makes the topology of `V`
the Euclidean one.

See more: standard textbooks
Convention: spinors are irreducible, so their rank is `2^m`; a module is a Spin^c structure on the representation with the orientation that the grading fixes. -/
structure SpinorModule (G V : Type*) [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [MulAction G V] (q : V → ℝ) where
  /-- Half the dimension. -/
  m : ℕ
  /-- `V` is finite-dimensional. -/
  finiteDimensional : FiniteDimensional ℝ V
  /-- The dimension of `V` is `2 * m`. -/
  finrank_eq : Module.finrank ℝ V = 2 * m
  /-- The representation on the spinors. -/
  rep : G →* Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ
  /-- It is continuous. -/
  continuous_rep : Continuous rep
  /-- It is unitary. -/
  rep_mem_unitary : ∀ g, rep g ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ
  /-- The even spinors, among the vectors of the standard basis. -/
  even : Fin (2 ^ m) → Bool
  /-- The group preserves the grading. -/
  rep_even : ∀ g i j, even i ≠ even j → rep g i j = 0
  /-- Clifford multiplication. -/
  clifford : V →ₗ[ℝ] Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ
  /-- It is continuous. -/
  continuous_clifford : Continuous clifford
  /-- It is odd. -/
  clifford_odd : ∀ v i j, even i = even j → clifford v i j = 0
  /-- It is self-adjoint. -/
  clifford_conjTranspose : ∀ v, (clifford v)ᴴ = clifford v
  /-- Its square is the form. -/
  clifford_mul_self : ∀ v, clifford v * clifford v = (q v : ℂ) • 1
  /-- It is equivariant. -/
  rep_clifford : ∀ g v, rep g * clifford v = clifford (g • v) * rep g
  /-- The form is continuous. -/
  continuous_form : Continuous q
  /-- The form tends to infinity at infinity. -/
  tendsto_form : Tendsto q (cocompact V) atTop
  /-- The form is positive definite. -/
  form_pos : ∀ v, v ≠ 0 → 0 < q v

namespace SpinorModule

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] {q : V → ℝ} (S : SpinorModule G V q)

/-- The projection on the even spinors. -/
def evenProj : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ :=
  diagonal fun i => if S.even i then 1 else 0

/-- The projection on the odd spinors. -/
def oddProj : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ :=
  diagonal fun i => if S.even i then 0 else 1

/-- The projection on the graph of Clifford multiplication by `v` from even to odd spinors. -/
def graphProj (v : V) : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ :=
  ((1 + q v : ℝ) : ℂ)⁻¹ • (S.evenProj + S.clifford v + (q v : ℂ) • S.oddProj)

include S in
/-- The form is not negative. -/
theorem form_nonneg (v : V) : 0 ≤ q v := by
  have i : Fin (2 ^ S.m) := ⟨0, Nat.two_pow_pos _⟩
  have h := congrFun (congrFun (S.clifford_mul_self v) i) i
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, mul_apply] at h
  have h' : ∑ j, Complex.normSq (S.clifford v i j) = q v := by
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_sum, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [← congrFun (congrFun (S.clifford_conjTranspose v) j) i]
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj]
  exact h' ▸ Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

/-- The entries of Clifford multiplication are bounded by the square root of the form. -/
theorem normSq_clifford_le (v : V) (i j : Fin (2 ^ S.m)) :
    Complex.normSq (S.clifford v i j) ≤ q v := by
  have h := congrFun (congrFun (S.clifford_mul_self v) i) i
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, mul_apply] at h
  have h' : ∑ j, Complex.normSq (S.clifford v i j) = q v := by
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_sum, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [← congrFun (congrFun (S.clifford_conjTranspose v) j) i]
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj]
  exact h' ▸ Finset.single_le_sum (f := fun j => Complex.normSq (S.clifford v i j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ j)

/-- The grading projections are complementary idempotents. -/
theorem oddProj_mul_self : S.oddProj * S.oddProj = S.oddProj ∧
    S.evenProj * S.evenProj = S.evenProj ∧ S.evenProj * S.oddProj = 0 ∧
    S.oddProj * S.evenProj = 0 ∧ S.evenProj + S.oddProj = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> by_cases h : i = j <;>
    cases h' : S.even j <;> simp [oddProj, evenProj, h, h', Matrix.one_apply]

/-- Clifford multiplication exchanges the grading projections. -/
theorem evenProj_clifford (v : V) : S.evenProj * S.clifford v = S.clifford v * S.oddProj ∧
    S.oddProj * S.clifford v = S.clifford v * S.evenProj := by
  constructor <;> ext i j <;> simp only [oddProj, evenProj, diagonal_mul, mul_diagonal] <;>
    cases hi : S.even i <;> cases hj : S.even j <;>
      simp [S.clifford_odd v i j, hi, hj]

/-- The graph projection is idempotent. -/
theorem graphProj_mul_self (v : V) : S.graphProj v * S.graphProj v = S.graphProj v := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := S.oddProj_mul_self
  obtain ⟨h6, h7⟩ := S.evenProj_clifford v
  have hne : ((1 + q v : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by linarith [S.form_nonneg v])
  have hc : S.clifford v * S.evenProj + S.clifford v * S.oddProj = S.clifford v := by
    rw [← mul_add, h5, mul_one]
  have key : (S.evenProj + S.clifford v + (q v : ℂ) • S.oddProj) *
      (S.evenProj + S.clifford v + (q v : ℂ) • S.oddProj) =
      ((1 + q v : ℝ) : ℂ) • (S.evenProj + S.clifford v + (q v : ℂ) • S.oddProj) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, h2, h3, h4, h6, h7,
      S.clifford_mul_self v, smul_zero, add_zero, zero_add]
    conv_rhs => rw [← hc]
    rw [← h5]
    push_cast
    module
  rw [graphProj, smul_mul_smul_comm, key, smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- The group commutes with the grading projections. -/
theorem rep_oddProj (g : G) : S.rep g * S.oddProj = S.oddProj * S.rep g ∧
    S.rep g * S.evenProj = S.evenProj * S.rep g := by
  constructor <;> ext i j <;> simp only [oddProj, evenProj, diagonal_mul, mul_diagonal] <;>
    cases hi : S.even i <;> cases hj : S.even j <;>
      simp [S.rep_even g i j, hi, hj]

include S in
/-- The form is invariant. -/
theorem form_smul (g : G) (v : V) : q (g • v) = q v := by
  have i : Fin (2 ^ S.m) := ⟨0, Nat.two_pow_pos _⟩
  have h : S.rep g * (S.clifford v * S.clifford v) =
      S.clifford (g • v) * S.clifford (g • v) * S.rep g := by
    rw [← mul_assoc, S.rep_clifford, mul_assoc, S.rep_clifford, ← mul_assoc]
  rw [S.clifford_mul_self, S.clifford_mul_self, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    at h
  have h' := congrArg (· * star (S.rep g)) h
  simp only [smul_mul_assoc, (Matrix.mem_unitaryGroup_iff.1 (S.rep_mem_unitary g))] at h'
  have h'' := congrFun (congrFun h' i) i
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h''
  exact_mod_cast h''.symm

/-- The graph projection is equivariant. -/
theorem rep_graphProj (g : G) (v : V) :
    S.rep g * S.graphProj v = S.graphProj (g • v) * S.rep g := by
  simp only [graphProj, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, S.form_smul,
    (S.rep_oddProj g).1, (S.rep_oddProj g).2, S.rep_clifford]

/-- An entry of the difference of the graph projection and the odd projection is small outside
a compact set. -/
theorem exists_isCompact_graphProj_le (i j : Fin (2 ^ S.m)) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set V, IsCompact K ∧ ∀ v ∉ K, ‖S.graphProj v i j - S.oddProj i j‖ < ε := by
  obtain ⟨K, hK, hKC⟩ := mem_cocompact.1
    (S.tendsto_form (eventually_gt_atTop (max 1 ((4 / ε) ^ 2))))
  refine ⟨K, hK, fun v hv => ?_⟩
  have hq : max 1 ((4 / ε) ^ 2) < q v := hKC hv
  obtain ⟨hq1, hq2⟩ := max_lt_iff.1 hq
  have hs : 1 ≤ Real.sqrt (q v) := Real.one_le_sqrt.2 hq1.le
  have hs2 : Real.sqrt (q v) * Real.sqrt (q v) = q v := Real.mul_self_sqrt (S.form_nonneg v)
  have hbig : 4 / ε < Real.sqrt (q v) := Real.lt_sqrt_of_sq_lt hq2
  have hdiff : S.graphProj v i j - S.oddProj i j =
      ((1 + q v : ℝ) : ℂ)⁻¹ * (S.evenProj i j + S.clifford v i j - S.oddProj i j) := by
    have hne : ((1 + q v : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by linarith [S.form_nonneg v])
    simp only [graphProj, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    push_cast at hne ⊢
    field_simp
    ring
  have h1 : ‖S.evenProj i j‖ ≤ 1 := by
    by_cases h : i = j <;> cases he : S.even j <;> simp [evenProj, h, he]
  have h2 : ‖S.oddProj i j‖ ≤ 1 := by
    by_cases h : i = j <;> cases he : S.even j <;> simp [oddProj, h, he]
  have h3 : ‖S.clifford v i j‖ ≤ Real.sqrt (q v) := by
    rw [Complex.norm_def]
    exact Real.sqrt_le_sqrt (S.normSq_clifford_le v i j)
  rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith [S.form_nonneg v] : 0 < 1 + q v)]
  calc (1 + q v)⁻¹ * ‖S.evenProj i j + S.clifford v i j - S.oddProj i j‖
      ≤ (1 + q v)⁻¹ * (3 * Real.sqrt (q v)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity [S.form_nonneg v])
        linarith [norm_sub_le (S.evenProj i j + S.clifford v i j) (S.oddProj i j),
          norm_add_le (S.evenProj i j) (S.clifford v i j)]
    _ < ε := by
        rw [inv_mul_lt_iff₀ (by linarith [S.form_nonneg v])]
        have h4 : 4 < ε * Real.sqrt (q v) := by
          rwa [div_lt_iff₀ hε, mul_comm] at hbig
        nlinarith [hs2, mul_lt_mul_of_pos_right h4 (lt_of_lt_of_le one_pos hs)]

variable [ContinuousSMul G V]

/-- A scalar function as a section of no twisting over `V`. -/
def scalarSection (f : V → ℂ) (hf : Continuous f)
    (h0 : ∀ ε : ℝ, 0 < ε → ∃ K : Set V, IsCompact K ∧ ∀ v ∉ K, ‖f v‖ < ε) :
    (trivialTwisting G V ℂ).sectionAlgebra :=
  ⟨fun r => f r.1 • (1 : ℂ →L[ℂ] ℂ),
    (hf.comp continuous_fst).smul continuous_const,
    fun r => (isCompactOperator_id (E := ℂ)).comp_clm (f r.1 • (1 : ℂ →L[ℂ] ℂ)),
    fun r u => by
      change f r.1 • (1 : ℂ →L[ℂ] ℂ) = star (u : ℂ →L[ℂ] ℂ) * (f r.1 • 1) * u
      rw [mul_smul_comm, mul_one, smul_mul_assoc, Unitary.star_mul_self_of_mem u.2],
    fun ε hε => by
      obtain ⟨K, hK, h⟩ := h0 ε hε
      refine ⟨K, hK, fun r hr => ?_⟩
      change ‖f r.1 • (1 : ℂ →L[ℂ] ℂ)‖ < ε
      rw [norm_smul, norm_one, mul_one]
      exact h r.1 hr⟩

/-- The matrix of the graph projection over the scalar functions on `V` with a unit adjoined. -/
def graphMatrix :
    Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m))
      (Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) :=
  Matrix.of fun i j => algebraMap ℂ _ (S.oddProj i j) + ↑(scalarSection (G := G)
    (fun v => S.graphProj v i j - S.oddProj i j)
    (by
      refine Continuous.sub ?_ continuous_const
      simp only [graphProj, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      have hq : Continuous fun v => (q v : ℂ) := Complex.continuous_ofReal.comp S.continuous_form
      refine (Continuous.inv₀ (Complex.continuous_ofReal.comp
        (continuous_const.add S.continuous_form))
        fun v => Complex.ofReal_ne_zero.2 (ne_of_gt (add_pos_of_pos_of_nonneg one_pos
          (S.form_nonneg v)))).mul ?_
      exact (continuous_const.add ((continuous_apply_apply i j).comp S.continuous_clifford)).add
        (hq.mul continuous_const))
    (S.exists_isCompact_graphProj_le i j))

/-- The value at a frame of a scalar function with a unit adjoined. -/
def evalAt (r : (trivialProjectiveRep G ℂ).Frames V) :
    Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra →ₐ[ℂ] (ℂ →L[ℂ] ℂ) :=
  Unitization.lift
    { toFun := fun s => s.1 r
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }

omit [AddCommGroup V] [Module ℝ V] in
/-- Matrices of scalar functions with a unit adjoined are determined by their values. -/
theorem matrix_ext {k : Type*}
    {A B : Matrix k k (Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra)}
    (h₀ : A.map (Unitization.fstHom ℂ _) = B.map (Unitization.fstHom ℂ _))
    (h : ∀ r, A.map (evalAt r) = B.map (evalAt r)) : A = B := by
  refine Matrix.ext fun i j => ?_
  have h1 : (A i j).fst = (B i j).fst := congrFun (congrFun h₀ i) j
  refine Unitization.ext h1 (Subtype.ext (funext fun r => ?_))
  have h2 := congrFun (congrFun (h r) i) j
  simp only [map_apply, evalAt, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply, h1,
    add_right_inj] at h2
  exact h2

/-- The scalar part of the matrix of the graph projection is the odd projection. -/
theorem graphMatrix_map_fst : S.graphMatrix.map (Unitization.fstHom ℂ _) = S.oddProj := by
  ext i j
  simp [graphMatrix, Unitization.algebraMap_eq_inl]

/-- The values of the matrix of the graph projection are the graph projections. -/
theorem graphMatrix_map_evalAt (r : (trivialProjectiveRep G ℂ).Frames V) :
    S.graphMatrix.map (evalAt r) = (S.graphProj r.1).map (algebraMap ℂ (ℂ →L[ℂ] ℂ)) := by
  ext i j
  simp only [graphMatrix, map_apply, of_apply, evalAt, map_add, AlgHom.commutes,
    Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply, Unitization.fst_inr, map_zero,
    Unitization.snd_inr, zero_add]
  simp [scalarSection, Algebra.algebraMap_eq_smul_one, ← add_smul]

/-- The equivariant idempotent of the graph projection. -/
def graphIdempotent : EquivariantIdempotent (trivialTwisting G V ℂ).action where
  rank := 2 ^ S.m
  rep := S.rep
  continuous_rep := S.continuous_rep
  matrix := S.graphMatrix
  isIdempotentElem := matrix_ext
    (by rw [Matrix.map_mul, S.graphMatrix_map_fst, S.oddProj_mul_self.1])
    fun r => by rw [Matrix.map_mul, S.graphMatrix_map_evalAt, ← Matrix.map_mul,
      S.graphProj_mul_self]
  equivariant g := by
    have hr : ∀ {B : Type} [Semiring B] [Algebra ℂ B]
        (f : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra →ₐ[ℂ] B),
        ((S.rep g).map (algebraMap ℂ _)).map f = (S.rep g).map (algebraMap ℂ B) := fun f => by
      ext i j
      simp
    refine matrix_ext ?_ fun r => ?_
    · have hfst : (S.graphMatrix.map ((trivialTwisting G V ℂ).action g)).map
          (Unitization.fstHom ℂ _) = S.oddProj := by
        ext i j
        simp [graphMatrix, CompactOperatorBundle.action, Unitization.algebraMap_eq_inl]
      rw [Matrix.map_mul, Matrix.map_mul, hfst, S.graphMatrix_map_fst]
      have he : ((S.rep g).map (algebraMap ℂ (Unitization ℂ
          (trivialTwisting G V ℂ).sectionAlgebra))).map (Unitization.fstHom ℂ _) = S.rep g := by
        ext i j
        simp
      rw [he, (S.rep_oddProj g).1]
    · have hev : (S.graphMatrix.map ((trivialTwisting G V ℂ).action g)).map (evalAt r) =
          S.graphMatrix.map (evalAt (g⁻¹ • r)) := by
        ext i j
        simp [graphMatrix, evalAt, CompactOperatorBundle.action, CompactOperatorBundle.translate,
          Unitization.algebraMap_eq_inl]
      rw [Matrix.map_mul, Matrix.map_mul, hev, hr, S.graphMatrix_map_evalAt,
        S.graphMatrix_map_evalAt, ← Matrix.map_mul, ← Matrix.map_mul]
      refine congrArg (fun M => Matrix.map M (algebraMap ℂ (ℂ →L[ℂ] ℂ))) ?_
      change S.rep g * S.graphProj (g⁻¹ • r.1) = S.graphProj r.1 * S.rep g
      rw [S.rep_graphProj, smul_inv_smul]

/-- The equivariant idempotent of the odd spinors. -/
def oddIdempotent : EquivariantIdempotent (trivialTwisting G V ℂ).action where
  rank := 2 ^ S.m
  rep := S.rep
  continuous_rep := S.continuous_rep
  matrix := S.oddProj.map (algebraMap ℂ _)
  isIdempotentElem := by
    rw [IsIdempotentElem, ← Matrix.map_mul, S.oddProj_mul_self.1]
  equivariant g := by
    rw [Matrix.map_map, show ((trivialTwisting G V ℂ).action g) ∘ (algebraMap ℂ _) =
      algebraMap ℂ _ from funext fun c => AlgHom.commutes _ c, ← Matrix.map_mul,
      ← Matrix.map_mul, (S.rep_oddProj g).1]

/-- The **Thom class** of a representation with a module of spinors: the class of the graph
projection of Clifford multiplication from even to odd spinors minus that of the odd spinors, in
the equivariant `K`-group with compact supports of `V`.

See more: standard textbooks
Convention: the symbol goes from even to odd spinors, so the class restricts at the origin to even minus odd spinors. -/
def thomClass : equivariantK0 (trivialTwisting G V ℂ).action :=
  equivariantK0.of S.graphIdempotent - equivariantK0.of S.oddIdempotent

end SpinorModule

namespace CompactOperatorBundle

variable {G X Y V H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  (τ : CompactOperatorBundle G X H P) (f : EquivariantMap G Y X)

/-- The projection `Y × V → Y → X`. -/
def compFst : EquivariantMap G (Y × V) X :=
  ⟨f.1.comp ⟨Prod.fst, continuous_fst⟩, fun g y => f.2 g y.1⟩

/-- The scalar by which an operator of `ℂ` multiplies. -/
def scalarOf : (ℂ →L[ℂ] ℂ) →ₐ[ℂ] ℂ where
  toFun T := T 1
  map_one' := rfl
  map_mul' T T' := by
    rw [mul_apply_eq_comp]
    conv_lhs => rw [← mul_one (T' 1), ← smul_eq_mul, map_smul]
    rw [smul_eq_mul, mul_comm]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]

/-- The pairing of the pull-back of a twisting to `Y` with no twisting over `V`, to the pull-back
to `Y × V`: the product of a frame over `y` and a point `v` is the same frame over `(y, v)`. -/
def scalarPairing : Pairing (τ.pullback f) (trivialTwisting G V ℂ)
    (τ.pullback (compFst (V := V) f))
    (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)) where
  tensor := LinearMap.flip (LinearMap.lsmul ℂ H)
  inner_tensor v v' w w' := by
    simp [inner_smul_left, inner_smul_right, RCLike.inner_apply]
    ring
  dense_tensor := by
    refine top_unique fun v _ => Submodule.le_topologicalClosure _ ?_
    exact Submodule.subset_span ⟨(v, 1), by simp⟩
  left := AlgHom.id ℂ _
  left_tensor T v w := by simp
  right := (Algebra.ofId ℂ (H →L[ℂ] H)).comp scalarOf
  right_tensor T v w := by
    have h : T w = w • T 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, scalarOf, h, smul_smul]
    rfl
  frame p r := ⟨((p.1.1, r.1), p.1.2), p.2⟩
  continuous_frame := by
    refine Continuous.subtype_mk ?_ _
    exact (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_snd.comp continuous_subtype_val).comp continuous_fst)
  proj_frame _ _ := rfl
  frame_smul _ _ _ := rfl
  frame_act_left p r u := ⟨u, rfl, rfl⟩
  frame_act_right p r v := by
    have hz : scalarOf (v : ℂ →L[ℂ] ℂ) * star (scalarOf (v : ℂ →L[ℂ] ℂ)) = 1 := by
      have hn := Unitary.norm_map v (1 : ℂ)
      rw [norm_one] at hn
      rw [Complex.star_def, Complex.mul_conj', show ‖scalarOf (v : ℂ →L[ℂ] ℂ)‖ = 1 from hn]
      simp
    refine ⟨⟨algebraMap ℂ (H →L[ℂ] H) (scalarOf (v : ℂ →L[ℂ] ℂ)), ?_⟩, rfl, ?_⟩
    · rw [Unitary.mem_iff]
      simp only [Algebra.algebraMap_eq_smul_one, star_smul, star_one, smul_mul_assoc, one_mul,
        smul_smul, mul_comm (star _), hz, one_smul, and_self]
    · refine Subtype.ext (Prod.ext rfl ?_)
      change p.1.2 = τ.act p.1.2 _
      refine ((τ.act_eq_self_iff p.1.2 _).2 ⟨scalarOf (v : ℂ →L[ℂ] ℂ), ?_⟩).symm
      simp [Algebra.algebraMap_eq_smul_one]

section thom

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V]
  [ContinuousSMul G V] {q : V → ℝ}

/-- The class `z` over `Y × V` is the **image of `x` under the Thom homomorphism** of spinors `S`
of the representation `V`: the exterior product of `x` with the Thom class of `S`, the untwisted
class over `V`, in the twisted group for the pull-back of the twisting to `Y × V`.

See more: standard textbooks
Convention: the Thom class is multiplied from the right, as the coordinates of `V` come last. The twisted groups are the classes of rank zero. -/
def IsThomImage (S : SpinorModule G V q) (x : equivariantK0 (τ.pullback f).action)
    (z : equivariantK0 (τ.pullback (compFst (V := V) f)).action) : Prop :=
  (τ.scalarPairing f).IsProduct x S.thomClass z

variable {Z H' Q : Type*} [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace Q] [MulAction G Q]

/-- The class `x` over `Z` is **the push-forward of `c` along the zero section of a trivialised
tubular neighbourhood**, an open `j : Y × V → Z`, with the orientation of spinors `S`: the exterior
product of `c` with the Thom class of `S` extends by zero along `j` to `x`.  The product is formed
through `κ`, an identification of the twisting `σ` of `Y` with that of `Z` along `j`: a pairing of
`σ` with no twisting over `V`.  It is an argument, since two identifications differ by an
equivariant line bundle on `Y`, and so do the push-forwards; for a given `κ` a class with compact
support has exactly one push-forward.

See more: standard textbooks
Convention: the Thom class product, formed from the right, is extended by zero; the identification `κ` of the twistings is an argument, as two of them differ by an equivariant line bundle on `Y`. The normal bundle is the trivial bundle of the representation. The twisted groups are the classes of rank zero. -/
def IsTubularPushforward {σ : CompactOperatorBundle G Y H' Q} (b : EquivariantMap G Z X)
    (j : EquivariantMap G (Y × V) Z) (hj : IsOpenEmbedding j.1)
    (κ : Pairing σ (trivialTwisting G V ℂ)
      (τ.pullback (⟨b.1.comp j.1, fun g y => (congrArg b.1 (j.2 g y)).trans (b.2 g (j.1 y))⟩ :
        EquivariantMap G (Y × V) X))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
    (S : SpinorModule G V q) (c : equivariantK0 σ.action)
    (x : equivariantK0 (τ.pullback b).action) : Prop :=
  ∃ z, κ.IsProduct c S.thomClass z ∧ τ.pushOpen _ b j (fun _ => rfl) hj z = x

end thom

end CompactOperatorBundle

end KTheory
