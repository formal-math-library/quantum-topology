/-
The complex algebraic hull of a compact group of real orthogonal matrices.
-/
import Canon.Lemmas.JonesRep.LieClosure
import Canon.Lemmas.SymmetryType.Lorentz
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# The algebraic hull of a compact group of orthogonal matrices

For a homomorphism `σ` from a group to the real orthogonal matrices, `hull σ` is the set of the
complex matrices at which every polynomial in the entries vanishes that vanishes on the image
of `σ`.  It is a closed group of complex orthogonal matrices, stable under complex conjugation,
and contains all complex one-parameter groups of which it contains the real part.  If the group
is compact, then the real matrices of the hull are the image of `σ`: compact groups of matrices
are algebraic.

## Main results

* `Checks.AlgebraicHull.exp_smul_mem_of_forall_real`: complex one-parameter groups.
* `Checks.AlgebraicHull.exp_smul_mem_of_isHermitian`: real powers of positive matrices.
* `Checks.AlgebraicHull.exists_eq_of_map_mem`: the real points.
-/

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

universe u

namespace Checks.AlgebraicHull

variable {m : Type u} [Fintype m] [DecidableEq m]

/-! ### Polynomial functions -/

variable (m) in
/-- The polynomial functions of the entries of a complex matrix. -/
def polynomials : Subalgebra ℂ (Matrix m m ℂ → ℂ) :=
  Algebra.adjoin ℂ (Set.range fun (p : m × m) (x : Matrix m m ℂ) => x p.1 p.2)

/-- The map `F` from matrices to matrices has polynomial entries. -/
def IsPolynomial (F : Matrix m m ℂ → Matrix m m ℂ) : Prop :=
  ∀ i j, (fun x => F x i j) ∈ polynomials m

omit [Fintype m] [DecidableEq m] in
/-- The identity has polynomial entries. -/
theorem isPolynomial_id : IsPolynomial fun x : Matrix m m ℂ => x :=
  fun i j => Algebra.subset_adjoin ⟨(i, j), rfl⟩

omit [Fintype m] [DecidableEq m] in
/-- Constant maps have polynomial entries. -/
theorem isPolynomial_const (a : Matrix m m ℂ) : IsPolynomial fun _ : Matrix m m ℂ => a :=
  fun i j => (polynomials m).algebraMap_mem (a i j)

omit [DecidableEq m] in
/-- The product of two maps with polynomial entries has polynomial entries. -/
theorem IsPolynomial.mul {F G : Matrix m m ℂ → Matrix m m ℂ} (hF : IsPolynomial F)
    (hG : IsPolynomial G) : IsPolynomial fun x => F x * G x := fun i j => by
  have h : (fun x => (F x * G x) i j) = ∑ k, (fun x => F x i k) * fun x => G x k j := by
    funext x
    simp [Matrix.mul_apply]
  rw [h]
  exact sum_mem fun k _ => mul_mem (hF i k) (hG k j)

omit [Fintype m] [DecidableEq m] in
/-- The transpose of a map with polynomial entries has polynomial entries. -/
theorem IsPolynomial.transpose {F : Matrix m m ℂ → Matrix m m ℂ} (hF : IsPolynomial F) :
    IsPolynomial fun x => (F x)ᵀ :=
  fun i j => hF j i

omit [Fintype m] [DecidableEq m] in
/-- A polynomial function of a map with polynomial entries is a polynomial function. -/
theorem IsPolynomial.comp_mem {F : Matrix m m ℂ → Matrix m m ℂ} (hF : IsPolynomial F)
    {p : Matrix m m ℂ → ℂ} (hp : p ∈ polynomials m) : (fun x => p (F x)) ∈ polynomials m := by
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hp
    exact hF i j
  | algebraMap a => exact (polynomials m).algebraMap_mem a
  | add p q _ _ hp hq => exact add_mem hp hq
  | mul p q _ _ hp hq => exact mul_mem hp hq

omit [Fintype m] [DecidableEq m] in
/-- Polynomial functions are continuous. -/
theorem continuous_of_mem {p : Matrix m m ℂ → ℂ} (hp : p ∈ polynomials m) : Continuous p := by
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hp
    exact continuous_id.matrix_elem i j
  | algebraMap a => exact continuous_const
  | add p q _ _ hp hq => exact hp.add hq
  | mul p q _ _ hp hq => exact hp.mul hq

/-- Polynomial functions are complex differentiable. -/
theorem differentiable_of_mem {p : Matrix m m ℂ → ℂ} (hp : p ∈ polynomials m) :
    Differentiable ℂ p := by
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hp
    exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).differentiable
  | algebraMap a => exact differentiable_const a
  | add p q _ _ hp hq => exact hp.add hq
  | mul p q _ _ hp hq => exact hp.mul hq

omit [Fintype m] [DecidableEq m] in
/-- The complex conjugate of a polynomial function at the complex conjugate of a matrix is a
polynomial function of the matrix. -/
theorem exists_conj {p : Matrix m m ℂ → ℂ} (hp : p ∈ polynomials m) :
    ∃ q ∈ polynomials m, ∀ x : Matrix m m ℂ,
      q x = starRingEnd ℂ (p (x.map (starRingEnd ℂ))) := by
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hp
    exact ⟨_, isPolynomial_id i j, fun x => by simp⟩
  | algebraMap a => exact ⟨_, (polynomials m).algebraMap_mem (starRingEnd ℂ a), fun x => rfl⟩
  | add p q _ _ hp hq =>
    obtain ⟨p', hp', hp⟩ := hp
    obtain ⟨q', hq', hq⟩ := hq
    exact ⟨_, add_mem hp' hq', fun x => by simp [hp, hq]⟩
  | mul p q _ _ hp hq =>
    obtain ⟨p', hp', hp⟩ := hp
    obtain ⟨q', hq', hq⟩ := hq
    exact ⟨_, mul_mem hp' hq', fun x => by simp [hp, hq]⟩

/-! ### The hull -/

variable {K : Type*} [Group K] (σ : K →* orthogonalGroup m ℝ)

/-- The matrix of an element of the group, read as a complex matrix. -/
def point (k : K) : Matrix m m ℂ :=
  (σ k : Matrix m m ℝ).map (algebraMap ℝ ℂ)

/-- The algebraic hull: the complex matrices at which every polynomial function vanishes that
vanishes on the group. -/
def hull : Set (Matrix m m ℂ) :=
  {x | ∀ p ∈ polynomials m, (∀ k, p (point σ k) = 0) → p x = 0}

/-- The elements of the group lie in the hull. -/
theorem point_mem (k : K) : point σ k ∈ hull σ :=
  fun _ _ h => h k

/-- The matrix of a product. -/
theorem point_mul (k k' : K) : point σ (k * k') = point σ k * point σ k' := by
  rw [point, map_mul, Submonoid.coe_mul, Matrix.map_mul]
  rfl

/-- The matrix of the unit. -/
theorem point_one : point σ 1 = 1 := by
  rw [point, map_one, Submonoid.coe_one, Matrix.map_one _ (map_zero _) (map_one _)]

/-- The matrix of the inverse is the transpose. -/
theorem point_inv (k : K) : point σ k⁻¹ = (point σ k)ᵀ := by
  rw [point, map_inv]
  rfl

/-- The matrices of the elements are real. -/
theorem point_map_conj (k : K) : (point σ k).map (starRingEnd ℂ) = point σ k :=
  LorentzMatrix.map_conj_map_ofReal _

variable {σ}

/-- The hull contains the unit matrix. -/
theorem one_mem : (1 : Matrix m m ℂ) ∈ hull σ :=
  point_one σ ▸ point_mem σ 1

/-- The hull is stable under products. -/
theorem mul_mem' {x y : Matrix m m ℂ} (hx : x ∈ hull σ) (hy : y ∈ hull σ) : x * y ∈ hull σ :=
  fun p hp h => hx _ ((isPolynomial_id.mul (isPolynomial_const y)).comp_mem hp) fun k =>
    hy _ (((isPolynomial_const (point σ k)).mul isPolynomial_id).comp_mem hp) fun k' => by
      rw [← point_mul]
      exact h _

/-- The hull is stable under transposition. -/
theorem transpose_mem {x : Matrix m m ℂ} (hx : x ∈ hull σ) : xᵀ ∈ hull σ :=
  fun p hp h => hx _ (isPolynomial_id.transpose.comp_mem hp) fun k => by
    rw [← point_inv]
    exact h _

/-- The matrices of the hull are complex orthogonal. -/
theorem mul_transpose {x : Matrix m m ℂ} (hx : x ∈ hull σ) : x * xᵀ = 1 := by
  ext i j
  refine sub_eq_zero.1 (hx (fun x => (x * xᵀ) i j - (1 : Matrix m m ℂ) i j)
    (sub_mem (isPolynomial_id.mul isPolynomial_id.transpose i j) (isPolynomial_const 1 i j))
    fun k => ?_)
  rw [← point_inv, ← point_mul, mul_inv_cancel, point_one, sub_self]

/-- The matrices of the hull are complex orthogonal. -/
theorem transpose_mul {x : Matrix m m ℂ} (hx : x ∈ hull σ) : xᵀ * x = 1 :=
  mul_eq_one_comm.1 (mul_transpose hx)

/-- The hull is stable under complex conjugation. -/
theorem map_conj_mem {x : Matrix m m ℂ} (hx : x ∈ hull σ) : x.map (starRingEnd ℂ) ∈ hull σ := by
  intro p hp h
  obtain ⟨q, hq, hqp⟩ := exists_conj hp
  have h0 := hx q hq fun k => by rw [hqp, point_map_conj, h, map_zero]
  rwa [hqp, map_eq_zero] at h0

variable (σ) in
/-- The hull is closed. -/
theorem isClosed_hull : IsClosed (hull σ) := by
  have h : hull σ = ⋂ (p ∈ polynomials m) (_ : ∀ k, p (point σ k) = 0), p ⁻¹' {0} := by
    ext x
    simp [hull]
  rw [h]
  exact isClosed_iInter fun p => isClosed_iInter fun hp => isClosed_iInter fun _ =>
    isClosed_singleton.preimage (continuous_of_mem hp)

/-- The hull of a normal subgroup is stable under conjugation by the hull of the group. -/
theorem conj_mem {K' : Type*} [Group K'] {σ' : K' →* orthogonalGroup m ℝ}
    (hN : ∀ k k', ∃ k'', point σ k * point σ' k' * (point σ k)ᵀ = point σ' k'')
    {x y : Matrix m m ℂ} (hx : x ∈ hull σ) (hy : y ∈ hull σ') : x * y * xᵀ ∈ hull σ' :=
  fun p hp h => hx _ (((isPolynomial_id.mul (isPolynomial_const y)).mul
      isPolynomial_id.transpose).comp_mem hp) fun k =>
    hy _ ((((isPolynomial_const (point σ k)).mul isPolynomial_id).mul
      (isPolynomial_const (point σ k)ᵀ)).comp_mem hp) fun k' => by
        obtain ⟨k'', hk⟩ := hN k k'
        rw [hk]
        exact h _

/-- The hull of a subgroup lies in the hull of the group. -/
theorem hull_subset {K' : Type*} [Group K'] {σ' : K' →* orthogonalGroup m ℝ}
    (hN : ∀ k', ∃ k, point σ k = point σ' k') : hull σ' ⊆ hull σ :=
  fun x hx p hp h => hx p hp fun k' => by
    obtain ⟨k, hk⟩ := hN k'
    rw [← hk]
    exact h k

/-! ### One-parameter groups -/

/-- An entire function that vanishes on the real numbers vanishes. -/
theorem eq_zero_of_forall_real {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : ∀ t : ℝ, f t = 0)
    (z : ℂ) : f z = 0 := by
  have ha : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  refine ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ (0 : ℂ)) ?_ (Set.mem_univ z)
  have ht : Filter.Tendsto (fun k : ℕ => (((k : ℝ)⁻¹ : ℝ) : ℂ)) Filter.atTop
      (nhdsWithin 0 {0}ᶜ) := by
    have h1 := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat
    rw [Complex.ofReal_zero] at h1
    refine tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    simpa using this
  exact ht.frequently (Filter.Frequently.of_forall fun k => h _)

/-- If the hull contains a real one-parameter group, then it contains the complex one. -/
theorem exp_smul_mem_of_forall_real {X : Matrix m m ℂ}
    (h : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ hull σ) (z : ℂ) :
    NormedSpace.exp (z • X) ∈ hull σ := by
  intro p hp hσ
  refine eq_zero_of_forall_real (f := fun z => p (NormedSpace.exp (z • X)))
    ((differentiable_of_mem hp).comp fun z =>
      (hasDerivAt_exp_smul_const (𝕂 := ℂ) X z).differentiableAt) (fun t => ?_) z
  have := h t p hp hσ
  rwa [← Complex.coe_smul] at this

/-- The functions `t ↦ exp (r t)` of a real variable, for real `r`, are linearly independent, and
even their restrictions to the natural numbers are. -/
theorem linearIndependent_exp :
    LinearIndependent ℂ fun (r : ℝ) (k : ℕ) => ((Real.exp (r * k) : ℝ) : ℂ) := by
  let φ : ℝ → (Multiplicative ℕ →* ℂ) := fun r =>
    { toFun := fun k => ((Real.exp (r * (Multiplicative.toAdd k : ℕ)) : ℝ) : ℂ)
      map_one' := by simp
      map_mul' := fun a b => by
        rw [toAdd_mul, Nat.cast_add, mul_add, Real.exp_add, Complex.ofReal_mul] }
  have hφ : Function.Injective φ := fun r s h => by
    have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    have h2 : ((Real.exp (r * (1 : ℕ)) : ℝ) : ℂ) = ((Real.exp (s * (1 : ℕ)) : ℝ) : ℂ) := h1
    rw [Complex.ofReal_inj, Real.exp_eq_exp] at h2
    simpa using h2
  exact (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp φ hφ

/-- The combinations of the functions `t ↦ exp (r t)` of a real variable, for real `r`. -/
def exponentials : Subalgebra ℂ (ℝ → ℂ) :=
  Algebra.adjoin ℂ (Set.range fun (r t : ℝ) => ((Real.exp (r * t) : ℝ) : ℂ))

/-- A combination of real exponential functions that vanishes at the natural numbers is zero. -/
theorem eq_zero_of_forall_nat {f : ℝ → ℂ} (hf : f ∈ exponentials) (h : ∀ k : ℕ, f k = 0) :
    f = 0 := by
  have hs : f ∈ Submodule.span ℂ (Set.range fun (r t : ℝ) => ((Real.exp (r * t) : ℝ) : ℂ)) := by
    have h1 : ((Submonoid.closure (Set.range fun (r t : ℝ) => ((Real.exp (r * t) : ℝ) : ℂ)) :
        Submonoid (ℝ → ℂ)) : Set (ℝ → ℂ)) ⊆
          Set.range fun (r t : ℝ) => ((Real.exp (r * t) : ℝ) : ℂ) := by
      intro g hg
      induction hg using Submonoid.closure_induction with
      | mem g hg => exact hg
      | one => exact ⟨0, funext fun t => by simp⟩
      | mul a b _ _ ha hb =>
        obtain ⟨r, rfl⟩ := ha
        obtain ⟨s, rfl⟩ := hb
        exact ⟨r + s, funext fun t => by simp [add_mul, Real.exp_add]⟩
    have h2 : f ∈ Subalgebra.toSubmodule exponentials := hf
    rw [exponentials, Algebra.adjoin_eq_span] at h2
    exact Submodule.span_mono h1 h2
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hs
  have hc : c = 0 := by
    refine (linearIndependent_iff.1 linearIndependent_exp) c (funext fun k => ?_)
    have := h k
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this
  simp [hc]

/-- The entries of the one-parameter group of a Hermitian matrix. -/
theorem exp_smul_apply_of_isHermitian {S : Matrix m m ℂ} (hS : S.IsHermitian) (t : ℝ) (i j : m) :
    NormedSpace.exp (t • S) i j =
      ∑ k, ((hS.eigenvectorUnitary : Matrix m m ℂ) i k *
        star ((hS.eigenvectorUnitary : Matrix m m ℂ) j k)) *
          ((Real.exp (hS.eigenvalues k * t) : ℝ) : ℂ) := by
  set U := hS.eigenvectorUnitary with hU
  have h1 : t • S = (U : Matrix m m ℂ) *
      diagonal (fun k => ((hS.eigenvalues k * t : ℝ) : ℂ)) * star (U : Matrix m m ℂ) := by
    conv_lhs => rw [hS.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext a b
    by_cases hab : a = b
    · subst hab; simp [mul_comm]
    · simp [hab]
  have h2 := Matrix.exp_units_conj (Unitary.toUnits U)
    (diagonal (fun k => ((hS.eigenvalues k * t : ℝ) : ℂ)) : Matrix m m ℂ)
  rw [h1]
  refine (congrFun (congrFun h2 i) j).trans ?_
  rw [Matrix.exp_diagonal, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal]
  have h3 : (NormedSpace.exp (fun k => ((hS.eigenvalues k * t : ℝ) : ℂ)) : m → ℂ) k =
      ((Real.exp (hS.eigenvalues k * t) : ℝ) : ℂ) := by
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [h3]
  exact mul_right_comm _ _ _

/-- If the hull contains the exponential of a Hermitian matrix, then it contains its real
one-parameter group. -/
theorem exp_smul_mem_of_isHermitian {S : Matrix m m ℂ} (hS : S.IsHermitian)
    (h : NormedSpace.exp S ∈ hull σ) (t : ℝ) : NormedSpace.exp (t • S) ∈ hull σ := by
  intro p hp hσ
  have hpow : ∀ k : ℕ, NormedSpace.exp ((k : ℝ) • S) ∈ hull σ := fun k => by
    induction k with
    | zero => simpa using one_mem
    | succ k ih =>
      have : ((k + 1 : ℕ) : ℝ) • S = (k : ℝ) • S + S := by push_cast; rw [add_smul, one_smul]
      rw [this, Matrix.exp_add_of_commute _ _ ((Commute.refl S).smul_left _)]
      exact mul_mem' ih h
  suffices hE : (fun t : ℝ => p (NormedSpace.exp (t • S))) ∈ exponentials from
    congrFun (eq_zero_of_forall_nat hE fun k => hpow k p hp hσ) t
  clear hσ
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hp
    have h1 : (fun t : ℝ => NormedSpace.exp (t • S) i j) = ∑ k,
        ((hS.eigenvectorUnitary : Matrix m m ℂ) i k *
          star ((hS.eigenvectorUnitary : Matrix m m ℂ) j k)) •
            fun t : ℝ => ((Real.exp (hS.eigenvalues k * t) : ℝ) : ℂ) := by
      funext t
      rw [exp_smul_apply_of_isHermitian hS]
      simp
    show (fun t : ℝ => NormedSpace.exp (t • S) i j) ∈ exponentials
    rw [h1]
    exact sum_mem fun k _ => exponentials.smul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) _
  | algebraMap a => exact exponentials.algebraMap_mem a
  | add p q _ _ hp hq => exact add_mem hp hq
  | mul p q _ _ hp hq => exact mul_mem hp hq

/-! ### The real points -/

variable (m) in
/-- The real polynomial functions of the entries of a real matrix. -/
def realPolynomials : Subalgebra ℝ C(Matrix m m ℝ, ℝ) :=
  Algebra.adjoin ℝ (Set.range fun p : m × m =>
    (⟨fun x => x p.1 p.2, continuous_id.matrix_elem p.1 p.2⟩ : C(Matrix m m ℝ, ℝ)))

omit [DecidableEq m] in
/-- A real polynomial function of a product is a sum of products of functions of the factors, of
which those of the first factor are polynomial. -/
theorem exists_eq_sum {g : C(Matrix m m ℝ, ℝ)} (hg : g ∈ realPolynomials m) :
    ∃ (ι : Type u) (_ : Fintype ι) (p : ι → Matrix m m ℂ → ℂ) (a : ι → C(Matrix m m ℝ, ℝ)),
      (∀ i, p i ∈ polynomials m) ∧ ∀ x y : Matrix m m ℝ,
        ((g (x * y) : ℝ) : ℂ) = ∑ i, p i (x.map (algebraMap ℝ ℂ)) * ((a i y : ℝ) : ℂ) := by
  induction hg using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hg
    refine ⟨m, inferInstance, fun k x => x i k,
      fun k => ⟨fun x => x k j, continuous_id.matrix_elem k j⟩, fun k => isPolynomial_id i k,
      fun x y => ?_⟩
    simp [Matrix.mul_apply]
  | algebraMap r =>
    exact ⟨PUnit, inferInstance, fun _ _ => 1, fun _ => algebraMap ℝ _ r,
      fun _ => (polynomials m).one_mem, fun x y => by simp⟩
  | add g h _ _ hg hh =>
    obtain ⟨ι, _, p, a, hp, hg⟩ := hg
    obtain ⟨κ, _, q, b, hq, hh⟩ := hh
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim p q, Sum.elim a b, ?_, fun x y => ?_⟩
    · rintro (i | i)
      exacts [hp i, hq i]
    · simp [hg, hh]
  | mul g h _ _ hg hh =>
    obtain ⟨ι, _, p, a, hp, hg⟩ := hg
    obtain ⟨κ, _, q, b, hq, hh⟩ := hh
    refine ⟨ι × κ, inferInstance, fun i x => p i.1 x * q i.2 x, fun i => a i.1 * b i.2,
      fun i => mul_mem (hp i.1) (hq i.2), fun x y => ?_⟩
    rw [ContinuousMap.mul_apply, Complex.ofReal_mul, hg, hh, Finset.sum_mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousMap.mul_apply, Complex.ofReal_mul]
    ring

omit [Fintype m] [DecidableEq m] in
/-- Real polynomial functions separate the real matrices. -/
theorem separatesPoints_realPolynomials : (realPolynomials m).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, j, hij⟩ : ∃ i j, x i j ≠ y i j := by
    by_contra! h
    exact hxy (Matrix.ext h)
  exact ⟨fun x => x i j, ⟨_, Algebra.subset_adjoin ⟨(i, j), rfl⟩, rfl⟩, hij⟩

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

/-- **Compact groups of matrices are algebraic**: the real matrices of the hull of a compact
group are the matrices of the group. -/
theorem exists_eq_of_map_mem (hσ : Continuous σ) {A : Matrix m m ℝ}
    (hA : A.map (algebraMap ℝ ℂ) ∈ hull σ) : ∃ k, (σ k : Matrix m m ℝ) = A := by
  by_contra! hne
  let c : K → Matrix m m ℝ := fun k => (σ k : Matrix m m ℝ)
  have hc : Continuous c := continuous_subtype_val.comp hσ
  have hcc : ∀ k k', c (k * k') = c k * c k' := fun k k' => by simp [c]
  have h1 : IsCompact (Set.range c) := isCompact_range hc
  have h2 : IsCompact (Set.range fun k => A * c k) := isCompact_range (continuous_const.mul hc)
  have hd : Disjoint (Set.range c) (Set.range fun k => A * c k) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨k, rfl⟩ ⟨k', hk⟩
    refine hne (k * k'⁻¹) ?_
    have h3 : c k' * c k'⁻¹ = 1 := by rw [← hcc, mul_inv_cancel]; simp [c]
    calc c (k * k'⁻¹) = c k * c k'⁻¹ := hcc _ _
      _ = A * (c k' * c k'⁻¹) := by rw [← hk, Matrix.mul_assoc]
      _ = A := by rw [h3, Matrix.mul_one]
  obtain ⟨φ, hφ0, hφ1, -⟩ := exists_continuous_zero_one_of_isClosed h1.isClosed h2.isClosed hd
  obtain ⟨g, hg, hgφ⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (separatesPoints_realPolynomials (m := m)) φ (h1.union h2) (by norm_num : (0 : ℝ) < 1 / 3)
  obtain ⟨ι, _, p, a, hp, hpa⟩ := exists_eq_sum hg
  borelize K
  let μ : Measure K := Measure.haarMeasure ⊤
  have hint : ∀ {E : Type} [NormedAddCommGroup E] {f : K → E}, Continuous f → Integrable f μ :=
    fun hf => hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the mean over the group is a polynomial
  have hmean : ∀ x : Matrix m m ℝ, ((∫ k, g (x * c k) ∂μ : ℝ) : ℂ) =
      ∑ i, p i (x.map (algebraMap ℝ ℂ)) * ((∫ k, a i (c k) ∂μ : ℝ) : ℂ) := fun x => by
    rw [← integral_complex_ofReal]
    simp only [hpa]
    rw [integral_finsetSum _ fun i _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, integral_complex_ofReal]
    · exact (hint (Complex.continuous_ofReal.comp ((a i).continuous.comp hc))).const_mul _
  have hq : ∫ k, g (A * c k) ∂μ = ∫ k, g (c k) ∂μ := by
    have h3 := hA (fun x => (∑ i, p i x * ((∫ k, a i (c k) ∂μ : ℝ) : ℂ)) -
      ((∫ k, g (c k) ∂μ : ℝ) : ℂ)) ?_ fun k => ?_
    · rw [← hmean, sub_eq_zero] at h3
      exact_mod_cast h3
    · refine sub_mem ?_ ((polynomials m).algebraMap_mem _)
      have : (fun x => ∑ i, p i x * ((∫ k, a i (c k) ∂μ : ℝ) : ℂ)) =
          ∑ i, ((∫ k, a i (c k) ∂μ : ℝ) : ℂ) • p i := by
        funext x
        simp [mul_comm]
      rw [this]
      exact sum_mem fun i _ => (polynomials m).smul_mem (hp i) _
    · rw [sub_eq_zero, point, ← hmean]
      norm_cast
      show ∫ k', g (c k * c k') ∂μ = _
      simp only [← hcc]
      exact integral_mul_left_eq_self (fun k => g (c k)) k
  have hpos : ∀ k, 1 / 3 ≤ g (A * c k) - g (c k) := fun k => by
    have h3 := hgφ (c k) (Or.inl ⟨k, rfl⟩)
    have h4 := hgφ (A * c k) (Or.inr ⟨k, rfl⟩)
    rw [hφ0 ⟨k, rfl⟩, Real.norm_eq_abs, abs_lt] at h3
    rw [hφ1 ⟨k, rfl⟩, Real.norm_eq_abs, abs_lt] at h4
    simp only [Pi.zero_apply, Pi.one_apply] at h3 h4
    linarith [h3.2, h4.1]
  have hi1 : Integrable (fun k => g (A * c k)) μ :=
    hint (g.continuous.comp (continuous_const.mul hc))
  have h5 := integral_mono (integrable_const (1 / 3 : ℝ))
    (hi1.sub (hint (g.continuous.comp hc))) hpos
  have h6 : μ.real Set.univ = 1 := by
    rw [Measure.real, show μ Set.univ = 1 from Measure.haarMeasure_self, ENNReal.toReal_one]
  rw [integral_const, h6, integral_sub' hi1 (hint (g.continuous.comp hc))] at h5
  have h7 : (1 : ℝ) • (1 / 3 : ℝ) ≤ ∫ k, g (A * c k) ∂μ - ∫ k, g (c k) ∂μ := h5
  rw [hq, sub_self] at h7
  norm_num at h7

end Checks.AlgebraicHull
