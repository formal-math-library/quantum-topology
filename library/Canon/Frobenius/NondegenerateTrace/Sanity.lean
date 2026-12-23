/-
Tests of nondegenerate traces on finite-dimensional algebras.
-/
import Canon.Frobenius.NondegenerateTrace
import Canon.Frobenius.Basic
import Canon.Frobenius.Triple
import Canon.CategoryTheory.Monoidal.Frobenius.Canonical
import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Frobenius.Copairing
import Canon.Lemmas.Frobenius.Examples
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Tests of nondegenerate traces

* Examples of the source's kind: the group algebra of a finite group with the trace picking the
  coefficient of `1`; the algebra `ℚ × ℚ` with the form `(x, y) ↦ x + y`; the algebra `kⁿ` with
  the form `x ↦ ∑ θᵢ xᵢ`, exactly when no `θᵢ` vanishes; the matrix algebra with the matrix
  trace; the dual numbers `k[ε]` (the cohomology ring of the sphere) with the form picking the
  coefficient of `ε`; the field `k` itself with the identity.
* Non-examples: the zero form on a nonzero algebra; on the dual numbers the form picking the
  constant coefficient, a nonzero trace that is degenerate; on `M₂(ℚ)` the form
  `X ↦ tr (X D)` with `D = diag (1, 2)`, which identifies the algebra with its dual but is not a
  trace.
* Properties: `tr (a a') = tr (a' a)`; the map `a ↦ tr (a ·)` is a map of bimodules; an element
  `a` with `tr (a a') = 0` for all `a'` vanishes; every linear form is `tr (a ·)` for exactly one
  `a`; a nonzero multiple of a nondegenerate trace is one; a trace whose form has no left kernel
  is nondegenerate.
* Links with the other forms of the notion: a linear form is a nondegenerate trace exactly when
  it is one in the sense of `LinearMap.IsNondegenerateTrace` (a trace with `tr (a b) ≠ 0` for
  some `b`, for every `a ≠ 0`), and exactly when it is the form of a symmetric Frobenius triple
  `(A, tr, e)` (`Frobenius.IsSymmetricFrobeniusTriple`); the counit of a symmetric Frobenius
  algebra in the form of an algebra with a coalgebra structure (`FrobeniusAlgebra.IsSymmetric`)
  is a nondegenerate trace, and every nondegenerate trace is the counit of such a structure.
-/

namespace NondegenerateTraceSanity

open Frobenius

section General

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- A nondegenerate trace takes the same value on `a a'` and on `a' a`. -/
theorem tr_mul_comm {tr : A →ₗ[k] k} (h : IsNondegenerateTrace tr)
    (a a' : A) : tr (a * a') = tr (a' * a) := by
  have := h.map_commutator a a'
  rwa [map_sub, sub_eq_zero] at this

/-- The map `a ↦ b (a, −)` of a nondegenerate trace is a map of bimodules, the dual of `A` being
a bimodule by `(x · f · y) (z) = f (y z x)`: `b (x a y, z) = b (a, y z x)`. -/
theorem tr_mul_mul_mul {tr : A →ₗ[k] k} (h : IsNondegenerateTrace tr)
    (x a y z : A) : tr (x * a * y * z) = tr (a * (y * z * x)) := by
  rw [mul_assoc x, mul_assoc x, tr_mul_comm h x, mul_assoc, mul_assoc, mul_assoc]

/-- For a nondegenerate trace, an element `a` with `tr (a a') = 0` for every `a'` is zero. -/
theorem eq_zero_of_forall {tr : A →ₗ[k] k} (h : IsNondegenerateTrace tr)
    {a : A} (ha : ∀ a' : A, tr (a * a') = 0) : a = 0 := by
  apply h.bijective.1
  apply LinearMap.ext
  intro a'
  simpa using ha a'

/-- For a nondegenerate trace, every linear form on `A` is `a' ↦ tr (a a')` for exactly one
`a`. -/
theorem existsUnique_tr_mul {tr : A →ₗ[k] k} (h : IsNondegenerateTrace tr)
    (φ : Module.Dual k A) : ∃! a : A, ∀ a' : A, tr (a * a') = φ a' := by
  obtain ⟨a, ha⟩ := h.bijective.2 φ
  refine ⟨a, fun a' => by rw [← ha]; rfl, fun b hb => h.bijective.1 ?_⟩
  apply LinearMap.ext
  intro a'
  change tr (b * a') = tr (a * a')
  rw [hb a', ← ha]
  rfl

/-- A linear form with `tr (a a') = tr (a' a)` such that no nonzero `a` has `tr (a a') = 0` for
all `a'` is a nondegenerate trace. -/
theorem isNondegenerateTrace_of_forall {tr : A →ₗ[k] k}
    (h₁ : ∀ a a' : A, tr (a * a') = tr (a' * a))
    (h₂ : ∀ a : A, (∀ a' : A, tr (a * a') = 0) → a = 0) : IsNondegenerateTrace tr := by
  refine ⟨fun a a' => by rw [map_sub, h₁ a a', sub_self], ?_⟩
  let L : A →ₗ[k] Module.Dual k A := (LinearMap.mul k A).compr₂ tr
  have hL : (fun a : A => (tr ∘ₗ LinearMap.mulLeft k a : Module.Dual k A)) = L := by
    funext a
    rfl
  rw [hL]
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    exact h₂ a fun a' => LinearMap.congr_fun ha a'
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := k) (V := A)).symm).1 hinj⟩

/-- A nonzero multiple of a nondegenerate trace is a nondegenerate trace. -/
theorem isNondegenerateTrace_smul {tr : A →ₗ[k] k} (h : IsNondegenerateTrace tr) {c : k}
    (hc : c ≠ 0) : IsNondegenerateTrace (c • tr) :=
  isNondegenerateTrace_of_forall
    (fun a a' => by rw [LinearMap.smul_apply, LinearMap.smul_apply, tr_mul_comm h])
    fun a ha => eq_zero_of_forall h fun a' => by
      have := ha a'
      rw [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at this
      exact this.resolve_left hc

/-- The zero form on a nonzero algebra is not a nondegenerate trace. -/
theorem not_isNondegenerateTrace_zero [Nontrivial A] :
    ¬ IsNondegenerateTrace (0 : A →ₗ[k] k) := fun h =>
  one_ne_zero (eq_zero_of_forall h (a := (1 : A)) fun _ => rfl)

end General

section Examples

variable (k : Type*) [Field k]

/-- The field `k` itself, with the identity as trace, is a Frobenius algebra. -/
theorem isNondegenerateTrace_id : IsNondegenerateTrace (LinearMap.id : k →ₗ[k] k) :=
  isNondegenerateTrace_of_forall (fun a a' => mul_comm a a') fun a ha => by
    simpa using ha 1

/-- The algebra `kⁿ` with the form `x ↦ ∑ θᵢ xᵢ`, the semisimple algebra spanned by orthogonal
projectors of traces `θᵢ`, is a Frobenius algebra exactly when no `θᵢ` vanishes. -/
theorem isNondegenerateTrace_pi_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → k) :
    IsNondegenerateTrace (∑ i, θ i • (LinearMap.proj i : (ι → k) →ₗ[k] k)) ↔ ∀ i, θ i ≠ 0 := by
  have happ : ∀ x : ι → k, (∑ i, θ i • (LinearMap.proj i : (ι → k) →ₗ[k] k)) x =
      ∑ i, θ i * x i := fun x => by
    simp [LinearMap.sum_apply]
  constructor
  · intro h i hi
    have h0 : (Pi.single i 1 : ι → k) = 0 := eq_zero_of_forall h fun a' => by
      rw [happ, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
        (fun hi' => absurd (Finset.mem_univ i) hi'), hi, zero_mul]
    have := congrFun h0 i
    simp at this
  · intro hθ
    refine isNondegenerateTrace_of_forall (fun a a' => by rw [mul_comm]) fun a ha => ?_
    funext i
    have h1 := ha (Pi.single i 1)
    rw [happ, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
      (fun hi' => absurd (Finset.mem_univ i) hi')] at h1
    simpa [hθ i] using h1

/-- The algebra `ℚ × ℚ` with the form `(x, y) ↦ x + y` is a Frobenius algebra. -/
theorem isNondegenerateTrace_prod :
    IsNondegenerateTrace (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ) :=
  isNondegenerateTrace_of_forall (fun a a' => by rw [mul_comm]) fun a ha => by
    have h1 := ha (1, 0)
    have h2 := ha (0, 1)
    simp only [LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, Prod.fst_mul,
      Prod.snd_mul, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext h1 h2

/-- The form `(x, y) ↦ x` on `ℚ × ℚ` is a trace, as the algebra is commutative, but it is not
nondegenerate. -/
theorem not_isNondegenerateTrace_fst : ¬ IsNondegenerateTrace (LinearMap.fst ℚ ℚ ℚ) := fun h => by
  have h0 : ((0, 1) : ℚ × ℚ) = 0 := eq_zero_of_forall h fun a' => by simp
  simpa using congrArg Prod.snd h0

/-- The matrix algebra with the matrix trace is a Frobenius algebra. -/
theorem isNondegenerateTrace_matrix (n : Type*) [Fintype n] [DecidableEq n] :
    IsNondegenerateTrace (Matrix.traceLinearMap n k k) :=
  isNondegenerateTrace_of_forall (fun a a' => Matrix.trace_mul_comm a a') fun a ha =>
    Matrix.ext_iff_trace_mul_right.2 fun x => by
      rw [Matrix.zero_mul, Matrix.trace_zero]
      exact ha x

/-- The matrix trace on `M₂(ℚ)` is a nondegenerate trace. -/
theorem isNondegenerateTrace_matrix_two :
    IsNondegenerateTrace (Matrix.traceLinearMap (Fin 2) ℚ ℚ) :=
  isNondegenerateTrace_matrix ℚ (Fin 2)

/-- The form `X ↦ tr (X D)` on `M₂(ℚ)`, for `D = diag (1, 2)`. -/
def twistedTrace : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ :=
  Matrix.traceLinearMap (Fin 2) ℚ ℚ ∘ₗ LinearMap.mulRight ℚ !![1, 0; 0, 2]

theorem twistedTrace_apply (X : Matrix (Fin 2) (Fin 2) ℚ) :
    twistedTrace X = (X * !![1, 0; 0, 2]).trace := rfl

/-- The form `X ↦ tr (X D)` on `M₂(ℚ)`, for `D = diag (1, 2)`, identifies `M₂(ℚ)` with its
dual. -/
theorem bijective_twistedTrace : Function.Bijective fun a : Matrix (Fin 2) (Fin 2) ℚ =>
    (twistedTrace ∘ₗ LinearMap.mulLeft ℚ a : Module.Dual ℚ (Matrix (Fin 2) (Fin 2) ℚ)) := by
  let L : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Module.Dual ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    (LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)).compr₂ twistedTrace
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have h : ∀ x : Matrix (Fin 2) (Fin 2) ℚ, (a * x * !![1, 0; 0, 2]).trace = 0 :=
      fun x => LinearMap.congr_fun ha x
    have h11 := h !![1, 0; 0, 0]
    have h12 := h !![0, 1; 0, 0]
    have h21 := h !![0, 0; 1, 0]
    have h22 := h !![0, 0; 0, 1]
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h11 h12 h21 h22
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11, h12, h21, h22]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℚ) (V := Matrix (Fin 2) (Fin 2) ℚ)).symm).1 hinj⟩

/-- The form `X ↦ tr (X D)` on `M₂(ℚ)`, for `D = diag (1, 2)`, although it identifies `M₂(ℚ)`
with its dual, is not a nondegenerate trace: it does not vanish on the commutator of the matrix
units `E₁₂` and `E₂₁`. -/
theorem not_isNondegenerateTrace_twistedTrace : ¬ IsNondegenerateTrace twistedTrace := fun h => by
  have h1 := h.map_commutator !![0, 1; 0, 0] !![0, 0; 1, 0]
  simp [twistedTrace_apply, Matrix.trace_fin_two] at h1
  norm_num at h1

/-- The coefficient of `1` takes the same value on `a b` and on `b a` in a group algebra. -/
theorem groupForm_mul_comm (G : Type*) [Group G] (a b : MonoidAlgebra k G) :
    groupForm k G (a * b) = groupForm k G (b * a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [add_mul, mul_add, map_add, ha, ha']
  | single g r =>
    rw [groupForm_apply, groupForm_apply, MonoidAlgebra.coeff_single_mul_apply,
      MonoidAlgebra.coeff_mul_single_apply, mul_one, one_mul, mul_comm]

/-- The group ring of a finite group, with the trace picking the coefficient of `1`, is a
Frobenius algebra. -/
theorem isNondegenerateTrace_groupForm (G : Type*) [Group G] [Fintype G] :
    IsNondegenerateTrace (groupForm k G) :=
  isNondegenerateTrace_of_forall (groupForm_mul_comm k G) fun a ha => by
    rw [← groupForm_left k G a]
    simp [ha]

/-- The dual numbers `k[ε]`, the cohomology ring of a sphere, with the form picking the
coefficient of `ε`, integration over the sphere, are a Frobenius algebra. -/
theorem isNondegenerateTrace_dualNumberForm :
    haveI : FiniteDimensional k (DualNumber k) := inferInstanceAs (FiniteDimensional k (k × k))
    IsNondegenerateTrace (dualNumberForm k) := by
  have : FiniteDimensional k (DualNumber k) := inferInstanceAs (FiniteDimensional k (k × k))
  exact isNondegenerateTrace_of_forall (fun a a' => by rw [mul_comm]) fun a ha => by
    rw [← dualNumber_left k a]
    simp [ha]

/-- On the dual numbers `k[ε]` the form picking the constant coefficient is a nonzero trace that
is degenerate: it vanishes on all multiples of `ε`. -/
theorem not_isNondegenerateTrace_fstHom :
    haveI : FiniteDimensional k (DualNumber k) := inferInstanceAs (FiniteDimensional k (k × k))
    ¬ IsNondegenerateTrace (TrivSqZeroExt.fstHom k k k).toLinearMap := by
  have : FiniteDimensional k (DualNumber k) := inferInstanceAs (FiniteDimensional k (k × k))
  intro h
  have h0 : (DualNumber.eps : DualNumber k) = 0 := eq_zero_of_forall h fun a' => by simp
  simpa using congrArg TrivSqZeroExt.snd h0

end Examples

section Links

open scoped TensorProduct

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- A linear form is a nondegenerate trace exactly when it is a trace for which every `a ≠ 0`
has some `b` with `tr (a b) ≠ 0`, the notion `LinearMap.IsNondegenerateTrace`. -/
theorem isNondegenerateTrace_iff_linearMap (tr : A →ₗ[k] k) :
    IsNondegenerateTrace tr ↔ LinearMap.IsNondegenerateTrace tr := by
  constructor
  · intro h
    refine ⟨fun a b => tr_mul_comm h a b, fun a ha => ?_⟩
    by_contra hcon
    push Not at hcon
    exact ha (eq_zero_of_forall h hcon)
  · rintro ⟨h₁, h₂⟩
    refine isNondegenerateTrace_of_forall h₁ fun a ha => ?_
    by_contra hne
    obtain ⟨b, hb⟩ := h₂ a hne
    exact hb (ha b)

/-- A linear form `tr` is a nondegenerate trace exactly when `(A, tr, e)` is a symmetric
Frobenius triple for some copairing `e`. -/
theorem isNondegenerateTrace_iff_exists_isSymmetricFrobeniusTriple (tr : A →ₗ[k] k) :
    IsNondegenerateTrace tr ↔ ∃ e : A ⊗[k] A, IsSymmetricFrobeniusTriple tr e := by
  have hL : (fun a : A => (tr ∘ₗ LinearMap.mulLeft k a : Module.Dual k A)) =
      ⇑((LinearMap.mul k A).compr₂ tr) := by
    funext a
    rfl
  constructor
  · intro h
    have hb : Function.Bijective ((LinearMap.mul k A).compr₂ tr) := by
      rw [← hL]
      exact h.bijective
    obtain ⟨e, he⟩ := exists_snakeRelations hb
    exact ⟨e, isFrobeniusTriple_of_snakeRelations he, tr_mul_comm h⟩
  · rintro ⟨e, he⟩
    refine ⟨fun a a' => by rw [map_sub, he.symmetric a a', sub_self], ?_⟩
    rw [hL]
    exact he.frobenius.snakeRelations.bijective

/-- The counit of a symmetric Frobenius algebra, an algebra with a coalgebra structure subject
to the Frobenius law whose counit is a trace, is a nondegenerate trace. -/
theorem isNondegenerateTrace_counit [Coalgebra k A] [FrobeniusAlgebra.IsSymmetric k A] :
    IsNondegenerateTrace (Coalgebra.counit : A →ₗ[k] k) :=
  isNondegenerateTrace_of_forall FrobeniusAlgebra.IsSymmetric.counit_mul_comm fun a ha =>
    FrobeniusAlgebra.eq_of_counit_mul_left fun b => by rw [ha b, zero_mul, map_zero]

/-- Every nondegenerate trace is the counit of a coalgebra structure that makes the algebra a
symmetric Frobenius algebra. -/
theorem exists_isSymmetric_of_isNondegenerateTrace {tr : A →ₗ[k] k}
    (h : IsNondegenerateTrace tr) :
    ∃ c : Coalgebra k A, @Coalgebra.counit k A _ _ _ c.toCoalgebraStruct = tr ∧
      @FrobeniusAlgebra.IsSymmetric k A _ _ _ c := by
  obtain ⟨c, hc, hF⟩ := FrobeniusAlgebra.exists_coalgebra_of_form tr fun a ha =>
    eq_zero_of_forall h fun b => by
      rw [tr_mul_comm h]
      exact ha b
  exact ⟨c, hc, @FrobeniusAlgebra.IsSymmetric.mk k A _ _ _ c hF fun a b => by
    rw [hc]
    exact tr_mul_comm h a b⟩

end Links

end NondegenerateTraceSanity
