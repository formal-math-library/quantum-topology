/-
Trivial bundles of fields on Euclidean space and their componentwise operators.
-/
import Canon.FieldTheory.BV.Functional
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Trivial bundles of fields on Euclidean space

Models for the tests of the BV formalism: a trivial graded bundle on `ℝⁿ` and the operators that
apply one scalar operator to the components through a constant matrix.

## Main definitions

* `BVTheory.Models.trivialBundle`: the trivial bundle with given degrees.
* `BVTheory.Models.componentOp`: a matrix of multiples of one scalar operator.
-/

open scoped Manifold ContDiff Topology
open Finset

noncomputable section

namespace BVTheory.Models

/-- Euclidean space as the manifold. -/
abbrev Space (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The trivial bundle with basis vectors of the given degrees. -/
abbrev trivialBundle (n : ℕ) {N : ℕ} (deg : Fin N → ℤ) : FieldBundle n (Space n) where
  size := N
  degree := deg
  proj _ := 1
  contMDiff_proj _ _ := contMDiff_const
  proj_mul_proj _ := mul_one 1
  proj_transpose _ := Matrix.transpose_one
  proj_eq_zero _ a b h := Matrix.one_apply_ne fun hab => h (by rw [hab])

variable {n N : ℕ} {deg : Fin N → ℤ}

theorem projectField_trivialBundle (u : Space n → Fin N → ℝ) :
    (trivialBundle n deg).projectField u = u := by
  funext x
  exact Matrix.one_mulVec _

theorem projectKernel_trivialBundle {k : ℕ} (s : Kernel (trivialBundle n deg) k) :
    (trivialBundle n deg).projectKernel s = s := by
  funext x α
  show ∑ β : Fin k → Fin N, (∏ i, (1 : Matrix (Fin N) (Fin N) ℝ) (α i) (β i)) * s x β = s x α
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.one_apply, Ne.symm hi]), zero_mul]
  · simp

/-- Smooth arrays on powers of Euclidean space are the smooth maps in the usual sense. -/
theorem isSmoothKernel_iff {k : ℕ} (s : Kernel (trivialBundle n deg) k) :
    IsSmoothKernel s ↔ ContDiff ℝ ∞ s := by
  have hc : ∀ x : Fin k → Space n, extChartAt (powModel n k) x = PartialEquiv.refl _ := fun x => by
    ext <;> simp [extChartAt, ModelWithCorners.pi, piChartedSpace_chartAt,
      OpenPartialHomeomorph.pi, powModel, PartialEquiv.pi, chartAt_self_eq]
  have hr : Set.range (powModel n k) = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨x, funext fun _ => rfl⟩
  constructor
  · intro h
    rw [contDiff_iff_contDiffAt]
    intro x
    have := (contMDiffAt_iff.mp (h x)).2
    rw [hc x, hr] at this
    simpa [contDiffWithinAt_univ, chartAt_self_eq] using this
  · intro h x
    rw [contMDiffAt_iff, hc x, hr]
    refine ⟨h.continuous.continuousAt, ?_⟩
    simpa [contDiffWithinAt_univ, chartAt_self_eq] using h.contDiffAt

/-- The operator that gives in component `a` the sum over `b` of `c a b` times `A` of the
component `b`. -/
def componentOp (n : ℕ) (c : Matrix (Fin N) (Fin N) ℝ)
    (A : (Space n → ℝ) → Space n → ℝ) : (Space n → Fin N → ℝ) → Space n → Fin N → ℝ :=
  fun u x a => ∑ b, c a b * A (fun y => u y b) x

theorem contMDiff_component {u : Space n → Fin N → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u) (b : Fin N) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun y => u y b :=
  contMDiff_pi_space.1 hu b

theorem iteratedCommutator_componentOp (c : Matrix (Fin N) (Fin N) ℝ)
    (A : (Space n → ℝ) → Space n → ℝ) (fs : List (Space n → ℝ)) :
    iteratedCommutator fs (componentOp n c A) = componentOp n c (iteratedCommutator fs A) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change commutator f (iteratedCommutator fs (componentOp n c A)) = _
    rw [ih]
    funext u x a
    show ∑ b, c a b * iteratedCommutator fs A (fun y => (f • u) y b) x -
        f x * ∑ b, c a b * iteratedCommutator fs A (fun y => u y b) x =
      ∑ b, c a b * (iteratedCommutator fs A (f • fun y => u y b) x -
        f x * iteratedCommutator fs A (fun y => u y b) x)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show (fun y => (f • u) y b) = f • fun y => u y b from rfl]
    ring

theorem isDiffOpOfOrder_componentOp {r : ℕ} {A : (Space n → ℝ) → Space n → ℝ}
    (hA : IsDiffOpOfOrder (𝓡 n) r A) (c : Matrix (Fin N) (Fin N) ℝ) :
    IsDiffOpOfOrder (𝓡 n) r (componentOp n c A) where
  contMDiff_apply u hu := contMDiff_pi_space.2 fun a =>
    contMDiff_finsetSum fun b _ => contMDiff_const.mul
      (hA.contMDiff_apply _ (contMDiff_component hu b))
  map_add u v hu hv := by
    funext x a
    simp only [componentOp, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show (fun y => u y b + v y b) = (fun y => u y b) + fun y => v y b from rfl,
      hA.map_add _ _ (contMDiff_component hu b) (contMDiff_component hv b), Pi.add_apply, mul_add]
  map_smul t u hu := by
    funext x a
    simp only [componentOp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show (fun y => t * u y b) = t • fun y => u y b from rfl,
      hA.map_smul _ _ (contMDiff_component hu b), Pi.smul_apply, smul_eq_mul]
    ring
  iteratedCommutator_eq_zero fs hl hf u hu := by
    rw [iteratedCommutator_componentOp]
    funext x a
    exact Finset.sum_eq_zero fun b _ => by
      rw [hA.iteratedCommutator_eq_zero fs hl hf _ (contMDiff_component hu b)]
      exact mul_zero _

/-- A componentwise operator has degree `d` when its matrix has. -/
theorem isFieldOperator_componentOp {r : ℕ} {A : (Space n → ℝ) → Space n → ℝ}
    (hA : IsDiffOpOfOrder (𝓡 n) r A) {c : Matrix (Fin N) (Fin N) ℝ} {d : ℤ}
    (hc : ∀ a b, c a b ≠ 0 → deg b + d = deg a) :
    IsFieldOperator (E := trivialBundle n deg) d (componentOp n c A) where
  isDiffOp := ⟨r, isDiffOpOfOrder_componentOp hA c⟩
  apply_projectField u _ := by rw [projectField_trivialBundle]
  projectField_apply u _ := projectField_trivialBundle _
  apply_eq_zero u _ a x h := Finset.sum_eq_zero fun b _ => by
    by_cases hb : c a b = 0
    · simp [hb]
    · have h0 : A (fun y => u y b) = 0 := by
        have : (fun y => u y b) = (0 : ℝ) • fun _ : Space n => (0 : ℝ) :=
          funext fun y => by simp [h y b (hc a b hb)]
        rw [this, hA.map_smul 0 _ contMDiff_const, zero_smul]
      simp [h0]

/-- Componentwise operators compose by the product of their matrices. -/
theorem componentOp_componentOp {r r' : ℕ} {A B : (Space n → ℝ) → Space n → ℝ}
    (hA : IsDiffOpOfOrder (𝓡 n) r A) (hB : IsDiffOpOfOrder (𝓡 n) r' B)
    (c d : Matrix (Fin N) (Fin N) ℝ) {u : Space n → Fin N → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u) :
    componentOp n c A (componentOp n d B u) = componentOp n (c * d) (A ∘ B) u := by
  have hlin : ∀ (t : Finset (Fin N)) (b : Fin N), A (fun y => ∑ i ∈ t, d b i * B (fun z => u z i) y)
      = fun x => ∑ i ∈ t, d b i * A (B fun z => u z i) x := by
    intro t b
    induction t using Finset.cons_induction with
    | empty =>
      have := hA.map_smul 0 (fun _ => 0) contMDiff_const
      simp only [zero_smul] at this
      simp only [Finset.sum_empty]
      exact this
    | cons i t hi ih =>
      have h1 : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (B fun z => u z i) :=
        hB.contMDiff_apply _ (contMDiff_component hu i)
      have h2 : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun y => ∑ j ∈ t, d b j * B (fun z => u z j) y :=
        contMDiff_finsetSum fun j _ => contMDiff_const.mul
          (hB.contMDiff_apply _ (contMDiff_component hu j))
      rw [show (fun y => ∑ j ∈ Finset.cons i t hi, d b j * B (fun z => u z j) y) =
          d b i • B (fun z => u z i) + fun y => ∑ j ∈ t, d b j * B (fun z => u z j) y from
        funext fun y => Finset.sum_cons hi, hA.map_add (d b i • B fun z => u z i) _ (contMDiff_const.mul h1) h2,
        hA.map_smul _ _ h1, ih]
      funext x
      simp [Finset.sum_insert hi]
  funext x a
  simp only [componentOp, hlin, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul,
    Function.comp_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

/-- The identity is an operator of order zero. -/
theorem isDiffOpOfOrder_id : IsDiffOpOfOrder (𝓡 n) 0 (id : (Space n → ℝ) → Space n → ℝ) where
  contMDiff_apply _ hu := hu
  map_add _ _ _ _ := rfl
  map_smul _ _ _ := rfl
  iteratedCommutator_eq_zero fs hl _ u _ := by
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
    funext x
    simp [iteratedCommutator, commutator]

end BVTheory.Models
