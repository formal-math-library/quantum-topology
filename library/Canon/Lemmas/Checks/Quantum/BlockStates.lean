/-
Pure states of a quasi-local algebra made of unit vectors of disjoint volumes.
-/
import Canon.Lemmas.Checks.Quantum.CutStates
import Canon.Lemmas.Links.QuantumLattice.EntangledPairs
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# States made of unit vectors of disjoint volumes

Finite volumes that are disjoint and cover a lattice of spins of one dimension each carry a unit
vector. There is exactly one state with value one on the projections onto all these vectors, and it
is pure: blockwise unitaries turn it into the product state of the zero vectors.

## Main results

* `Checks.Quantum.isVacuum_of_forall_exists`: a state with value one on the zero configurations of
  volumes that cover the lattice is the product state of the zero vectors.
* `Checks.Quantum.exists_blockState`: the state of the unit vectors.
-/

open CStarAlgebra Quantum.Lattice InnerProductSpace
open scoped ComplexOrder

namespace Checks.Quantum

/-- Conjugation of the projection onto a vector. -/
theorem conj_rankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (x : H) : T * rankOne ℂ x x * star T = rankOne ℂ (T x) (T x) := by
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, comp_rankOne, rankOne_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]

variable {V : Type*} [DecidableEq V] {n : ℕ} [NeZero n] {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- The projection onto the zero configuration. -/
theorem vacuumProj_eq_rankOne (X : Finset V) : vacuumProj n X =
    rankOne ℂ (EuclideanSpace.single (fun _ => 0) 1) (EuclideanSpace.single (fun _ => 0) 1) := by
  have h : vacuumProj n X = matrixUnit (d := fun _ => n) X (fun _ => 0) fun _ => 0 :=
    opMatrix_injective ((opMatrix_vacuumProj X).trans
      (opMatrix_matrixUnit (d := fun _ => n) _ _).symm)
  refine h.trans (ContinuousLinearMap.ext fun z => PiLp.ext fun u => ?_)
  rw [matrixUnit, Matrix.ofLp_toEuclideanCLM, Matrix.single_mulVec, rankOne_apply,
    EuclideanSpace.inner_single_left]
  simp [Function.update_apply]

/-- If a state has value one on the zero configuration of a volume, then also on that of every
smaller one. -/
theorem apply_vacuumProj_of_subset (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    {φ : A →ₗ[ℂ] ℂ} (hφ : IsState φ) {X Y : Finset V} (h : X ⊆ Y)
    (hY : φ (ι Y (vacuumProj n Y)) = 1) : φ (ι X (vacuumProj n X)) = 1 := by
  rw [← (hφ.apply_compress ((isStarProjection_vacuumProj Y).map (ι Y)) hY _).2,
    ← hι.apply_includeOp h, ← map_mul, include_vacuumProj_mul, hY]

/-- A state that has value one on the zero configuration of some volume around each site is the
product state of the zero vector. -/
theorem isVacuum_of_forall_exists (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {φ : A →ₗ[ℂ] ℂ}
    (hφ : IsState φ) (h : ∀ x, ∃ X : Finset V, x ∈ X ∧ φ (ι X (vacuumProj n X)) = 1) :
    IsVacuum ι φ := by
  refine ⟨hφ, fun X => ?_⟩
  induction X using Finset.induction with
  | empty =>
    have h1 : (fun _ : (∅ : Finset V) => (Matrix.single 0 0 1 : Matrix (Fin n) (Fin n) ℂ)) =
      fun _ => 1 := funext fun x => isEmptyElim x
    rw [vacuumProj, h1, productOp_one, map_one, hφ.apply_one]
  | insert x X hx ih =>
    obtain ⟨Y, hxY, hY⟩ := h x
    have h1 := apply_vacuumProj_of_subset hι hφ (Finset.singleton_subset_iff.2 hxY) hY
    rw [vacuumProj, productOp_eq_mul (d := fun _ => n)
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x X)) (Finset.subset_insert x X)
      (Finset.disjoint_singleton_left.2 hx) (Finset.insert_eq x X).symm, map_mul,
      hι.apply_includeOp, hι.apply_includeOp]
    exact (hφ.apply_compress ((isStarProjection_vacuumProj {x}).map (ι {x})) h1 _).1.trans ih

/-- **Unit vectors of disjoint volumes** that cover all sites give exactly one state, and it is
pure. -/
theorem exists_blockState [Countable V] (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {K : Type*}
    [Countable K] {B : K → Finset V} (hB : Pairwise fun j k => Disjoint (B j) (B k))
    (hcov : ∀ s, ∃ k, s ∈ B k) {x : ∀ k, EuclideanSpace ℂ (B k → Fin n)} (hx : ∀ k, ‖x k‖ = 1) :
    ∃ ω : A →ₗ[ℂ] ℂ, IsPureState ω ∧ (∀ k, ω (ι (B k) (rankOne ℂ (x k) (x k))) = 1) ∧
      ∀ φ, IsState φ → (∀ k, φ (ι (B k) (rankOne ℂ (x k) (x k))) = 1) → φ = ω := by
  choose w hw using fun k => exists_unitary_single (fun _ => (0 : Fin n)) (hx k)
  obtain ⟨α, -, hα⟩ := hι.exists_blockAut hB fun k => star (w k)
  obtain ⟨v, hv⟩ := exists_isVacuum hι
  have hwx : ∀ k, α (ι (B k) (rankOne ℂ (x k) (x k))) = ι (B k) (vacuumProj n (B k)) := fun k => by
    rw [hα, conj_rankOne, vacuumProj_eq_rankOne]
    have : (star (w k) : VolumeOp (fun _ => n) (B k)) (x k) =
        EuclideanSpace.single (fun _ => 0) 1 := by
      rw [← hw k, ← mul_apply_eq_comp, Unitary.star_mul_self_of_mem (w k).2, one_apply_eq_self]
    exact congrArg (fun z => ι (B k) (rankOne ℂ z z)) this
  refine ⟨v.comp α.toAlgEquiv.toLinearMap, isPureState_comp (hv.isPureState hι) α,
    fun k => (congrArg v (hwx k)).trans (hv.apply_proj _), fun φ hφ h => LinearMap.ext fun a => ?_⟩
  have h1 : φ.comp α.symm.toAlgEquiv.toLinearMap = v := hv.ext hι
    (isVacuum_of_forall_exists hι (isState_comp hφ α.symm) fun s => by
      obtain ⟨k, hk⟩ := hcov s
      refine ⟨B k, hk, (congrArg φ ?_).trans (h k)⟩
      exact (congrArg α.symm (hwx k)).symm.trans (α.symm_apply_apply _))
  exact (congrArg φ (α.symm_apply_apply a)).symm.trans (LinearMap.congr_fun h1 (α a))

end Checks.Quantum
