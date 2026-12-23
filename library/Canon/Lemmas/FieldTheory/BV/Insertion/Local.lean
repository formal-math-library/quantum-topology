/-
Local vector fields on the space of fields and their action on observables.
-/
import Canon.Lemmas.FieldTheory.BV.Convenient.Complete
import Canon.Lemmas.FieldTheory.BV.Insertion.Compose
import Canon.Lemmas.FieldTheory.BV.Insertion.Leibniz

/-!
# Local vector fields

A local vector field of degree `f` on the space of fields is given by its Taylor coefficients:
insertions of degree `f` whose values at a point are supported there.  Constant fields, field
operators and the brackets of a local L∞ algebra are examples.  Its coderivation is a bounded
derivation of degree `f` of the observables on every open set, and the graded commutator of two of
them is computed on the coefficients.

## Main definitions

* `BVTheory.IsLocalVectorField`: local vector fields.

## Main results

* `BVTheory.IsLocalVectorField.add`: sums, and `BVTheory.coderivation_add_family`.
* `BVTheory.IsLocalVectorField.mem`: observables go to observables of the same open set.
* `BVTheory.IsLocalVectorField.isScalarlyBoundedMap_coderivation`: the action is bounded.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k m : ℕ} {d f : ℤ} {P Q : (k : ℕ) → MultiOp E k} {U : Set M}

/-- A **local vector field** of degree `f` on the space of fields, by its Taylor coefficients. -/
structure IsLocalVectorField (f : ℤ) (P : (k : ℕ) → MultiOp E k) : Prop where
  /-- The coefficients are insertions of degree `f`. -/
  isInsertion : ∀ k, IsInsertion f (P k)
  /-- The values at a point are supported there. -/
  distSupport_subset : ∀ k z c, distSupport (evalFunctional (P k) z c) ⊆ univ.pi fun _ => {z}

namespace IsLocalVectorField

/-- The values are supported at the point and in the empty set. -/
theorem exists_compact (hP : IsLocalVectorField f P) (U : Set M) (k : ℕ) :
    ∃ C ⊆ U, IsCompact C ∧
      ∀ z c, distSupport (evalFunctional (P k) z c) ⊆ univ.pi fun _ => insert z C :=
  ⟨∅, empty_subset U, isCompact_empty, fun z c => by
    simpa only [insert_empty_eq] using hP.distSupport_subset k z c⟩

end IsLocalVectorField

/-- The value of a sum at a point and an index. -/
theorem evalFunctional_add (B B' : MultiOp E k) (z : M) (c : Fin E.size) :
    evalFunctional (B + B') z c = evalFunctional B z c + evalFunctional B' z c :=
  funext fun v => by
    by_cases hv : IsSmoothKernel v
    · simp [evalFunctional, onSmooth_apply _ hv]
    · simp [evalFunctional, onSmooth_of_not _ hv]

/-- The coderivation of the zero family is zero. -/
theorem coderivation_zero {O : Jet E} (hO : IsClassicalObservable U d O) :
    coderivation f 0 O = 0 := by
  funext m w
  by_cases hw : IsSmoothKernel w
  · rw [coderivation_apply _ _ hw]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => (hO.isDistribution _).map_zero
  · exact onSmooth_of_not _ hw

/-- The action is additive in the vector field. -/
theorem coderivation_add_family (hP : ∀ k, IsInsertion f (P k)) (hQ : ∀ k, IsInsertion f (Q k))
    {O : Jet E} (hO : IsClassicalObservable U d O) :
    coderivation f (P + Q) O = coderivation f P O + coderivation f Q O := by
  funext m w
  by_cases hw : IsSmoothKernel w
  swap
  · simp [coderivation, onSmooth_of_not _ hw]
  rw [Pi.add_apply, Pi.add_apply, coderivation_apply _ _ hw, coderivation_apply _ _ hw,
    coderivation_apply _ _ hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hs : IsSmoothKernel (reindex π (castKernel (Finset.mem_antidiagonal.mp p.2).symm
    (degreeTwist f w))) := ((hw.degreeTwist f).castKernel _).reindex π
  refine (congrArg (O _) ?_).trans ((hO.isDistribution _).map_add _ _
    ((isAdmissible_iff (hO.hasCompactSupportIn _).isCompact_distSupport).2
      ((hP p.1.1).isSmoothKernel_applyFirst hs))
    ((isAdmissible_iff (hO.hasCompactSupportIn _).isCompact_distSupport).2
      ((hQ p.1.1).isSmoothKernel_applyFirst hs)))
  exact funext fun y => funext fun γ => by simp [coderivationArray, applyFirst_eq]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- The sum of two insertions of one degree is an insertion. -/
theorem IsInsertion.add {B B' : MultiOp E k} (hB : IsInsertion f B) (hB' : IsInsertion f B') :
    IsInsertion f (B + B') := by
  have h := fun z c => (hB.isDistribution z c).add_spec (hB'.isDistribution z c)
    (hB.isCompact_distSupport z c) (hB'.isCompact_distSupport z c)
  refine ⟨fun z c => evalFunctional_add B B' z c ▸ (h z c).1, fun z c =>
    evalFunctional_add B B' z c ▸ ((hB.isCompact_distSupport z c).union
      (hB'.isCompact_distSupport z c)).of_isClosed_subset (isClosed_distSupport _) (h z c).2,
    fun z c s hs h0 => ?_, fun s hs => ?_, fun π s hs => ?_, fun m j i Φ hΦ => ?_⟩
  · rw [evalFunctional_add, Pi.add_apply, hB.isOfDegree z c s hs h0, hB'.isOfDegree z c s hs h0,
      add_zero]
  · conv_rhs => rw [Pi.add_apply, ← hB.projectField_apply s hs, ← hB'.projectField_apply s hs]
    exact funext fun x => Matrix.mulVec_add _ _ _
  · rw [Pi.add_apply, Pi.add_apply, hB.apply_reindex π s hs, hB'.apply_reindex π s hs]
  · exact (hB.contMDiff_apply m j i Φ hΦ).add (hB'.contMDiff_apply m j i Φ hΦ)

/-- The sum of two local vector fields. -/
theorem IsLocalVectorField.add (hP : IsLocalVectorField f P) (hQ : IsLocalVectorField f Q) :
    IsLocalVectorField f (P + Q) :=
  ⟨fun k => (hP.isInsertion k).add (hQ.isInsertion k), fun k z c => by
    rw [Pi.add_apply, evalFunctional_add]
    exact ((((hP.isInsertion k).isDistribution z c).add_spec ((hQ.isInsertion k).isDistribution z c)
      ((hP.isInsertion k).isCompact_distSupport z c)
      ((hQ.isInsertion k).isCompact_distSupport z c)).2).trans
        (union_subset (hP.distSupport_subset k z c) (hQ.distSupport_subset k z c))⟩

namespace IsLocalVectorField

variable (hP : IsLocalVectorField f P)
include hP

/-- **A local vector field keeps the observables** on every set, the degree grows by its own. -/
theorem mem {O : Jet E} (hO : IsClassicalObservable U d O) :
    IsClassicalObservable U (d + f) (coderivation f P O) :=
  coderivation_mem hP.isInsertion (hP.exists_compact U) hO

/-- **The action of a local vector field is bounded.** -/
theorem isScalarlyBoundedMap_coderivation [SecondCountableTopology M] (hU : IsOpen U) :
    IsScalarlyBoundedMap (observableValue U) (observableValue U)
      {O : Jet E | IsClassicalObservable U d O} (coderivation f P) := by
  intro B hBS hbd a
  obtain ⟨C, hCU, hC, htr⟩ := exists_truncation hU (fun O hO => hBS hO) hbd (a.degree + 1)
  obtain ⟨w, hw, hrep⟩ := exists_representative hU a (K := univ.pi fun _ => C)
    (isCompact_univ_pi fun _ => hC) (pi_mono fun _ _ => hCU)
  choose c hc using fun (p : Finset.antidiagonal a.degree)
      (π : Equiv.Perm (Fin (p.1.1 + p.1.2))) =>
    exists_bound_of_isScalarlyBounded hU (fun O hO => hBS hO) hbd
      (s := coderivationArray f (P p.1.1) (Finset.mem_antidiagonal.mp p.2) π w)
      ((hP.isInsertion _).isSmoothKernel_applyFirst (((hw.degreeTwist f).castKernel _).reindex π))
  refine ⟨∑ p, ∑ π ∈ shuffles p.1.1 p.1.2, c p π, ?_⟩
  rintro _ ⟨O, hO, rfl⟩
  obtain ⟨O', hO', hobs⟩ := htr O hO
  have he : coderivation f P O a.degree = coderivation f P O' a.degree :=
    coderivation_congr P fun j hj => (hO' j hj).symm
  have hmem := hP.mem hobs
  rw [hrep _ (he ▸ hmem.isDistribution _)
    (he ▸ (hmem.hasCompactSupportIn _).distSupport_subset), coderivation_apply P O hw]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => hc p π O hO))

end IsLocalVectorField

end BVTheory
