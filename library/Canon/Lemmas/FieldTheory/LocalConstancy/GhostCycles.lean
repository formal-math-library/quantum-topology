/-
Constant ghosts in front of a cycle of fields.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Affine
import Canon.Lemmas.FieldTheory.BV.Translation.Homotopy

/-!
# Constant ghosts in front of a cycle of fields

An array of fields is a cycle when every exact observable vanishes on it.  If a constant ghost
makes an infinitesimal translation null homotopic, then it makes cycles from the cycles that are
invariant under this translation.

## Main results

* `BVTheory.LInfinityTheory.ceDifferential_insertField_eq_zero`: the ghost in front of a cycle.
-/

open scoped Manifold ContDiff
open FurtherTheory.BVExamples Set

noncomputable section

namespace BVTheory.LInfinityTheory

variable {n : ℕ} (T : LInfinityTheory n (EuclideanSpace ℝ (Fin n)))

/-- **A ghost in front of a cycle**: if an affine vector field trivialises the translations along
an axis and an invariant array of fields is a cycle that its linear part does not see, then the
constant part in front of the array gives a cycle. -/
theorem ceDifferential_insertField_eq_zero (hE : ∀ x, T.bundle.proj x = 1) {i : Fin n}
    {g : EuclideanSpace ℝ (Fin n) → Fin T.bundle.size → ℝ} {A : FieldOp T.bundle}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ g)
    (hdeg : ∀ z c, T.bundle.degree c ≠ -1 → g z c = 0) (hA : IsFieldOperator (-1) A)
    (hd : ∀ k s, IsSmoothKernel s →
      compositeFamily (affineField g A) T.bracket k s +
        compositeFamily T.bracket (affineField g A) k s = -linearInsertion (partialDeriv i) k s)
    {U : Set (EuclideanSpace ℝ (Fin n))} {l : ℕ} {w : Kernel T.bundle (1 + l)}
    (hw : IsSmoothKernel w) (hwi : diagonalDeriv i w = 0)
    (hAw : ∀ π, applyFirst (linearInsertion A 1) (reindex π (degreeTwist (-1) w)) = 0)
    (hcycle : ∀ p O, IsClassicalObservable U p O → T.ceDifferential O (1 + l) w = 0)
    {p : ℤ} {O : Jet T.bundle} (hO : IsClassicalObservable U p O) :
    T.ceDifferential O (1 + (1 + l)) (insertField g w) = 0 := by
  have hproj : T.bundle.projectField g = g := funext fun x => by
    rw [FieldBundle.projectField, hE, Matrix.one_mulVec]
  have hP := isLocalVectorField_affineField hg hdeg hproj hA
  have h := congrFun (congrFun ((T.ceDifferential_coderivation_add
    (isFieldOperator_partialDeriv hE i) hP hd hO).trans (coderivation_partialDeriv i hO)) (1 + l)) w
  have hdO := T.ceDifferential_mem hO
  rw [Pi.add_apply, Pi.add_apply, hcycle _ _ (hP.mem hO), zero_add,
    coderivation_affineField_apply hg hdeg hproj hA hdO hw, derivJet_apply _ _ hw, hwi,
    (hO.isDistribution _).map_zero, Finset.sum_eq_zero fun π _ => by
      rw [hAw, (hdO.isDistribution _).map_zero], add_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (zpow_ne_zero _ (by norm_num))

end BVTheory.LInfinityTheory
