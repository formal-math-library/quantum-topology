/-
The Chevalley–Eilenberg differential squares to zero.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Brackets
import Canon.Lemmas.FieldTheory.BV.Insertion.Compose

/-!
# The Chevalley–Eilenberg differential squares to zero

The differential is the coderivation of the brackets.  Its commutator with itself, which is twice
its square, is the coderivation of the square of the coderivation on arrays, and that is zero by
the L∞ relations.

## Main results

* `BVTheory.LInfinityTheory.ceDifferential_ceDifferential`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- The zero operator is an insertion of every degree. -/
theorem isInsertion_zero [T2Space M] [IsManifold (𝓡 n) ∞ M] (e : ℤ) (k : ℕ) :
    IsInsertion e (0 : MultiOp E k) := by
  have h : ∀ z c, evalFunctional (0 : MultiOp E k) z c = 0 := fun z c => funext fun v => by
    by_cases hv : IsSmoothKernel v
    · simp [evalFunctional, onSmooth_apply _ hv]
    · simp [evalFunctional, onSmooth_of_not _ hv]
  exact ⟨fun z c => h z c ▸ (observableTerms E k (∅ : Set M) 0).zero_mem.1,
    fun z c => by simp [h, distSupport_zero],
    fun z c => h z c ▸ fun _ _ _ => rfl,
    fun s _ => by ext; simp [FieldBundle.projectField],
    fun _ _ _ => rfl, fun _ _ _ _ _ => contMDiff_const⟩

/-- The zero operators act by zero. -/
theorem coderivation_zero_family (e : ℤ) {U : Set M} {d : ℤ} {O : Jet E}
    (hO : IsClassicalObservable U d O) : coderivation e (fun _ => 0) O = 0 := by
  funext m w
  by_cases hw : IsSmoothKernel w
  · refine (coderivation_apply _ _ hw).trans (Finset.sum_eq_zero fun p _ =>
      Finset.sum_eq_zero fun π _ => ?_)
    exact (hO.isDistribution _).map_zero
  · simp [coderivation, onSmooth_of_not _ hw]

/-- **The Chevalley–Eilenberg differential squares to zero.** -/
theorem LInfinityTheory.ceDifferential_ceDifferential [MeasurableSpace M] [T2Space M]
    [IsManifold (𝓡 n) ∞ M] (T : LInfinityTheory n M) {U : Set M} {d : ℤ} {O : Jet T.bundle}
    (hO : IsClassicalObservable U d O) : T.ceDifferential (T.ceDifferential O) = 0 := by
  have h := coderivation_commutator T.isInsertion_bracket T.isInsertion_bracket
    T.exists_compact_bracket T.exists_compact_bracket
    (R := fun _ => 0) (fun k => isInsertion_zero _ k) (fun q v hv => by
      have h0 : compositeFamily T.bracket T.bracket q v = 0 :=
        T.coderivationSquare_eq_zero q v hv
      simp [h0]) hO
  rw [coderivation_zero_family _ hO] at h
  rw [T.ceDifferential_eq_coderivation, T.ceDifferential_eq_coderivation]
  funext m w
  have h1 := congrFun (congrFun h m) w
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_one, zpow_one] at h1
  simp only [Pi.zero_apply]
  linarith

end BVTheory
