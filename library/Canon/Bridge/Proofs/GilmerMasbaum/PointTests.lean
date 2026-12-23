/-
The functionals of test manifolds on 3-manifolds with tangles.
-/
import Canon.Bridge.Proofs.WRT.PointVectors

/-!
# Functionals of tests on formal combinations of 3-manifolds with tangles

A test manifold with a tangle gives the functional on formal combinations of 3-manifolds with
tangles whose value on one of them is their glued value, which is unique, and `0` if there is
none.  A combination which all these functionals kill has the vector zero, and a combination of
the functionals which kills the 3-manifolds with a turnback descends to the space.

## Main definitions

* `WRT.PointFilling.Test P`: the test manifolds with tangles.
* `WRT.PointFilling.testEval p A t`: the functional of a test.

## Main results

* `WRT.PointStateSpace.mkLinear_eq_zero_of_testEval`: combinations killed by all tests vanish.
* `WRT.PointStateSpace.exists_functional`: combinations of tests descend.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}

namespace PointFilling

/-- The test manifolds: extended bordisms from the surface to surfaces without points, with
tangles ending at the cables. -/
def Test (P : BandedPoints S) : Type 1 :=
  Σ (E' : {E' : ExtendedSurface // IsEmpty E'.surface.carrier}) (N : ExtendedBordismB S E'.1),
    {K : Set N.toBordismB.carrier // P.IsTangle N.toBordismB.inCollar K}

open Classical in
/-- The glued value with a test, `0` if there is none. -/
def testValue (p : ℕ) (A : ℂˣ) (t : Test P) (F : PointFilling P) : ℂ :=
  if h : ∃ z, F.IsGluedValue p A t.2.1 t.2.2.1 z then h.choose else 0

/-- The functional of a test on formal combinations. -/
def testEval (p : ℕ) (A : ℂˣ) (t : Test P) : (PointFilling P →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (testValue p A t)

/-- A glued value is the value of the test. -/
theorem testValue_eq (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {t : Test P}
    {F : PointFilling P} {z : ℂ} (h : F.IsGluedValue p A t.2.1 t.2.2.1 z) :
    testValue p A t F = z := by
  classical
  rw [testValue, dif_pos ⟨z, h⟩]
  have := t.1.2
  exact F.isGluedValue_unique hp hA (Exists.choose_spec (⟨z, h⟩ : ∃ z, F.IsGluedValue p A t.2.1
    t.2.2.1 z)) h

/-- Without glued values the value of the test is zero. -/
theorem testValue_eq_zero {t : Test P} {F : PointFilling P}
    (h : ¬ ∃ z, F.IsGluedValue p A t.2.1 t.2.2.1 z) : testValue p A t F = 0 := by
  classical
  rw [testValue, dif_neg h]

/-- The functional on a single 3-manifold. -/
@[simp] theorem testEval_single (t : Test P) (F : PointFilling P) (c : ℂ) :
    testEval p A t (Finsupp.single F c) = c * testValue p A t F := by
  rw [testEval, Finsupp.linearCombination_single, smul_eq_mul]

end PointFilling

namespace PointStateSpace

open PointFilling

/-- The linear map from formal combinations to the space. -/
def mkLinear (p : ℕ) (A : ℂˣ) (P : BandedPoints S) :
    (PointFilling P →₀ ℂ) →ₗ[ℂ] PointStateSpace p A P :=
  (pointKernel p A P ⊔ turnbackSpan P).mkQ

/-- On one 3-manifold it is its vector. -/
@[simp] theorem mkLinear_single (F : PointFilling P) (c : ℂ) :
    mkLinear p A P (Finsupp.single F c) = c • mk p A F := by
  rw [show Finsupp.single F c = c • Finsupp.single F (1 : ℂ) by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul]
  rfl

/-- It is onto. -/
theorem mkLinear_surjective : Function.Surjective (mkLinear p A P) :=
  Submodule.mkQ_surjective _

/-- A combination which every test kills has the vector zero. -/
theorem mkLinear_eq_zero_of_testEval (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {a : PointFilling P →₀ ℂ} (h : ∀ t : Test P, testEval p A t a = 0) :
    mkLinear p A P a = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left ?_)
  simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  intro E' N K z
  have hz : z.1 = testValue p A (⟨E', N, K⟩ : Test P) := funext fun F => by
    rcases z.2 F with hF | ⟨hF, hF0⟩
    · exact (testValue_eq hp hA (t := ⟨E', N, K⟩) hF).symm
    · rw [hF0, testValue_eq_zero (t := (⟨E', N, K⟩ : Test P)) hF]
  rw [hz]
  exact h ⟨E', N, K⟩

/-- A combination of tests which kills the 3-manifolds with a turnback descends to the space. -/
theorem exists_functional {ι : Type*} [Fintype ι] (c : ι → ℂ) (t : ι → Test P)
    (hT : ∀ F : PointFilling P, F.HasTurnback → ∑ i, c i * testValue p A (t i) F = 0) :
    ∃ Y : PointStateSpace p A P →ₗ[ℂ] ℂ,
      ∀ a, Y (mkLinear p A P a) = ∑ i, c i * testEval p A (t i) a := by
  classical
  let Φ : (PointFilling P →₀ ℂ) →ₗ[ℂ] ℂ := ∑ i, c i • testEval p A (t i)
  have hΦ : ∀ a, Φ a = ∑ i, c i * testEval p A (t i) a := fun a => by simp [Φ]
  have hle : pointKernel p A P ⊔ turnbackSpan P ≤ LinearMap.ker Φ := by
    refine sup_le (fun a ha => ?_) fun a ha => ?_
    · rw [LinearMap.mem_ker, hΦ]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker] at ha
      rw [testEval, ha (t i).1 (t i).2.1 (t i).2.2 ⟨testValue p A (t i), fun F => ?_⟩, mul_zero]
      by_cases h : ∃ z, F.IsGluedValue p A (t i).2.1 (t i).2.2.1 z
      · exact Or.inl (by rw [testValue, dif_pos h]; exact h.choose_spec)
      · exact Or.inr ⟨h, by rw [testValue, dif_neg h]⟩
    · rw [turnbackSpan, Finsupp.mem_supported] at ha
      rw [LinearMap.mem_ker, ← Finsupp.sum_single a, map_finsuppSum]
      refine Finset.sum_eq_zero fun F hF => ?_
      show Φ (Finsupp.single F (a F)) = 0
      rw [hΦ]
      simp only [testEval_single]
      simp_rw [mul_left_comm _ (a F)]
      rw [← Finset.mul_sum, hT F (ha hF), mul_zero]
  exact ⟨Submodule.liftQ _ Φ hle, fun a => (Submodule.liftQ_apply _ Φ a).trans (hΦ a)⟩

end PointStateSpace

end WRT

end
