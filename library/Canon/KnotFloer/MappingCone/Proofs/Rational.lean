/-
The rational surgery formula of Ozsváth and Szabó for one flip equivalence.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelChoices
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelExistence

/-!
# The mapping cone formula for rational surgeries on a knot, for one flip equivalence

The formula follows from the comparisons of the classes of the surgery with the cones at
arbitrarily high levels.  These are made from the targets of all levels.
-/

open scoped Manifold ContDiff DirectSum ENNReal Polynomial

open Metric (sphere)
open FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

namespace KnotFloer

open HeegaardFloer SurgeryFormula

-- The statement reads the scalars as the commutative ring of integers modulo two: the routes to
-- their semiring that start from a field are tried last here.
attribute [local instance 10] DivisionSemiring.toSemiring DivisionRing.toRing
  Semifield.toCommSemiring Field.toCommRing

/-- The rational surgery formula with one flip equivalence up to homotopy and the chosen one in the
maps `h`.  By `SurgeryFormula.surgery_anyFlip` it gives the formula for every flip equivalence. -/
theorem exists_bijective_rationalSurgery_proved
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (hT : T.IsZeroFramed) (p q : ℤ) (hp : p ≠ 0) (hq : 1 ≤ q) (hpq : Int.gcd p q = 1)
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y)
    (hY : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) o) :
    (∃ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface),
      0 < D₀.genus ∧ IsSecondBasepoint K D₀ z₀) ∧
    ∃ t : Fin p.natAbs → SmoothEulerStructure (𝓡 3) Y, Function.Bijective t ∧
      ∀ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface), 0 < D₀.genus →
        IsSecondBasepoint K D₀ z₀ → SurgeryFormula.HoldsForKnotComplex K D₀ z₀ fun C =>
          ∃ hC : HasFlipEquivalence C,
            IsTotalPlusHomology o (ModuleCat.of (ZMod 2)[X]
              (⨁ i : Fin p.natAbs, coneHomology C hC (fun k => ((i : ℤ) + p * k) / q) 1)) ∧
            ∀ i : Fin p.natAbs, IsSpinPlusHomology o (t i)
              (coneHomologyDegree C hC (fun k => ((i : ℤ) + p * k) / q) 1) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hq' : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg (zero_le_one.trans hq)
  exact rationalSurgery_of_classComparisons hT hp hq hpq hY
    (hasClassComparisons_of_targets hT hp (by rw [hq']; exact hY) (fun i k => by rw [hq'])
      fun G _ _ _ _ κ hW hM hH hR ⟨_, hHw⟩ _ _ _ _ hc₁ _ =>
        G.hasLevelTargets hY.2.1 hT hp hW hM hH hR hHw κ hc₁)

end KnotFloer
