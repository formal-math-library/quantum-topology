/-
The surgery formulas for every flip equivalence.
-/
import Canon.KnotFloer.MappingConeHomology
import Canon.Lemmas.KnotFloer.SurgeryFormula.BasisMaps
import Canon.Lemmas.KnotFloer.SurgeryFormula.FlipChange
import Canon.Lemmas.KnotFloer.SurgeryFormula.SpinSplit
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# The surgery formulas for every flip equivalence

When a knot complex has one flip equivalence up to homotopy and the homology of the cones of one
of them is that of a three-manifold, so is that of every one.

## Main results

* `KnotFloer.SurgeryFormula.isTotalPlusHomology_anyFlip`,
  `KnotFloer.SurgeryFormula.isTotalPlusHomology_sum_anyFlip`,
  `KnotFloer.SurgeryFormula.isSpinPlusHomology_anyFlip`, and all together
  `KnotFloer.SurgeryFormula.surgery_anyFlip`.
-/

open HeegaardFloer
open scoped Manifold ContDiff DirectSum Polynomial

namespace KnotFloer.SurgeryFormula

variable {G : Type*} {C : KnotComplex G} (hC : HasFlipEquivalence C) (e : FlipEquivalence C)
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- The total homology of a cone may be computed with any flip equivalence. -/
theorem isTotalPlusHomology_anyFlip {s : ℤ → ℤ} {step : ℤ}
    (h : IsTotalPlusHomology o (coneHomology C hC s step)) :
    IsTotalPlusHomology o (coneHomology C e s step) :=
  isTotalPlusHomology_congr h (nonempty_coneHomology_equiv_flip hC e s step).some

/-- The sum of the homologies of several cones may be computed with any flip equivalence. -/
theorem isTotalPlusHomology_sum_anyFlip {N : ℕ} {s : Fin N → ℤ → ℤ}
    (h : IsTotalPlusHomology o
      (ModuleCat.of (ZMod 2)[X] (⨁ i, coneHomology C hC (s i) 1))) :
    IsTotalPlusHomology o (ModuleCat.of (ZMod 2)[X] (⨁ i, coneHomology C e (s i) 1)) :=
  isTotalPlusHomology_congr h
    (DFinsupp.mapRange.linearEquiv fun i => (nonempty_coneHomology_equiv_flip hC e (s i) 1).some)

variable [CompactSpace Y]

/-- The graded homology of a cone with consecutive labels may be computed with any flip
equivalence. -/
theorem isSpinPlusHomology_anyFlip {t : Manifold.VectorFieldClass (𝓡 3) Y} {s : ℤ → ℤ}
    (h : IsSpinPlusHomology o t (coneHomologyDegree C hC s 1)) :
    IsSpinPlusHomology o t (coneHomologyDegree C e s 1) :=
  isSpinPlusHomology_congr h (hasRelativelyGradedEquiv_symm (hasRelativelyGradedEquiv_flip hC e s))

/-- The homologies of the cones of all classes, if they are those of a three-manifold for the
chosen flip equivalence, are so for every one. -/
theorem surgery_anyFlip {N : ℕ} {t : Fin N → Manifold.VectorFieldClass (𝓡 3) Y}
    {s : Fin N → ℤ → ℤ}
    (h : ∃ hC : HasFlipEquivalence C,
      IsTotalPlusHomology o (ModuleCat.of (ZMod 2)[X] (⨁ i, coneHomology C hC (s i) 1)) ∧
        ∀ i, IsSpinPlusHomology o (t i) (coneHomologyDegree C hC (s i) 1)) :
    (∃ e, IsFlipEquivalence C e) ∧ ∀ e, ∀ he : IsFlipEquivalence C e,
      IsTotalPlusHomology o (ModuleCat.of (ZMod 2)[X] (⨁ i, coneHomology C ⟨e, he⟩ (s i) 1)) ∧
        ∀ i, IsSpinPlusHomology o (t i) (coneHomologyDegree C ⟨e, he⟩ (s i) 1) := by
  obtain ⟨hC, htot, hspin⟩ := h
  exact ⟨⟨_, (flipEquivalence C hC).2⟩, fun e he => ⟨isTotalPlusHomology_sum_anyFlip hC ⟨e, he⟩ htot,
    fun i => isSpinPlusHomology_anyFlip hC ⟨e, he⟩ (hspin i)⟩⟩

end KnotFloer.SurgeryFormula
