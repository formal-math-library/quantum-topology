/-
The small circle after the inclusion bounds a sphere.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveSurfaces
import Canon.Lemmas.ClarkMorrisonWalker.TableSphere

/-!
# The inclusion followed by the cap of the small circle

The disc of the inclusion on the small circle and its cap form a sphere without dots, so the
composite is zero.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure.Sphere

open BarNatan CategoryTheory Sum Diagram Diagram.PD TableLabels

set_option synthInstance.maxSize 32768

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The regions of `inclusion`. -/
def inclusionRegions : PointLabelling (seams₀₀ inclusionMate straight₀ circ₀) (dartJoin sameArc₀₀)
    (Fin 4) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 1, 1, 2, 3, 3, 2, 1, 1, 3, 3]
    ![0, 3, 0, 3, 0, 3, 1, 1, 1, 1, 1, 1, 0, 2, 4, 2, 4, 2, 1, 4, 2, 4, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `inclusion`. -/
def inclusionCurves : PointLabelling (seams₀₀ inclusionMate straight₀ circ₀) (fun _ _ => False)
    (Fin 6) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 4, 4, 5, 3, 3, 5, 4, 4, 3, 3]
    ![0, 3, 0, 3, 0, 3, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `capCircle`. -/
def capCircleRegions : PointLabelling (seams₀₀ capCircleMate circ₀ low₀) (dartJoin awayFromCircle)
    (Fin 4) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 1, 1, 2, 3, 3, 2, 1, 1, 3, 3]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 4, 2, 4, 3, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `capCircle`. -/
def capCircleCurves : PointLabelling (seams₀₀ capCircleMate circ₀ low₀) (fun _ _ => False) (Fin 6)
    :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 4, 4, 5, 3, 3, 5, 4, 4, 3, 3]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 0, 3, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The inclusion followed by the cap of the small circle is zero. -/
theorem inclusion_comp_capCircle :
    (DisCob.ofSurface inclusion : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
      DisCob.ofSurface capCircle = 0 := by
  unfold inclusion capCircle
  exact ofSurface_comp_eq_zero
    (glueTable inclusionRegions capCircleRegions (![0, 1, 2, 3, 3, 1, 2, 4] : Fin 8 → Fin 5)
      (![99, 99, 99, 99, 0, 2, 4, 99] : Fin 8 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (seamTable (![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0] : Fin 18 → Fin 3)
      ![![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    inclusionCurves capCircleCurves ![0, 1, 2, 3, 1, 2] ![0, 1, 2, 3, 1, 2]
    (by decide +kernel) (by decide +kernel) 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ClarkMorrisonWalker.CyclicClosure.Sphere

end
