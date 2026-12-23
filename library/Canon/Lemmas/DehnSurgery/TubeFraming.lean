/-
The framing of a tube as a linking number.
-/
import Canon.Lemmas.Knot.SphereFramingLinking

/-!
# The framing of a tube as a linking number

## Main results

* `Knot.Tube.hasFraming_iff_corePair`: in the 3-sphere the framing of a tube is read from the
  linking numbers of the components with their parallels.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {m n : ℕ}
  {L : Link (𝓡 3) M n}

section Sphere

variable {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- For a tube of a link of the 3-sphere which preserves the standard orientation, the framing
of a component is its linking number with its parallel. -/
theorem hasFraming_iff_corePair (T : Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (i : Fin n) (k : ℤ) :
    T.HasFraming i k ↔ (T.corePair i).sphereLinkingNumber 0 1 = k :=
  T.abelianization_eq_meridian_zpow_iff_of_frameDet_pos i
    ((preservesOrientation_sphere_iff T).1 hT i (0, 0)) (T.parallelLoop i) (T.meridianLoop i)
    (fun _ => rfl) (fun _ => rfl) k

end Sphere

end Knot.Tube
