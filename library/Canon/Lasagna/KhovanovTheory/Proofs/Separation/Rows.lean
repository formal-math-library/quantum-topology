/-
The bidegrees of a cable and their classes in the cabled homology.
-/
import Canon.Lasagna.CabledHomology
import Mathlib.Algebra.DirectSum.Module

/-!
# Rows of cables

The classes of bidegree `(0, j)` of a cable form a submodule of the sum of all its bidegrees, on
which the maps of dots, annuli and braids act.  All bidegrees of a cable together map to the
cabled homology of its class.

## Main definitions

* `Lasagna.Theory.cableRow A T k j`: the bidegree `(0, j)` of a cable.
* `Lasagna.CabledHomology.cableClass`: the classes of a cable.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N m : ℕ} (A : Theory.{v} R N)
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)

/-- The classes of bidegree `(0, j)` of a cable, among those of all bidegrees. -/
def Theory.cableRow (k : (Fin m → ℕ) × (Fin m → ℕ)) (j : ℤ) :
    Submodule R (⨁ d, A.space (cable T k) d) :=
  LinearMap.range (DirectSum.lof R (ℤ × ℤ) (fun d => A.space (cable T k) d) (0, j))

/-- The classes in the cabled homology of the classes of one cable. -/
def CabledHomology.cableClass {α : Fin m → ℤ} (k : Multiplicity α) :
    (⨁ d, A.space (cable T k.1) d) →ₗ[R] CabledHomology A T α :=
  DirectSum.toModule R _ _ fun d =>
    ((Submodule.span R (cabledRelators A T α)).mkQ : CableSum A T α →ₗ[R] CabledHomology A T α).comp
      (DirectSum.lof R (Multiplicity α × (ℤ × ℤ)) (fun q => A.space (cable T q.1.1) q.2) (k, d))

theorem CabledHomology.cableClass_lof {α : Fin m → ℤ} (k : Multiplicity α) (d : ℤ × ℤ)
    (v : A.space (cable T k.1) d) :
    CabledHomology.cableClass A T k (DirectSum.lof R _ (fun d => A.space (cable T k.1) d) d v) =
      CabledHomology.mk k.1 k.2 d v :=
  (DirectSum.toModule_lof (φ := fun d' => ((Submodule.span R (cabledRelators A T α)).mkQ :
      CableSum A T α →ₗ[R] CabledHomology A T α).comp
    (DirectSum.lof R (Multiplicity α × (ℤ × ℤ)) (fun q => A.space (cable T q.1.1) q.2) (k, d')))
    R d v :)

end Lasagna

end
