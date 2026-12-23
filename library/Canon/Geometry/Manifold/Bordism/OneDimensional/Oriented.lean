import Canon.Geometry.Manifold.Bordism.Cubical
import Canon.Geometry.Manifold.Bordism.FramedOne
import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.Geometry.Manifold.GenericMap.SheetData
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Canon.Geometry.Manifold.Bordism.Collar

/-!
# Signed points

An orientation of a point is the same thing as a sign, so a single point gives two closed
oriented `0`-manifolds. Oriented bordism in dimension `1` has these two as its generating objects.

## Contents

* `ClosedOrientedManifold.signedOrientedPoint sgn`: a single point with the sign `sgn`, where
  `true` means `+` and `false` means `-`.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace ClosedOrientedManifold

/-- The positive orientation of `ℝ⁰`, which the empty basis defines at each point. Continuity holds
because the sign never changes. -/
def positivePointOrientation :
    TangentOrientation (𝓡 0) (EuclideanSpace ℝ (Fin 0)) 0 where
  toFun := fun _ => positiveOrientation
  exists_frame := fun _ => by
    -- Take the frame with no vectors, defined everywhere.
    refine ⟨Set.univ, Filter.univ_mem, Fin.elim0, (·.elim0), true, ?_⟩
    intro x _
    have flat : Subsingleton (TangentSpace (𝓡 0) x) :=
      inferInstanceAs (Subsingleton <| EuclideanSpace ℝ (Fin 0))
    refine ⟨Basis.empty _, (·.elim0), by simp [Basis.orientation_isEmpty]⟩

/-- The closed oriented manifold `ℝ⁰` whose only point has the sign `sgn`; here `true` stands for
`+` and `false` for `-`. -/
def signedOrientedPoint (sgn : Bool) : ClosedOrientedManifold.{0} 0 where
  carrier := EuclideanSpace ℝ <| Fin 0
  orientation :=
    cond sgn positivePointOrientation positivePointOrientation.neg

end ClosedOrientedManifold
