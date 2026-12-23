/-
The carrier of a finite correspondence as a finite type.
-/
import Canon.Burnside.Correspondence

/-!
# The labels of a correspondence form a finite type

The field `Burnside.Correspondence.finite` as an instance, so that constructions for finitely
many labels apply to correspondences.
-/

universe u

namespace Burnside

/-- The set of labels of a correspondence is finite. -/
instance Correspondence.instFiniteCarrier {X Y : FiniteSet.{u}} (A : Correspondence X Y) :
    Finite A.carrier :=
  A.finite

end Burnside
