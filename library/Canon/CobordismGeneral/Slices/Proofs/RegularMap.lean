import Canon.CobordismGeneral.Generation.Proofs.Classes.FrameChart
import Canon.CobordismGeneral.Slices.Proofs.Reindex
import Canon.CobordismGeneral.Slices.Proofs.Local
import Canon.CobordismGeneral.Slices.Proofs.Point
import Canon.CobordismGeneral.Slices.Proofs.RegularLabels

/-!
# The first class of the filtration as products of slices

Families with sliced values map to the labelled bordisms without critical points of the last time
by taking products with the interval and labels zero.  This map is local, and slicing at the
middle level goes the other way.

## Main definitions

* `CobordismGeneral.Slices.regularMap n`: sliced families as labelled bordisms without critical
  points.
* `CobordismGeneral.Slices.regularSlice d`: the slice of such a bordism.

## Main results

* `CobordismGeneral.Slices.isLocal_regularMap`: the products map locally.
* `CobordismGeneral.Slices.regularMap_slicedPoint`: the point.
-/

open CategoryTheory Simplicial Opposite HigherCat Canon.Bordism CobordismLow
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Slices (IsRegular regularSub levelPoint middle sliceFamily)
open CobordismGeneral.Generation (filtration filtration_zero_eq)
open CobordismGeneral.Assembly (framesIso framesPoint)

noncomputable section

namespace CobordismGeneral.Slices

variable {n : ℕ}

/-- Sliced families as labelled bordisms without critical points, with labels zero. -/
def regularMap (n : ℕ) :
    forgetLast n ⋙ fieldBord (slicedType n) ⟶ (filtration n 0).toDiagram :=
  toRegular ≫ zeroRegular n ≫ Local.Sub.homOfLE filtration_zero_eq.ge

/-- A labelled bordism without critical points, forgotten and sliced. -/
def regularSlice (d : Local.Index (n + 1)) :
    (filtration n 0).toDiagram.obj d ⟶
      (fieldBord (slicedType n)).obj ((forgetLast n).obj d) :=
  (Local.Sub.homOfLE filtration_zero_eq.le).app d ≫ (forgetRegular n).app d ≫ ofRegular d

/-- The first class and the bordisms without critical points are included in each other by
isomorphisms. -/
theorem homOfLE_filtration_zero :
    Local.Sub.homOfLE (filtration_zero_eq (n := n)).ge ≫
      Local.Sub.homOfLE filtration_zero_eq.le = 𝟙 _ := by
  rw [Local.Sub.homOfLE_comp]
  rfl

/-- The inclusion of the bordisms without critical points in the first class is an
isomorphism. -/
theorem isIso_homOfLE_filtration_zero :
    IsIso (Local.Sub.homOfLE (filtration_zero_eq (n := n)).ge) :=
  ⟨_, homOfLE_filtration_zero, by rw [Local.Sub.homOfLE_comp]; rfl⟩

/-- The products map locally onto the first class of the filtration. -/
theorem isLocal_regularMap (n : ℕ) : Local.IsLocal (regularMap n) := by
  have := isIso_homOfLE_filtration_zero (n := n)
  exact (isLocal_toRegular n).comp (isLocal_zeroRegular.comp (Local.isLocal_of_isIso _))

/-- **The point with the last basis vector as direction goes to the labelled point.** -/
theorem regularMap_slicedPoint :
    (((regularMap n).app (objectIndex (n + 1))).app (op ⦋0⦌) (slicedPoint default)).1 =
      ((zeroLabels (n + 1)).app (objectIndex (n + 1))).app (op ⦋0⦌) (framesPoint (n + 1)) := by
  change (((framesIso (n + 1)).hom ≫ zeroLabels (n + 1)).app (objectIndex (n + 1))).app (op ⦋0⦌)
    (((suspension (n := n)).app (objectIndex (n + 1))).app (op ⦋0⦌) (slicedPoint default)) = _
  rw [suspension_app_slicedPoint]
  rfl

end CobordismGeneral.Slices
