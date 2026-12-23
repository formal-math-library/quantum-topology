import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.InfinityCat.PathFibreProductRestriction

/-!
# Fibre products of derived stacks

The fibre product of derived stacks over a derived stack is a derived stack: locality along a
descent cone is inherited by fibre products of paths.

## Main results

* `DerivedGeometry.isDerivedStack_pathFibreProduct`
* `DerivedGeometry.Prestack.isDerivedStack_fibreProduct`
-/

universe u

open CategoryTheory SSet InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Maps into a fibre product by paths are local along a monomorphism along which maps into both
factors and into the target are. -/
theorem isLocalAlong_pathFibreProduct {B : SSet.{u}} {K K' X U V : Over B} (j : K ⟶ K')
    [Mono j.left] (f : X ⟶ V) (g : U ⟶ V) (hX : leftFibrations X.hom) (hU : leftFibrations U.hom)
    (hV : leftFibrations V.hom) (hjX : IsLocalAlong j X) (hjU : IsLocalAlong j U)
    (hjV : IsLocalAlong j V) : IsLocalAlong j (pathFibreProduct f g) :=
  (isLocalAlong_iff_restricts j (pathFibreProduct.leftFibrations_hom f g hX hU hV)).2
    (((isLocalAlong_iff_restricts j hX).1 hjX).pathFibreProduct f g
      ((isLocalAlong_iff_restricts j hU).1 hjU) ((isLocalAlong_iff_restricts j hV).1 hjV))

/-- **Fibre products of derived stacks** are derived stacks. -/
theorem isDerivedStack_pathFibreProduct {X U V : Over (animatedAlgebras k)} (f : X ⟶ V)
    (g : U ⟶ V) (hX : IsDerivedStack X) (hU : IsDerivedStack U) (hV : IsDerivedStack V) :
    IsDerivedStack (pathFibreProduct f g) := by
  refine ⟨pathFibreProduct.leftFibrations_hom f g hX.1 hU.1 hV.1, fun n F hF ↦ ?_,
    fun A B e he he' T hT ↦ ?_⟩
  · exact isLocalAlong_pathFibreProduct _ f g hX.1 hU.1 hV.1 (hX.2.1 n F hF) (hU.2.1 n F hF)
      (hV.2.1 n F hF)
  · exact isLocalAlong_pathFibreProduct _ f g hX.1 hU.1 hV.1 (hX.2.2 A B e he he' T hT)
      (hU.2.2 A B e he he' T hT) (hV.2.2 A B e he he' T hT)

namespace Prestack

/-- The fibre product of maps of derived stacks is a derived stack. -/
theorem isDerivedStack_fibreProduct {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V)
    (hX : IsDerivedStack X.obj) (hU : IsDerivedStack U.obj) (hV : IsDerivedStack V.obj) :
    IsDerivedStack (fibreProduct f g).obj :=
  isDerivedStack_pathFibreProduct f.hom g.hom hX hU hV

end Prestack

end DerivedGeometry
