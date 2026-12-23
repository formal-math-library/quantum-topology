/-
Cells between surfaces without points, with and without points.
-/
import Canon.Bordism.CobBicat
import Canon.Lemmas.Bordism.SolidTorus
import Canon.Lemmas.Bordism.TwoClosed
import Canon.Lemmas.BordismPresentation.Generators.SmallSurfaces

/-!
# Cells between surfaces without points

* `emptyCollarDiffeo`: two bordisms without points are diffeomorphic.
* `threeTorusCell`: the 3-torus, as a bordism from the empty cylinder to the empty surface glued
  to itself.
-/

open BordismB Oriented

open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.GeneratorsWitnesses

instance : IsEmpty (glue emptySurface emptySurface).carrier :=
  ⟨fun p => by rcases glue_cases emptySurface emptySurface p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    exact isEmptyElim a⟩

instance : IsEmpty (cylinder (ClosedOrientedManifold.empty 1)).carrier :=
  isEmpty_cylinder_carrier _

/-- Two bordisms without points between manifolds without points are diffeomorphic. -/
def emptyCollarDiffeo {M N : ClosedOrientedManifold 1} (S T : BordismB M N) [IsEmpty M.carrier]
    [IsEmpty N.carrier] [IsEmpty S.carrier] [IsEmpty T.carrier] : CollarDiffeo S T :=
  ⟨⟨Equiv.equivOfIsEmpty _ _, fun x => isEmptyElim x, fun y => isEmptyElim y⟩,
    fun x => isEmptyElim x, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
    1, one_pos, fun p _ => isEmptyElim p.2⟩

/-- The 3-torus, as a bordism between surfaces without points. -/
def threeTorusCell : TwoBordism (cylinder (ClosedOrientedManifold.empty 1))
    (glue emptySurface emptySurface) :=
  TwoBordism.ofClosed _ _ SolidTorus.ThreeTorus SolidTorus.threeTorusOrientation

instance : Nonempty threeTorusCell.carrier :=
  inferInstanceAs (Nonempty SolidTorus.ThreeTorus)

end BordismPresentation.GeneratorsWitnesses
