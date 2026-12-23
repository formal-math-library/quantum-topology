/-
The Gluck twist criterion for `CP²`-stability of semisimple theories: the proof.
-/
import Canon.Bordism.ProjectivePlaneStable.Proofs.Backward
import Canon.Bordism.ProjectivePlaneStable.Proofs.Forward
import Canon.Bordism.ProjectivePlaneStable.Statements

/-!
# The Gluck twist criterion: proof

* `BordismB.TQFT.isProjectivePlaneStable_iff_gluckTwistActsTrivially_proved`.
-/

noncomputable section

universe u

namespace BordismB

namespace TQFT

/-- A semisimple theory is `CP²`-stable exactly when the Gluck twist acts trivially in it, proved.

Route: Reutter shows by relative Kirby moves that the mapping cylinder of the twist and the cylinder
become diffeomorphic after a sum with a projective plane; here
`BordismB.exists_isProjectivePlaneSum_gluckTwist` gives their common sum by an explicit gluing.
This is one direction, `BordismB.TQFT.gluckTwistActsTrivially_of_isProjectivePlaneStable`.  For the
other the source obtains `CP² # CP̄²` from `S² × S²` by Gluck surgery; here it is two tubes of
two-spheres glued by the twist, `BordismB.exists_projectivePlanesTubes`.

Departures: only semisimplicity of the fusion algebra is used.  The decomposition into
indecomposable theories, their multiplicativity under connected sums, the invertible value of
`S² × S²` and the diffeomorphism from `CP̄² # 2 CP²` to `(S² × S²) # CP²` are not used.  In their
place, the value of `CP² # CP̄²` without two balls is that of the punctured `S² × D²` followed by
the exterior of a small circle in the four-ball
(`BordismB.exists_isTwicePunctured_of_isTwoTubeModel`).  The first map is one-to-one and the second
onto, and the composite the other way is multiplication by the vector of `S² × D²`, so the first
composite is bijective as the algebra is reduced
(`BordismB.TQFT.bijective_map_puncture_comp_exterior`).  Hence each plane without two balls has a
bijective value (`BordismB.TQFT.exists_bijective_twicePunctured`), and sums with planes can be
cancelled on punctures (`BordismB.TQFT.map_puncture_eq_of_isProjectivePlaneSum`). -/
theorem isProjectivePlaneStable_iff_gluckTwistActsTrivially_proved {k : Type u} [Field k]
    (Z : TQFT 3 (ModuleCat.{u} k)) (_h₁ : Z.HasSemisimpleLocalOperators)
    (h₂ : Z.HasSemisimpleFusionAlgebra) :
    Z.IsProjectivePlaneStable ↔ Z.GluckTwistActsTrivially :=
  ⟨gluckTwistActsTrivially_of_isProjectivePlaneStable Z,
    isProjectivePlaneStable_of_gluckTwistActsTrivially Z h₂⟩

end TQFT

end BordismB
