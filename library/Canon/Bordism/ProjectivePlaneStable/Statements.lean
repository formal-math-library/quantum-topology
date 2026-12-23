/-
The Gluck twist criterion for `CP²`-stability of semisimple four-dimensional theories.
-/
import Canon.Bordism.GluckTwist
import Canon.Bordism.ProjectivePlaneStable
import Canon.Bordism.SemisimpleFusionAlgebra
import Canon.Bordism.SemisimpleLocalOperators

/-!
# The Gluck twist criterion

* `BordismB.TQFT.isProjectivePlaneStable_iff_gluckTwistActsTrivially`: a semisimple theory is
  `CP²`-stable exactly when the Gluck twist acts trivially in it.
-/

universe u

namespace BordismB

namespace TQFT

/-- **The Gluck twist criterion.**  Let `Z` be an oriented field theory of dimension four over a
field `k` which is semisimple: its algebra of local operators `Z(S³)` and its fusion algebra
`Z(S² × S¹)` are semisimple.  Then `Z` has the same value on every two connected bordisms which
are `CP²`-stably diffeomorphic if and only if the Gluck twist of `S² × S¹` acts as the identity of
`Z(S² × S¹)`.

Catalogue: qt-thm-w-gluck-twist-criterion-for-cp-2-stability-of-semi
First proved or stated (we believe): Reutter (2020), Semisimple 4-dimensional topological field theories cannot detect exotic smooth structure. -/
theorem isProjectivePlaneStable_iff_gluckTwistActsTrivially {k : Type u} [Field k]
    (Z : TQFT 3 (ModuleCat.{u} k)) (h₁ : Z.HasSemisimpleLocalOperators)
    (h₂ : Z.HasSemisimpleFusionAlgebra) :
    Z.IsProjectivePlaneStable ↔ Z.GluckTwistActsTrivially :=
  sorry

end TQFT

end BordismB
