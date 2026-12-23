/-
The product cylinder over a surface with p₁-structure.
-/
import Canon.AlgebraicTopology.TQFT.Invertible.CentralExtension
import Canon.Lemmas.Bordism.P1Cylinder

/-!
# The product cylinder over a surface with `p₁`-structure

The cylinder `[0, 1] × Y` over a surface with `p₁`-structure carries the structure pulled back
along the projection `T([0, 1] × Y) → ℝ ⊕ TY`.  It restricts to the structure of the surface at
both ends, so it is a bordism with `p₁`-structure from the surface to itself, the identity of the
`p₁`-structure bordism category.

## Main definitions

* `BordismB.P1Cobordism.cylinder M`: the product cylinder over `M`.
-/

open Manifold BordismB.P1Cylinder
open scoped ContDiff

noncomputable section

namespace BordismB.P1Cobordism

/-- The **product cylinder** over a surface `M` with `p₁`-structure: the cylinder `[0, 1] × Y` with
the structure pulled back from `ℝ ⊕ TY`, the unit vector of the segment going to that of the line.
It is the identity of `M` in the `p₁`-structure bordism category.

See more: schommer-pries-invertible-tft p.61
See more: schommer-pries-invertible-tft p.61
Convention: the example of p.5373 over a sphere, here over any surface; the collars of the two ends are those of the oriented cylinder. -/
def cylinder (M : P1Surface) : P1Cobordism M M where
  bordism := BordismB.cylinder M.manifold
  p1Structure := cylinderStructure M.manifold M.p1Structure
  restrict_inCollar y u := by
    refine congrArg (M.p1Structure.toFun y) (Prod.ext (funext fun k => ?_) ?_)
    · refine (mvfderiv_height_collar M.manifold _
        (BordismB.cylinder M.manifold).isLocalDiffeomorph_inCollar
        hasDerivAt_collarProfile_zero (fun p => cylinderInCollar_fst p) y _).trans ?_
      simp [Subsingleton.elim k 0]
    · exact mfderiv_proj_collar M.manifold _
        (BordismB.cylinder M.manifold).isLocalDiffeomorph_inCollar rfl y _
  restrict_outCollar y u := by
    refine congrArg (M.p1Structure.toFun y) (Prod.ext (funext fun k => ?_) ?_)
    · refine (mvfderiv_height_collar M.manifold _
        (BordismB.cylinder M.manifold).isLocalDiffeomorph_outCollar
        (hasDerivAt_collarProfile_zero.const_sub 1) (fun p => cylinderOutCollar_fst p) y _).trans ?_
      simp [Subsingleton.elim k 0]
    · exact mfderiv_proj_collar M.manifold _
        (BordismB.cylinder M.manifold).isLocalDiffeomorph_outCollar rfl y _

end BordismB.P1Cobordism
