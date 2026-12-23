/-
The action of the exterior current algebra of sl₂ on sutured annular Khovanov homology.
-/
import Canon.Lemmas.FurtherTheory.AnnularCurrent.Stable

/-!
# The action of `sl₂(∧)` on sutured annular Khovanov homology

The operators of the elements of `sl₂(∧)` on the sutured annular chains carry cycles to cycles and
boundaries to boundaries, so they act on the homology.

## Main definitions

* `FurtherTheory.AnnularCurrent.annularAction`: the action of `sl₂(∧)` on the homology.
-/

noncomputable section

namespace FurtherTheory.AnnularCurrent

open KhovanovB Diagram

/-- The map `Ψ` by which the exterior current algebra `sl₂(∧)` acts on the sutured annular Khovanov
homology of an annular diagram: the element `x = (a, b)`, standing for `a ⊗ 1 + b ⊗ ω`, sends the
class of a cycle `z` to the class of the cycle `currentOperator A x z`.

See more: glw-annular-khovanov-homology p.20
See more: glw-annular-khovanov-homology p.18
Convention: Ψ is the linear map that Φ induces on homology, through its values at the lifts of the elements a ⊗ 1 + b ⊗ ω of sl₂(∧); that it is a homomorphism of Lie superalgebras is the source's theorem, not part of it. -/
def annularAction (A : AnnularPD) :
    (↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) × ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) →ₗ[ℂ]
      Module.End ℂ (SKh ℂ A) where
  toFun x := Submodule.mapQ _ _
    ((currentOperator A x).restrict fun _ => currentOperator_mem_ker A x)
    fun _ => currentOperator_mem_range A x
  map_add' x y := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine congrArg (SKh.class ℂ A) (Subtype.ext ?_)
    simp
  map_smul' c x := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine congrArg (SKh.class ℂ A) (Subtype.ext ?_)
    simp

end FurtherTheory.AnnularCurrent

end
