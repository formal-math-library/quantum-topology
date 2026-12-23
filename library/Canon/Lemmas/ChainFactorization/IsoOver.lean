import Canon.ChainFactorization.CubeNerve
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Isomorphisms over a simplicial set

The isomorphisms over `S` of simplicial sets with maps `p` and `q` to `S` are those of the category
of objects over `S`.

## Main results

* `ChainFactorization.IsoOver.bijective_isoMk`
-/

universe u

open CategoryTheory

namespace ChainFactorization.IsoOver

/-- **An isomorphism over `S`** is the same as an isomorphism in the category of simplicial sets
over `S`. -/
theorem bijective_isoMk {X Y S : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ S) :
    Function.Bijective fun f : IsoOver p q =>
      (Over.isoMk f.toIso f.hom_comp : Over.mk p ≅ Over.mk q) := by
  refine ⟨fun f g h => ?_, fun e => ⟨⟨(Over.forget S).mapIso e, Over.w e.hom⟩, Iso.ext rfl⟩⟩
  have h' : f.toIso = g.toIso := Iso.ext (congrArg (fun e => e.hom.left) h)
  cases f
  cases g
  cases h'
  rfl

end ChainFactorization.IsoOver
