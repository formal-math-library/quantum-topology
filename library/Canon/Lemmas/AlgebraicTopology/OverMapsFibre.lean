/-
The maps over a simplicial set as a fibre.
-/
import Canon.AlgebraicTopology.Quasicategory.LeftFibration.Basic

/-!
# The maps over a simplicial set as a fibre

## Main results

* `SSet.isPullback_overSHom`: the Cartesian square that defines the maps over `C`.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace SSet

variable {C : SSet.{u}}

/-- **The simplicial set of maps over `C` is a fibre.**  It is the fibre over the vertex `p` of the
map from `Hom(X, Y)` to `Hom(X, C)` given by `q`, for two simplicial sets `p : X ⟶ C` and
`q : Y ⟶ C` over `C`. -/
theorem isPullback_overSHom (X Y : Over C) :
    IsPullback (overSHomFibre X Y).ι (stdSimplex.isTerminalObj₀.from (overSHom X Y))
      (((SimplicialCategory.sHomFunctor SSet.{u}).obj (op X.left)).map Y.hom)
      (yonedaEquiv.symm (SimplicialCategory.homEquiv' X.left C X.hom)) := by
  refine .of_forall_isPullback_app fun n => (Limits.Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext σ
    exact Functor.HomObj.ext (funext fun m => funext fun f => σ.2 m f)
  · exact fun σ τ h => Subtype.ext h.1
  · exact fun σ s h => ⟨⟨σ, fun m f =>
      congrArg (fun τ : (SimplicialCategory.sHom X.left C).obj n => τ.app m f) h⟩, rfl,
      stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩

end SSet
