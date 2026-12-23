import Canon.Bordism.Higher.TangentialType
import Canon.Lemmas.Checks.TangentialTypes.Classification

/-!
# Types of tangential structure are maps to `BO(d)`

A type of tangential structure is a space `X` with a map `ξ : X → BO(d)`.
`HigherBord.TangentialType` records the bundle of the map instead, whose fibre at `x` is the plane
`ξ(x)` of `ℝ^∞`.

## Main results

* `HigherBord.TangentialType.exists_mapToGrassmannian`
-/

open Checks.TangentialTypes (ofMap)

namespace HigherBord.TangentialType

/-- **Types of tangential structure are maps to `BO(d)`**: over a paracompact Hausdorff space `X` a
bundle of rank `d` is the bundle of the planes `ξ(x)` for a map `ξ : X → BO(d)`, which is unique up
to homotopy. -/
theorem exists_mapToGrassmannian {d : ℕ} (T : TangentialType d) [T2Space T.space]
    [ParacompactSpace T.space] :
    ∃ ξ : C(T.space, TopCat.infiniteGrassmannian d), T.bundle.Isomorphic (ofMap ξ) ∧
      ∀ ξ' : C(T.space, TopCat.infiniteGrassmannian d),
        T.bundle.Isomorphic (ofMap ξ') → ξ.Homotopic ξ' :=
  Checks.TangentialTypes.exists_classifyingMap T.bundle

end HigherBord.TangentialType
