import Canon.Geometry.Manifold.Bordism.Corners.Duality

/-!
# The dual object in `Bord_n`

The dual `X^∨` of an object `X` of the bordism category `Bord_n` with tangential structures: the
same points, with the tangential structure pulled back along the reflection of the last
coordinate of `ℝⁿ`.
-/

open Manifold Bundle Module

noncomputable section

universe u

namespace Bordism

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ} {ζ : Y → Type*} [∀ y, AddCommGroup (ζ y)]
  [∀ y, Module ℝ (ζ y)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) ζ)]
  [Bundle.IsRankVectorBundle n ζ]

/-- The **dual object** `X^∨` of an object `X` of `Bord_n`, for `0 < n`.  It has the points of
`X`, and its tangential structure is the one of `X` precomposed, over every point, with the
linear map `ρ (ξ¹, …, ξⁿ⁻¹, ξⁿ) = (ξ¹, …, ξⁿ⁻¹, -ξⁿ)` of the fibre `ℝⁿ` of the trivial bundle
`X × ℝⁿ`, the reflection that changes the sign of the last coordinate and of no other: the
pullback of the structure of `X` along the automorphism `id × ρ` of `X × ℝⁿ`.

See more: freed-teleman-gapped-boundary-3d p.34
See more: freed-teleman-gapped-boundary-3d p.34
Convention: the dual is taken for `0 < n`, where `ℝⁿ` has a last coordinate, the one of index `n - 1`; the pullback of a structure `S` along a bundle map `L` is `S ∘ L`, the map `L` acting first. -/
def BordObject.dualObject (P : BordObject.{u} n ζ) (hn : 0 < n) : BordObject.{u} n ζ :=
  { P with
    tangential := P.tangential.precompTrivial
      (LinearIsometryEquiv.piLpCongrRight 2 (Function.update
        (fun _ : Fin (n - finrank ℝ (EuclideanSpace ℝ (Fin 0))) => LinearIsometryEquiv.refl ℝ ℝ)
        ⟨n - 1, by rw [finrank_euclideanSpace_fin]; omega⟩
        (LinearIsometryEquiv.neg ℝ))).toContinuousLinearEquiv }

end Bordism
