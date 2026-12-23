/-
Equivalence of coloured open-closed cobordisms.
-/
import Canon.Geometry.Manifold.Bordism.OpenClosed

/-!
# Equivalence of coloured open-closed cobordisms

An `S`-coloured open-closed cobordism is a compact oriented surface with corners whose boundary
is cut into two faces, the black boundary `∂₀` and the coloured boundary `∂₁`, together with a
colour in `S` for each connected component of `∂₁`.  Two of them are equivalent when a
diffeomorphism of the surfaces with their faces preserves the orientations, is the identity on
the black boundary and respects the colours.

## Main definitions

* `OpenClosedCobordism.IsEquivalent C D e`: the coloured open-closed cobordisms `C` and `D`,
  with their black boundaries identified by `e`, are equivalent.
-/

universe u v

namespace OpenClosedCobordism

/-- The `S`-coloured open-closed cobordisms `C` and `D`, whose black boundaries are identified by
the homeomorphism `e` of `∂₀ C` with `∂₀ D`, are *equivalent*: there is a diffeomorphism `f` of
`⟨2⟩`-manifolds from `C` to `D`, a diffeomorphism of the surfaces with corners that maps each of
the two faces of `C` onto the face of `D` of the same index, such that `f` preserves the
orientations, `f` restricts to the identity on the black boundary, that is, `f x = e x` for `x`
in `∂₀ C`, and `f` respects the colourings: a point of the coloured boundary `∂₁ C` and its image
under `f`, a point of `∂₁ D`, lie in connected components of the same colour.

See more: lauda-pfeiffer-open-closed-strings p.14
Convention: "the identity on `∂₀ M`" has a meaning only if `∂₀ M` and `∂₀ N` are one space, which two abstract surfaces are only through an identification: `e` names it. When the two black boundaries are equal, `e` is the identity and the clause reads `f x = x` on `∂₀ M`. -/
def IsEquivalent {S : Type v} (C D : OpenClosedCobordism.{u} S)
    (e : C.faces.face 0 ≃ₜ D.faces.face 0) : Prop :=
  ∃ f : ChartedSpace.JanichStructure.Diffeomorph C.faces D.faces,
    C.orientation.IsPreservedBy D.orientation f.toDiffeomorph ∧
      (∀ x : C.faces.face 0, f.toDiffeomorph x = (e x : D.carrier)) ∧
      ∀ (x : C.faces.face 1) (y : D.faces.face 1), (y : D.carrier) = f.toDiffeomorph x →
        D.colouring (.mk y) = C.colouring (.mk x)

end OpenClosedCobordism
