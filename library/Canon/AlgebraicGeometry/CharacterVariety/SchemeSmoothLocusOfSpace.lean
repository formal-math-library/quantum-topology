import Canon.AlgebraicGeometry.CharacterVariety.Tangent

/-!
# The scheme smooth locus of the character variety of a space

For a path-connected space `Y` and an algebraic group `G`, the character variety `X_G(Y)` is the
character variety of the fundamental group `π₁(Y)`; its points are classes of representations
`π₁(Y) → G`. The scheme smooth locus `X_G^s(Y)` is the set of the classes that contain a scheme
smooth representation: one that is a regular point of the representation scheme
`Hom(π₁(Y), G)`.

## Main definitions

* `Matrix.GeneralLinearGroup.schemeSmoothCharacterLocusOfSpace Y G hG`: the subset `X_G^s(Y)` of
  `X_G(Y)`, for a Zariski closed subgroup `G` of `GL_n(k)` over an algebraically closed field.
-/

universe u

namespace Matrix.GeneralLinearGroup

variable {n k : Type u} [Fintype n] [DecidableEq n] [Field k]

/-- The **scheme smooth locus** `X_G^s(Y)` of the character variety of a path-connected space
`Y`, for an algebraic group `G`: the set of those points of `X_G(Y)`, the character variety of
the fundamental group `π₁(Y)`, that are the class of at least one scheme smooth representation
`π₁(Y) → G`.

An isomorphism of groups carries the scheme smooth locus of one group onto that of the other, so
the basepoint of `π₁(Y)` does not matter.

See more: sikora-character-varieties p.4
Convention: `Y` is path connected, without which `π₁(Y)` has no meaning; the basepoint changes it only up to isomorphism. The algebraic group is a Zariski closed subgroup `G` of `GL_n(k)`, `k` algebraically closed (every affine algebraic group has this form): by `hG`, the zero set of a set `S` of polynomials. -/
def schemeSmoothCharacterLocusOfSpace (Y : Type u) [TopologicalSpace Y] [PathConnectedSpace Y]
    [IsAlgClosed k] (G : Subgroup (GL n k))
    (_hG : ∃ S : Set (MvPolynomial (n × n) k), ∀ g : GL n k, g ∈ G ↔
      ∀ q ∈ S, MvPolynomial.aeval (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) q = 0) :
    Set (characterVariety (PathConnectedSpace.FundamentalGroup Y) G) :=
  schemeSmoothCharacterLocus (PathConnectedSpace.FundamentalGroup Y) G

end Matrix.GeneralLinearGroup
