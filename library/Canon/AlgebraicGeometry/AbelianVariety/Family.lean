import Canon.AlgebraicGeometry.Group.PDivisible.AbelianScheme
import Canon.AlgebraicGeometry.Variety.Nonsingular
import Mathlib.Data.Complex.Basic

open CategoryTheory

namespace AlgebraicGeometry

/-- A family of abelian varieties of dimension `g` over a nonsingular complex variety. The base is
a nonsingular (smooth, separated, finite type) variety `s : V ⟶ Spec ℂ`. The total space is a
group object `A` of `Over V`: a regular map `f = A.hom : A ⟶ V` with a multiplication
`A ×_V A ⟶ A` over `V`, together with its unit section and inverse. `f` is smooth, proper and
geometrically connected, so `A` is an abelian scheme over `V` and every fibre is an abelian
variety. `f` is smooth of relative dimension `g`, so all fibres have the same dimension `g`.

See more: Clay Math. Proc. 4, Harmonic analysis, the trace formula and Shimura varieties (Milne,
Introduction to Shimura varieties), §14, unnumbered, p. 352.
See more: Milne, Introduction to Shimura varieties, p. 122, unnumbered
Catalogue: nt-def-family-of-abelian-varieties-abelian-scheme-over-a-nonsingula. -/
class IsFamilyOfAbelianVarieties {V : Scheme.{0}} (s : V ⟶ Spec (.of ℂ)) (A : Over V)
    [GrpObj A] (g : ℕ) : Prop where
  /-- The base `V` is a nonsingular algebraic variety over `ℂ`. -/
  isNonsingularVariety : IsNonsingularVariety s
  /-- `A` is an abelian scheme over `V`: `A ⟶ V` is smooth, proper, geometrically connected. -/
  isAbelianScheme : IsAbelianScheme A
  /-- The fibres have constant dimension `g`: `A ⟶ V` is smooth of relative dimension `g`. -/
  smoothOfRelativeDimension : SmoothOfRelativeDimension g A.hom

end AlgebraicGeometry
