import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.Topology.JacobsonSpace

universe u v

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The `k`-algebra structure on the residue field `k(x)` of a point `x` of a `k`-scheme
`f : X ⟶ Spec k`: the structure map is `k ≅ Γ(Spec k, 𝒪) → Γ(X, 𝒪_X) → k(x)`, global sections
along `f` followed by evaluation at `x`.
See more: Frenkel, Lectures on the Langlands program and CFT, p. 25, prose.
Catalogue: rt-def-points-curve-finite-field. -/
noncomputable abbrev Scheme.Hom.residueFieldAlgebra (f : X ⟶ Spec (.of k)) (x : X) :
    Algebra k (X.residueField x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra

/-- The points of a `k`-scheme `f : X ⟶ Spec k` with values in a field extension `F` of `k`, in
the sense used for curves over a finite field: the closed points `x ∈ |X|` whose residue field
`k(x)` is isomorphic to `F` as a `k`-algebra. For an affine curve `Spec R` they are the maximal
ideals `I` of `R` with `R/I ≅ F`; for `A¹ = Spec F_q[t]` and `F = F_q`, the ideals `(t - a)`.
See more: Frenkel, Lectures on the Langlands program and CFT, p. 25, prose.
Catalogue: rt-def-points-curve-finite-field. -/
def Scheme.Hom.pointsWithResidueField (f : X ⟶ Spec (.of k)) (F : Type v) [Field F]
    [Algebra k F] : Set X :=
  {x | x ∈ closedPoints X ∧
    letI := f.residueFieldAlgebra x
    Nonempty (X.residueField x ≃ₐ[k] F)}

end AlgebraicGeometry

namespace IsLocalRing

/-- The formal coordinates of a local ring `O`: the topological generators `t` of the maximal
ideal `m̂ = ker(Ô → O/m)` of the completion `Ô = lim O/m^n`, i.e. the `t ∈ Ô` whose ideal has
closure `⋂_n ((t) + ker(Ô → O/m^n)) = m̂` in the inverse-limit topology of `Ô`.
See more: Frenkel, Langlands correspondence for loop groups, p. 91, prose.
Catalogue: rt-def-set-formal-coordinates-point. -/
def formalCoordinates (O : Type u) [CommRing O] [IsLocalRing O] :
    Set (AdicCompletion (maximalIdeal O) O) :=
  {t | ⨅ n : ℕ, (Ideal.span {t} ⊔ RingHom.ker (AdicCompletion.evalₐ (maximalIdeal O) n)) =
    RingHom.ker (AdicCompletion.evalOneₐ (maximalIdeal O))}

end IsLocalRing

namespace AlgebraicGeometry

/-- The set `Aut_x` of formal coordinates at a point `x` of a scheme `X`: the topological
generators of the ideal `m_x` of functions vanishing at `x` in the complete local ring
`O_x = Ô_{X,x}`, the completion of the stalk of `X` at `x`.
See more: Frenkel, Langlands correspondence for loop groups, p. 91, prose.
Catalogue: rt-def-set-formal-coordinates-point. -/
abbrev Scheme.formalCoordinates (X : Scheme.{u}) (x : X) :
    Set (AdicCompletion (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x)) :=
  IsLocalRing.formalCoordinates (X.presheaf.stalk x)

end AlgebraicGeometry
