import Canon.AlgebraicGeometry.Variety.RationalMap
import Canon.ClassicalLanglands.Picard.LineBundle
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

/-- A group variety over a field `k`: a group object `G` (multiplication `μ`, inverse `ι`, unit
`η : Spec k ⟶ G`, with the group-object identities) in the category of `k`-schemes whose structure
map `G ⟶ Spec k` is an algebraic variety (of finite type, geometrically reduced, separated).
The empty scheme is excluded, since `η` is a `k`-point.
Original citation: Milne, Abelian Varieties, §1.
See more: Brion, Some structure theorems for algebraic groups, arXiv:1509.03059, §2.1, after
Definition 2.1.5.
Original citation: Poonen, Rational Points on Varieties, Definition 5.1.6.
See more: Brion, Some structure theorems for algebraic groups, arXiv:1509.03059, Definition 2.1.1;
Definition 2.1.5 and following remark, in the geometrically reduced case.
Catalogue: nt-def-algebraic-group-group-variety. -/
class IsGroupVariety (G : Over (Spec (.of k))) [GrpObj G] : Prop extends
    IsAlgebraicVariety G.hom

/-- An abelian variety over a field `k`: a group variety whose structure map is proper and whose
space is connected.

Original citation: Milne (2008), Abelian Varieties, p.14.
See more: Stacks Project, Tag 0H2U; Tag 03RO; Bhatt, Abelian varieties, Definition 1.3.1
See more: standard textbooks
Catalogue: nt-def-abelian-variety-2. -/
class IsAbelianVariety (A : Over (Spec (.of k))) [GrpObj A] : Prop extends
    IsGroupVariety A, IsProper A.hom where
  connectedSpace : ConnectedSpace A.left

/-- The invertible sheaves on `X`, as a full subcategory of `𝒪_X`-modules.
Original citation: Milne, Abelian Varieties, §5.
See more: Stacks Project, Tag 01CX.
Catalogue: nt-def-picard-group. -/
abbrev Scheme.InvertibleSheaf (X : Scheme.{u}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (Scheme.Modules.IsInvertible (X := X))

/-- The underlying set of the Picard group `Pic(X)` of a scheme `X`: the isomorphism classes of
invertible sheaves on `X`. No group structure is put on it: the law (tensor product, unit
`[𝒪_X]`, inverse the dual) is not defined here.
Original citation: Milne, Abelian Varieties, §5.
See more: Stacks Project, Tag 01CX.
Catalogue: nt-def-picard-group. -/
def Scheme.Pic (X : Scheme.{u}) : Type (u + 1) :=
  Quotient (isIsomorphicSetoid X.InvertibleSheaf)

/-- The isomorphism class `[L]` of an invertible sheaf `L`, an element of the underlying set
`Scheme.Pic X`.
Original citation: Milne, Abelian Varieties, §5.
See more: Stacks Project, Tag 01CX.
Catalogue: nt-def-picard-group. -/
def Scheme.Pic.mk {X : Scheme.{u}} (L : X.Modules) (hL : L.IsInvertible) : X.Pic :=
  Quotient.mk _ ⟨L, hL⟩

/-- The family `(L_t)` of sheaves parametrised by `T` attached to an `𝒪`-module `L` on `V ×_k T`:
`L_t` is the pullback of `L` to the fibre `V_t = V ×_k Spec κ(t)` of the projection `V ×_k T ⟶ T`
over `t ∈ T`. When `L` is invertible, so is each `L_t`; for `k` algebraically closed and `t` closed,
`V_t = V`.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), Chapter II,
introduction (before (2.1)).
Catalogue: nt-con-family-of-invertible-sheaves-parametrized-by-a-base. -/
noncomputable def Scheme.Modules.familyFiber {V T : Scheme.{u}} (f : V ⟶ Spec (.of k))
    (g : T ⟶ Spec (.of k)) (L : (Limits.pullback f g).Modules) (t : T) :
    ((Scheme.constantFamily f g).fiber t).Modules :=
  (Scheme.Modules.pullback ((Scheme.constantFamily f g).fiberι t)).obj L

end AlgebraicGeometry
