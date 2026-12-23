import Canon.AlgebraicGeometry.EtaleCohomology.Site
import Canon.RingTheory.Henselian.Basic
import Canon.AlgebraicGeometry.EtaleCohomology.Stalk

universe u v u' v'

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- The *strictly local ring* `O_{X,x̄}` of a scheme `X` at a geometric point `x̄`: the colimit
of `Γ(U, O_U)` over the étale neighbourhoods `(U, ū)` of `x̄`, i.e. the fibre at the point
`pointSmallEtale x̄.hom` of `X_et` of the presheaf of rings `U ↦ Γ(U, O_U)`.
Original citation: Milne, Lectures on Étale Cohomology, p. 36.
See more: Stacks Project, Tag 03PS; Gille, Introduction to reductive group schemes over rings.
Catalogue: nt-con-strictly-local-ring-2. -/
noncomputable def GeometricPoint.strictlyLocalRing (x : X.GeometricPoint) : CommRingCat.{u} :=
  (pointSmallEtale x.hom).presheafFiber.obj ((Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ)

variable (X)

/-- The strictly local ring `O_{X,x̄}` at a point `x` of `X` whose residue field
`κ(x)` is separably closed (a closed point of a variety over an algebraically closed field): the
colimit of `Γ(U, O_U)` over the étale neighbourhoods `(U, u)` of `x`, realised as the strictly
local ring at the geometric point `Spec κ(x) → X`.
Original citation: Milne, Lectures on Étale Cohomology, §4.
See more: Stacks Project, Tag 03PS; Gille, Introduction to reductive group schemes over rings.
Catalogue: nt-con-strictly-local-ring. -/
noncomputable def strictlyLocalRing (x : X) [IsSepClosed (X.residueField x)] : CommRingCat.{u} :=
  GeometricPoint.strictlyLocalRing { field := X.residueField x, hom := X.fromSpecResidueField x }

/-- The *local ring `O_{X,Z}` of `X` along an irreducible closed subset `Z`*: the stalk of `O_X`
at the generic point of `Z`, equivalently the colimit of `Γ(U, O_X)` over the opens `U` meeting
`Z`.
Original citation: Milne, Lectures on Étale Cohomology, §15.
See more: Poonen, Lectures on rational points on curves, Definition 1.8.3; Bauer, Characteristic
classes in topology, geometry, and algebra; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-con-local-ring-at-the-generic-point-of-a-subvariety. -/
noncomputable def localRingAlong (Z : IrreducibleCloseds X) : CommRingCat.{u} :=
  X.presheaf.stalk (irreducibleSetEquivPoints Z)

/-- The *skyscraper sheaf* `Λ_x` on `X_et` at a point `x` with separably closed residue field
(a closed point of a variety over an algebraically closed field): `Λ_x(U)` is the product of
copies of `Λ` indexed by the points of `U` over `x`, i.e. the skyscraper sheaf at the geometric
point `Spec κ(x) → X`. It is right adjoint to the stalk at `x`.
Original citation: Milne, Lectures on Étale Cohomology, §6.
See more: Stacks Project, Tag 00Y9.
Catalogue: nt-con-skyscraper-sheaf-tale-site-of-a-variety. -/
noncomputable def etaleSkyscraperSheaf (x : X) [IsSepClosed (X.residueField x)]
    {A : Type u'} [Category.{v'} A] [HasProducts.{u} A] (Λ : A) :
    Sheaf (smallEtaleTopology X) A :=
  (pointSmallEtale (Ω := X.residueField x) (X.fromSpecResidueField x)).skyscraperSheaf Λ

end AlgebraicGeometry.Scheme
