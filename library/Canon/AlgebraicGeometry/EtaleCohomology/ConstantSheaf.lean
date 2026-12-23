import Canon.AlgebraicGeometry.EtaleCohomology.Cohomology
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Sites.ConstantSheaf

universe u u' v' v₁ u₁ w

open CategoryTheory Limits Opposite

namespace CategoryTheory.Sheaf

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}

/-- A sheaf of abelian groups `F` is a *sheaf of `ℤ/nℤ`-modules* (is *killed by `n`*) if
`nF = 0`, that is, multiplication by `n` is the zero endomorphism of `F`.
Original citation: Milne, Lectures on Étale Cohomology, §14.
See more: Stacks Project, chapter Brauer Groups; Mustaţă, Zeta functions in algebraic geometry.
Catalogue: nt-not-sheaf-of-z-nz-modules. -/
def IsTorsionBy (n : ℕ) (F : Sheaf J AddCommGrpCat.{w}) : Prop :=
  n • 𝟙 F = 0

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

variable (X) in
/-- The presheaf of sets on `X_et` *represented by* an `X`-scheme `Z`, its functor of points
`F_Z(U) = Hom_X(U, Z)`, with restriction along `V → U` given by composition.
Original citation: Milne, Lectures on Étale Cohomology, §6.
See more: Stacks Project, Tags 03ND, 03YZ and 022S; Hoskins, Moduli problems and geometric invariant
theory, Definition 2.7.
Catalogue: nt-con-representable-presheaf-yoneda-presheaf-of-an-x-scheme. -/
def etaleRepresentedPresheaf (Z : Over X) : X.Etaleᵒᵖ ⥤ Type u :=
  (Etale.forget X).op ⋙ yoneda.obj Z

variable (X) in
/-- The presheaf of groups on `X_et` represented by a group scheme `G` over `X` (a group object
of `Over X`): `F_G(U) = Hom_X(U, G)`, with `(f · g)(u) = f(u) · g(u)`, i.e. `f · g` is
`U → G ×_X G → G`. Its underlying presheaf of sets is `etaleRepresentedPresheaf X G`.
Original citation: Milne, Lectures on Étale Cohomology, §6.
See more: Stacks Project, Tags 03ND, 03YZ and 022S; Hoskins, Moduli problems and geometric invariant
theory, Definition 2.7.
Catalogue: nt-con-representable-presheaf-yoneda-presheaf-of-an-x-scheme. -/
noncomputable def etaleRepresentedGroupPresheaf (G : Over X) [GrpObj G] : X.Etaleᵒᵖ ⥤ GrpCat.{u} :=
  (Etale.forget X).op ⋙ yonedaGrpObj G

/-- A sheaf `F` on `X_et` is *locally constant* if there is an étale covering `(Uᵢ → X)ᵢ` of `X`
such that each restriction `F|Uᵢ` is constant, i.e. isomorphic to the constant sheaf on `(Uᵢ)_et`
defined by some `Mᵢ`.
Original citation: Milne, Lectures on Étale Cohomology, §6.
See more: Stacks Project, Tag 03RU; Anschütz, Lecture notes on étale cohomology, Definition 10.60.
Catalogue: nt-def-locally-constant-tale-sheaf. -/
def IsLocallyConstantEtale {A : Type u'} [Category.{v'} A]
    [∀ Y : Scheme.{u}, HasWeakSheafify (smallEtaleTopology Y) A]
    (F : Sheaf (smallEtaleTopology X) A) : Prop :=
  ∃ 𝒰 : X.EtaleCovering, ∀ i : 𝒰.I₀, ∃ M : A,
    Nonempty (((𝒰.X i).hom : (𝒰.X i).left ⟶ X).etaleCompose.op ⋙ F.obj ≅
      ((constantSheaf (smallEtaleTopology (𝒰.X i).left) A).obj M).obj)

/-- A sheaf of abelian groups `F` on `X_et` is *finite locally constant* (for `n`) if it is
locally constant, killed by `n` (a sheaf of `ℤ/nℤ`-modules), and its stalk at every geometric
point is finite.
Original citation: Milne, Lectures on Étale Cohomology, p. 93.
See more: Stacks Project, Tag 03RU; Anschütz, Lecture notes on étale cohomology, Definition 10.60.
Catalogue: nt-def-finite-locally-constant-sheaf. -/
def IsFiniteLocallyConstantEtale (n : ℕ) (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) :
    Prop :=
  IsLocallyConstantEtale F ∧ Sheaf.IsTorsionBy n F ∧
    ∀ x : X.GeometricPoint,
      Finite (((pointSmallEtale x.hom).sheafFiber (A := AddCommGrpCat.{u})).obj F)

end AlgebraicGeometry.Scheme
