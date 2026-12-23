import Canon.AlgebraicGeometry.Curve.Correspondence

universe u

open CategoryTheory Order MonoidalCategory MonObj

noncomputable section

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [CompactSpace X]
  [IsIntegral X] [IsLocallyNoetherian X]

open scoped Classical in
variable (k X) in
/-- A model of the Jacobian variety: a proper smooth integral group scheme `J` over `k` with a group
isomorphism `J(k) ≅ J(X)` and an Abel–Jacobi `k`-morphism `aj : X → J` based at `P₀ ∈ X(k)`, such
that the isomorphism sends `aj(P)` to the class `[P − P₀]` for every `k`-point `P` of `X` (whenever
`P − P₀ ∈ Div⁰(X)`, as on a curve), and `(J, aj)` is the Albanese variety of `(X, P₀)`: every
`k`-morphism `g : X → A` to a proper smooth integral group scheme `A` with `g(P₀) = 0` factors as
`f ∘ aj` for a unique homomorphism `f : J → A`. The universal property pins `(J, aj)` down up to
unique isomorphism and excludes quotients of `J` by infinitesimal subgroups in characteristic `p`.
Here `X` is only a compact integral locally Noetherian `k`-scheme: the structure does not require
`X` to be proper, nonsingular or of dimension one, so it is stated more widely than for a
complete nonsingular curve.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 115.
See more: Poonen, Lectures on rational points on curves (2006), Theorems 5.1.1 and 5.3.1; Ribet and
Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003), 9.5.2.
Catalogue: nt-con-the-ring-of-correspondences-of-a-curve-identified-with-the-e. -/
structure Scheme.JacobianModel where
  /-- The group scheme `J`. -/
  J : Over (Spec (.of k))
  /-- The group law of `J`. -/
  [grpObj : GrpObj J]
  /-- `J` is proper over `k`. -/
  [isProper : IsProper J.hom]
  /-- `J` is smooth over `k`. -/
  [smooth : Smooth J.hom]
  /-- `J` is integral. -/
  [isIntegral : IsIntegral J.left]
  /-- The identification of the `k`-points of `J` with `J(X)`. -/
  pointsEquiv : (𝟙_ (Over (Spec (.of k))) ⟶ J) ≃ Scheme.PicZero k X
  /-- The identification is a group isomorphism. -/
  map_mul : ∀ x y, pointsEquiv (x * y) = pointsEquiv x + pointsEquiv y
  /-- The base point `P₀ ∈ X(k)`. -/
  basePoint : 𝟙_ (Over (Spec (.of k))) ⟶ X.asOver (Spec (.of k))
  /-- The Abel–Jacobi map `aj : X → J` over `k`. -/
  abelJacobi : X.asOver (Spec (.of k)) ⟶ J
  /-- The identification sends `aj(P)` to `[P − P₀]`. -/
  pointsEquiv_abelJacobi : ∀ (P : 𝟙_ (Over (Spec (.of k))) ⟶ X.asOver (Spec (.of k)))
    (h : (Function.locallyFinsuppWithin.single (X := X) (P.left (default : Spec (.of k))) 1 -
      Function.locallyFinsuppWithin.single (X := X) (basePoint.left (default : Spec (.of k))) 1 :
        AlgebraicCycle X ℤ) ∈ Scheme.degreeZeroDivisors k X),
    pointsEquiv (P ≫ abelJacobi) = QuotientAddGroup.mk ⟨_, h⟩
  /-- The Albanese property: a `k`-morphism `g : X → A` to a proper smooth integral group scheme
  with `g(P₀) = 0` factors uniquely through `aj` by a homomorphism `f : J → A`. -/
  albanese : ∀ (A : Over (Spec (.of k))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [IsIntegral A.left] (g : X.asOver (Spec (.of k)) ⟶ A), basePoint ≫ g = 1 →
    ∃! f : J ⟶ A, IsMonHom f ∧ abelJacobi ≫ f = g

attribute [instance] Scheme.JacobianModel.grpObj

/-- The endomorphism `x ↦ φ(x)` of `J(X) ≅ J(k)` defined by a regular map `φ : J → J` over `k`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 115.
See more: Stacks Project, chapter trace.
Catalogue: nt-con-the-ring-of-correspondences-of-a-curve-identified-with-the-e. -/
def Scheme.JacobianModel.endToEnd (M : Scheme.JacobianModel k X) (φ : M.J ⟶ M.J) :
    Function.End (Scheme.PicZero k X) :=
  fun x ↦ M.pointsEquiv (M.pointsEquiv.symm x ≫ φ)

/-- Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 115. See more: Poonen, Lectures on rational points on curves (2006), Theorems 5.1.1 and 5.3.1; Ribet
and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003), 9.5.2.
Catalogue: nt-con-the-ring-of-correspondences-of-a-curve-identified-with-the-e. -/
def Scheme.JacobianModel.regularEndomorphisms (M : Scheme.JacobianModel k X) :
    Set (Function.End (Scheme.PicZero k X)) :=
  {ψ | ∃ φ : M.J ⟶ M.J, η[M.J] ≫ φ = η[M.J] ∧ ψ = M.endToEnd φ}

end AlgebraicGeometry
