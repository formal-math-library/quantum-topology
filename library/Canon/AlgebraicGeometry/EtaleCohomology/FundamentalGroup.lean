import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Finite
import Canon.AlgebraicGeometry.FundamentalGroup.Etale

universe w v u₁ u

open CategoryTheory Opposite Limits

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v} C]

/-- A *pro-representation* of a set-valued functor `F : C ⥤ Type v` by a projective system
`X̃ = (X_i)_{i ∈ I}` over a directed set `I`: an isomorphism `F(Y) ≅ colim_{i ∈ I} Hom(X_i, Y)`,
natural in `Y`. It is recorded as a cocone `ι : Hom(X_i, -) ⟶ F` that is a colimit at every `Y`.
Original citation: Milne, Lectures on Étale Cohomology, p. 26.
See more: Kindler, Rülling, Introductory course on ℓ-adic sheaves and their ramification theory on
curves, arXiv:1409.6899, §6.1, text between Examples 6.5 and 6.6.
Catalogue: nt-con-tale-fundamental-group-pro-system. -/
structure ProRepresentation (F : C ⥤ Type v) where
  /-- The index set `I`. -/
  I : Type w
  /-- The reflexive transitive relation `≤` on `I`. -/
  [preorder : Preorder I]
  /-- Any two indices have an upper bound: `I` is a directed set. -/
  [isDirectedOrder : IsDirectedOrder I]
  /-- The projective system `i ↦ X_i`, with a transition `X_j ⟶ X_i` for `i ≤ j`. -/
  system : Iᵒᵖ ⥤ C
  /-- The maps `Hom(X_i, Y) → F(Y)`, compatible with the transitions and natural in `Y`. -/
  ι : system.rightOp ⋙ coyoneda ⟶ (Functor.const I).obj F
  /-- For every `Y`, `F(Y)` is the colimit of the `Hom(X_i, Y)` along `ι`. -/
  isColimit (Y : C) : IsColimit (((evaluation C (Type v)).obj Y).mapCocone ⟨F, ι⟩)

attribute [instance] ProRepresentation.preorder ProRepresentation.isDirectedOrder

end CategoryTheory.Functor

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- The *universal covering system* `X̃ = (X_i)_{i ∈ I}` of a scheme `X` at a geometric point
`x̄`: a projective system of finite étale covers of `X` over a directed set that pro-represents
the fibre functor, `Hom_X(x̄, Y) ≅ colim_i Hom_X(X_i, Y)` naturally in `Y ∈ FEt_X`.
Original citation: Milne, Lectures on Étale Cohomology, p. 26.
See more: Kindler, Rülling, Introductory course on ℓ-adic sheaves and their ramification theory on
curves, arXiv:1409.6899, §6.1, text between Examples 6.5 and 6.6.
Catalogue: nt-con-tale-fundamental-group-pro-system. -/
abbrev UniversalCoveringSystem (x : X.GeometricPoint) : Type _ :=
  (FiniteEtale.fiberFunctor x).ProRepresentation.{w}

/-- The left action of `π₁(X, x̄)` on the fibres `F(Y) = Hom_X(x̄, Y)`, `σ • y = σ_Y(y)`, as a
functor `FEt_X ⥤ π₁(X, x̄)-Sets`: morphisms of covers are equivariant. With `F(Y)` discrete the
action is continuous, i.e. it factors through a finite quotient.
Original citation: Milne, Lectures on Étale Cohomology, p. 27.
See more: Stacks Project, Tags 03VD and 03VF; Fundamental Groups, Definition 6.1 and Theorem 6.2;
Edixhoven, van der Geer and Moonen, Abelian Varieties, Theorem 10.28.
Catalogue: nt-con-continuous-action-of-the-tale-fundamental-group-on-the-fibre. -/
noncomputable def EtaleFundamentalGroup.fiberAction (x : X.GeometricPoint) :
    X.FiniteEtale ⥤ Action (Type u) (EtaleFundamentalGroup X x) where
  obj Y :=
    { V := (FiniteEtale.fiberFunctor x).obj Y
      ρ := { toFun σ := σ.hom.app Y, map_one' := rfl, map_mul' _ _ := rfl } }
  map f :=
    { hom := (FiniteEtale.fiberFunctor x).map f
      comm σ := (σ.hom.naturality f).symm }

end AlgebraicGeometry.Scheme

namespace FiniteGaloisIntermediateField

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

/-- A finite Galois extension `L/k` is an étale `k`-algebra: it is formally étale because it is
separable, and finitely presented because it is finite. Used by `galoisSystem`, whose terms
`FiniteEtale.of k L` need this instance; Mathlib has no `Algebra.Etale` instance for finite
separable extensions.
Original citation: Milne, Lectures on Étale Cohomology, p. 28.
See more: Stacks Project, Tag 00U0.
Catalogue: nt-con-the-category-et-k-of-tale-k-algebras-and-its-fibre-functor. -/
instance algebraEtale (L : FiniteGaloisIntermediateField k Ω) : Algebra.Etale k L where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable k L
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance

end FiniteGaloisIntermediateField

namespace CommAlgCat.FiniteEtale

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω]

/-- The system `k̃ = (k_i)_{i ∈ I}` of all finite Galois extensions of `k` inside `Ω`. It is
indexed by the directed set of such subfields under inclusion, with the inclusions
`k_i ↪ k_j` as transitions. Each `k_i` is an étale `k`-algebra with its point `k_i ↪ Ω` in
`F(k_i) = Hom_k(k_i, Ω)`. In `Et/k` this is an ind-system; it is a projective system of covers
of `Spec k`.
Original citation: Milne, Lectures on Étale Cohomology, p. 28.
See more: Kindler, Rülling, Introductory course on ℓ-adic sheaves and their ramification theory on
curves, arXiv:1409.6899, Example 6.6(a).
Catalogue: nt-con-the-category-et-k-of-tale-k-algebras-and-its-fibre-functor. -/
noncomputable def galoisSystem : FiniteGaloisIntermediateField k Ω ⥤
    CostructuredArrow (ObjectProperty.ι (finiteEtale.{u} k)) (CommAlgCat.of k Ω) where
  obj L := CostructuredArrow.mk (Y := FiniteEtale.of k L)
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k L Ω))
  map h := CostructuredArrow.homMk (FiniteEtale.ofHom (IntermediateField.inclusion (leOfHom h)))
    rfl

end CommAlgCat.FiniteEtale
