import Canon.DGGPR.CobordismFunctor
import Canon.DGGPR.StateSpace.BichromeGraph
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The non-semisimple TQFT and its state spaces

The morphisms of the category of admissible cobordisms are cobordisms with bichrome graphs. The
state space of a decorated surface is the free vector space on the admissible cobordisms from the
empty surface to it, modulo the right radical of the pairing with those from it to the empty
surface, whose values are those of the renormalised invariant of the closed composites.

## Main definitions

* `DGGPR.BichromeCobordism`: cobordisms with bichrome graphs.
* `DGGPR.BichromeCobordism.IsAdmissible`: the admissibility condition.
* `DGGPR.BichromeCobordism.IsMappingCylinder`: mapping cylinders, such as the identities.
* `DGGPR.IsClosedValue`: the renormalised invariant of closed cobordisms.
* `DGGPR.StateSpace`: the space `V_C(S)`.
* `DGGPR.IsStateSpaceTQFT`: the functor `V_C`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

universe w v u

noncomputable section

namespace DGGPR

variable {C : Type u} [Category.{v} C]

/-- A marked point with its colour as a blue colour. -/
def MarkedPoint.blue {S : ClosedOrientedManifold 2} (p : MarkedPoint C S) :
    MarkedPoint (BichromeColour C) S where
  pt := p.pt
  positive := p.positive
  vec := p.vec
  vec_ne_zero := p.vec_ne_zero
  colour := BichromeColour.blue p.colour

/-- A decorated surface with blue marked points. -/
abbrev DecoratedSurface.blue (S : DecoratedSurface C) : DecoratedSurface (BichromeColour C) where
  toExtendedSurface := S.toExtendedSurface
  marks := MarkedPoint.blue '' S.marks
  finite_marks := S.finite_marks.image _
  injOn_pt := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    exact congrArg _ (S.injOn_pt hp hq h)

variable [MonoidalCategory C] [RigidCategory C] {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)

/-- A cobordism `(M, T, n)` with a bichrome graph `T` from the blue marked points of `S` to those
of `S'`. The coend is that of `X ⊗ ᘁX`; its structure morphisms are read on `Xᘁ ⊗ X`, and the end
is its dual, as in `DGGPR.IsBichrome`.

See more: rggpr-3-dimensional-tqfts p.26
See more: rggpr-3-dimensional-tqfts p.27
See more: rggpr-3-dimensional-tqfts p.18
Convention: a representative of a morphism; the cobordisms, their composition and their diffeomorphisms are those of `DGGPR.DecoratedCobordism` for the colours of bichrome graphs. The definition makes sense for any family `i`; in the source it is that of the coend. -/
structure BichromeCobordism (S S' : DecoratedSurface C) where
  /-- The cobordism with its graph. -/
  toDecorated : DecoratedCobordism S.blue S'.blue
  /-- The graph is bichrome. -/
  isBichrome : IsBichrome i toDecorated.graph.diagram

variable {i} {S S' : DecoratedSurface C}

/-- The cobordism `M` is **admissible**: every component disjoint from the incoming boundary
contains a blue edge of a projective colour.

See more: rggpr-3-dimensional-tqfts p.28 -/
def BichromeCobordism.IsAdmissible (M : BichromeCobordism i S S') : Prop :=
  ∀ x : M.toDecorated.toBordismB.carrier,
    Disjoint (connectedComponent x) (range M.toDecorated.toBordismB.inEnd) →
      ∃ z ∈ M.toDecorated.graph.figure.1, z.1 ∈ connectedComponent x ∧
        ∃ V : C, Projective V ∧ z.2.2.2 = BichromeColour.blue V

/-- The bichrome cobordism `M` is **blue**: its graph features no red edge.

See more: rggpr-3-dimensional-tqfts p.19 -/
def BichromeCobordism.IsBlue (M : BichromeCobordism i S S') : Prop :=
  ∀ r, M.toDecorated.graph.diagram.colouring.ribbon r ≠ BichromeColour.red C

/-- The bichrome cobordism `M` is the **mapping cylinder** of the diffeomorphism `f`: the cylinder
over `S'`, whose incoming end is read through `f`, with vertical blue edges over the marked points
and the weight `0`. For `f` the identity it is the identity of `S`.

See more: rggpr-3-dimensional-tqfts p.27
Convention: for any diffeomorphism, in the source the identity; a relation on representatives, that of `DGGPR.DecoratedCobordism.IsMappingCylinder`; the Lagrangian subspaces are not compared. -/
def BichromeCobordism.IsMappingCylinder (M : BichromeCobordism i S S')
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier) : Prop :=
  M.toDecorated.IsMappingCylinder (S := S.blue) (S' := S'.blue) f

variable (i) in
/-- The morphisms from `S` to `S'` of the category of admissible cobordisms: the admissible
cobordisms with bichrome graphs up to diffeomorphism. -/
abbrev AdmissibleClass (S S' : DecoratedSurface C) : Type _ :=
  Quot fun M N : {M : BichromeCobordism i S S' // M.IsAdmissible} =>
    M.1.toDecorated.IsDiffeomorphic N.1.toDecorated

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [BraidedCategory C]
  (θ : 𝟭 C ≅ 𝟭 C) (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
  (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (D δ : k)

/-- The values of the **renormalised invariant** `L'` of closed admissible cobordisms:
`δ^n L'(M, T)` for a connected `(M, T, n)`, the product of the values of the parts for a disjoint
union, and `δ^n` for the empty cobordism of weight `n`.

See more: rggpr-3-dimensional-tqfts p.28
Convention: a relation on representatives; closed cobordisms are composed by disjoint union; the product over no components is one, and weights count as with `(∅, n)`. Only a component asks for the nonzero `D` and `δ = D / Δ₋`; the value of the empty cobordism is written for any `δ`, with `0⁻¹ = 0`. -/
inductive IsClosedValue :
    BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty →
      k → Prop
  | empty X (h : IsEmpty X.toDecorated.toBordismB.carrier) :
      IsClosedValue X (δ ^ X.toDecorated.weight)
  | connected X (h : ConnectedSpace X.toDecorated.toBordismB.carrier)
      (T : InManifold (BichromeColour C) X.toDecorated.toBordismB.orientation)
      (hT : X.toDecorated.HasClosedGraph T) (V : C) (z : k)
      (hz : IsRenormalizedValueAt k θ hF Λ t D δ T V z) :
      IsClosedValue X (δ ^ X.toDecorated.weight * z)
  | union M N X (y z : k) (hM : IsClosedValue M y) (hN : IsClosedValue N z)
      (h : M.toDecorated.IsGluing N.toDecorated X.toDecorated) : IsClosedValue X (y * z)

/-- The function `l` is the form `⟨M', -⟩` on the admissible cobordisms from the empty surface to
`S`: its value `⟨M', M⟩` is the renormalised invariant `L'(M' ∘ M)` of the closed composite, and `0`
where the composite has none. -/
def IsPairing (M' : BichromeCobordism i S DecoratedSurface.empty)
    (l : AdmissibleClass i DecoratedSurface.empty S → k) : Prop :=
  ∀ (M : {M : BichromeCobordism i DecoratedSurface.empty S // M.IsAdmissible})
    (X : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty),
    M.1.toDecorated.IsGluing M'.toDecorated X.toDecorated →
      IsClosedValue k θ hF Λ t D δ X (l (Quot.mk _ M)) ∨
        (∀ z, ¬ IsClosedValue k θ hF Λ t D δ X z) ∧ l (Quot.mk _ M) = 0

/-- The **state space** `V_C(S)` of the decorated surface `S`: the free vector space on the
admissible morphisms from the empty surface to `S` modulo the right radical of the pairing
`⟨M', M⟩ = L'(M' ∘ M)` with the admissible morphisms from `S` to the empty surface.

See more: rggpr-3-dimensional-tqfts p.28
Convention: for the modular categories of the source `L'` has exactly one value on each closed admissible morphism; elsewhere the pairing is `0` where `L'` has no value, and takes any of them where it has several. -/
abbrev StateSpace (S : DecoratedSurface C) : Type _ :=
  (AdmissibleClass i DecoratedSurface.empty S →₀ k) ⧸
    ⨅ l : {l : AdmissibleClass i DecoratedSurface.empty S → k //
      ∃ M' : BichromeCobordism i S DecoratedSurface.empty,
        M'.IsAdmissible ∧ IsPairing k θ hF Λ t D δ M' l},
    LinearMap.ker (Finsupp.linearCombination k l.1)

/-- The data `V`, `map` are the **functor `V_C`** on admissible cobordisms: `V S` is the state space
of `S`, and `map M` sends the class of `N` to that of `M ∘ N`.

See more: rggpr-3-dimensional-tqfts p.28
Convention: up to isomorphisms `e S` with the explicit quotients; `map` is given on representatives. -/
def IsStateSpaceTQFT (V : DecoratedSurface C → Type w) [∀ S, AddCommGroup (V S)]
    [∀ S, Module k (V S)]
    (map : ∀ {S T : DecoratedSurface C} (M : BichromeCobordism i S T),
      M.IsAdmissible → (V S →ₗ[k] V T)) : Prop :=
  ∃ e : ∀ S, StateSpace k θ hF Λ t D δ S ≃ₗ[k] V S,
    ∀ (S T : DecoratedSurface C) (M : BichromeCobordism i S T) (hM : M.IsAdmissible)
      (N : {M : BichromeCobordism i DecoratedSurface.empty S // M.IsAdmissible})
      (X : {M : BichromeCobordism i DecoratedSurface.empty T // M.IsAdmissible}),
      N.1.toDecorated.IsGluing M.toDecorated X.1.toDecorated →
        map M hM (e S (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ N) 1))) =
          e T (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ X) 1))

end DGGPR

end
