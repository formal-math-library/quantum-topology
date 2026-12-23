import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.CategoryTheory.Galois.Topology
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Covering.Basic
import Canon.AlgebraicGeometry.EtaleCohomology.Stalk
import Canon.Topology.Covering.FiniteCovering

universe u

open CategoryTheory Opposite Topology

noncomputable section

namespace TopCat

variable (X : TopCat.{u})

/-- The category `Covers_X` of *covers* of a space `X`: the full subcategory of `Over X` on the
covering maps `p : Y → X`. A covering map need not be surjective, and its morphisms are the
continuous maps over `X`. The empty cover is a cover.
Original citation: Poonen, Rational Points on Varieties, §3.5.9.1.
See more: Lenstra, Galois theory for schemes, Introduction; 1.13; 3.7; May, A Concise Course in
Algebraic Topology; Achinger, Fundamental groups in algebraic geometry.
Catalogue: nt-con-category-of-covering-spaces. -/
abbrev Cover : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun Y : Over X => IsCoveringMap Y.hom

variable {X}

/-- The total space `Y` of a cover `p : Y → X`. -/
def Cover.total (Y : X.Cover) : TopCat.{u} :=
  Y.obj.left

/-- The projection `p : Y → X` of a cover of `X`. -/
def Cover.proj (Y : X.Cover) : Y.total ⟶ X :=
  Y.obj.hom

/-- The *fibre functor* `F_x : Covers_X ⥤ Sets` at `x ∈ X`. It sends a cover `p : Y → X` to
its fibre `p⁻¹(x)` and a morphism of covers `f : Y → Z` to the restriction `p⁻¹(x) → q⁻¹(x)`.
A standard treatment may give only the action on objects; the action on morphisms is
taken here to be the restriction to fibres. `F_x` is defined for every space `X`, a wider regime
than the usual path connected, locally path connected, locally simply connected `X`.
Original citation: Poonen, Rational Points on Varieties, §3.5.9.1.
See more: Lenstra, Galois theory for schemes, 3.7; Freed, Bordism: old and new, Example 13.24.
Catalogue: nt-con-fiber-functor. -/
def Cover.fiberFunctor (x : X) : X.Cover ⥤ Type u where
  obj Y := Y.obj.hom ⁻¹' {x}
  map {Y Z} f := ↾fun y => ⟨f.hom.left y.1, by
    have h := ConcreteCategory.congr_hom (Over.w f.hom) y.1
    rw [ConcreteCategory.comp_apply] at h
    rw [Set.mem_preimage, h]
    exact y.2⟩

/-- The restriction `F_x|_{FCovers_X}` of the fibre functor to the covers with finite fibres,
`Y ↦ p⁻¹(x)`, as a functor to finite sets: the fibres of an object of `FCovers_X` are finite by
definition. It sends a morphism of covers to its restriction `p⁻¹(x) → q⁻¹(x)`. Here
`FCovers_X` is `TopCat.FiniteCovering X`, a full subcategory of `Over X`.
Original citation: Poonen, Rational Points on Varieties, p. 77.
See more: Lenstra, Galois theory for schemes, 3.7, 3.10 with 3.5; Theorem 1.15.
Catalogue: nt-con-profinite-fundamental-group. -/
def FiniteCovering.fiberFunctor (x : X) : FiniteCovering X ⥤ FintypeCat.{u} where
  obj Y := have := Y.property.2 x; FintypeCat.of (Y.obj.hom ⁻¹' {x})
  map {Y Z} f := FintypeCat.homMk fun y => ⟨f.hom.left y.1, by
    have h := ConcreteCategory.congr_hom (Over.w f.hom) y.1
    rw [ConcreteCategory.comp_apply] at h
    rw [Set.mem_preimage, h]
    exact y.2⟩

variable (X) in
/-- The *profinite fundamental group* `π̂₁(X, x)`: the automorphism group `Aut(F_x)` of the fibre
functor `F_x` restricted to the covers with finite fibres. The product `σ * τ` is `τ` followed
by `σ`.
Original citation: Poonen, Rational Points on Varieties, p. 77.
See more: Lenstra, Galois theory for schemes, 3.7, 3.10 with 3.5; Theorem 1.15.
Catalogue: nt-con-profinite-fundamental-group. -/
def ProfiniteFundamentalGroup (x : X) : Type (u + 1) :=
  Aut (FiniteCovering.fiberFunctor x)

namespace ProfiniteFundamentalGroup

variable (x : X)

/-- The group law of `π̂₁(X, x) = Aut(F_x)`, Mathlib's on `Aut`: `σ * τ` is `τ` followed by `σ`,
so `π̂₁(X, x)` acts on the left on the fibres, `(σ * τ)(y) = σ(τ(y))`.
Original citation: Poonen, Rational Points on Varieties, p. 77.
See more: Lenstra, Galois theory for schemes, 3.7, 3.10 with 3.5; Theorem 1.15.
Catalogue: nt-con-profinite-fundamental-group. -/
instance : Group (ProfiniteFundamentalGroup X x) := inferInstanceAs (Group (Aut _))

/-- The profinite topology of `π̂₁(X, x)`, Mathlib's topology on `Aut` of a functor to
`FintypeCat`: the one induced from `∏_Y Aut(F_x(Y))`, each factor discrete, i.e. pointwise
convergence on the finite discrete fibres.
Original citation: Poonen, Rational Points on Varieties, p. 77.
See more: Lenstra, Galois theory for schemes, 3.7, 3.10 with 3.5; Theorem 1.15.
Catalogue: nt-con-profinite-fundamental-group. -/
instance : TopologicalSpace (ProfiniteFundamentalGroup X x) :=
  inferInstanceAs (TopologicalSpace (Aut (FiniteCovering.fiberFunctor x)))

/-- `π̂₁(X, x)` is a topological group (Mathlib, `Aut` of a functor to `FintypeCat`).
Original citation: Poonen, Rational Points on Varieties, p. 77.
See more: Lenstra, Galois theory for schemes, 3.7, 3.10 with 3.5; Theorem 1.15.
Catalogue: nt-con-profinite-fundamental-group. -/
instance : IsTopologicalGroup (ProfiniteFundamentalGroup X x) :=
  inferInstanceAs (IsTopologicalGroup (Aut (FiniteCovering.fiberFunctor x)))

/-- `π̂₁(X, x)` is compact: `Aut(F_x)` is closed in the compact product `∏_Y Aut(F_x(Y))`.
Original citation: Poonen, Rational Points on Varieties, p. 77.
See more: Lenstra, Galois theory for schemes, 3.7, 3.10 with 3.5; Theorem 1.15.
Catalogue: nt-con-profinite-fundamental-group. -/
instance : CompactSpace (ProfiniteFundamentalGroup X x) :=
  inferInstanceAs (CompactSpace (Aut (FiniteCovering.fiberFunctor x)))

/-- `π̂₁(X, x)` is Hausdorff.
Original citation: Poonen, Rational Points on Varieties, p. 77.
See more: Lenstra, Galois theory for schemes, 3.7, 3.10 with 3.5; Theorem 1.15.
Catalogue: nt-con-profinite-fundamental-group. -/
instance : T2Space (ProfiniteFundamentalGroup X x) :=
  inferInstanceAs (T2Space (Aut (FiniteCovering.fiberFunctor x)))

/-- `π̂₁(X, x)` is totally disconnected, so with compactness and `T2Space` it is profinite.
Original citation: Poonen, Rational Points on Varieties, p. 77.
See more: Lenstra, Galois theory for schemes, 3.7, 3.10 with 3.5; Theorem 1.15.
Catalogue: nt-con-profinite-fundamental-group. -/
instance : TotallyDisconnectedSpace (ProfiniteFundamentalGroup X x) :=
  inferInstanceAs (TotallyDisconnectedSpace (Aut (FiniteCovering.fiberFunctor x)))

end ProfiniteFundamentalGroup

end TopCat

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- The category `FEt_X` of *finite étale covers* of a scheme `X`: the full subcategory of
`Over X` on the finite étale morphisms `Y → X`. Its morphisms are the `X`-morphisms, which are
automatically finite étale.
Original citation: Poonen, Rational Points on Varieties, p. 77.
See more: Lenstra, Galois theory for schemes, 3.7, 3.10 with 3.5; Theorem 1.15.
Original citation: Milne, Lectures on Étale Cohomology, p. 26.
See more: Stacks Project, Fundamental Groups of Schemes, Section 5.
Catalogue: nt-def-category-of-finite-tale-coverings. -/
abbrev FiniteEtale : Type (u + 1) :=
  MorphismProperty.Over (@IsFinite ⊓ @Etale) ⊤ X

variable {X}

/-- The fibre functor `F_x̄ : FEt_X ⥤ Sets` at a geometric point `x̄ : Spec Ω → X`. It sends a
finite étale cover `Y → X` to its set `Hom_X(x̄, Y)` of `x̄`-valued points, the morphisms
`Spec Ω → Y` over `X`.
Original citation: Poonen, Rational Points on Varieties, Definition 3.5.43.
See more: Stacks Project, Tags 0BNB and 0BNC; Edixhoven, van der Geer, Moonen, Abelian Varieties;
Lenstra, Galois theory for schemes, 5.19.
Original citation: Milne, Lectures on Étale Cohomology, p. 26-27.
See more: Stacks Project, Tags 0BNB and 0BNC; Edixhoven, van der Geer, Moonen, Abelian Varieties;
Lenstra, Galois theory for schemes, 5.19.
Catalogue: nt-def-tale-fundamental-group.
Catalogue: nt-con-fibre-functor. -/
def FiniteEtale.fiberFunctor (x : X.GeometricPoint) : X.FiniteEtale ⥤ Type u :=
  MorphismProperty.Over.forget _ ⊤ X ⋙ coyoneda.obj (op (Over.mk x.hom))

variable (X) in
/-- The *étale fundamental group* `π₁(X, x̄)`: the automorphism group `Aut(F_x̄)` of the fibre
functor at the geometric point `x̄`, with the topology of pointwise convergence on the discrete
fibres. The product `σ * τ` is `τ` followed by `σ`.
Original citation: Poonen, Rational Points on Varieties, Definition 3.5.43.
See more: Stacks Project, Tags 0BNB and 0BNC; Edixhoven, van der Geer, Moonen, Abelian Varieties;
Lenstra, Galois theory for schemes, 5.19.
Original citation: Milne, Lectures on Étale Cohomology, p. 26-27.
See more: Stacks Project, Tags 0BNB and 0BNC; Edixhoven, van der Geer, Moonen, Abelian Varieties;
Lenstra, Galois theory for schemes, 5.19.
Catalogue: nt-def-tale-fundamental-group. -/
def EtaleFundamentalGroup (x : X.GeometricPoint) : Type (u + 1) :=
  Aut (FiniteEtale.fiberFunctor x)

namespace EtaleFundamentalGroup

variable (x : X.GeometricPoint)

/-- The group law of `π₁(X, x̄) = Aut(F_x̄)`, Mathlib's on `Aut`: `σ * τ` is `τ` followed by `σ`,
so `π₁(X, x̄)` acts on the left on the fibres, `(σ * τ)(y) = σ(τ(y))`.
Original citation: Poonen, Rational Points on Varieties, Definition 3.5.43.
See more: Stacks Project, Tags 0BNB and 0BNC; Edixhoven, van der Geer, Moonen, Abelian Varieties;
Lenstra, Galois theory for schemes, 5.19.
Original citation: Milne, Lectures on Étale Cohomology, p. 26-27.
See more: Stacks Project, Tag 0BNC; Edixhoven, van der Geer, Moonen, Abelian Varieties, (10.26);
Kindler, Rülling, Introductory course on ℓ-adic sheaves and their ramification theory on curves,
arXiv:1409.6899.
Catalogue: nt-def-tale-fundamental-group. -/
instance : Group (EtaleFundamentalGroup X x) := inferInstanceAs (Group (Aut _))

/-- The topology of `π₁(X, x̄)`, the coarsest one making every evaluation `σ ↦ σ(y)` at a point
`y ∈ F_x̄(Y)` continuous into the discrete space `F_x̄(Y)`.
Original citation: Poonen, Rational Points on Varieties, Definition 3.5.43.
See more: Stacks Project, Tags 0BNB and 0BNC; Edixhoven, van der Geer, Moonen, Abelian Varieties;
Lenstra, Galois theory for schemes, 5.19.
Original citation: Milne, Lectures on Étale Cohomology, p. 26-27.
See more: Stacks Project, Tags 0BNB and 0BNC; Edixhoven, van der Geer, Moonen, Abelian Varieties;
Lenstra, Galois theory for schemes, 5.19.
Catalogue: nt-def-tale-fundamental-group. -/
instance : TopologicalSpace (EtaleFundamentalGroup X x) :=
  ⨅ (Y : X.FiniteEtale) (y : (FiniteEtale.fiberFunctor x).obj Y),
    TopologicalSpace.induced (fun σ : Aut (FiniteEtale.fiberFunctor x) => σ.hom.app Y y) ⊥

end EtaleFundamentalGroup

variable (X) in
/-- A scheme `X` is *algebraically simply connected* if it is connected (in particular nonempty)
and has no nontrivial connected finite étale cover, i.e. every finite étale `Y → X` with `Y`
connected is an isomorphism.
Original citation: Poonen, Rational Points on Varieties, Definition 3.5.45.
See more: Vakil, Wickelgren, Universal covering spaces and fundamental groups in algebraic geometry as
schemes, arXiv:0902.3464, §3, Definition 5; Lenstra, Galois theory for schemes, 1.12.
Catalogue: nt-def-algebraically-simply-connected. -/
structure IsAlgebraicallySimplyConnected : Prop where
  /-- `X` is connected, in particular nonempty. -/
  connectedSpace : ConnectedSpace X
  /-- Every connected finite étale cover of `X` is an isomorphism. -/
  isIso_of_connectedSpace (Y : X.FiniteEtale) : ConnectedSpace Y.left → IsIso Y.hom

end AlgebraicGeometry.Scheme

end
