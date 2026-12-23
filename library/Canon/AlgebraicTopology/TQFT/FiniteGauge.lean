import Canon.Topology.FiberBundle.Principal
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Real.ENatENNReal
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Gauge theories with a finite group

Principal bundles with a discrete group over a space, with their groupoid, give the state spaces,
the numbers and the maps of the gauge theory of this group. The file also defines the state spaces
and numbers of the theory whose fields are the maps to a space with finite homotopy groups, and the
local systems on a double loop space with their convolution.
-/

open CategoryTheory MulOpposite Topology.Homotopy
open scoped ENNReal Topology

universe u v w

noncomputable section

/-- The type of objects of the groupoid of the isomorphisms of a category: Mathlib's `Core`, with
the category as an argument, so that the type records which morphisms it carries. -/
abbrev CategoryTheory.GroupoidOfIsos (C : Type*) [Category C] : Type _ := Core C

namespace PrincipalBundle

variable {F : Type v} [Group F] [TopologicalSpace F] {X : Type u} [TopologicalSpace X]

/-- A morphism of principal `F`-bundles over the space `X`, from `P` to `Q`: a continuous map
`toFun` of the total spaces that commutes with the right action of the group,
`toFun (p · g) = toFun p · g`, and lies over the identity of `X`. The right action of `g` is
the action of `op g`. Among the maps of bundles, the equivariant maps of total spaces, which
induce a map between the bases, the morphisms are those between two bundles over one base
that induce the identity of the base. For a discrete group over a manifold a morphism is
smooth, for the charts that the total spaces take from the base. -/
@[ext]
structure Hom (P Q : PrincipalBundle.{u} F X) where
  /-- The underlying continuous map of total spaces. -/
  toFun : C(P.E, Q.E)
  proj_comp : ∀ p, Q.proj (toFun p) = P.proj p
  map_smul : ∀ (g : Fᵐᵒᵖ) (p : P.E), toFun (g • p) = g • toFun p

instance category : Category.{u} (PrincipalBundle.{u} F X) where
  Hom := Hom
  id P := Hom.mk (ContinuousMap.id P.E) (fun _ => rfl) (fun _ _ => rfl)
  comp f g := Hom.mk ((Hom.toFun g).comp (Hom.toFun f))
    (fun p => (Hom.proj_comp g _).trans (Hom.proj_comp f p))
    (fun a p => (congrArg (Hom.toFun g) (Hom.map_smul f a p)).trans (Hom.map_smul g a _))

/-- The restriction of principal `F`-bundles over `X`, and of their morphisms, to the subset `S` of
`X`. -/
def restrictFunctor (S : Set X) : PrincipalBundle.{u} F X ⥤ PrincipalBundle.{u} F S where
  obj P :=
    letI : MulAction Fᵐᵒᵖ (P.proj ⁻¹' S) :=
      { smul g p := ⟨g • p.1, by rw [Set.mem_preimage, P.proj_smul]; exact p.2⟩
        one_smul p := Subtype.ext (one_smul _ p.1)
        mul_smul g h p := Subtype.ext (mul_smul g h p.1) }
    { E := P.proj ⁻¹' S
      continuousSMul :=
        ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
      proj := S.restrictPreimage P.proj
      proj_smul := fun g p => Subtype.ext (P.proj_smul g p.1)
      exists_trivialization := fun b => by
        obtain ⟨e, hb, he⟩ := P.exists_trivialization b
        exact ⟨e.restrictPreimage ⟨b, b.2, hb⟩, hb, fun p hp g => he p.1 hp g⟩ }
  map {P Q} f :=
    have h (p : P.proj ⁻¹' S) : Hom.toFun f p.1 ∈ Q.proj ⁻¹' S := by
      rw [Set.mem_preimage, Hom.proj_comp f]; exact p.2
    Hom.mk ⟨fun p => ⟨_, h p⟩, ((Hom.toFun f).continuous.comp continuous_subtype_val).subtype_mk h⟩
      (fun p => Subtype.ext (Hom.proj_comp f p.1)) (fun g p => Subtype.ext (Hom.map_smul f g p.1))
  map_id _ := rfl
  map_comp _ _ := rfl

variable (F X) in
/-- The groupoid of principal `F`-bundles over the space `X`: its objects are the principal
`F`-bundles with base `X`, and a morphism between two of them is an isomorphism of bundles over
`X`, an equivariant continuous map of the total spaces that lies over the identity of `X` and
has an inverse of the same kind. It is the groupoid of isomorphisms of the category of
principal `F`-bundles over `X`.

See more: standard textbooks
Convention: the groupoid is Mathlib's `Core` of the category of principal `F`-bundles over `X`, whose morphisms are the `F`-equivariant continuous maps of total spaces over the identity of `X`; so a morphism is an isomorphism of bundles. `F` is any discrete group; finiteness is not asked. -/
abbrev Bun [DiscreteTopology F] : Type _ := GroupoidOfIsos (PrincipalBundle.{u} F X)

end PrincipalBundle

namespace CategoryTheory.Groupoid

variable (G : Type w) [Groupoid.{v} G]

/-- The cardinality of a groupoid: the sum, over its isomorphism classes, of the inverse of the
number of automorphisms, as a number in `[0, ∞]`. -/
def card : ℝ≥0∞ :=
  ∑' c : Quotient (isIsomorphicSetoid G), ((ENat.card (c.out ⟶ c.out) : ℕ∞) : ℝ≥0∞)⁻¹

variable {G}

/-- The function on the isomorphism classes of `G'` that a function `f` on those of `G` gives along
two functors `r` and `r'` from a groupoid `H`: its value at `y` is the sum, over the isomorphism
classes of pairs of an object `h` of `H` and a morphism from `r' h` to `y`, of the value of `f` at
the class of `r h`, divided by the number of automorphisms of the pair. -/
def pushPull {H G' : Type w} [Groupoid.{v} H] [Groupoid.{v} G'] (r : H ⥤ G) (r' : H ⥤ G')
    (f : Quotient (isIsomorphicSetoid G) → ℂ) (y : Quotient (isIsomorphicSetoid G')) : ℂ :=
  ∑' c : Quotient (isIsomorphicSetoid (CostructuredArrow r' y.out)),
    (Nat.card (c.out ⟶ c.out) : ℂ)⁻¹ * f (Quotient.mk _ (r.obj c.out.left))

end CategoryTheory.Groupoid

namespace DijkgraafWitten

open PrincipalBundle

variable (F : Type v) [Group F] [TopologicalSpace F] [DiscreteTopology F]

/-- The state space of `N` in the gauge theory of `F`: the complex functions on the isomorphism
classes of principal `F`-bundles over `N`. -/
abbrev stateSpace (N : Type u) [TopologicalSpace N] : Type _ :=
  Quotient (isIsomorphicSetoid (Bun F N)) → ℂ

/-- The value `Z_F(M)` of the gauge theory of a discrete group `F` on a space `M`: the sum, over
the isomorphism classes `[P]` of principal `F`-bundles over `M`, of `1 / #Aut P`, where `Aut P`
is the group of the automorphisms of `P`, as a number in `[0, ∞]`.

See more: freed-quinn-finite-gauge-group p.2
Convention: every space `M` and every discrete group `F` are allowed, beyond the closed manifolds and finite groups of the source; the sum is taken in `ℝ≥0∞`, the extended non-negative reals, where a bundle with infinitely many automorphisms counts `0`. -/
def partitionFunction (M : Type u) [TopologicalSpace M] : ℝ≥0∞ := Groupoid.card (Bun F M)

/-- The map `Z_F(M) : Z_F(S₀) → Z_F(S₁)` that the gauge theory of a discrete group `F` gives
to a space `M` with an incoming part `S₀` and an outgoing part `S₁`, two subsets of `M`, on the
complex functions on the isomorphism classes of principal `F`-bundles over `S₀` and `S₁`. The
value of `Z_F(M) f` at the class of a bundle `P₁` over `S₁` is the sum, over the classes of the
pairs `(Q, φ)` of a bundle `Q` over `M` and an isomorphism `φ` from the restriction of `Q` to
`S₁` to `P₁`, of `f [Q|S₀] / #Aut (Q, φ)`. Two pairs are in one class when an isomorphism of the
bundles over `M` carries one identification to the other, and the automorphisms of `(Q, φ)` are
the automorphisms of `Q` that are the identity over `S₁`.

See more: freed-quinn-finite-gauge-group p.2
Convention: `S₀` and `S₁` are any subsets of any space `M`, beyond the boundary parts of a compact bordism; the sum is taken in `ℂ`, is `0` when it does not converge, and a pair with infinitely many automorphisms counts `0`; the map is given as a function, and its linearity is not part of the data. -/
def bordismMap {M : Type u} [TopologicalSpace M] (S₀ S₁ : Set M) :
    stateSpace F S₀ → stateSpace F S₁ :=
  Groupoid.pushPull (restrictFunctor S₀).core (restrictFunctor S₁).core

end DijkgraafWitten

/-- The space `X` has finitely many path components and finite homotopy groups, and those of degree
above `D` vanish. -/
def IsFiniteHomotopyType (X : Type u) [TopologicalSpace X] (D : ℕ) : Prop :=
  Finite (ZerothHomotopy X) ∧
    ∀ (n : ℕ) (x : X), Finite (π_ (n + 1) X x) ∧ (D ≤ n → Subsingleton (π_ (n + 1) X x))

namespace HomotopyGaugeTheory

/-- The state space of `N` in the theory of maps to `X`: the locally constant complex functions on
the space of continuous maps from `N` to `X`. -/
abbrev stateSpace (N X : Type u) [TopologicalSpace N] [TopologicalSpace X] : Type u :=
  LocallyConstant C(N, X) ℂ

/-- The value at `M` of the theory of maps to `X`: the sum, over the path components of the space of
continuous maps from `M` to `X`, of the product of the orders of its homotopy groups of even degree,
divided by those of odd degree, in the degrees from `1` to `D`. -/
def partitionFunction (D : ℕ) (M X : Type u) [TopologicalSpace M] [TopologicalSpace X] : ℝ≥0∞ :=
  ∑' c : ZerothHomotopy C(M, X), ∏ i ∈ Finset.Icc 1 D,
    if Even i then ((ENat.card (π_ i C(M, X) (Quotient.out c)) : ℕ∞) : ℝ≥0∞)
    else ((ENat.card (π_ i C(M, X) (Quotient.out c)) : ℕ∞) : ℝ≥0∞)⁻¹

end HomotopyGaugeTheory

/-- The local systems of finite-dimensional complex vector spaces on `Y` that vanish outside
finitely many path components. -/
def isFinSuppLocalSystem {Y : Type u} [TopologicalSpace Y] :
    ObjectProperty (FundamentalGroupoid Y ⥤ ModuleCat.{0} ℂ) := fun U =>
  (∀ γ, Module.Finite ℂ (U.obj γ)) ∧ ∃ s : Set (ZerothHomotopy Y), s.Finite ∧
    ∀ γ : FundamentalGroupoid Y, ZerothHomotopy.mk γ.as ∉ s → Subsingleton (U.obj γ)

/-- The category of the local systems of finite-dimensional complex vector spaces on the double loop
space of `X` at `x` that vanish outside finitely many path components. -/
abbrev DoubleLoopLocalSystem (X : Type u) [TopologicalSpace X] (x : X) : Type _ :=
  (isFinSuppLocalSystem (Y := Ω^ (Fin 2) X x)).FullSubcategory

namespace DoubleLoopLocalSystem

variable (X : Type u) [TopologicalSpace X] (x : X)

/-- The continuous map that concatenates two double loops in the first coordinate. -/
def loopMul : C(Ω^ (Fin 2) X x × Ω^ (Fin 2) X x, Ω^ (Fin 2) X x) where
  toFun p := GenLoop.transAt 0 p.1 p.2
  continuous_toFun := ((GenLoop.continuous_fromLoop 0).comp (Path.continuous_trans.comp
    ((GenLoop.continuous_toLoop 0).prodMap (GenLoop.continuous_toLoop 0)))).congr
    fun _ => GenLoop.fromLoop_trans_toLoop

/-- The functor of fundamental groupoids given by the concatenation of double loops. -/
def loopMulFunctor :
    FundamentalGroupoid (Ω^ (Fin 2) X x) × FundamentalGroupoid (Ω^ (Fin 2) X x) ⥤
      FundamentalGroupoid (Ω^ (Fin 2) X x) :=
  FundamentalGroupoidFunctor.prodToProdTop (TopCat.of (Ω^ (Fin 2) X x))
    (TopCat.of (Ω^ (Fin 2) X x)) ⋙ FundamentalGroupoid.map (loopMul X x)

end DoubleLoopLocalSystem

namespace DoubleLoopLocalSystem

open MonoidalCategory

variable (X : Type) [TopologicalSpace X] (x : X)

/-- The convolution of local systems on the double loop space: their tensor product over the pairs
of double loops, carried along the concatenation by the left Kan extension. -/
def convolution : (FundamentalGroupoid (Ω^ (Fin 2) X x) ⥤ ModuleCat.{0} ℂ) ×
    (FundamentalGroupoid (Ω^ (Fin 2) X x) ⥤ ModuleCat.{0} ℂ) ⥤
      (FundamentalGroupoid (Ω^ (Fin 2) X x) ⥤ ModuleCat.{0} ℂ) :=
  prodFunctor ⋙ (Functor.whiskeringRight _ _ _).obj (tensor (ModuleCat.{0} ℂ)) ⋙
    (loopMulFunctor X x).lan

variable {X x} in
/-- The convolution of two local systems that vanish outside finitely many path components. -/
def tensorObj (U V : DoubleLoopLocalSystem X x) :
    FundamentalGroupoid (Ω^ (Fin 2) X x) ⥤ ModuleCat.{0} ℂ :=
  (convolution X x).obj (U.obj, V.obj)

end DoubleLoopLocalSystem
