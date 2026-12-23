/-
Size conditions on objects of a quasi-category, shapes of spaces, and Weiss covers.
-/
import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.Comma
import Canon.AlgebraicTopology.Quasicategory.Operad.LittleCubes
import Canon.CategoryTheory.Enriched.Singular
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Truncated and connective objects, and the shape of a space

This file bounds the homotopy of simplicial sets, and of objects in a quasi-category, from above
(truncation) and from below (connectivity). It then sets up the functors on simplicial sets that
describe the shape of a topological space.

## Main definitions

* `SSet.IsTruncatedKan m A`: all homotopy of `|A|` sits in degrees at most `m`. The version for
  objects, `SSet.IsTruncatedObject m C c`, asks this of every mapping space with target `c`.
* `IsConnective d s`: all homotopy based at `s` sits in degrees at least `d`. In a quasi-category
  with a final vertex, `SSet.IsConnectiveObject` and `SSet.IsConnectivePointedObject` test
  connectivity by mapping into truncated objects.
* `SSet.pointedObjects C b`: arrows of `C` starting at the vertex `b`, that is, pointed objects.
* `CategoryTheory.IsOfConstantShape P e`: a Kan complex corepresents `B ↦ Map(e, P B)`, as a
  functor on Kan complexes.
* `TopCat.shapeProObject S`: the assignment `A ↦ Map(S, |A|)`; the counit `|Sing S| → S` induces
  the comparison `TopCat.shapeComparison`.
* `TopologicalSpace.IsWeissCover`: families of open sets in which any finitely many points share
  a member.
-/

universe u v w

open CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory
open Simplicial Topology

/-- All homotopy of the space `S` based at `s` in degrees strictly below `d` is trivial. -/
def IsConnective
    (d : ℕ) {S : Type u} [TopologicalSpace S] (s : S) : Prop :=
  ∀ i : ℕ, i < d → Subsingleton (π_ i S s)

namespace SSet

section Truncation

/-- A vertex of `A` determines a point of `|A|`: apply the adjunction unit `A → Sing |A|`, and
identify the vertices of `Sing |A|` with the points of `|A|`. -/
noncomputable def vertexPoint {A : SSet.{u}} (a : A _⦋0⦌) : |A| :=
  TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app A).app _ a)

/-- The simplicial set `A` is `m`-truncated if `|A|`, based at any vertex of `A`, has trivial
homotopy in every degree greater than `m`. When `m ≤ -2` the condition should say that `A` is
contractible, so the existence of a vertex is then required as well. -/
def IsTruncatedKan (m : ℤ) (A : SSet.{u}) : Prop :=
  (m ≤ -2 → Nonempty (A _⦋0⦌)) ∧
    ∀ (a : A _⦋0⦌) (i : ℕ), m < i → Subsingleton (π_ i |A| (vertexPoint a))

/-- The vertex `c` of a quasi-category `C` is `m`-truncated if all mapping spaces with target `c`
are `m`-truncated simplicial sets. -/
def IsTruncatedObject (m : ℤ) (C : SSet.{u}) (c : C _⦋0⦌) : Prop :=
  ∀ b : C _⦋0⦌, (homSpace C b c).IsTruncatedKan m

end Truncation

section Connectivity

/-- The object of the homotopy category of `C` given by a vertex. -/
abbrev toHo {C : SSet.{u}} (c : C _⦋0⦌) : hoFunctor.obj C :=
  (hoFunctor.obj.equiv C).symm c

/-- Connectivity of a vertex `c`, given a vertex `b` that is final in the homotopy category:
for each `(d - 1)`-truncated `y`, every homotopy class of maps `c → y` factors through `c → b`
by exactly one class of maps `b → y`. -/
def IsConnectiveObject {C : SSet.{u}} (d : ℕ) {b : C _⦋0⦌}
    (hb : IsTerminal (toHo b)) (c : C _⦋0⦌) : Prop :=
  ∀ y : C _⦋0⦌, IsTruncatedObject (Int.ofNat d - 1) C y →
    Function.Bijective fun g : toHo b ⟶ toHo y => hb.from (toHo c) ≫ g

/-- Pointed objects of `C` with respect to a vertex `b`. They form a simplicial set whose
vertices are the arrows of `C` out of `b`. -/
noncomputable abbrev pointedObjects (C : SSet.{u}) (b : C _⦋0⦌) : SSet.{u} :=
  comma (const b : Δ[0] ⟶ C) (𝟙 C)

/-- Forgetting the base point: an arrow out of `b` is sent to its target. -/
noncomputable def pointedObjects.forget (C : SSet.{u}) (b : C _⦋0⦌) :
    pointedObjects C b ⟶ C :=
  comma.toProd (const b : Δ[0] ⟶ C) (𝟙 C) ≫ snd _ _

/-- Connectivity of a pointed object, which means `d`-connectivity of the object that remains
after forgetting the base point. -/
def IsConnectivePointedObject {C : SSet.{u}} (d : ℕ) {b : C _⦋0⦌}
    (hb : IsTerminal (toHo b)) (q : (pointedObjects C b) _⦋0⦌) : Prop :=
  IsConnectiveObject d hb ((pointedObjects.forget C b).app _ q)

end Connectivity

end SSet

namespace CategoryTheory

variable {E : Type v} [EnrichedCategory SSet.{w} E]

/-- A point `p` of `Map(e, P A)` gives a map `Map(A, B) → Map(e, P B)`: send a map `A → B` to its
image under `P`, precomposed with `p`. -/
noncomputable abbrev IsOfConstantShape.comparison
    (P : EnrichedFunctor SSet.{w} SSet.{w} E) {e : E} {A : SSet.{w}}
    (p : 𝟙_ SSet.{w} ⟶ (e ⟶[SSet.{w}] P.obj A)) (B : SSet.{w}) :
    EnrichedCategory.Hom (V := SSet.{w}) A B ⟶ (e ⟶[SSet.{w}] P.obj B) :=
  P.map A B ≫ (λ_ _).inv ≫ p ▷ _ ≫
    eComp SSet.{w} e (P.obj A) (P.obj B)

/-- Constant shape of `e` relative to `P`: there are a Kan complex `A` and a point of
`Map(e, P A)` for which the comparison `Map(A, B) → Map(e, P B)` is a weak equivalence whenever
`B` is a Kan complex. -/
def IsOfConstantShape
    (P : EnrichedFunctor SSet.{w} SSet.{w} E) (e : E) : Prop :=
  ∃ (A : SSet.{w}) (_ : SSet.KanComplex A) (p : 𝟙_ SSet.{w} ⟶ (e ⟶[SSet.{w}] P.obj A)),
    ∀ B : SSet.{w}, SSet.KanComplex B →
      SSet.IsWeakEquivalence (IsOfConstantShape.comparison P p B)

end CategoryTheory

namespace TopCat

/-- The functor `T ↦ Map(S, T)` from spaces to simplicial sets. An `n`-simplex of `Map(S, T)` is
a continuous map from `S × Δⁿ` to `T`. -/
noncomputable def mappingSpaceFunctor (S : TopCat.{u}) :
    TopCat.{u} ⥤ SSet.{u} where
  obj T := (SimplexCategory.toTop.{u} ⋙ tensorLeft S).op ⋙ yoneda.obj T
  map h := Functor.whiskerLeft (SimplexCategory.toTop.{u} ⋙ tensorLeft S).op (yoneda.map h)

/-- A continuous map `h : T ⟶ S` induces `Map(S, Z) → Map(T, Z)`, naturally in the space `Z`. -/
noncomputable def mappingSpacePrecomp {S T : TopCat.{u}} (h : T ⟶ S) :
    S.mappingSpaceFunctor ⟶ T.mappingSpaceFunctor :=
  Functor.whiskerLeft yoneda
    ((Functor.whiskeringLeft _ _ _).map
      (NatTrans.op
        (Functor.whiskerLeft SimplexCategory.toTop.{u}
          ((curriedTensor TopCat.{u}).map h))))

/-- The functor `A ↦ Map(S, |A|)` on simplicial sets, which encodes the shape of `S`. -/
noncomputable def shapeProObject (S : TopCat.{u}) :
    SSet.{u} ⥤ SSet.{u} :=
  SSet.toTop ⋙ mappingSpaceFunctor S

/-- Comparison of the shape functors of `S` and `|Sing S|`, given by precomposition with the
counit `|Sing S| → S`. -/
noncomputable def shapeComparison (S : TopCat.{u}) :
    shapeProObject S ⟶ shapeProObject |toSSet.obj S| :=
  Functor.whiskerLeft SSet.toTop
    (mappingSpacePrecomp (sSetTopAdj.counit.app S))

end TopCat

namespace TopologicalSpace

/-- A Weiss cover of `S` is a collection of open subsets such that any finite subset of `S` is
contained in at least one of them. -/
def IsWeissCover {S : Type u} [TopologicalSpace S]
    (𝒲 : Set (Set S)) : Prop :=
  (∀ V ∈ 𝒲, IsOpen V) ∧ ∀ t : Finset S, ∃ V ∈ 𝒲, ↑t ⊆ V

end TopologicalSpace
