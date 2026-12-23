/-
Finite disjoint unions of intervals, as a simplicial set over the nerve of pointed finite sets.
-/
import Canon.InfinityCat.FinPointed
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Disc-like open subsets of an interval

For an interval `J` of the real line, the oriented `1`-disks over `J` are the open subsets of
`J` that are finite disjoint unions of intervals, and an embedding of a disjoint union of such
disks in another one, over `J`, is an inclusion.  This file arranges them in the simplicial set
over the nerve of pointed finite sets on which the algebras with values in a symmetric monoidal
∞-category are defined: `J = ℝ` gives the `E₁`-algebras, the half-open intervals give modules,
and `J = [-1, 1]` gives pairs of a left and a right module over one algebra.

## Main definitions

* `FactorizationHomology.IntervalOp J`: the nerve of the category of finite families of
  disc-like open subsets of `J`, together with its map to the nerve of pointed finite sets.
* `FactorizationHomology.IntervalOp.Disc J`: the category of the disc-like open subsets of
  `J`, a partially ordered set.

Their ingredients carry the name `IntervalOp`:

* `FactorizationHomology.IntervalOp.IsBasic J U`: `U` is a basic interval of `J`.
* `FactorizationHomology.IntervalOp.IsDiscLike J U`: `U` is a finite disjoint union of basic
  intervals of `J`.
* `FactorizationHomology.IntervalOp.Fam J`: the category of finite families of disc-like open
  subsets of `J`.
* `FactorizationHomology.IntervalOp.proj J`: the map from its nerve to the nerve of pointed
  finite sets.
-/

universe u

open CategoryTheory Simplicial

namespace FactorizationHomology

/-- The set `U` of real numbers is a *basic interval* of the set `J`: a non-empty subset of `J`
that is order-connected, open in `J` and not compact.  For `J` the real line these are the
non-empty open intervals, bounded or not; for `J = [-1, 1]` they are the intervals `[-1, a)`,
`(a, b)` and `(b, 1]`, and `[-1, 1]` itself is not one of them. -/
def IntervalOp.IsBasic (J U : Set ℝ) : Prop :=
  U ⊆ J ∧ U.Nonempty ∧ U.OrdConnected ∧ (∃ O : Set ℝ, IsOpen O ∧ U = O ∩ J) ∧ ¬ IsCompact U

/-- The set `U` of real numbers is a *disc-like open subset* of `J`: the union of a finite
family of pairwise disjoint basic intervals of `J`.  The empty set is disc-like. -/
def IntervalOp.IsDiscLike (J U : Set ℝ) : Prop :=
  ∃ (k : ℕ) (I : Fin k → Set ℝ), (∀ i, IntervalOp.IsBasic J (I i)) ∧
    Pairwise (Function.onFun Disjoint I) ∧ U = ⋃ i, I i

/-- A finite family of disc-like open subsets of `J`: a natural number `k` together with
disc-like open subsets `U 0, …, U (k - 1)` of `J`; the type is lifted to the universe `u + 1`,
the universe of the types of manifolds on which the families are evaluated. -/
def IntervalOp.Fam (J : Set ℝ) : Type (u + 1) :=
  ULift.{u + 1} (Σ k : ℕ, (Fin k → {U : Set ℝ // IntervalOp.IsDiscLike J U}))

namespace IntervalOp.Fam

variable {J : Set ℝ}

/-- The number of members of a family. -/
abbrev card (X : IntervalOp.Fam.{u} J) : ℕ :=
  X.down.1

/-- The member of index `i` of a family, a set of real numbers. -/
abbrev mem (X : IntervalOp.Fam.{u} J) (i : Fin X.card) : Set ℝ :=
  (X.down.2 i).1

/-- The family with the given members. -/
abbrev of {k : ℕ} (U : Fin k → {U : Set ℝ // IntervalOp.IsDiscLike J U}) :
    IntervalOp.Fam.{u} J :=
  ULift.up ⟨k, U⟩

/-- The family with the one member `U`. -/
abbrev single {U : Set ℝ} (hU : IntervalOp.IsDiscLike J U) : IntervalOp.Fam.{u} J :=
  of fun _ : Fin 1 => ⟨U, hU⟩

/-- A map `α : Fin k → Option (Fin l)` of index sets is *admissible* from the family
`(U_i)_{i < k}` to the family `(V_j)_{j < l}` if the members `U i` with `α i = some j` are
pairwise disjoint and contained in `V j`, for every `j`. -/
def IsAdmissible (X Y : IntervalOp.Fam.{u} J) (α : Fin X.card → Option (Fin Y.card)) : Prop :=
  (∀ i i' j, α i = some j → α i' = some j → i ≠ i' → Disjoint (X.mem i) (X.mem i')) ∧
    ∀ i j, α i = some j → X.mem i ⊆ Y.mem j

theorem isAdmissible_some (X : IntervalOp.Fam.{u} J) : IsAdmissible X X some :=
  ⟨fun _ _ _ hi hi' hne => absurd ((Option.some.inj hi).trans (Option.some.inj hi').symm) hne,
    fun _ _ hi => (Option.some.inj hi) ▸ subset_rfl⟩

theorem IsAdmissible.bind {X Y Z : IntervalOp.Fam.{u} J} {α : Fin X.card → Option (Fin Y.card)}
    {β : Fin Y.card → Option (Fin Z.card)} (hα : IsAdmissible X Y α) (hβ : IsAdmissible Y Z β) :
    IsAdmissible X Z fun i => (α i).bind β := by
  refine ⟨fun i i' k hi hi' hne => ?_, fun i k hi => ?_⟩
  · obtain ⟨j, hj, hjk⟩ := Option.bind_eq_some_iff.1 hi
    obtain ⟨j', hj', hjk'⟩ := Option.bind_eq_some_iff.1 hi'
    by_cases h : j = j'
    · subst h
      exact hα.1 i i' j hj hj' hne
    · exact (hβ.1 j j' k hjk hjk' h).mono (hα.2 i j hj) (hα.2 i' j' hj')
  · obtain ⟨j, hj, hjk⟩ := Option.bind_eq_some_iff.1 hi
    exact (hα.2 i j hj).trans (hβ.2 j k hjk)

theorem isAdmissible_some_single {U U' : Set ℝ} (hU : IntervalOp.IsDiscLike J U)
    (hU' : IntervalOp.IsDiscLike J U') (h : U ⊆ U') :
    IsAdmissible (single.{u} hU) (single hU') some :=
  ⟨fun i i' _ _ _ hne => absurd (Subsingleton.elim i i') hne, fun _ _ _ => h⟩

/-- A morphism of families of disc-like open subsets from `(U_i)_{i < k}` to `(V_j)_{j < l}`: an
admissible map `α : Fin k → Option (Fin l)`, a base point preserving map of pointed finite sets
in which `none` is the base point. -/
def Hom (X Y : IntervalOp.Fam.{u} J) : Type u :=
  ULift.{u} {α : Fin X.card → Option (Fin Y.card) // IsAdmissible X Y α}

/-- The category of finite families of disc-like open subsets of `J`.  The identity is the
identity of the index set, and the composite of `α` and `β` is their composite as base point
preserving maps. -/
instance category : Category.{u} (IntervalOp.Fam.{u} J) where
  Hom := Hom
  id X := ⟨⟨some, isAdmissible_some X⟩⟩
  comp f g := ⟨⟨fun i => (f.down.1 i).bind g.down.1, f.down.2.bind g.down.2⟩⟩
  id_comp _ := rfl
  comp_id _ := ULift.ext _ _ (Subtype.ext (funext fun _ => Option.bind_fun_some _))
  assoc _ _ _ := ULift.ext _ _ (Subtype.ext (funext fun _ => Option.bind_assoc _ _ _))

/-- The morphism of families with a given admissible map of index sets. -/
abbrev homMk {X Y : IntervalOp.Fam.{u} J} (α : Fin X.card → Option (Fin Y.card))
    (h : IsAdmissible X Y α) : X ⟶ Y :=
  ULift.up ⟨α, h⟩

/-- Two morphisms of families with the same map of index sets are equal. -/
theorem hom_ext {X Y : IntervalOp.Fam.{u} J} {f g : X ⟶ Y} (h : f.down.1 = g.down.1) : f = g :=
  ULift.ext _ _ (Subtype.ext h)

/-- The functor from finite families of disc-like open subsets to pointed finite sets that
sends a family `(U_i)_{i < k}` to the pointed set `⟨k⟩` and a morphism to its map of index
sets. -/
def index (J : Set ℝ) : IntervalOp.Fam.{u} J ⥤ InfinityCat.FinPtd.{u + 1} where
  obj X := InfinityCat.FinPtd.of X.card
  map f := f.down.1

end IntervalOp.Fam

/-- The structure map of the simplicial set of finite families of disc-like open subsets of
`J`, which forgets the open subsets: it sends a vertex `(U_i)_{i < k}` to the pointed set `⟨k⟩`
and an edge to its map of pointed finite sets. -/
def IntervalOp.proj (J : Set ℝ) :
    nerve (IntervalOp.Fam.{u} J) ⟶ InfinityCat.NFin.{u + 1} where
  app _ := ↾fun X => ((IntervalOp.Fam.index J).mapComposableArrows _).obj X

/-- The coloured operad of the `1`-disks embedded in the interval `J`, with its ordinary sets
of operations and no topology on them, in the form of its category of operators: a simplicial
set together with its map to the nerve of pointed finite sets.

A disk over `J` is a finite disjoint union of subintervals of `J` that are open in `J` and not
compact: copies of the line and, at an end point of `J`, of the half-line.  It is recorded by
its image, a disc-like open subset of `J`, and an embedding over `J` of a disjoint union of
disks in a disk is an inclusion of pairwise disjoint subsets: there is one operation from
`U_1, …, U_k` to `V` when the `U_i` are pairwise disjoint subsets of `V`, and none otherwise.

The simplicial set is the nerve of the category of operators `IntervalOp.Fam J`.  A vertex is
a finite family `(U_i)_{i < k}` of disc-like open subsets of `J`, and an edge from
`(U_i)_{i < k}` to `(V_j)_{j < l}` is a map of pointed finite sets `α` from `⟨k⟩` to `⟨l⟩`
such that, for every `j`, the `U_i` with `α i = j` are pairwise disjoint and contained in
`V_j`.  The map sends a family `(U_i)_{i < k}` to the pointed set `⟨k⟩` and an edge to its map
`α`.  The disjoint union of two disjoint disks over `J` is a disk over `J`, and this is the
tensor product, where it is defined.  No isotopy equivalence has been inverted: the inclusion
of an interval in a larger one is not invertible.

See more: ayala-francis-factorization-homology p.12 ; ayala-francis-factorization-homology p.14 ; lurie-ha p.173
Convention: the ordinary category of disks over `J`, morphisms not topologised, is presented as a coloured operad, as in Lurie's Higher Algebra, by the nerve of its category of operators with the map to the nerve of pointed finite sets; a disk is recorded by its image; end points of `J` are boundary points. -/
def IntervalOp (J : Set ℝ) : Σ X : SSet.{u + 1}, (X ⟶ InfinityCat.NFin.{u + 1}) :=
  ⟨nerve (IntervalOp.Fam.{u} J), IntervalOp.proj J⟩

/-- The vertex of the simplicial set of families of disc-like open subsets of `J` given by
the family with the one member `U`. -/
def IntervalOp.pt {J U : Set ℝ} (hU : IntervalOp.IsDiscLike J U) : (IntervalOp.{u} J).1 _⦋0⦌ :=
  nerveEquiv.symm (IntervalOp.Fam.single hU)

/-- The edge, over the identity of `⟨1⟩`, given by an inclusion of disc-like open subsets. -/
def IntervalOp.inclEdge {J U U' : Set ℝ} (hU : IntervalOp.IsDiscLike J U)
    (hU' : IntervalOp.IsDiscLike J U') (h : U ⊆ U') :
    SSet.Edge (IntervalOp.pt.{u} hU) (IntervalOp.pt hU') :=
  nerve.edgeMk (IntervalOp.Fam.homMk (X := IntervalOp.Fam.single hU)
    (Y := IntervalOp.Fam.single hU') some (IntervalOp.Fam.isAdmissible_some_single hU hU' h))

/-- The type of the disc-like open subsets of `J`, lifted to the universe `u + 1`. -/
def IntervalOp.DiscSet (J : Set ℝ) : Type (u + 1) :=
  ULift.{u + 1} {U : Set ℝ // IntervalOp.IsDiscLike J U}

/-- The disc-like open subsets of `J` form a category: the partial order by inclusion, with one
morphism from `U` to `U'` when `U ⊆ U'` and none otherwise. -/
instance IntervalOp.DiscSet.category {J : Set ℝ} : Category.{u} (IntervalOp.DiscSet.{u} J) where
  Hom X Y := ULift.{u} (PLift (X.down.1 ⊆ Y.down.1))
  id _ := ⟨⟨subset_rfl⟩⟩
  comp a b := ⟨⟨a.down.down.trans b.down.down⟩⟩

/-- The ordinary category of the `1`-disks embedded in the interval `J`, each recorded by its
image: the partially ordered set of the disc-like open subsets of `J`, as a category.  An
object is a finite disjoint union of subintervals of `J` that are open in `J` and not compact,
the empty set among them, and there is one morphism from `U` to `U'` when `U ⊆ U'` and none
otherwise.  The objects are lifted to the universe `u + 1`.  The one-member families embed the
nerve of this category in the simplicial set of `IntervalOp J`, as the part that lies over the
pointed set `⟨1⟩` and its identity map.

See more: lurie-ha p.959 ; ayala-francis-factorization-homology p.17
Convention: the ordinary category of the disks over `J`: morphisms are not topologised, no isotopy equivalence is inverted. A disk is a finite disjoint union of basic intervals, not only a single one, recorded by its image, so the category is a partially ordered set; end points of `J` are boundary points. -/
def IntervalOp.Disc (J : Set ℝ) : Cat.{u, u + 1} :=
  Cat.of (IntervalOp.DiscSet.{u} J)

namespace IntervalOp.Disc

variable {J : Set ℝ}

/-- The functor from the disc-like open subsets of `J` to the finite families of them that
sends `U` to the family with the one member `U` and an inclusion to the morphism over the
identity of `⟨1⟩`. -/
def single (J : Set ℝ) : IntervalOp.Disc.{u} J ⥤ IntervalOp.Fam.{u} J where
  obj X := IntervalOp.Fam.single X.down.2
  map a := IntervalOp.Fam.homMk some
    (IntervalOp.Fam.isAdmissible_some_single _ _ a.down.down)
  map_id _ := rfl
  map_comp _ _ := IntervalOp.Fam.hom_ext (funext fun _ => rfl)

end IntervalOp.Disc

end FactorizationHomology
