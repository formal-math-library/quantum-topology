import Canon.AlgebraicTopology.Orbispace.Basic
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.Orbispace.LiftKanComplex

/-!
# Coverings of classifying spaces and their deck transformations

* `SSet.ConnectedCoverings T`: the category `Cov(T)` of connected coverings of `T`;
* `SSet.DeckGroup f`: the group of deck transformations of a map `f : T₀ ⟶ T`;
* `SSet.kanComplexNerve.ofFunctor F`: the diagram in `S` of a functor `F` to Kan complexes.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

noncomputable section

namespace SSet

/-- `f : E ⟶ B` is a *covering*: for every `n`-simplex `b` of `B`, every vertex `i` of `Δ[n]` and
every vertex `e` of `E` over the `i`-th vertex of `b`, exactly one `n`-simplex of `E` lies over `b`
and has `i`-th vertex `e`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 5.1.11.
Catalogue: qt-def-category-of-connected-coverings-of-a-classifying-space. -/
def IsCovering {E B : SSet.{u}} (f : E ⟶ B) : Prop :=
  ∀ (n : ℕ) (i : ⦋0⦌ ⟶ ⦋n⦌) (b : B _⦋n⦌) (e : E _⦋0⦌), f.app _ e = B.map i.op b →
    ∃! x : E _⦋n⦌, f.app _ x = b ∧ E.map i.op x = e

/-- `f : E ⟶ B` is a *connected covering*: a covering with connected (so nonempty) total space.
A strict simplicial covering (see `IsCovering`), with no hypothesis on the base: a strict model,
not invariant under equivalence over the base: a `π₁`-injective map of `𝒯` is only equivalent
to one of these.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 5.1.11.
Catalogue: qt-def-category-of-connected-coverings-of-a-classifying-space. -/
def IsConnectedCovering {E B : SSet.{u}} (f : E ⟶ B) : Prop :=
  IsCovering f ∧ E.IsConnected

/-- `Cov(T)`, the category of connected coverings of `T`: an object is a map of simplicial sets
`p : T₀ ⟶ T` that is a covering (`IsCovering`) and whose total space is connected in Mathlib's
sense (`SSet.IsConnected`: nonempty, with a single connected component), and a morphism is a map
of total spaces commuting with the maps to `T`.

Convention: `T` is any simplicial set, a sound widening: the source's `T` is a Kan model of a `BH`; the definition needs no more. `SSet.IsConnected` means nonempty and path-connected (one class in `π₀`). A covering lifts uniquely from every vertex, on a Kan `T` equivalently from the initial one.

See more: lurie-ec3 p.153
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 5.1.11.
Catalogue: qt-def-category-of-connected-coverings-of-a-classifying-space. -/
abbrev ConnectedCoverings (T : SSet.{u}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : Over T => IsConnectedCovering X.hom

/-- The group `Aut(T₀/T)` of deck transformations of `f : T₀ ⟶ T`: the maps `g : T₀ ⟶ T₀` with
`g ≫ f = f` that have an inverse of the same kind, that is, the automorphisms of `(T₀, f)` over
`T`. The product is composition of maps, `g * g' = g' ≫ g`, so the group acts on `T₀` on the left.

Convention: `f` is any map of simplicial sets; the deck group of a connected covering of a classifying space is the special case.

See more: lurie-ec3 p.158
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 5.2.1.
Catalogue: qt-def-deck-group-of-a-covering-of-a-classifying-space. -/
abbrev DeckGroup {E B : SSet.{u}} (f : E ⟶ B) : Type u := Aut (Over.mk f)

/-- The map `N(K) ⟶ S` of a functor `F` from `K` to Kan complexes: a chain of `K` goes to
its image under `F`, read in the coherent nerve by `CoherentNerve.ofNerve`. -/
def kanComplexNerve.ofFunctor {K : Type (u + 1)} [SmallCategory K]
    (F : K ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y) :
    nerve K ⟶ kanComplexNerve.{u} :=
  ({ app := fun _ => ↾fun c => c ⋙ F } : nerve K ⟶ nerve _) ≫ CoherentNerve.ofNerve _

end SSet
