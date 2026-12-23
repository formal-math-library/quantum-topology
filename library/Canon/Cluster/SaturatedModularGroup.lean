import Canon.Cluster.RationalFeed
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Quotient
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Basic

/-!
# The saturated cluster modular groupoid and the saturated cluster modular group

Fock and Goncharov attach to the feeds a groupoid `Ĝ`: its objects are feeds, its morphisms are
the feed cluster transformations, the formal composites of mutations and feed isomorphisms,
modulo a short list of identifications. The automorphism group of a feed `i` in it is the
saturated cluster modular group `Γ̂` of `i`.

Here a feed is a `Cluster.RationalFeed` together with its index set, so that mutations and feed
isomorphisms are bijections between the index sets of two feeds.

## Main definitions

* `Cluster.SaturatedModularGroupoid`: the groupoid `Ĝ` on all feeds.
* `Cluster.saturatedModularGroup`: the group `Γ̂` of a feed.
-/

universe u

open CategoryTheory

namespace Cluster

/-- A feed together with its finite index set. -/
abbrev IndexedFeed :=
  Σ I : FintypeCat.{u}, RationalFeed I

namespace RationalFeed

variable {I I' : Type u} [Finite I] [Finite I']

/-- The bijection `σ` of the index sets is a feed isomorphism from `f` to `g`: it carries the
matrix and the multipliers of `f` to those of `g`. -/
def IsIsomorphism (f : RationalFeed I) (g : RationalFeed I') (σ : I ≃ I') : Prop :=
  (∀ a b, g.ε (σ a) (σ b) = f.ε a b) ∧ ∀ a, g.d (σ a) = f.d a

/-- The bijection `μ` of the index sets is a mutation of `f` in the direction `k` with value `g`:
it carries the multipliers of `f` to those of `g`, and the matrix `ε'` of `g` is given by
`ε' (μ a) (μ b) = -ε a b` if `a = k` or `b = k`, and otherwise by `ε' (μ a) (μ b) = ε a b` if
`ε a k * ε k b ≤ 0` and `ε' (μ a) (μ b) = ε a b + |ε a k| * ε k b` if `ε a k * ε k b > 0`. -/
def IsMutation (f : RationalFeed I) (g : RationalFeed I') (k : I) (μ : I ≃ I') : Prop :=
  (∀ a, g.d (μ a) = f.d a) ∧
    (∀ a b, a = k ∨ b = k → g.ε (μ a) (μ b) = -f.ε a b) ∧
    (∀ a b, a ≠ k → b ≠ k → f.ε a k * f.ε k b ≤ 0 → g.ε (μ a) (μ b) = f.ε a b) ∧
    ∀ a b, a ≠ k → b ≠ k → 0 < f.ε a k * f.ε k b →
      g.ε (μ a) (μ b) = f.ε a b + |f.ε a k| * f.ε k b

end RationalFeed

/-- The letters from the feed `f` to the feed `g`: the feed isomorphisms, and the mutations in a
direction `k`, each of them a bijection of the index sets. -/
def FeedStep (f g : IndexedFeed.{u}) : Type u :=
  {σ : f.1 ≃ g.1 // f.2.IsIsomorphism g.2 σ} ⊕
    {kμ : f.1 × (f.1 ≃ g.1) // f.2.IsMutation g.2 kμ.1 kμ.2}

/-- The feeds are the vertices of a quiver, with the letters as arrows: a path of this quiver is a
formal composite of mutations and feed isomorphisms, a feed cluster transformation. -/
instance IndexedFeed.quiver : Quiver.{u} IndexedFeed.{u} :=
  ⟨FeedStep⟩

/-- The feed isomorphism `σ` as a formal composite with one letter. -/
def isoPath {f g : IndexedFeed.{u}} (σ : f.1 ≃ g.1) (h : f.2.IsIsomorphism g.2 σ) :
    (Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g :=
  (Paths.of IndexedFeed.{u}).map (Sum.inl ⟨σ, h⟩)

/-- The mutation `μ` in the direction `k` as a formal composite with one letter. -/
def mutationPath {f g : IndexedFeed.{u}} (k : f.1) (μ : f.1 ≃ g.1)
    (h : f.2.IsMutation g.2 k μ) :
    (Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g :=
  (Paths.of IndexedFeed.{u}).map (Sum.inr ⟨(k, μ), h⟩)

/-- The formal composites `(σ ∘ μ) ^ n` from the feed `f` to the feed `g` on the index set `I`,
where `μ` is a mutation in the direction `i` with the identity bijection and `σ` is the feed
isomorphism given by the transposition of `i` and `j`: for `n = 0` the identity of `f = g`, and
for the successor of `n` a mutation, then a feed isomorphism, then a composite `(σ ∘ μ) ^ n`. -/
def IsPolygonWalk {I : FintypeCat.{u}} [DecidableEq I] (i j : I) :
    ℕ → ∀ f g : RationalFeed I,
      ((Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩) → Prop
  | 0, f, g, w =>
    ∃ h : f = g, w = eqToHom (congrArg (fun a => (Paths.of IndexedFeed.{u}).obj ⟨I, a⟩) h)
  | .succ n, f, g, w =>
    ∃ (f' f'' : RationalFeed I) (hμ : f.IsMutation f' i (Equiv.refl I))
      (hσ : f'.IsIsomorphism f'' (Equiv.swap i j))
      (r : (Paths.of IndexedFeed.{u}).obj ⟨I, f''⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩),
      IsPolygonWalk i j n f'' g r ∧
        w = mutationPath (f := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ ≫
          isoPath (f := ⟨I, f'⟩) (g := ⟨I, f''⟩) (Equiv.swap i j) hσ ≫ r

/-- The identifications between two formal composites `p` and `q` of mutations and feed
isomorphisms from the feed `x` to the feed `y`:

* two composed feed isomorphisms are the feed isomorphism of the composite bijection, and the
  identity bijection of a feed is the identity;
* a feed isomorphism composed with a mutation, on either side, is the mutation of the composite
  bijection;
* a mutation `μ` in the direction `k` followed by the mutation in the direction `μ k` given by
  the inverse bijection is the identity;
* for a feed with indices `i`, `j` such that `ε i j = -(p * ε j i) = -p`, where `p` is one of
  `0, 1, 2, 3` and `h = 2, 3, 4, 6` respectively, a composite `(σ ∘ μ) ^ (h + 2)` from the feed to
  itself is the identity, `μ` being the mutation in the direction `i` with the identity bijection
  and `σ` the feed isomorphism of the transposition of `i` and `j`. -/
def SaturatedRel : HomRel (Paths IndexedFeed.{u}) :=
  fun (x y : IndexedFeed.{u})
      (p q : (Paths.of IndexedFeed.{u}).obj x ⟶ (Paths.of IndexedFeed.{u}).obj y) =>
    (∃ (g : IndexedFeed.{u}) (σ : x.1 ≃ g.1) (τ : g.1 ≃ y.1) (hσ : x.2.IsIsomorphism g.2 σ)
        (hτ : g.2.IsIsomorphism y.2 τ) (hστ : x.2.IsIsomorphism y.2 (σ.trans τ)),
        p = isoPath σ hσ ≫ isoPath τ hτ ∧ q = isoPath (σ.trans τ) hστ) ∨
      (∃ (e : x = y) (h : x.2.IsIsomorphism x.2 (Equiv.refl x.1)),
        p = isoPath (Equiv.refl x.1) h ≫ eqToHom (congrArg (Paths.of IndexedFeed.{u}).obj e) ∧
          q = eqToHom (congrArg (Paths.of IndexedFeed.{u}).obj e)) ∨
      (∃ (g : IndexedFeed.{u}) (σ : x.1 ≃ g.1) (k : g.1) (μ : g.1 ≃ y.1)
        (hσ : x.2.IsIsomorphism g.2 σ) (hμ : g.2.IsMutation y.2 k μ)
        (hσμ : x.2.IsMutation y.2 (σ.symm k) (σ.trans μ)),
        p = isoPath σ hσ ≫ mutationPath k μ hμ ∧ q = mutationPath (σ.symm k) (σ.trans μ) hσμ) ∨
      (∃ (g : IndexedFeed.{u}) (k : x.1) (μ : x.1 ≃ g.1) (σ : g.1 ≃ y.1)
        (hμ : x.2.IsMutation g.2 k μ) (hσ : g.2.IsIsomorphism y.2 σ)
        (hμσ : x.2.IsMutation y.2 k (μ.trans σ)),
        p = mutationPath k μ hμ ≫ isoPath σ hσ ∧ q = mutationPath k (μ.trans σ) hμσ) ∨
      (∃ (e : x = y) (g : IndexedFeed.{u}) (k : x.1) (μ : x.1 ≃ g.1)
        (hμ : x.2.IsMutation g.2 k μ) (hμ' : g.2.IsMutation x.2 (μ k) μ.symm),
        p = mutationPath k μ hμ ≫ mutationPath (μ k) μ.symm hμ' ≫
            eqToHom (congrArg (Paths.of IndexedFeed.{u}).obj e) ∧
          q = eqToHom (congrArg (Paths.of IndexedFeed.{u}).obj e)) ∨
      ∃ (e : x = y) (_ : DecidableEq x.1) (i j : x.1) (p' : Fin 4)
        (w : (Paths.of IndexedFeed.{u}).obj x ⟶ (Paths.of IndexedFeed.{u}).obj x),
        (x.2.ε i j = -((p' : ℤ) * x.2.ε j i) ∧ x.2.ε i j = -(p' : ℤ)) ∧
          IsPolygonWalk i j (![2, 3, 4, 6] p' + 2) x.2 x.2 w ∧
            p = w ≫ eqToHom (congrArg (Paths.of IndexedFeed.{u}).obj e) ∧
              q = eqToHom (congrArg (Paths.of IndexedFeed.{u}).obj e)

/-- The saturated cluster modular groupoid `Ĝ`. Its objects are all feeds; a feed is a finite
index set `I` with a `Cluster.RationalFeed` on it. A feed isomorphism is a bijection of the index
sets that carries the matrix `ε` and the multipliers `d` of one feed to those of the other, and a
mutation in a direction `k` is the bijection of the index sets of its definition. A morphism of
`Ĝ` is a feed cluster transformation, a formal composite of mutations and feed isomorphisms, and
two composites are the same morphism when they are related by the smallest equivalence relation
compatible with composition that contains these identifications:

* two composed feed isomorphisms are the feed isomorphism of the composite bijection, the
  identity bijection of a feed is the identity, and a feed isomorphism composed with a mutation,
  on either side, is the mutation of the composite bijection, so that `σ ∘ μ_k = μ_{σ k} ∘ σ`;
* a mutation `μ` in the direction `k` followed by the mutation in the direction `μ k` given by
  the inverse bijection is the identity;
* the `(h + 2)`-gon relations: if `ε i j = -(p * ε j i) = -p` with `p = 0, 1, 2, 3` and
  `h = 2, 3, 4, 6` respectively, then `(σ ∘ μ) ^ (h + 2)` is the identity, where `μ` is the
  mutation in the direction `i` with the identity bijection and `σ` is the feed isomorphism of
  the transposition of `i` and `j`.

Every morphism of this category is invertible.

See more: fock-goncharov-quantum-dilogarithm p.13
See more: fock-goncharov-quantum-dilogarithm p.4 -/
abbrev SaturatedModularGroupoid :=
  Quotient SaturatedRel.{u}

/-- The feed `f` as an object of the saturated cluster modular groupoid. -/
abbrev SaturatedModularGroupoid.of (f : IndexedFeed.{u}) : SaturatedModularGroupoid.{u} :=
  (Quotient.functor SaturatedRel.{u}).obj ((Paths.of IndexedFeed.{u}).obj f)

/-- The saturated cluster modular group `Γ̂` of a feed `i`: the group of automorphisms of the
object `i` of the saturated coordinate groupoid built from `i`, whose objects are the feeds
equivalent to `i`, those reached from `i` by a feed cluster transformation, and whose morphisms
are those of `Cluster.SaturatedModularGroupoid`, the feed cluster transformations modulo its
identifications. The product of the group is the composition of automorphisms, `x * y` being `y`
followed by `x`.

See more: fock-goncharov-quantum-dilogarithm p.13
See more: fock-goncharov-quantum-dilogarithm p.37 -/
abbrev saturatedModularGroup (i : IndexedFeed.{u}) :=
  Aut (⟨SaturatedModularGroupoid.of i, ⟨𝟙 _⟩⟩ :
    ObjectProperty.FullSubcategory fun x : SaturatedModularGroupoid.{u} =>
      Nonempty (SaturatedModularGroupoid.of i ⟶ x))

end Cluster
