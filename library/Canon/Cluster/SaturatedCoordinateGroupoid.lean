import Canon.Cluster.SaturatedModularGroup
import Mathlib.CategoryTheory.InducedCategory

/-!
# The saturated coordinate groupoid of a feed

For a feed `i`, Fock and Goncharov consider the groupoid `Ĝ'` presented by the mutations and the
feed isomorphisms between the feeds equivalent to `i`, and its version `Ĝ` on the isomorphism
classes of these feeds, the saturated coordinate groupoid: one representative feed is fixed in
each class, and the morphisms between two classes are the morphisms of `Ĝ'` between their
representatives. The presented groupoid on all feeds is `Cluster.SaturatedModularGroupoid`.

## Main definitions

* `Cluster.SaturatedCoordinateGroupoid.IsEquivalent i f`: the feed `f` is equivalent to `i`.
* `Cluster.SaturatedCoordinateGroupoid.isomorphic i`: the relation of being isomorphic feeds,
  on the feeds equivalent to `i`.
* `Cluster.SaturatedCoordinateGroupoid.representative c`: the representative of a class.
* `Cluster.SaturatedCoordinateGroupoid i`: the saturated coordinate groupoid `Ĝ` of `i`.
-/

universe u

open CategoryTheory

namespace Cluster

namespace SaturatedCoordinateGroupoid

/-- The feed `f` is equivalent to the feed `i`: a feed cluster transformation, a formal
composite of mutations and feed isomorphisms, leads from `i` to `f`. -/
def IsEquivalent (i f : IndexedFeed.{u}) : Prop :=
  Nonempty ((Paths.of IndexedFeed.{u}).obj i ⟶ (Paths.of IndexedFeed.{u}).obj f)

/-- The relation of being isomorphic on the feeds equivalent to `i`: two feeds are isomorphic
when a bijection of their index sets is a feed isomorphism from one to the other. -/
def isomorphic (i : IndexedFeed.{u}) : Setoid {f : IndexedFeed.{u} // IsEquivalent i f} where
  r f g := ∃ σ : f.1.1 ≃ g.1.1, f.1.2.IsIsomorphism g.1.2 σ
  iseqv :=
    ⟨fun _ => ⟨Equiv.refl _, fun _ _ => rfl, fun _ => rfl⟩,
      fun ⟨σ, h⟩ => ⟨σ.symm,
        fun a b => by rw [← h.1, σ.apply_symm_apply, σ.apply_symm_apply],
        fun a => by rw [← h.2, σ.apply_symm_apply]⟩,
      fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ => ⟨σ.trans τ,
        fun a b => by rw [Equiv.trans_apply, Equiv.trans_apply, hτ.1, hσ.1],
        fun a => by rw [Equiv.trans_apply, hτ.2, hσ.2]⟩⟩

/-- The representative feed fixed in an isomorphism class of feeds equivalent to `i`. -/
noncomputable def representative {i : IndexedFeed.{u}} (c : Quotient (isomorphic i)) :
    IndexedFeed.{u} :=
  c.out.1

end SaturatedCoordinateGroupoid

/-- The saturated coordinate groupoid `Ĝ` of a feed `i`. Two feeds are equivalent when a feed
cluster transformation, a composite of mutations and feed isomorphisms, leads from one to the
other. The objects of `Ĝ` are the isomorphism classes of the feeds equivalent to `i`. One
representative feed is fixed in each class, and the morphisms between two classes are the
morphisms between their representatives in the groupoid `Ĝ'` presented by the mutations and the
feed isomorphisms, subject to the relations of `Cluster.SaturatedModularGroupoid`, with the
composition of `Ĝ'`. Every morphism is invertible, and the automorphism group of the class of
`i` is the saturated cluster modular group `Γ̂` of `i`.

See more: fock-goncharov-quantum-dilogarithm p.13
See more: fock-goncharov-quantum-dilogarithm p.4
See more: fock-goncharov-quantum-dilogarithm p.37
Convention: feeds have positive rational multipliers (`Cluster.RationalFeed`), those of the source being integers, and index sets in one universe; a class is represented by `Quotient.out`, any other choice of representatives giving an isomorphic groupoid (test `exists_functor_of_representatives`). -/
def SaturatedCoordinateGroupoid (i : IndexedFeed.{u}) : Type (u + 1) :=
  InducedCategory SaturatedModularGroupoid.{u}
    fun c : Quotient (SaturatedCoordinateGroupoid.isomorphic i) =>
      SaturatedModularGroupoid.of (SaturatedCoordinateGroupoid.representative c)

/-- The category structure of the saturated coordinate groupoid: its morphisms and their
composition are those of the saturated cluster modular groupoid between the representatives. -/
noncomputable instance SaturatedCoordinateGroupoid.category (i : IndexedFeed.{u}) :
    Category (SaturatedCoordinateGroupoid i) :=
  inferInstanceAs (Category (InducedCategory SaturatedModularGroupoid.{u} _))

end Cluster
