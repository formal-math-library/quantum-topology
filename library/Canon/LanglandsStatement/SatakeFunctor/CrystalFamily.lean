import Canon.DerivedGeometry.NegatedSheaves
import Canon.InfinityCat.CorrespondenceFamilyPullback
import Canon.LanglandsStatement.SatakeFunctor.ChainNode

/-!
# Sheaves on spaces over the operations of the factorisation operad

A space over the operations and over animated algebras has dg points, and over these the family of
modules gives the family on correspondences of quasi-coherent sheaves: pullback and tensor
products, and no push-forward.

## Main definitions

* `LanglandsStatement.sheafFamily ω a`: the family, with `sheafFamily.proj` and `pullback`.
-/

universe u

open CategoryTheory Simplicial Limits MonoidalCategory CartesianMonoidalCategory DerivedGeometry
  InfinityCat

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [CommRing k] [Algebra ℚ k] {W W' : SSet.{u + 1}}
  (ω : W ⟶ nerve FactorisationOperation.{u + 1}) (a : W ⟶ animatedAlgebras k)

/-- The dg points of a space over animated algebras. -/
abbrev dgPointsOver : SSet.{u + 1} :=
  pullback a (toAnimated k)

/-- The sheaves on the spaces of the operations, with pullback and tensor product along the
operations. -/
def sheafFamily : SSet.{u + 1} :=
  correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (moduleFamilyProj k)

/-- The family lies over the operators. -/
def sheafFamily.proj : sheafFamily ω a ⟶ nerve FactorisationOperad.{u + 1} :=
  correspondenceFamily.proj _ _ _

variable {ω a} {ω' : W' ⟶ nerve FactorisationOperation.{u + 1}} {a' : W' ⟶ animatedAlgebras k}
  (g : W' ⟶ W) (hω : g ≫ ω = ω') (ha : g ≫ a = a')

/-- The map of dg points of a map of spaces. -/
def dgPointsOverMap : dgPointsOver a' ⟶ dgPointsOver a :=
  pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _)
    (by rw [Category.assoc, ha]; exact pullback.condition)

/-- Pullback of sheaves along a map of spaces over the operations and the algebras. -/
def sheafFamily.pullback : sheafFamily ω a ⟶ sheafFamily ω' a' :=
  correspondenceFamily.pullback (moduleFamilyProj k) (dgPointsOverMap g ha)
    (by rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc, hω]) (pullback.lift_snd _ _ _)

/-- Pullback lies over the operators. -/
lemma sheafFamily.pullback_proj :
    sheafFamily.pullback g hω ha ≫ sheafFamily.proj ω' a' = sheafFamily.proj ω a :=
  correspondenceFamily.pullback_proj _ _ _ _

end LanglandsStatement
