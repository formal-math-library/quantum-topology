import Canon.ClassicalLanglands.Bun
import Canon.ClassicalLanglands.Deformation
import Canon.ClassicalLanglands.TorsorBundle

/-!
# Infinitesimal automorphisms of a bundle given by sections of the adjoint bundle

A torsor `E` on a scheme `X` over a field `k` is a point of the stack of bundles on `X`. On its
trivial deformation over the dual numbers a section `s` of `ad E` moves the point `p` to
`p (1 + ε s(p))`.

## Main definitions

* `ClassicalLanglands.Bun.ofTorsor`: the point of the stack of bundles given by a torsor.
* `ClassicalLanglands.Bun.translateBySection`: the map given by a section of the adjoint bundle.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

section Point

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- The `k`-point of `Bun X G` given by a torsor `E` on `X`: the inverse image of `E` on
`X × Spec k = X`.

See more: beilinson-drinfeld-hitchin p.15 -/
def ofTorsor (E : SchemeTorsor G X) : Bun X G where
  base := pointBase k
  torsor := E.pullback (fst X (pointBase k))

variable {P : Bun X G} (d : Deformation (M := k) toBase P)

/-- The map from the total space of a deformation to the spectrum of the dual numbers. -/
def toDualNumbers : d.obj.torsor.tot ⟶ squareZeroBase k k :=
  have := d.isHomLift
  d.obj.torsor.proj ≫ snd X d.obj.base ≫
    eqToHom (IsHomLift.codomain_eq toBase (squareZeroPoint k k) d.incl)

/-- The function `ε` on the total space of a deformation over the dual numbers. -/
def dualNumberFunction : overSections d.obj.torsor.tot.hom (⊤ : d.obj.torsor.tot.left.Opens) :=
  overMap (toDualNumbers d).left (Over.w _) le_top
    (toSpecSections (TrivSqZeroExt k k) (TrivSqZeroExt.inr 1))

theorem dualNumberFunction_mul_self : dualNumberFunction d * dualNumberFunction d = 0 := by
  rw [dualNumberFunction, ← map_mul, ← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero, map_zero]

end Point

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) X}

/-- On a trivial deformation of `E` over `k[ε]`, the map `p ↦ p (1 + ε s(p))` given by a global
section `s` of `ad E`.

See more: standard notion (Demazure–Gabriel, Groupes algébriques, II §4) -/
def translateBySection (t : TrivialDeformation (M := k) toBase (ofTorsor E))
    (s : Γ(E.adjointBundle, ⊤)) : t.obj.torsor.tot ⟶ t.obj.torsor.tot :=
  lift (𝟙 t.obj.torsor.tot)
    (SchemeTorsor.infinitesimalTranslation
      (t.retraction.map.hom ≫ E.pullbackFst (fst X (ofTorsor E).base))
      (dualNumberFunction t.toDeformation) (dualNumberFunction_mul_self t.toDeformation) s) ≫
    t.obj.torsor.act

end ClassicalLanglands.Bun
