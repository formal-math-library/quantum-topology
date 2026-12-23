import Canon.ClassicalLanglands.BorelTorus
import Canon.ClassicalLanglands.Bun
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.Quotient

/-!
# Bundles for a Borel subgroup and their induced torsors

For a Borel subgroup `B` with a maximal torus `T` and unipotent radical `N` of an affine group `G`
and a scheme `C`, this file defines the maps out of a `B`-torsor that exhibit the induced torsors
for `B → B/N ≅ T` and for `B → G`, the category of `B`-bundles on `C` with both induced torsors
and the fibre `Bun_{N,P}` of `Bun_B → Bun_T` at a fixed `T`-torsor `P` on `C`.

## Main definitions

* `HopfAlgebra.BorelTorus.InducesTorusTorsor`, `HopfAlgebra.BorelTorus.InducesGroupTorsor`.
* `HopfAlgebra.BorelTorus.BunInduced`: `Bun_B` with its legs to `Bun_T` and `Bun_G`.
* `HopfAlgebra.BorelTorus.BunFixedTorus`: the fibre of `Bun_B → Bun_T` at a torsor.
-/

noncomputable section
universe u
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  ClassicalLanglands

namespace HopfAlgebra.BorelTorus
variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

instance : P.borel.IsHopfIdeal k := P.isBorel.prop.1.1
instance : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1

/-- `B = Spec (H / J_B)` as a group scheme over `k`. -/
abbrev borelGroup : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of (H ⧸ P.borel))).asOver (Spec (CommRingCat.of k))
/-- `T = Spec k[X]` as a group scheme over `k`. -/
abbrev torusGroup (_P : BorelTorus k H X) : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k))
/-- `N = Spec (H / J_N)` as a group scheme over `k`. -/
abbrev radicalGroup : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of (H ⧸ P.radical))).asOver (Spec (CommRingCat.of k))


/-- The inclusion of `T` into `B`. -/
def torusInclusion : P.torusGroup ⟶ P.borelGroup :=
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k X) P.borel_le_ker_torus).toRingHom)).asOver _
/-- `G = Spec H` as a group scheme over `k`. -/
abbrev ambientGroup (_P : BorelTorus k H X) : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))

/-- The inclusion of `B` into `G`. -/
def borelInclusion : P.borelGroup ⟶ P.ambientGroup :=
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ k P.borel).toRingHom)).asOver _

/-- The inclusion of `N` into `B`. -/
def radicalInclusion : P.radicalGroup ⟶ P.borelGroup :=
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factorₐ k P.isUnipotentRadical.1.1).toRingHom)).asOver _

variable {P} {Y Y' : Over (Spec (CommRingCat.of k))}

/-- A map `h` from a `B`-torsor `E` to a `T`-torsor `F` over a map `q` of their bases exhibits the
`T`-torsor induced along `B → B/N ≅ T`: it is equivariant for `T ⊆ B` and invariant under `N`, so
that it identifies `E ×^B T` with the inverse image of `F` along `q`.

See more: standard notion (torsor induced along a homomorphism)
Convention: the identification `B/N ≅ T` is the composite `T → B → B/N`, so no projection `B → T` is chosen, and an isomorphism from the induced torsor is given by the map out of `E` that determines it. -/
structure InducesTorusTorsor (q : Y' ⟶ Y) (E : SchemeTorsor P.borelGroup Y')
    (F : SchemeTorsor P.torusGroup Y) (h : E.tot ⟶ F.tot) : Prop where
  /-- The map lies over `q`. -/
  comp_proj : h ≫ F.proj = E.proj ≫ q
  /-- The map is equivariant for the torus. -/
  torus_equivariant : lift (fst E.tot P.torusGroup) (snd E.tot P.torusGroup ≫ P.torusInclusion) ≫
      E.act ≫ h = lift (fst E.tot P.torusGroup ≫ h) (snd E.tot P.torusGroup) ≫ F.act
  /-- The map is invariant under the unipotent radical. -/
  radical_invariant : lift (fst E.tot P.radicalGroup)
      (snd E.tot P.radicalGroup ≫ P.radicalInclusion) ≫ E.act ≫ h = fst E.tot P.radicalGroup ≫ h

/-- A map `h` from a `B`-torsor `E` to a `G`-torsor `F` over a map `q` of their bases exhibits the
`G`-torsor induced along the inclusion `B → G`: it is equivariant along the inclusion.

See more: standard notion (torsor induced along a homomorphism)
Convention: an isomorphism from the induced torsor is given by the map out of `E` that determines it. -/
structure InducesGroupTorsor (q : Y' ⟶ Y) (E : SchemeTorsor P.borelGroup Y')
    (F : SchemeTorsor P.ambientGroup Y) (h : E.tot ⟶ F.tot) : Prop where
  /-- The map lies over `q`. -/
  comp_proj : h ≫ F.proj = E.proj ≫ q
  /-- The map is equivariant along `B → G`. -/
  equivariant : E.act ≫ h =
    lift (fst E.tot P.borelGroup ≫ h) (snd E.tot P.borelGroup ≫ P.borelInclusion) ≫ F.act

variable (P) (C : Over (Spec (CommRingCat.of k)))

/-- `Bun_B` of the scheme `C` together with its maps to `Bun_T` and `Bun_G`: a `B`-torsor on
`C × S` with the torsors induced along `B → T` and `B → G`.

See more: standard notion (the maps induced on moduli stacks of bundles by homomorphisms of groups)
Convention: the induced torsors are part of an object, as they are unique up to unique isomorphism; the category is then equivalent to `Bun C B` by forgetting them, wherever induced torsors exist. -/
structure BunInduced where
  /-- The `B`-bundle. -/
  bundle : Bun C P.borelGroup
  /-- The induced `T`-torsor. -/
  torusTorsor : SchemeTorsor P.torusGroup (C ⊗ bundle.base)
  /-- The map that exhibits it. -/
  toTorus : bundle.torsor.tot ⟶ torusTorsor.tot
  inducesTorus : InducesTorusTorsor (𝟙 _) bundle.torsor torusTorsor toTorus
  /-- The induced `G`-torsor. -/
  groupTorsor : SchemeTorsor P.ambientGroup (C ⊗ bundle.base)
  /-- The map that exhibits it. -/
  toGroup : bundle.torsor.tot ⟶ groupTorsor.tot
  inducesGroup : InducesGroupTorsor (𝟙 _) bundle.torsor groupTorsor toGroup

namespace BunInduced

variable {P C}

/-- The `T`-bundle of an object. -/
abbrev torusBundle (a : BunInduced P C) : Bun C P.torusGroup :=
  ⟨a.bundle.base, a.torusTorsor⟩

/-- The `G`-bundle of an object. -/
abbrev groupBundle (a : BunInduced P C) : Bun C P.ambientGroup :=
  ⟨a.bundle.base, a.groupTorsor⟩

/-- A morphism: compatible morphisms of the three bundles over one map of test schemes. -/
@[ext]
structure Hom (a b : BunInduced P C) where
  /-- The map of `B`-bundles. -/
  bundle : a.bundle ⟶ b.bundle
  /-- The map of `T`-bundles. -/
  torus : a.torusBundle ⟶ b.torusBundle
  /-- The map of `G`-bundles. -/
  group : a.groupBundle ⟶ b.groupBundle
  torus_base : torus.base = bundle.base
  group_base : group.base = bundle.base
  hom_toTorus : bundle.map.hom ≫ b.toTorus = a.toTorus ≫ torus.map.hom
  hom_toGroup : bundle.map.hom ≫ b.toGroup = a.toGroup ≫ group.map.hom

instance : Category (BunInduced P C) where
  Hom := Hom
  id a :=
    { bundle := 𝟙 _, torus := 𝟙 _, group := 𝟙 _, torus_base := rfl, group_base := rfl
      hom_toTorus := by simp, hom_toGroup := by simp }
  comp f g :=
    { bundle := f.bundle ≫ g.bundle, torus := f.torus ≫ g.torus, group := f.group ≫ g.group
      torus_base := by simp [f.torus_base, g.torus_base]
      group_base := by simp [f.group_base, g.group_base]
      hom_toTorus := by simp [g.hom_toTorus, reassoc_of% f.hom_toTorus]
      hom_toGroup := by simp [g.hom_toGroup, reassoc_of% f.hom_toGroup] }
  id_comp f := Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- Forgetting the induced torsors. -/
def toBorel : BunInduced P C ⥤ Bun C P.borelGroup where
  obj a := a.bundle
  map f := f.bundle

/-- The map `Bun_B → Bun_T` induced by `B → B/N ≅ T`.

See more: standard notion (the map induced on moduli stacks of bundles by a homomorphism of groups) -/
def toBunTorus : BunInduced P C ⥤ Bun C P.torusGroup where
  obj a := a.torusBundle
  map f := f.torus

/-- The map `Bun_B → Bun_G` induced by `B → G`.

See more: standard notion (the map induced on moduli stacks of bundles by a homomorphism of groups) -/
def toBunGroup : BunInduced P C ⥤ Bun C P.ambientGroup where
  obj a := a.groupBundle
  map f := f.group

end BunInduced

variable (F : SchemeTorsor P.torusGroup C)

/-- `Bun_{N,P}`, the fibre of `Bun_B → Bun_T` at the `T`-torsor `F` on `C`: an object is a
`B`-torsor on `C × S` with an isomorphism of the induced `T`-torsor with the inverse image of `F`.

See more: standard notion (fibre of the map on moduli stacks of bundles induced by `B → B/N ≅ T`)
Convention: the isomorphism is given by the map from the `B`-torsor to `F` over `C × S → C` that is equivariant for `T` and invariant under `N`. -/
structure BunFixedTorus where
  /-- The `B`-bundle. -/
  bundle : Bun C P.borelGroup
  /-- The map to `F`. -/
  toFixed : bundle.torsor.tot ⟶ F.tot
  induces : InducesTorusTorsor (fst C bundle.base) bundle.torsor F toFixed

namespace BunFixedTorus

variable {P C F}

/-- A morphism: a map of `B`-bundles compatible with the maps to `F`. -/
@[ext]
structure Hom (a b : BunFixedTorus P C F) where
  /-- The map of `B`-bundles. -/
  bundle : a.bundle ⟶ b.bundle
  hom_toFixed : bundle.map.hom ≫ b.toFixed = a.toFixed

instance : Category (BunFixedTorus P C F) where
  Hom := Hom
  id a := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.bundle ≫ g.bundle, by simp [f.hom_toFixed, g.hom_toFixed]⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _)

/-- Forgetting the isomorphism. -/
def toBun : BunFixedTorus P C F ⥤ Bun C P.borelGroup where
  obj a := a.bundle
  map f := f.bundle

/-- The projection of `Bun_{N,P}` to test schemes.

See more: standard notion (fibred category of a moduli stack of bundles) -/
def toBase : BunFixedTorus P C F ⥤ Over (Spec (CommRingCat.of k)) :=
  toBun ⋙ Bun.toBase

end BunFixedTorus

end HopfAlgebra.BorelTorus
