import Canon.ClassicalLanglands.TorsorMap

/-!
# Families of torsors on a fixed scheme

For a scheme `C` and a group scheme `G` over a base `B`, the category `Bun C G` has as objects the
pairs of a test scheme `S` over `B` and a `G`-torsor on `C × S`. Its projection to test schemes
makes it the category fibred in groupoids of `G`-bundles on `C`.

## Main definitions

* `ClassicalLanglands.Bun C G`: the category of families of torsors.
* `ClassicalLanglands.Bun.toBase`: its projection to test schemes.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry

namespace ClassicalLanglands

variable {B : Scheme.{u}}

/-- `Bun C G`, the category fibred in groupoids over schemes over `B` of `G`-bundles on `C`: an
object is a test scheme `S` with a `G`-torsor on `C × S`.

See more: standard notion (moduli stack of principal bundles)
Convention: torsors are the schemes that are torsors for the fppf topology; for a smooth group these are the torsors that are locally trivial for the étale topology. -/
structure Bun (C G : Over B) [GrpObj G] where
  /-- The test scheme `S`. -/
  base : Over B
  /-- The torsor on `C × S`. -/
  torsor : SchemeTorsor G (C ⊗ base)

namespace Bun

variable {C G : Over B} [GrpObj G]

/-- A morphism of families: a map of test schemes and a cartesian equivariant map over it. -/
@[ext]
structure Hom (a b : Bun C G) where
  /-- The map of test schemes. -/
  base : a.base ⟶ b.base
  /-- The map of torsors over it. -/
  map : SchemeTorsor.MapOver (C ◁ base) a.torsor b.torsor

/-- Two morphisms agree if their maps of test schemes and of total spaces do. -/
theorem Hom.ext' {a b : Bun C G} {f g : Hom a b} (h₁ : f.base = g.base)
    (h₂ : f.map.hom = g.map.hom) : f = g := by
  obtain ⟨fb, ⟨fh, _, _⟩⟩ := f
  obtain ⟨gb, ⟨gh, _, _⟩⟩ := g
  cases h₁
  cases h₂
  rfl

/-- The identity of a family is cartesian over the identity of its test scheme. -/
theorem isPullback_id (a : Bun C G) :
    IsPullback (𝟙 a.torsor.tot) a.torsor.proj a.torsor.proj (C ◁ 𝟙 a.base) := by
  rw [MonoidalCategory.whiskerLeft_id]
  exact IsPullback.id_horiz _

/-- The composite of two morphisms of families is cartesian over the composite of their maps of
test schemes. -/
theorem isPullback_comp {a b c : Bun C G} (f : Hom a b) (g : Hom b c) :
    IsPullback (f.map.hom ≫ g.map.hom) a.torsor.proj c.torsor.proj
      (C ◁ (f.base ≫ g.base)) := by
  rw [MonoidalCategory.whiskerLeft_comp]
  exact (f.map.comp g.map).isPullback

instance : Category (Bun C G) where
  Hom := Hom
  id a :=
    { base := 𝟙 _
      map :=
        { hom := 𝟙 _
          isPullback := isPullback_id a
          act_hom := by simp } }
  comp f g :=
    { base := f.base ≫ g.base
      map :=
        { hom := f.map.hom ≫ g.map.hom
          isPullback := isPullback_comp f g
          act_hom := (f.map.comp g.map).act_hom } }
  id_comp f := Hom.ext' (Category.id_comp _) (Category.id_comp _)
  comp_id f := Hom.ext' (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Hom.ext' (Category.assoc _ _ _) (Category.assoc _ _ _)

@[simp]
theorem id_base (a : Bun C G) : Hom.base (𝟙 a) = 𝟙 a.base :=
  rfl

@[simp]
theorem id_hom (a : Bun C G) : (Hom.map (𝟙 a)).hom = 𝟙 a.torsor.tot :=
  rfl

@[simp]
theorem comp_base {a b c : Bun C G} (f : a ⟶ b) (g : b ⟶ c) :
    Hom.base (f ≫ g) = f.base ≫ g.base :=
  rfl

@[simp]
theorem comp_hom {a b c : Bun C G} (f : a ⟶ b) (g : b ⟶ c) :
    (Hom.map (f ≫ g)).hom = f.map.hom ≫ g.map.hom :=
  rfl

/-- The projection to test schemes, which makes `Bun C G` a category fibred in groupoids over the
schemes over `B`.

See more: standard notion (moduli stack of principal bundles) -/
def toBase : Bun C G ⥤ Over B where
  obj a := a.base
  map f := f.base

end Bun

end ClassicalLanglands
