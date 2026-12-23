import Canon.HigherFusion.FusionTwo.Classification.Multifusion.Resolution

/-!
# Strict functors that preserve generators

The generators of the standard resolution are the words with one letter and the 1-morphisms given by
one 1-morphism between the tensor products of two words.  A weak functor from `D` to `D'` is a
strict functor between the resolutions that carries generators to generators.

## Main definitions

* `HigherFusion.LinearGrayCat.of a`: the word with one letter.
* `HigherFusion.LinearGrayCat.gen f`: the generating 1-morphism of `f`.
* `HigherFusion.LinearGrayCat.PreservesGenerators F`: strict functors of resolutions that are weak
  functors.
-/

universe w u

open CategoryTheory Bicategory Quiver

namespace HigherFusion.LinearGrayCat

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j : ι}

/-- The word with one letter. -/
def of (a : D.hom i j) : D.resolution.left.hom i j :=
  (⟨a, Hom.toPath (V := D.Ob) a, composePath_toPath (C := D.Ob) a⟩ : D.Word i j)

/-- The generating 1-morphism of a 1-morphism between the values of two words. -/
def gen {x y : D.resolution.left.hom i j} (f : x.1 ⟶ y.1) : x ⟶ y :=
  (⟨f, [⟨i, j, .nil i, .nil j, x, y, f⟩], Word.isComposite_singleton f⟩ : Word.Hom x y)

/-- An invertible 2-morphism between values, as one of the resolution. -/
def isoMk {x y : D.resolution.left.hom i j} {f g : x ⟶ y} (e : f.1 ≅ g.1) : f ≅ g where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

variable {D' D'' : LinearGrayCat.{w, u} k ι}

/-- A strict functor between resolutions *preserves generators* when it carries words with one
letter to such words and generating 1-morphisms to generating 1-morphisms. -/
def PreservesGenerators (F : Functor D.resolution.left D'.resolution.left id) : Prop :=
  (∀ i j (a : D.hom i j), ∃ b, F.obj i j (of a) = of b) ∧
    ∀ i j (x y : D.resolution.left.hom i j) (f : x.1 ⟶ y.1), ∃ g,
      ((F.fn i j).map x y).obj (gen f) = gen g

theorem preservesGenerators_id : PreservesGenerators (𝟙 D.resolution.left) :=
  ⟨fun _ _ a => ⟨a, rfl⟩, fun _ _ _ _ f => ⟨f, rfl⟩⟩

theorem PreservesGenerators.comp {F : D.resolution.left ⟶ D'.resolution.left}
    {G : D'.resolution.left ⟶ D''.resolution.left} (hF : PreservesGenerators F)
    (hG : PreservesGenerators G) : PreservesGenerators (F ≫ G) := by
  refine ⟨fun i j a => ?_, fun i j x y f => ?_⟩
  · obtain ⟨b, hb⟩ := hF.1 i j a
    obtain ⟨c, hc⟩ := hG.1 i j b
    exact ⟨c, (congrArg (Functor.obj G i j) hb).trans hc⟩
  · obtain ⟨g, hg⟩ := hF.2 i j x y f
    obtain ⟨h, hh⟩ := hG.2 i j _ _ g
    exact ⟨h, (congrArg ((Functor.fn G i j).map _ _).obj hg).trans hh⟩

end HigherFusion.LinearGrayCat
