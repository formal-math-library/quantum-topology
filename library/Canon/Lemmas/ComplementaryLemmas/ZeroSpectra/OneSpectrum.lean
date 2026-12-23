import Canon.Lemmas.ComplementaryLemmas.OneObjectSmash
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.ZeroUniverse
import Mathlib.CategoryTheory.Monad.Algebra

/-!
# The category with one spectrum

Over the zero inner product space a based space is a spectrum. The category with this one object is
the category of algebras over its identity monad.

## Main definitions

* `ComplementaryLemmas.ZeroUniverse.OneSpectrum.monad`: the identity monad of the category with the spectrum
  of one based space.
-/

open CategoryTheory CoordinateFree

noncomputable section

namespace ComplementaryLemmas.ZeroUniverse.OneSpectrum

variable {Z : Type} [TopologicalSpace Z] (z : Z)

/-- The spectrum of one based space. -/
def property : ObjectProperty (Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet Zero)) :=
  fun X => X = (ofBased Z z).obj

/-- The identity monad of the category with one spectrum. -/
abbrev monad : Monad (property z).FullSubcategory := Monad.id _

/-- The spectrum as an algebra over the identity monad. -/
def object : (monad z).Algebra where
  A := ⟨(ofBased Z z).obj, rfl⟩
  a := 𝟙 _
  unit := Category.comp_id _
  assoc := rfl

theorem eq_object (M : (monad z).Algebra) : M = object z := by
  obtain ⟨⟨X, hX⟩, a, h, -⟩ := M
  obtain rfl : X = _ := hX
  obtain rfl : a = 𝟙 _ := (Category.id_comp a).symm.trans h
  rfl

/-- There is one object. -/
def iso (M : (monad z).Algebra) : M ≅ object z := eqToIso (eq_object z M)

/-- The zero endomorphism. -/
def zero : object z ⟶ object z where
  f := ObjectProperty.homMk (Prespectrum.constHom _ _)
  h := (Category.comp_id _).trans (Category.id_comp _).symm

variable {z} in
theorem hom_ext {f g : object z ⟶ object z}
    (h : ∀ V (x : Z), (f.f.hom.map V x : Z) = g.f.hom.map V x) : f = g :=
  Monad.Algebra.Hom.ext (ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
    ContinuousMap.ext (h V))))

/-- The endomorphisms of the space with two points commute. -/
theorem comm (f g : object false ⟶ object false) : f ≫ g = g ≫ f := by
  have h (f g : Bool → Bool) (hf : f false = false) (hg : g false = false) (x : Bool) :
      g (f x) = f (g x) := by
    cases x <;> cases hf' : f true <;> cases hg' : g true <;> simp [*]
  exact hom_ext fun V x =>
    h (f.f.hom.map V) (g.f.hom.map V) (f.f.hom.map_base V) (g.f.hom.map_base V) x

/-- The endomorphisms of the space with two points are idempotent. -/
theorem comp_self (f : object false ⟶ object false) : f ≫ f = f := by
  have h (f : Bool → Bool) (hf : f false = false) (x : Bool) : f (f x) = f x := by
    cases x <;> cases hf' : f true <;> simp [*]
  exact hom_ext fun V x => h (f.f.hom.map V) (f.f.hom.map_base V) x

end ComplementaryLemmas.ZeroUniverse.OneSpectrum
