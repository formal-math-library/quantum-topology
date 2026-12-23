/-
Graded modules and their homogeneous linear maps of arbitrary degree, up to units.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Category.Cat

/-!
# Graded modules and homogeneous maps up to units

For a commutative ring `R` and an additive commutative monoid `ι` of degrees, the category
`GradedModule.ProjCat R ι` has the `ι`-graded `R`-modules as objects.  A morphism is a linear map
between the total modules that is homogeneous of some degree, not necessarily zero, and two such
maps are the same morphism when one is the other multiplied by a unit of `R`.

For `R = ℚ` and `ι = ℤ × ℤ` this is the category of bigraded rational vector spaces in which
Khovanov and Rozansky's maps of link homology induced by link cobordisms live: these are defined
up to a nonzero rational factor only, and they shift the bidegree.

## Main definitions

* `GradedModule.ProjCat R ι`: the category of `ι`-graded `R`-modules and homogeneous linear maps
  of arbitrary degree up to units.
* `GradedModule.ProjCat.HasDegree φ d`: the morphism `φ` is the class of a map homogeneous of
  degree `d`.
-/

open CategoryTheory DirectSum

namespace GradedModule

universe w u

/-- A linear map between the direct sums of two families of modules is homogeneous of degree `d`:
it maps the summand of index `i` into the summand of index `i + d`, for every `i`.  The zero map
is homogeneous of every degree. -/
def IsHomogeneous {R : Type u} [CommRing R] {ι : Type} [AddCommMonoid ι] [DecidableEq ι]
    {M N : ι → ModuleCat.{w} R} (f : (⨁ i, M i) →ₗ[R] ⨁ i, N i) (d : ι) : Prop :=
  ∀ (i : ι) (x : M i), ∃ y : N (i + d),
    f (lof R ι (fun i => M i) i x) = lof R ι (fun i => N i) (i + d) y

/-- The category of `ι`-graded `R`-modules and homogeneous linear maps of arbitrary degree, up to
units of `R`.

* An object is a family of `R`-modules indexed by `ι`, the homogeneous parts of the graded module
  that is their direct sum.
* A morphism from `M` to `N` is a class of linear maps from the direct sum of `M` to the direct
  sum of `N` that are homogeneous of some degree; two such maps `f` and `g` are in the same class
  when `g = u • f` for a unit `u` of `R`.
* Identities and composition are those of linear maps.

See more: khovanov-rozansky-matrix-factorizations-i p.101
Convention: a graded module is given by the family of its homogeneous parts, and a graded map by the induced map of the direct sums; for bigraded rational vector spaces take `R = ℚ` and `ι = ℤ × ℤ`. -/
noncomputable def ProjCat (R : Type u) [CommRing R] (ι : Type) [AddCommMonoid ι]
    [DecidableEq ι] : Cat.{w, max u (w+1)} :=
  @Cat.of (ι → ModuleCat.{w} R)
    { Hom := fun M N =>
        Quot fun f g : {f : (⨁ i, M i) →ₗ[R] ⨁ i, N i // ∃ d, IsHomogeneous f d} =>
          ∃ u : Rˣ, g.1 = u • f.1
      id := fun M => Quot.mk _ ⟨LinearMap.id, 0, fun i x => by
        rw [add_zero]
        exact ⟨x, rfl⟩⟩
      comp := fun {M N P} φ ψ => Quot.map₂
        (fun (f : {f : (⨁ i, M i) →ₗ[R] ⨁ i, N i // ∃ d, IsHomogeneous f d})
          (g : {g : (⨁ i, N i) →ₗ[R] ⨁ i, P i // ∃ d, IsHomogeneous g d}) =>
          (⟨g.1 ∘ₗ f.1, by
            obtain ⟨d, hf⟩ := f.2
            obtain ⟨e, hg⟩ := g.2
            refine ⟨d + e, fun i x => ?_⟩
            obtain ⟨y, hy⟩ := hf i x
            obtain ⟨z, hz⟩ := hg (i + d) y
            rw [← add_assoc]
            exact ⟨z, by rw [LinearMap.comp_apply, hy, hz]⟩⟩ :
            {h : (⨁ i, M i) →ₗ[R] ⨁ i, P i // ∃ d, IsHomogeneous h d}))
        (fun f g₁ g₂ ⟨u, hu⟩ => ⟨u, by
          show g₂.1 ∘ₗ f.1 = u • (g₁.1 ∘ₗ f.1)
          rw [hu, LinearMap.smul_comp]⟩)
        (fun f₁ f₂ g ⟨u, hu⟩ => ⟨u, by
          show g.1 ∘ₗ f₂.1 = u • (g.1 ∘ₗ f₁.1)
          rw [hu, LinearMap.comp_smul]⟩) φ ψ
      id_comp := by
        rintro M N ⟨f⟩
        rfl
      comp_id := by
        rintro M N ⟨f⟩
        rfl
      assoc := by
        rintro M N P Q ⟨f⟩ ⟨g⟩ ⟨h⟩
        rfl }

/-- The morphism `φ` from `M` to `N` is of degree `d`: it is the class of a linear map from the
direct sum of `M` to the direct sum of `N` that is homogeneous of degree `d`, that is, it carries
the part of `M` of each degree `i` into the part of `N` of degree `i + d`.

See more: khovanov-rozansky-matrix-factorizations-i p.101
Convention: the zero morphism is of every degree; when addition in `ι` can be cancelled, as in `ℤ × ℤ`, a nonzero morphism is of at most one degree. -/
def ProjCat.HasDegree {R : Type u} [CommRing R] {ι : Type} [AddCommMonoid ι] [DecidableEq ι]
    {M N : ι → ModuleCat.{w} R} (φ : @Quiver.Hom (ProjCat.{w, u} R ι) _ M N) (d : ι) : Prop :=
  ∃ f : {f : (⨁ i, M i) →ₗ[R] ⨁ i, N i // ∃ d, IsHomogeneous f d},
    IsHomogeneous f.1 d ∧ φ = Quot.mk _ f

end GradedModule
