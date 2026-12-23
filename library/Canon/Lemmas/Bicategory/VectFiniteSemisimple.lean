/-
Finite-dimensional vector spaces over a field form a finite semisimple category.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Finite-dimensional vector spaces form a finite semisimple category

For a field `K`, the category `FGModuleCat K` of finite-dimensional vector spaces is finite
semisimple: a basis splits every object into copies of the line `K`, the line is simple, and
every simple object is isomorphic to it.  This makes `FGModuleCat K` an object of the bicategory
of finite semisimple `K`-linear categories, where it serves as the standard example.

## Main results

* `CategoryTheory.FinSemisimpleLinCat.simple_fgModuleCat_self`: the line is simple.
* `CategoryTheory.FinSemisimpleLinCat.isFiniteSemisimpleCategory_fgModuleCat`: the category of
  finite-dimensional vector spaces is finite semisimple.
-/

universe u

open CategoryTheory Limits

namespace CategoryTheory.FinSemisimpleLinCat

variable (K : Type u) [Field K]

/-- The line `K` is a simple object of the category of finite-dimensional vector spaces. -/
theorem simple_fgModuleCat_self : Simple (FGModuleCat.of K K) := by
  let F := forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)
  have h : Simple (F.obj (FGModuleCat.of K K)) :=
    simple_of_finrank_eq_one (k := K) (Module.finrank_self K)
  exact F.simple_of_simple_obj _

/-- The line `K` is not a zero object. -/
theorem not_isZero_fgModuleCat_self : ¬ IsZero (FGModuleCat.of K K) :=
  have := simple_fgModuleCat_self K
  Simple.not_isZero _

/-- A finite-dimensional vector space is the direct sum of the lines spanned by the vectors of
a basis. -/
theorem isSemisimpleObject_fgModuleCat (V : FGModuleCat.{u} K) : IsSemisimpleObject V := by
  let b := Module.finBasis K V
  let c : Bicone fun _ : Fin (Module.finrank K V) => FGModuleCat.of K K :=
    { pt := V
      π := fun i => FGModuleCat.ofHom (b.coord i)
      ι := fun i => FGModuleCat.ofHom (LinearMap.toSpanSingleton K V (b i))
      ι_π := fun i j => by
        ext
        change b.coord j ((1 : K) • b i) = _
        rw [one_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
        obtain rfl | h := eq_or_ne i j
        · simp
        · simp [h, Finsupp.single_eq_of_ne' h] }
  have total : ∑ i, c.π i ≫ c.ι i = 𝟙 c.pt := by
    ext v
    change ((forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).map _).hom v = v
    rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    exact b.sum_repr v
  exact ⟨_, _, c, fun _ => simple_fgModuleCat_self K, ⟨isBilimitOfTotal c total⟩, ⟨Iso.refl _⟩⟩

/-- A simple finite-dimensional vector space is isomorphic to the line. -/
theorem nonempty_iso_fgModuleCat_self (V : FGModuleCat.{u} K) [Simple V] :
    Nonempty (V ≅ FGModuleCat.of K K) := by
  have := simple_fgModuleCat_self K
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
    by_contra! h
    refine Simple.not_isZero V ((IsZero.iff_id_eq_zero _).2 ?_)
    ext x
    change x = 0
    exact h x
  let f : FGModuleCat.of K K ⟶ V := FGModuleCat.ofHom (LinearMap.toSpanSingleton K V v)
  have hf : f ≠ 0 := fun h => hv <| by
    have h1 := congrArg (fun g : FGModuleCat.of K K ⟶ V => g.hom.hom (1 : K)) h
    change LinearMap.toSpanSingleton K V v 1 = 0 at h1
    rwa [LinearMap.toSpanSingleton_apply, one_smul] at h1
  have := isIso_of_hom_simple hf
  exact ⟨(asIso f).symm⟩

/-- The category of finite-dimensional vector spaces over a field is finite semisimple, with
one isomorphism class of simple objects. -/
theorem isFiniteSemisimpleCategory_fgModuleCat :
    IsFiniteSemisimpleCategory (FGModuleCat.{u} K) where
  isSemisimpleObject := isSemisimpleObject_fgModuleCat K
  comp_ne_zero := fun {X Y Z} _ _ _ {f g} hf hg hfg => by
    have := isIso_of_hom_simple hf
    exact hg (by rw [← IsIso.inv_hom_id_assoc f g, hfg, comp_zero])
  toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
  toIsIdempotentComplete := inferInstance
  finiteDimensional_hom := fun _ _ => inferInstance
  finite_simpleClasses :=
    haveI : Subsingleton {x : Quotient (isIsomorphicSetoid (FGModuleCat.{u} K)) // Simple x.out} :=
      ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext <| by
        obtain ⟨e⟩ := nonempty_iso_fgModuleCat_self K x.out
        obtain ⟨e'⟩ := nonempty_iso_fgModuleCat_self K y.out
        change x = y
        rw [← Quotient.out_eq x, ← Quotient.out_eq y]
        exact Quotient.sound ⟨e ≪≫ e'.symm⟩⟩
    Finite.of_subsingleton

end CategoryTheory.FinSemisimpleLinCat
