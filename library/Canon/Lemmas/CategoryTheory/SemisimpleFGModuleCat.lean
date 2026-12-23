/-
Finite-dimensional vector spaces form a semisimple category with one simple object.
-/
import Canon.CategoryTheory.Linear.Semisimple
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Finite-dimensional vector spaces form a semisimple category

The category of finite-dimensional vector spaces over a field is a semisimple category in the
sense of `CategoryTheory.IsSemisimpleCategory`, and each of its simple objects is isomorphic to
the line.

## Main results

* `FGModuleCat.simple_self`: the line is a simple object.
* `FGModuleCat.isSemisimpleCategory`: finite-dimensional vector spaces form a semisimple
  category.
* `FGModuleCat.nonempty_iso_self_of_simple`: every simple object is isomorphic to the line.
-/

namespace FGModuleCat

open CategoryTheory Limits

variable (k : Type) [Field k]

/-- The line `k` is a simple object of the category of finite-dimensional vector spaces. -/
theorem simple_self : Simple (FGModuleCat.of k k) := by
  have : Simple ((forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k)).obj (FGModuleCat.of k k)) :=
    simple_of_finrank_eq_one (k := k) (Module.finrank_self k)
  exact (forget₂ (FGModuleCat k) (ModuleCat k)).simple_of_simple_obj _

/-- Every finite-dimensional vector space is a direct sum of finitely many copies of the
line. -/
theorem isSemisimpleObject (V : FGModuleCat.{0} k) : IsSemisimpleObject V := by
  have : Simple (FGModuleCat.of k k) := simple_self k
  let b := Module.finBasis k V
  refine ⟨Module.finrank k V, fun _ => FGModuleCat.of k k,
    { pt := V
      π := fun i => FGModuleCat.ofHom (b.coord i)
      ι := fun i => FGModuleCat.ofHom (LinearMap.toSpanSingleton k V (b i))
      ι_π := fun i j => ?_ }, fun _ => inferInstance, ⟨isBilimitOfTotal _ ?_⟩, ⟨Iso.refl _⟩⟩
  · ext
    change b.coord j ((1 : k) • b i) = _
    rw [one_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  · ext v
    change ((forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k)).map _).hom v = v
    rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    exact b.sum_repr v

/-- The finite-dimensional vector spaces over a field form a semisimple category. -/
theorem isSemisimpleCategory : IsSemisimpleCategory (FGModuleCat.{0} k) :=
  { isSemisimpleObject := isSemisimpleObject k
    comp_ne_zero := fun {X Y Z} _ _ _ {f g} hf hg hfg => by
      have := isIso_of_hom_simple hf
      exact hg (by rw [← IsIso.inv_hom_id_assoc f g, hfg, comp_zero])
    toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
    toIsIdempotentComplete := inferInstance }

variable {k}

/-- Every simple finite-dimensional vector space is isomorphic to the line. -/
theorem nonempty_iso_self_of_simple (T : FGModuleCat.{0} k) [Simple T] :
    Nonempty (T ≅ FGModuleCat.of k k) := by
  have : Simple (FGModuleCat.of k k) := simple_self k
  obtain ⟨v, hv⟩ : ∃ v : T, v ≠ 0 := by
    by_contra h
    refine id_nonzero T ?_
    ext x
    exact (not_not.mp fun hx => h ⟨_, hx⟩).trans (not_not.mp fun hx => h ⟨_, hx⟩).symm
  let f : FGModuleCat.of k k ⟶ T := FGModuleCat.ofHom (LinearMap.toSpanSingleton k T v)
  have hf : f ≠ 0 := by
    intro h0
    have h1 : f.hom.hom (1 : k) = (0 : FGModuleCat.of k k ⟶ T).hom.hom (1 : k) := by rw [h0]
    have h2 : f.hom.hom (1 : k) = v := one_smul k v
    exact hv (h2.symm.trans h1)
  have := isIso_of_hom_simple hf
  exact ⟨(asIso f).symm⟩

end FGModuleCat
