/-
Weak equivalences and whiskering.
-/
import Canon.Lemmas.HigherCat.HoPullbackPi

/-!
# Weak equivalences and whiskering

## Main results

* `HigherCat.Bridge.isWeakEquivalence_whiskerRight`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

namespace HigherCat.Bridge

/-- The product with a simplicial set keeps weak homotopy equivalences. -/
theorem isWeakEquivalence_whiskerRight {X Y : SSet.{u}} {f : X ⟶ Y} (hf : IsWeakEquivalence f)
    (A : SSet.{u}) : IsWeakEquivalence (f ▷ A) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_anodyneExtensions_kanComplex.{u}
  have := hR X
  have := hR Y
  have := hR A
  have hRf : IsWeakEquivalence (R.map f) := by
    refine (IsWeakEquivalence.of_anodyneExtensions (hη X)).of_comp_left ?_
    rw [← η.naturality f]
    exact hf.comp (IsWeakEquivalence.of_anodyneExtensions (hη Y))
  refine (isWeakEquivalence_tensorHom_of_anodyneExtensions (hη Y) (hη A)).of_comp_right ?_
  have e : f ▷ A ≫ (η.app Y ⊗ₘ η.app A) = (η.app X ⊗ₘ η.app A) ≫ R.map f ▷ R.obj A := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
    exact congrArg (· ⊗ₘ η.app A) (η.naturality f)
  rw [e]
  exact (isWeakEquivalence_tensorHom_of_anodyneExtensions (hη X) (hη A)).comp
    (isWeakEquivalence_whiskerRight_of_kanComplex hRf _)

end HigherCat.Bridge
