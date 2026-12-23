/-
Objects with a unique trivialisation of the Serre automorphism and equivalences from them.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.UniqueSerreTrivialisation
import Canon.Lemmas.Bicategory.CalabiYauTransport

/-!
# Equivalences from objects with a unique trivialisation of the Serre automorphism

A 1-morphism of Calabi–Yau objects is an equivalence of the objects that is compatible with the
trivialisations of the Serre automorphisms.  An object `X` has a unique trivialisation exactly
when it underlies a Calabi–Yau object and the compatibility is no condition on the equivalences
out of it: the Calabi–Yau structure of `X` is then a property of `X`, and structures at objects
equivalent to `X` are kept by every equivalence.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.SymMonBicat

variable {C : SymMonBicat.{w, v, u}}

/-- An object `x` has a unique trivialisation of its Serre automorphism exactly when it underlies
a Calabi–Yau object and every equivalence of `C` from a Calabi–Yau object on `x` to any
Calabi–Yau object is a 1-morphism of Calabi–Yau objects. -/
theorem hasUniqueSerreTrivialisation_iff_forall_isCompatible (x : C.carrier) :
    C.HasUniqueSerreTrivialisation x ↔
      (∃ P : C.CalabiYauObject, P.dual.pair.left = x) ∧
        ∀ P Q : C.CalabiYauObject, P.dual.pair.left = x →
          ∀ f : P.dual.pair.left ⟶ Q.dual.pair.left, IsEquivalence f → P.IsCompatible Q f := by
  constructor
  · rintro ⟨hx, hu⟩
    refine ⟨?_, fun P Q hP f hf => ?_⟩
    · obtain ⟨P, rfl, ⟨Q, hQ, hev⟩, -⟩ := id hx
      obtain ⟨-, r, -, ⟨adj⟩⟩ := hQ P.ev hev
      obtain ⟨u⟩ := hu ⟨P, r, adj⟩ rfl
      exact ⟨⟨⟨P, r, adj⟩, hx, u.default⟩, rfl⟩
    · obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := id hf
      obtain ⟨t, ht, -⟩ := Q.existsUnique_triv_isCompatible P.dual P.fullyDualizable
        (f := g) ⟨f, ⟨j.symm⟩, ⟨i.symm⟩⟩
      obtain ⟨u⟩ := hu P.dual hP
      rw [(u.uniq t).trans (u.uniq P.triv).symm] at ht
      exact ht.of_inverse j.symm i.symm
  · rintro ⟨⟨P, rfl⟩, h⟩
    refine ⟨P.fullyDualizable, fun D hD => ?_⟩
    have hfd : C.monoidal.IsFullyDualizableObject D.pair.left := hD ▸ P.fullyDualizable
    obtain ⟨f, hf⟩ : ∃ f : P.dual.pair.left ⟶ D.pair.left, IsEquivalence f := by
      rw [hD]
      exact ⟨𝟙 _, IsEquivalence.id _⟩
    obtain ⟨t, -, ht⟩ := P.existsUnique_triv_isCompatible D hfd hf
    exact ⟨{ default := t, uniq := fun s => ht s (h P ⟨D, hfd, s⟩ rfl f hf) }⟩

end CategoryTheory.Bicategory.SymMonBicat
