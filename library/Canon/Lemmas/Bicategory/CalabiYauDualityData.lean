/-
The bigroupoid of Calabi–Yau objects does not depend on the duality data.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.Lemmas.Bicategory.CalabiYauGroupoid
import Mathlib.CategoryTheory.Bicategory.InducedBicategory

/-!
# Calabi–Yau objects with one Serre automorphism for each object

A Calabi–Yau object of the library carries the duality data from which its Serre automorphism is
formed.  Choose duality data for every fully dualizable object `x` of `C`, and so one Serre
automorphism `S_x` of `x`.  The pairs `(x, λ)` of a fully dualizable object `x` and an invertible
2-cell `λ : S_x ⇒ 1_x`, with the same 1-cells and 2-cells, form a bicategory that is biequivalent
to the bigroupoid of all Calabi–Yau objects.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.SymMonBicat

variable {C : SymMonBicat.{w, v, u}}

/-- **The duality data that a Calabi–Yau object carries do not matter.**  Let `D` choose duality
data for every fully dualizable object `x`.  The bicategory whose objects are the pairs of a fully
dualizable object `x` and a trivialisation of the Serre automorphism that `D x` gives is
biequivalent to the bigroupoid `calabiYauBicategory C`, by the inclusion, which is the identity on
1-cells and 2-cells. -/
theorem isBiequivalence_forget_calabiYauBicategory
    (D : {x // C.monoidal.IsFullyDualizableObject x} → C.AdjointDualPair)
    (hD : ∀ x, (D x).pair.left = x) :
    (@InducedBicategory.forget (Σ x, (D x).serre ≅ 𝟙 (D x).pair.left) C.CalabiYauObject
      (calabiYauBicategory C) fun P =>
        ⟨D P.1, (hD P.1).symm ▸ P.1.2, P.2⟩).toPseudofunctor.IsBiequivalence := by
  refine ⟨fun Y => ?_, fun P Q => ?_⟩
  · let x : {x // C.monoidal.IsFullyDualizableObject x} := ⟨Y.dual.pair.left, Y.fullyDualizable⟩
    have hx : C.monoidal.IsFullyDualizableObject (D x).pair.left := (hD x).symm ▸ x.2
    have key : ∀ y : C, (D x).pair.left = y → ∃ f : y ⟶ (D x).pair.left, IsEquivalence f := by
      rintro _ rfl
      exact ⟨𝟙 _, IsEquivalence.id _⟩
    obtain ⟨f, hf⟩ := key Y.dual.pair.left (hD x)
    obtain ⟨t, ht, -⟩ := CalabiYauObject.existsUnique_triv_isCompatible Y (D x) hx hf
    let F : Y ⟶ (⟨D x, hx, t⟩ : C.CalabiYauObject) :=
      ⟨f, (isEquivalence_iff_exists_equivalence f).1 hf, ht⟩
    obtain ⟨e, -⟩ := (isEquivalence_iff_exists_equivalence F).1 (calabiYau_isEquivalence F)
    exact ⟨⟨x, t⟩, ⟨e.symm⟩⟩
  · exact
      { faithful := ⟨fun h => InducedBicategory.hom₂_ext h⟩
        full := ⟨fun η => ⟨⟨η⟩, rfl⟩⟩
        essSurj := ⟨fun f => ⟨InducedBicategory.mkHom f, ⟨Iso.refl _⟩⟩⟩ }

end CategoryTheory.Bicategory.SymMonBicat
