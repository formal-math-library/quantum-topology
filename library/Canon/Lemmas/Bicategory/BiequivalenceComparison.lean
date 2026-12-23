/-
Two biequivalences out of one bicategory differ by a biequivalence.
-/
import Canon.Lemmas.Bicategory.DescendTransformation
import Canon.Lemmas.Bicategory.EquivalenceBiequivalence
import Canon.Lemmas.StatementNotions.HomomorphismStrings.Trifunctors

/-!
# Comparison of two biequivalences

Let `L` and `L'` be biequivalences from a bicategory `A` to `B` and to `C`.  There is a
homomorphism `E` from `B` to `C` whose composite with `L` is equivalent to `L'`.  It is a
biequivalence, and it is unique up to equivalence.

## Main result

* `CategoryTheory.Pseudofunctor.IsBiequivalence.exists_equivalent_comp_iff`
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B] {C : Type u₃}
  [Bicategory.{w₃, v₃} C]

/-- Equivalent homomorphisms have equivalent values. -/
theorem equivalent_obj {F G : A ⥤ᵖ B} (h : Bicategory.Equivalent (A ⥤ᵖ B) F G) (a : A) :
    Bicategory.Equivalent B (F.obj a) (G.obj a) :=
  let ⟨σ, _, ⟨u⟩, ⟨c⟩⟩ := h
  ⟨σ.app a, (TensorComparison.isEquivalence_app (.mkOfAdjointifyCounit u c) a).1⟩

/-- **Two biequivalences** out of one bicategory differ by a biequivalence, which is unique up to
equivalence. -/
theorem IsBiequivalence.exists_equivalent_comp_iff {L : A ⥤ᵖ B} {L' : A ⥤ᵖ C}
    (h : L.IsBiequivalence) (h' : L'.IsBiequivalence) : ∃ E : B ⥤ᵖ C, E.IsBiequivalence ∧
      ∀ F, Bicategory.Equivalent (A ⥤ᵖ C) (L.comp F) L' ↔ Bicategory.Equivalent (B ⥤ᵖ C) F E := by
  obtain ⟨G, hG, σ, σ', ⟨u⟩, ⟨c⟩⟩ := h.isEquivalence
  obtain ⟨χ, hχ⟩ : ∃ χ : L.comp (G.comp L') ⟶ L', ∀ a, Bicategory.IsEquivalence (χ.app a) := by
    suffices ∃ χ : (L.comp G).comp L' ⟶ (Pseudofunctor.id A).comp L',
        ∀ a, Bicategory.IsEquivalence (χ.app a) by
      rwa [comp_assoc, id_comp] at this
    exact ⟨.postWhisker σ' L', fun a => isEquivalence_map _
      (TensorComparison.isEquivalence_app (.mkOfAdjointifyCounit u c) a).2⟩
  refine ⟨G.comp L', .comp (IsEquivalence.isBiequivalence ⟨L, ⟨σ, σ', ⟨u⟩, ⟨c⟩⟩, hG⟩) h',
    fun F => ⟨fun ⟨M, M', ⟨u⟩, ⟨c⟩⟩ => ?_, fun ⟨τ, τ', ⟨u⟩, ⟨c⟩⟩ => ?_⟩⟩
  · obtain ⟨e, -⟩ := exists_equivalence_of_comp L h M χ
      (fun a => (TensorComparison.isEquivalence_app (.mkOfAdjointifyCounit u c) a).1) hχ
    exact ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  · exact StrongTrans.equivalent_of_app (.preWhisker L τ ≫ χ) fun a =>
      (TensorComparison.isEquivalence_app (.mkOfAdjointifyCounit u c) _).1.comp (hχ a)

end CategoryTheory.Pseudofunctor
