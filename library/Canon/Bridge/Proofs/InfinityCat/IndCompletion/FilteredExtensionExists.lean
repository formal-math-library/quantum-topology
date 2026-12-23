import Canon.Bridge.Proofs.InfinityCat.Dualisable.RightExactRestriction
import Canon.Bridge.Proofs.InfinityCat.IndExtension.Segal
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.RightComplete.Restriction

/-!
# Extensions from an abstract Ind-completion exist

An Ind-completion of an infinity-category restricts along an equivalence to an Ind-completion.
So when the source is equivalent to a small infinity-category, every functor from it to an
infinity-category with small filtered colimits has an extension that preserves them.

See more: Lurie, *Higher topos theory*, Propositions 5.3.5.10 and 5.3.5.11.

## Main results

* `InfinityCat.IsEquivalence.exists_vertexIso_app`: equivalences are essentially surjective.
* `InfinityCat.IsIndCompletion.equivalence_comp`: restriction along an equivalence.
* `InfinityCat.IsIndCompletion.exists_isFilteredExtension`: the extension.
-/

universe w u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite SSet
open scoped Cardinal

namespace InfinityCat

/-- An equivalence is essentially surjective. -/
theorem IsEquivalence.exists_vertexIso_app {X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsEquivalence F)
    (y : Y _⦋0⦌) : ∃ x, Y.VertexIso (F.app _ x) y := by
  obtain ⟨hX, hY, G, -, h⟩ := hF
  exact ⟨G.app _ y, vertexIso_app_of_areNaturallyEquivalent h y⟩

/-- An Ind-completion restricted along an equivalence is an Ind-completion. -/
theorem IsIndCompletion.equivalence_comp {A B D : SSet.{u}} {j : B ⟶ D}
    (hj : IsIndCompletion.{w} j) {e : A ⟶ B} (he : IsEquivalence e) :
    IsIndCompletion.{w} (e ≫ j) := by
  obtain ⟨hB, hD, hcol, -⟩ := id hj
  have : Quasicategory A := he.1
  have : Quasicategory B := hB
  have : Quasicategory D := hD
  obtain ⟨hff, hcpt, hgen⟩ := hj.generators_equivalence_comp he
  exact ⟨he.1, hD, hcol, hff.toQuasicategory, hcpt, fun P hP hcl x =>
    hgen P (by rintro _ ⟨a, rfl⟩; exact hP a) hcl x⟩

variable {C D E : SSet.{w + 1}}

/-- **Existence of extensions.** A functor from the generators of an Ind-completion of an
essentially small infinity-category to one with small filtered colimits extends preserving
them. -/
theorem IsIndCompletion.exists_isFilteredExtension {j : C ⟶ D} (hj : IsIndCompletion.{w} j)
    {J : SSet.{w + 1}} [∀ n, Small.{w} (J.obj n)] {φ : J ⟶ C} (hφ : IsEquivalence φ)
    [Quasicategory E] (hE : HasFilteredColimits.{w} E) (f : C ⟶ E) :
    ∃ F : D ⟶ E, IsFilteredExtension.{w} j f F := by
  obtain ⟨hJ, hC, ψ, -, hψ⟩ := id hφ
  have : Quasicategory J := hJ
  have : Quasicategory C := hC
  have : Quasicategory D := hj.snd.fst
  obtain ⟨v, hv⟩ := ((hj.equivalence_comp hφ).isEquivalence_restriction hE).exists_vertexIso_app
    (homVertexEquiv J E (φ ≫ f))
  obtain ⟨F, hF, hF'⟩ : ∃ F : D ⟶ E, PreservesFilteredColimits.{w} F ∧
      AreNaturallyEquivalent ((φ ≫ j) ≫ F) (φ ≫ f) := by
    refine ⟨homOfVertex v.1, (vertex_mem_fullSubcomplex_iff _).1 v.2,
      areNaturallyEquivalent_iff_vertexIso.2 ?_⟩
    refine (congrArg (fun a => VertexIso _ a _) ?_).mp hv
    apply (homVertexEquiv _ E).symm.injective
    rw [Equiv.symm_apply_apply]
    exact RightCompleteness.homOfVertex_pre (φ ≫ j) v.1
  refine ⟨F, hF, ?_⟩
  have h₁ := hF'.comp_left ψ
  have h₂ := hψ.comp_right (j ≫ F)
  have h₃ := hψ.comp_right f
  simp only [Category.assoc, Category.id_comp] at h₁ h₂ h₃
  exact (h₂.symm.trans h₁).trans h₃

end InfinityCat
