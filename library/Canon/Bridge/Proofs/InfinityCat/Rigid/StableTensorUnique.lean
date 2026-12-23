import Canon.Bridge.Proofs.InfinityCat.Rigid.StableTensor
import Canon.Lemmas.InfinityCat.CocontinuousYoneda
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Uniqueness of tensor products of presentable infinity-categories

A colimit-preserving functor between two tensor products of one pair that respects the exterior
products is an equivalence, for presentable infinity-categories and for the stable ones.  Being a
tensor product does not change along equivalences of the factors and of the target.

See more: Lurie, *Higher algebra*, Propositions 4.8.1.15 and 4.8.2.18.

## Main results

* `InfinityCat.IsPresentableTensorProduct.isEquivalence_of_comp`
* `InfinityCat.IsStableTensorProduct.isEquivalence_of_comp`
* `InfinityCat.isStableTensorProduct_iff_of_isEquivalence`: invariance.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- Let `P : K ⟶ T` and `P' : K ⟶ T'` be universal for the same maps to `T` and to `T'`.  Then a
colimit-preserving functor from `T` to `T'` that carries `P` to `P'` is an equivalence. -/
theorem isEquivalence_of_restrictsToEquivalence {K T T' : SSet.{u}} [Quasicategory T]
    [Quasicategory T'] {P : K ⟶ T} {P' : K ⟶ T'} {Q : Set (((ihom K).obj T) _⦋0⦌)}
    {Q' : Set (((ihom K).obj T') _⦋0⦌)}
    (h₁ : RestrictsToEquivalence P (cocontinuousMaps.{w} T T) Q)
    (h₂ : RestrictsToEquivalence P' (cocontinuousMaps.{w} T' T) Q)
    (h₃ : RestrictsToEquivalence P' (cocontinuousMaps.{w} T' T') Q')
    (hP : homVertexEquiv K T P ∈ Q) {φ : T ⟶ T'} (hφ : SSet.PreservesSmallColimits.{w} φ)
    (h : AreNaturallyEquivalent P' (P ≫ φ)) : IsEquivalence φ := by
  obtain ⟨R₁, hR₁, he₁⟩ := h₁
  obtain ⟨R₂, hR₂, he₂⟩ := h₂
  obtain ⟨R₃, hR₃, he₃⟩ := h₃
  obtain ⟨ψ, hψ, e⟩ := CocontinuousRestriction.exists_factor hR₂ he₂
    ((vertex_mem_fullSubcomplex_iff _).2 hP)
  refine ⟨inferInstance, inferInstance, ψ, ?_, ?_⟩
  · refine CocontinuousRestriction.areNaturallyEquivalent hR₁ he₁
      (PresentableObj.preservesSmallColimits_id T)
      (PresentableObj.preservesSmallColimits_comp hφ hψ) ?_
    rw [Category.comp_id, ← Category.assoc]
    exact e.symm.trans (h.comp_right ψ)
  · refine CocontinuousRestriction.areNaturallyEquivalent hR₃ he₃
      (PresentableObj.preservesSmallColimits_comp hψ hφ)
      (PresentableObj.preservesSmallColimits_id T') ?_
    rw [Category.comp_id, ← Category.assoc]
    exact (e.comp_right φ).trans h.symm

section

variable {C D T T' : SSet.{u}} {P : C ⊗ D ⟶ T} {P' : C ⊗ D ⟶ T'}

/-- A colimit-preserving functor between two tensor products of presentable infinity-categories of
one pair that respects the exterior products is an equivalence. -/
theorem IsPresentableTensorProduct.isEquivalence_of_comp (hP : IsPresentableTensorProduct.{w} P)
    (hP' : IsPresentableTensorProduct.{w} P') {φ : T ⟶ T'}
    (hφ : SSet.PreservesSmallColimits.{w} φ) (h : AreNaturallyEquivalent P' (P ≫ φ)) :
    IsEquivalence φ := by
  obtain ⟨⟨hT, hTp⟩, hPc, hu⟩ := id hP
  obtain ⟨⟨hT', hTp'⟩, -, hu'⟩ := id hP'
  exact isEquivalence_of_restrictsToEquivalence (hu T hT hTp) (hu' T hT hTp) (hu' T' hT' hTp')
    (show PreservesColimitsInEachVariable.{w} _ by rwa [Equiv.symm_apply_apply]) hφ h

/-- A colimit-preserving functor between two tensor products of presentable stable
infinity-categories of one pair that respects the exterior products is an equivalence. -/
theorem IsStableTensorProduct.isEquivalence_of_comp (hP : IsStableTensorProduct.{w} P)
    (hP' : IsStableTensorProduct.{w} P') {φ : T ⟶ T'} (hφ : SSet.PreservesSmallColimits.{w} φ)
    (h : AreNaturallyEquivalent P' (P ≫ φ)) : IsEquivalence φ := by
  obtain ⟨⟨hT, hTp⟩, hTs, hPc, hu⟩ := id hP
  obtain ⟨⟨hT', hTp'⟩, hTs', -, hu'⟩ := id hP'
  exact isEquivalence_of_restrictsToEquivalence (hu T hT hTp hTs) (hu' T hT hTp hTs)
    (hu' T' hT' hTp' hTs')
    (show PreservesColimitsInEachVariable.{w} _ by rwa [Equiv.symm_apply_apply]) hφ h

end

/-- Being a tensor product of presentable stable infinity-categories does not change along
equivalences of the factors and of the target. -/
theorem isStableTensorProduct_iff_of_isEquivalence {C C' D D' T T' : SSet.{u}} {E₀ : C ⟶ C'}
    (h₀ : IsEquivalence E₀) {E₁ : D ⟶ D'} (h₁ : IsEquivalence E₁) {e : T' ⟶ T}
    (he : IsEquivalence e) {P : C ⊗ D ⟶ T} {Q : C' ⊗ D' ⟶ T'}
    (h : AreNaturallyEquivalent ((E₀ ⊗ₘ E₁) ≫ Q ≫ e) P) :
    IsStableTensorProduct.{w} Q ↔ IsStableTensorProduct.{w} P := by
  obtain ⟨hC, hC', G₀, a₀, b₀⟩ := id h₀
  obtain ⟨hD, hD', G₁, a₁, b₁⟩ := id h₁
  obtain ⟨hT', hT, g, a, b⟩ := id he
  have hG₀ : IsEquivalence G₀ := ⟨hC', hC, E₀, b₀.symm, a₀.symm⟩
  have hG₁ : IsEquivalence G₁ := ⟨hD', hD, E₁, b₁.symm, a₁.symm⟩
  have hg : IsEquivalence g := ⟨hT, hT', e, b.symm, a.symm⟩
  have key : ∀ {A A' B B' S S' : SSet.{u}} [Quasicategory A] [Quasicategory A'] [Quasicategory B]
      [Quasicategory B'] [Quasicategory S] [Quasicategory S'] {F₀ : A ⟶ A'} {F₁ : B ⟶ B'}
      {f : S' ⟶ S} {R : A' ⊗ B' ⟶ S'} {R' : A ⊗ B ⟶ S}, IsEquivalence F₀ → IsEquivalence F₁ →
      IsEquivalence f → AreNaturallyEquivalent ((F₀ ⊗ₘ F₁) ≫ R ≫ f) R' →
      IsStableTensorProduct.{w} R → IsStableTensorProduct.{w} R' := by
    intro A A' B B' S S' _ _ _ _ _ _ F₀ F₁ f R R' k₀ k₁ k e' hR
    refine ((hR.precomp_equivalence_right k₁).precomp_equivalence
      k₀).comp_equivalence_of_areNaturallyEquivalent k ?_
    rw [MonoidalCategory.tensorHom_def] at e'
    simpa only [Category.assoc] using e'.symm
  refine ⟨key h₀ h₁ he h, key hG₀ hG₁ hg ?_⟩
  have e₁ := ((b₀.comp_left (fst C' D')).prod_lift (b₁.comp_left (snd C' D'))).comp_right Q
  have e₂ := ((h.comp_left (G₀ ⊗ₘ G₁)).comp_right g).symm
  have e₃ := a.symm.comp_left ((G₀ ⊗ₘ G₁) ≫ (E₀ ⊗ₘ E₁) ≫ Q)
  simp only [Category.comp_id, Category.assoc] at e₁ e₂ e₃
  refine (e₂.trans e₃).trans ?_
  simpa using e₁

end InfinityCat
