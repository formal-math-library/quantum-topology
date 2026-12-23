import Canon.Lemmas.ComplementaryLemmas.CompactProjective.Dual
import Canon.Lemmas.ComplementaryLemmas.CompactProjective.Point

/-!
# Compact projective objects of the base are the dualizable ones

Let `V` be a closed braided monoidal category, enriched over itself. The enriched hom-functor out of
`x` preserves small weighted colimits exactly if `x` has a dual.
-/

universe w u

open CategoryTheory MonoidalCategory MonoidalClosed

namespace ComplementaryLemmas.CompactProjective

attribute [local instance] MonoidalClosed.enrichedCategorySelf

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]

/-- Composition in `V`, written with the maps out of tensor products. -/
theorem uncurry_tensorHom_eComp {x y z a b : V} (f : a ⟶ (ihom x).obj y) (g : b ⟶ (ihom y).obj z) :
    uncurry ((f ⊗ₘ g) ≫ eComp V x y z) = (α_ x a b).inv ≫ uncurry f ▷ b ≫ uncurry g := by
  rw [uncurry_natural_left, enrichedCategorySelf_comp, MonoidalClosed.comp_eq, uncurry_curry,
    compTranspose_eq, uncurry_eq f, uncurry_eq g]
  simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight]
  rw [associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
    whisker_exchange_assoc]
  rfl

/-- The tensor product is a copower in `V`. -/
theorem isTensor_of_isIso_uncurry {v y t : V} (e : v ⟶ (ihom y).obj t) [IsIso (uncurry e)] :
    Enriched.IsTensor (V := V) v y t e := by
  intro A n μ
  refine ⟨curry (inv (uncurry e) ▷ A ≫ (α_ y v A).hom ≫ uncurry μ), ?_, fun g hg => ?_⟩
  · refine uncurry_injective ((uncurry_tensorHom_eComp _ _).trans ?_)
    rw [uncurry_curry, ← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id_assoc]
  · refine uncurry_injective ?_
    rw [← hg, uncurry_curry]
    refine Eq.symm ((_ ≫= (_ ≫= uncurry_tensorHom_eComp e g)).trans ?_)
    rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight,
      Category.id_comp]

omit [MonoidalClosed V] in
/-- Let `ε : x ⊗ d ⟶ 1` be a pairing that determines the maps to `d`. If a map `η : 1 ⟶ d ⊗ x`
satisfies one of the two triangle identities, it satisfies the other, so `d` is a dual of `x`. -/
theorem nonempty_hasLeftDual_of_triangle {x d : V} (ε : x ⊗ d ⟶ 𝟙_ V)
    (hε : ∀ f g : 𝟙_ V ⊗ d ⟶ d, x ◁ f ≫ ε = x ◁ g ≫ ε → f = g) (η : 𝟙_ V ⟶ d ⊗ x)
    (h : x ◁ η ≫ (α_ _ _ _).inv ≫ ε ▷ x = (ρ_ x).hom ≫ (λ_ x).inv) :
    Nonempty (HasLeftDual x) := by
  refine ⟨@HasLeftDual.mk _ _ _ _ d {
    coevaluation' := η
    evaluation' := ε
    coevaluation_evaluation' := h
    evaluation_coevaluation' := ?_ }⟩
  rw [← cancel_mono (ρ_ d).hom]
  refine hε _ _ ?_
  calc x ◁ ((η ▷ d ≫ (α_ d x d).hom ≫ d ◁ ε) ≫ (ρ_ d).hom) ≫ ε
    _ = 𝟙 _ ⊗≫ x ◁ η ▷ d ⊗≫ ((x ⊗ d) ◁ ε ≫ ε ▷ 𝟙_ V) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (x ◁ η ≫ (α_ _ _ _).inv ≫ ε ▷ x) ▷ d ⊗≫ ε := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [h]; monoidal

/-- If the enriched hom-functor out of an object `x` of `V` preserves small weighted colimits, then
`x` has a dual. -/
theorem nonempty_hasLeftDual [BraidedCategory V] {x : V}
    (h : PreservesWeightedColimits (closedEnrichedCoyoneda V x)) : Nonempty (HasLeftDual x) := by
  have : IsIso (uncurry (curry (λ_ x).hom)) := by rw [uncurry_curry]; infer_instance
  have h₁ : IsIso ((𝟙 ((ihom x).obj (𝟙_ V)) ⊗ₘ curry (λ_ x).hom) ≫ eComp V x (𝟙_ V) x) := by
    rw [id_tensorHom]
    exact isIso_of_preservesWeightedColimits h _ (isTensor_of_isIso_uncurry _)
  refine nonempty_hasLeftDual_of_triangle (uncurry (𝟙 ((ihom x).obj (𝟙_ V))))
    (fun f g hfg => uncurry_injective ?_) (MonoidalClosed.id x ≫ inv ((𝟙 ((ihom x).obj (𝟙_ V)) ⊗ₘ
      curry (λ_ x).hom) ≫ eComp V x (𝟙_ V) x)) ?_
  · rwa [Copower.whiskerLeft_uncurry_id, Copower.whiskerLeft_uncurry_id] at hfg
  · rw [← cancel_mono (λ_ x).hom, Category.assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    have h₂ := uncurry_tensorHom_eComp (𝟙 ((ihom x).obj (𝟙_ V))) (curry (λ_ x).hom)
    rw [uncurry_curry] at h₂
    rw [← h₂, ← uncurry_natural_left, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      MonoidalClosed.id_eq, uncurry_curry]

/-- In a closed braided monoidal category, enriched over itself, the enriched hom-functor out of `x`
preserves small weighted colimits exactly if `x` has a dual. -/
theorem preservesWeightedColimits_iff_hasLeftDual [BraidedCategory V] (x : V) :
    PreservesWeightedColimits (closedEnrichedCoyoneda V x) ↔ Nonempty (HasLeftDual x) :=
  ⟨nonempty_hasLeftDual, fun ⟨_⟩ => preservesWeightedColimits_of_hasLeftDual x⟩

end ComplementaryLemmas.CompactProjective
