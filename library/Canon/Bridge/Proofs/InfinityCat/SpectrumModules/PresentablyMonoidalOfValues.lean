import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.Proofs.TensorInvariance
import Canon.Lemmas.InfinityCat.RelativeTensor.Restriction
import Canon.Lemmas.InfinityCat.TensorAdjunction
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Presentably symmetric monoidal structures from values of a diagram

Let `C` be symmetric monoidal with fibres equivalent to given infinity-categories, such that
functors associated to the edges into `{*, 1}` correspond to given ones.  If the value at
`{*, 1}` is presentable and the given binary functor preserves small colimits in each variable,
`C` is presentably symmetric monoidal.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.isPresentablySymmetricMonoidal_of_values`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace SymmetricMonoidalInfinityCategory

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The criterion. -/
theorem isPresentablySymmetricMonoidal_of_values [Quasicategory (underlying C.proj : SSet.{u})]
    {V₂ V₁ : SSet.{u}} [Quasicategory V₁] [Quasicategory V₂] (hV : IsPresentable.{w} V₁)
    (ε₂ : V₂ ⟶ (fibre C.proj (NFin.pt 2) : SSet.{u}))
    (ε₁ : V₁ ⟶ (underlying C.proj : SSet.{u})) (hε₁ : IsEquivalence ε₁)
    (r : Fin 2 → (V₂ ⟶ V₁)) (φ : V₂ ⟶ V₁)
    (hr : ∀ i F, IsAssociatedFunctor C.proj (NFin.rho 2 i) F →
      AreNaturallyEquivalent (ε₂ ≫ F) (r i ≫ ε₁))
    (hφ : ∀ F, IsAssociatedFunctor C.proj (NFin.fold 2) F →
      AreNaturallyEquivalent (ε₂ ≫ F) (φ ≫ ε₁))
    (hm : ∀ m : V₁ ⊗ V₁ ⟶ V₁, AreNaturallyEquivalent (lift (r 0) (r 1) ≫ m) φ →
      PreservesColimitsInEachVariable.{w} m) :
    C.IsPresentablySymmetricMonoidal.{w} := by
  have hU : IsPresentable.{w} (underlying C.proj : SSet.{u}) := hε₁.isPresentable_iff.1 hV
  refine ⟨⟨inferInstance, hU⟩, fun T hT => ?_⟩
  have hmain := C.areNaturallyEquivalent_of_isTensorProduct ε₂ ε₁ r φ hr hφ hT
  obtain ⟨-, -, G, h₁, h₂⟩ := id hε₁
  have hG : IsEquivalence G := ⟨inferInstance, inferInstance, ε₁, h₂.symm, h₁.symm⟩
  -- the tensor product read on `V₁`
  let m : V₁ ⊗ V₁ ⟶ V₁ := (ε₁ ⊗ₘ ε₁) ≫ T ≫ G
  have hm' : AreNaturallyEquivalent (lift (r 0) (r 1) ≫ m) φ := by
    have := (hmain.comp_right G).trans (by
      simpa only [Category.assoc, Category.comp_id] using (h₁.symm.comp_left φ))
    simpa only [m, Category.assoc] using this
  have key : AreNaturallyEquivalent ((G ⊗ₘ G) ≫ m ≫ ε₁) T := by
    have e₁ : AreNaturallyEquivalent ((G ≫ ε₁) ⊗ₘ (G ≫ ε₁))
        (𝟙 ((underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}))) := by
      have := (h₂.comp_left (fst (underlying C.proj : SSet.{u}) (underlying C.proj : SSet.{u}))).prod_lift
        (h₂.comp_left (snd (underlying C.proj : SSet.{u}) (underlying C.proj : SSet.{u})))
      simp only [Category.comp_id, lift_fst_snd] at this
      rwa [lift_fst_comp_snd_comp] at this
    have e₂ := (e₁.comp_right (T ≫ G ≫ ε₁)).trans
      ((h₂.comp_left T).comp_left (𝟙 _))
    simpa only [m, ← tensorHom_comp_tensorHom, Category.assoc, Category.id_comp, Category.comp_id]
      using e₂
  have hGc : SSet.PreservesSmallColimits.{w} G := hG.preservesSmallColimits
  have hGG : (G ⊗ₘ G) ≫ m ≫ ε₁ = (G ▷ _) ≫ (_ ◁ G) ≫ m ≫ ε₁ := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc]
  refine PreservesColimitsInEachVariable.of_areNaturallyEquivalent
    (fun _ hK => hU.hasColimitsOfShape hK) ?_ key
  rw [hGG]
  exact (((hm m hm').comp hε₁.preservesSmallColimits).whiskerLeft_comp hGc).whiskerRight_comp hGc

end SymmetricMonoidalInfinityCategory

end InfinityCat
