import Canon.DGGPR.StateSpace.Proofs.RedToBlue.LastPair

/-!
# The value of a coupon that makes the last pair of a cut row

Followed by the legs of the coend, the coupon that makes the last pair of a cut row acts as one
morphism between the powers of the coend, for all labels of the row. This morphism adds one more
factor to a power of an element.

## Main results

* `DGGPR.exists_eval_lastPair`
-/

open CategoryTheory MonoidalCategory Lyubashenko

universe v u

noncomputable section

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- **The value of the coupon that makes the last pair.** -/
theorem exists_eval_lastPair (θ : 𝟭 C ≅ 𝟭 C) (Λ : 𝟙_ C ⟶ F) (V : C) (m : ℕ) :
    ∃ g : BraidRep.tensorPow F m ⊗ V ⟶ BraidRep.tensorPow F (m + 1) ⊗ V,
      (λ_ V).inv ≫ powPoint Λ m ▷ V ≫ g = (λ_ V).inv ≫ powPoint Λ (m + 1) ▷ V ∧
      ∀ (y : Fin (m + 1) → C)
        (c : V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => y (Fin.last m)) V)),
        c ≫ bottomLegs i 1 (fun _ => y (Fin.last m)) V = (λ_ V).inv ≫ powPoint Λ 1 ▷ V →
          RibbonDiagramB.eval θ (lastPair m y c) ≫ bottomLegs i (m + 1) y V =
            bottomLegs i m (fun j => y j.castSucc) V ≫ g := by
  induction m with
  | zero =>
    refine ⟨powPoint Λ 1 ▷ V, congrArg ((λ_ V).inv ≫ ·) ?_, fun y c hc => hc⟩
    exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)
  | succ m ih =>
    obtain ⟨g, hg, h⟩ := ih
    rw [cancel_epi] at hg
    -- one more tensor factor on the left
    have key₁ {T T' : C} (p : 𝟙_ C ⟶ T) (p' : 𝟙_ C ⟶ T') (g : T ⊗ V ⟶ T' ⊗ V)
        (h : p ▷ V ≫ g = p' ▷ V) : ((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ p)) ▷ V ≫
          (α_ F T V).hom ≫ F ◁ g ≫ (α_ F T' V).inv = ((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ p')) ▷ V := by
      rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
      calc
        _ = 𝟙 _ ⊗≫ Λ ▷ V ⊗≫ F ◁ (p ▷ V ≫ g) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [h]; monoidal
    have key₂ {A X Y T T' : C} (f : A ⟶ F) (e : X ⟶ Y) (b : X ⟶ T ⊗ V) (b' : Y ⟶ T' ⊗ V)
        (g : T ⊗ V ⟶ T' ⊗ V) (h : e ≫ b' = b ≫ g) :
        (𝟙 A ⊗ₘ e) ≫ (f ⊗ₘ b') ≫ (α_ F T' V).inv =
          ((f ⊗ₘ b) ≫ (α_ F T V).inv) ≫ (α_ F T V).hom ≫ F ◁ g ≫ (α_ F T' V).inv := by
      rw [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, h, Category.assoc,
        Iso.inv_hom_id_assoc, ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
        Category.comp_id]
    exact ⟨(α_ F (BraidRep.tensorPow F m) V).hom ≫ F ◁ g ≫
      (α_ F (BraidRep.tensorPow F (m + 1)) V).inv, congrArg ((λ_ V).inv ≫ ·) (key₁ _ _ g hg),
      fun y c hc => key₂ _ _ _ _ g (h (fun j => y j.succ) c hc)⟩

end DGGPR

end
