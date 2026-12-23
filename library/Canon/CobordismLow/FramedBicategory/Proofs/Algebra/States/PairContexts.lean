/-
Morphisms from one and from two pairs of letters in the presence of twists.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.TwistedComposites
import Canon.Other.Proofs.Lemmas.Category.Monoidal.PairContexts

/-!
# Morphisms from two pairs of twisted letters

In a symmetric monoidal category with zigzag elbows on two different letters, every morphism into
the pair or out of it is an elbow followed or preceded by an endomorphism of one letter. A matching
of two pairs of letters which may carry twists removes the pairs separately, by two morphisms into
the unit, or removes the inner letters turned and the outer ones afterwards.

## Main results

* `CobordismLow.TwistedComposites.exists_eq_coev`, `exists_eq_coev_first`, `exists_eq_ev`.
* `CobordismLow.TwistedComposites.IsMatching.exists_pull`: some pair is removed first.
* `CobordismLow.TwistedComposites.IsMatching.eq_separate_or_crossed`: two pairs.
-/

namespace CobordismLow.TwistedComposites

open CategoryTheory MonoidalCategory Canon.MonoidalElbows

universe v u o

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

section Transposes

variable {A B : C} {e : A ⊗ B ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ B}

/-- A morphism into a product with the first object is the coevaluation followed by a morphism of
the second. -/
theorem exists_eq_coev (h : IsZigzag e c) {W : C} (ψ : 𝟙_ C ⟶ A ⊗ W) :
    ∃ m : B ⟶ W, ψ = c ≫ A ◁ m := by
  let : ExactPairing B A := h.exactPairing
  let : ExactPairing A B := BraidedCategory.exactPairing_swap B A
  have hη : η_ A B = c := by
    change (c ≫ (β_ A B).hom) ≫ (β_ A B).inv = c
    simp
  refine ⟨(ρ_ B).inv ≫ (tensorLeftHomEquiv (𝟙_ C) A B W).symm ψ, ?_⟩
  conv_lhs => rw [← (tensorLeftHomEquiv (𝟙_ C) A B W).apply_symm_apply ψ]
  rw [← hη]
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  monoidal

/-- A morphism into the pair is the coevaluation followed by an endomorphism of the first
object. -/
theorem exists_eq_coev_first (h : IsZigzag e c) (ψ : 𝟙_ C ⟶ A ⊗ B) :
    ∃ f : A ⟶ A, ψ = c ≫ f ▷ B := by
  let : ExactPairing B A := h.exactPairing
  let : ExactPairing A B := BraidedCategory.exactPairing_swap B A
  have hη : η_ A B = c := by
    change (c ≫ (β_ A B).hom) ≫ (β_ A B).inv = c
    simp
  refine ⟨(λ_ A).inv ≫ (tensorRightHomEquiv (𝟙_ C) A B A).symm ψ, ?_⟩
  conv_lhs => rw [← (tensorRightHomEquiv (𝟙_ C) A B A).apply_symm_apply ψ]
  rw [← hη]
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  monoidal

/-- A morphism from the pair to the unit is an endomorphism of the first object followed by the
evaluation. -/
theorem exists_eq_ev (h : IsZigzag e c) (φ : A ⊗ B ⟶ 𝟙_ C) :
    ∃ f : A ⟶ A, φ = f ▷ B ≫ e := by
  let : ExactPairing B A := h.exactPairing
  have hε : ε_ B A = e := rfl
  refine ⟨tensorRightHomEquiv A B A (𝟙_ C) φ ≫ (λ_ A).hom, ?_⟩
  conv_lhs => rw [← (tensorRightHomEquiv A B A (𝟙_ C)).symm_apply_apply φ]
  rw [← hε]
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  monoidal

omit [SymmetricCategory C] in
/-- A morphism of the first factor before the evaluation changes the evaluation. -/
theorem whiskerRight_comp_evFirst (E : A ⊗ B ⟶ 𝟙_ C) (f : A ⟶ A) (X : C) :
    f ▷ (B ⊗ X) ≫ evFirst E X = evFirst (f ▷ B ≫ E) X := by
  simp [evFirst]

omit [SymmetricCategory C] in
/-- A morphism of the second factor before the evaluation changes the evaluation. -/
theorem whiskerLeft_comp_evFirst (E : A ⊗ B ⟶ 𝟙_ C) (g : B ⟶ B) (X : C) :
    A ◁ g ▷ X ≫ evFirst E X = evFirst (A ◁ g ≫ E) X := by
  simp [evFirst]

/-- The first letter evaluated with the fourth and the second with the third: the inner pair may
be removed first. -/
theorem crossed_pulls (E E' : A ⊗ B ⟶ 𝟙_ C) (X : C) :
    A ◁ (B ◁ swap A B X ≫ swap B B (A ⊗ X)) ≫ evFirst E (B ⊗ (A ⊗ X)) ≫
        swap B A X ≫ evFirst E' X =
      A ◁ swap B A (B ⊗ X) ≫ A ◁ evFirst E' (B ⊗ X) ≫ evFirst E X := by
  have key : B ◁ swap A B X ≫ swap B B (A ⊗ X) ≫ B ◁ (swap B A X ≫ evFirst E' X) =
      swap B A (B ⊗ X) ≫ evFirst E' (B ⊗ X) := by
    rw [MonoidalCategory.whiskerLeft_comp, whiskerLeft_evFirst, reassoc_of% swap_braid B B A X,
      ← MonoidalCategory.whiskerLeft_comp_assoc, swap_swap, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc A, swap_swap,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [← evFirst_naturality E (swap B A X ≫ evFirst E' X)]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, key]

end Transposes

section Pairs

variable {O : Type o} {obj : O → C} {a b : O} {S : ∀ x, (obj x ⟶ obj x) → Prop}
  {e : obj a ⊗ obj b ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ obj a ⊗ obj b}

/-- A twist before bringing a letter to the front is a twist behind it. -/
theorem exists_twist_of_pull {x : O} {L L' : List O} (P : Pull x L L')
    {τ : nest obj L ⟶ nest obj L} (hτ : IsTwist obj S τ) :
    ∃ τ', IsTwist obj S τ' ∧ τ ≫ P.hom obj = P.hom obj ≫ τ' := by
  induction P with
  | head => exact ⟨τ, hτ, by simp⟩
  | @cons y L L' P ih =>
    have key : ∀ τ₂ : nest obj (y :: x :: L') ⟶ nest obj (y :: x :: L'), IsTwist obj S τ₂ →
        ∃ τ' : nest obj (x :: y :: L') ⟶ nest obj (x :: y :: L'), IsTwist obj S τ' ∧
          τ₂ ≫ swap (obj y) (obj x) (nest obj L') =
          swap (obj y) (obj x) (nest obj L') ≫ τ' := fun τ₂ h₂ ↦ by
      obtain ⟨τ', h', e'⟩ := exists_twist_of_isExchange (IsExchange.swap x y L') h₂
      refine ⟨τ', h', ?_⟩
      rw [← swap_swap_assoc (obj y) (obj x) (nest obj L')
        (τ₂ ≫ swap (obj y) (obj x) (nest obj L')), reassoc_of% e', swap_swap, Category.comp_id]
    cases hτ with
    | @front _ h hh _ =>
      obtain ⟨τ', h', e'⟩ := key _ (.front hh _)
      exact ⟨τ', h', by rw [Category.assoc, ← e', whisker_exchange_assoc]⟩
    | cons _ hτ =>
      obtain ⟨τ₁, h₁, e₁⟩ := ih hτ
      obtain ⟨τ', h', e'⟩ := key _ (.cons y h₁)
      exact ⟨τ', h', by
        rw [Category.assoc, ← e', ← MonoidalCategory.whiskerLeft_comp_assoc, e₁,
          MonoidalCategory.whiskerLeft_comp_assoc]⟩

/-- A matching of at least one letter removes some pair first, by a twisted evaluation. -/
theorem IsMatching.exists_pull {L : List O} {g : nest obj L ⟶ 𝟙_ C}
    (h : IsMatching obj S e c g) (hL : L ≠ []) :
    ∃ (L₀ L' : List O) (P : Pull a L L₀) (Q : Pull b L₀ L') (E : obj a ⊗ obj b ⟶ 𝟙_ C)
      (g' : nest obj L' ⟶ 𝟙_ C), IsMatching obj S e c g' ∧
        g = P.hom obj ≫ obj a ◁ Q.hom obj ≫ evFirst E (nest obj L') ≫ g' := by
  induction h with
  | nil => exact absurd rfl hL
  | loop hf _ ih =>
    obtain ⟨L₀, L', P, Q, E, g', hg', rfl⟩ := ih hL
    exact ⟨L₀, L', P, Q, E, _, hg'.loop hf, by simp⟩
  | @ev L g hg _ => exact ⟨_, _, .head _, .head _, e, g, hg, by simp [Pull.hom]⟩
  | @exchange L L₁ p g hp hg ih =>
    have hL₁ : L₁ ≠ [] := fun e₁ ↦ hL (List.length_eq_zero_iff.1 (by
      rw [hp.length_eq, e₁]; rfl))
    obtain ⟨L₀, L', P, Q, E, g', hg', rfl⟩ := ih hL₁
    obtain ⟨M₀, P', π₁, hπ₁, e₁⟩ := (hp.comp P.isExchange).factor
    obtain ⟨M₁, Q', π₂, hπ₂, e₂⟩ := (hπ₁.comp Q.isExchange).factor
    refine ⟨M₀, M₁, P', Q', E, π₂ ≫ g', hg'.exchange hπ₂, ?_⟩
    rw [reassoc_of% e₁, ← MonoidalCategory.whiskerLeft_comp_assoc, e₂,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, evFirst_naturality_assoc]
  | @twist L τ g hτ _ ih =>
    obtain ⟨L₀, L', P, Q, E, g', hg', rfl⟩ := ih hL
    obtain ⟨τ₁, h₁, e₁⟩ := exists_twist_of_pull P hτ
    rw [reassoc_of% e₁]
    cases h₁ with
    | @front _ h hh _ =>
      refine ⟨L₀, L', P, Q, h ▷ obj b ≫ E, g', hg', ?_⟩
      rw [← whisker_exchange_assoc, reassoc_of% whiskerRight_comp_evFirst E h]
    | cons _ h₁ =>
      obtain ⟨τ₂, h₂, e₂⟩ := exists_twist_of_pull Q h₁
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, e₂,
        MonoidalCategory.whiskerLeft_comp_assoc]
      cases h₂ with
      | @front _ h hh _ =>
        exact ⟨L₀, L', P, Q, obj a ◁ h ≫ E, g', hg', by
          rw [reassoc_of% whiskerLeft_comp_evFirst E h]⟩
      | cons _ h₂ =>
        exact ⟨L₀, L', P, Q, E, _, hg'.twist h₂, by rw [evFirst_naturality_assoc]⟩

variable (hab : a ≠ b)

include hab in
/-- A matching of one pair is a morphism from the pair to the unit. -/
theorem IsMatching.exists_eq_evFirst {g : nest obj [a, b] ⟶ 𝟙_ C}
    (h : IsMatching obj S e c g) :
    ∃ E : obj a ⊗ obj b ⟶ 𝟙_ C, g = evFirst E (nest obj []) := by
  obtain ⟨L₀, L', P, Q, E, g', -, rfl⟩ := h.exists_pull (by simp)
  cases P with
  | head =>
    cases Q with
    | head =>
      exact ⟨E ≫ g', by simp [Pull.hom, evFirst, unitors_equal]⟩
    | cons _ Q => cases Q
  | cons _ P =>
    cases P with
    | head => exact absurd rfl hab
    | cons _ P => cases P

include hab in
/-- A matching of two pairs removes them separately, or the inner letters and then the outer. -/
theorem IsMatching.eq_separate_or_crossed {g : nest obj [a, b, a, b] ⟶ 𝟙_ C}
    (h : IsMatching obj S e c g) :
    ∃ E E' : obj a ⊗ obj b ⟶ 𝟙_ C,
      g = evFirst E (nest obj [a, b]) ≫ evFirst E' (nest obj []) ∨
      g = obj a ◁ swap (obj b) (obj a) (nest obj [b]) ≫ obj a ◁ evFirst E' (nest obj [b]) ≫
        evFirst E (nest obj []) := by
  obtain ⟨L₀, L', P, Q, E, g', hg', rfl⟩ := h.exists_pull (by simp)
  cases P with
  | head =>
    cases Q with
    | head =>
      obtain ⟨E', rfl⟩ := hg'.exists_eq_evFirst hab
      exact ⟨E, E', .inl (by simp [Pull.hom])⟩
    | cons _ Q =>
      cases Q with
      | head => exact absurd rfl hab
      | cons _ Q =>
        cases Q with
        | head =>
          obtain ⟨E', he⟩ := (hg'.exchange (IsExchange.swap a b [])).exists_eq_evFirst hab
          refine ⟨E, E', .inr ?_⟩
          have : g' = swap (obj b) (obj a) (nest obj []) ≫ evFirst E' (nest obj []) := by
            rw [← he, swap_swap_assoc]
          rw [this]
          simp only [Pull.hom, MonoidalCategory.whiskerLeft_id, Category.id_comp]
          exact crossed_pulls E E' (nest obj [])
        | cons _ Q => cases Q
  | cons _ P =>
    cases P with
    | head => exact absurd rfl hab
    | cons _ P =>
      cases P with
      | head =>
        cases Q with
        | head => exact absurd rfl hab
        | cons _ Q =>
          cases Q with
          | head =>
            obtain ⟨E', rfl⟩ := hg'.exists_eq_evFirst hab
            refine ⟨E', E, .inr ?_⟩
            simp only [Pull.hom, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc]
            rw [whiskerLeft_evFirst E (obj a) (obj b ⊗ 𝟙_ C)]
            simp
          | cons _ Q =>
            cases Q with
            | head =>
              obtain ⟨E', rfl⟩ := hg'.exists_eq_evFirst hab
              refine ⟨E', E, .inl ?_⟩
              simp only [Pull.hom, MonoidalCategory.whiskerLeft_id, Category.id_comp,
                MonoidalCategory.whiskerLeft_comp, Category.assoc]
              conv_rhs => rw [← evFirst_naturality E' (evFirst E (nest obj [])),
                whiskerLeft_evFirst E (obj b)]
              simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
              conv_rhs => rw [reassoc_of% whiskerLeft_evFirst E (obj a)]
              rw [swap_naturality_assoc]
            | cons _ Q => cases Q
      | cons _ P =>
        cases P with
        | head => exact absurd rfl hab
        | cons _ P => cases P

end Pairs

section Readings

variable {A B : C}

omit [SymmetricCategory C] in
/-- A morphism from two pairs, read on the list of their letters, removes them separately. -/
theorem eq_separate_of_reading (K : (A ⊗ B) ⊗ (A ⊗ B) ⟶ 𝟙_ C) (E E' : A ⊗ B ⟶ 𝟙_ C)
    (h : (((α_ (A ⊗ B) (A ⊗ B) (𝟙_ C)) ≪≫
          whiskerLeftIso (A ⊗ B) (α_ A B (𝟙_ C) ≪≫ whiskerLeftIso A (Iso.refl _) ≪≫ Iso.refl _) ≪≫
          (α_ A B (A ⊗ B ⊗ 𝟙_ C) ≪≫ whiskerLeftIso A (Iso.refl _) ≪≫ Iso.refl _)).inv ≫
        K ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ =
      evFirst E (A ⊗ B ⊗ 𝟙_ C) ≫ evFirst E' (𝟙_ C)) :
    K = (E ⊗ₘ E') ≫ (λ_ (𝟙_ C)).hom := by
  rw [Category.comp_id, Iso.inv_comp_eq] at h
  rw [← cancel_epi (ρ_ _).hom]
  calc _ = K ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by simp [unitors_equal]
    _ = _ := h
    _ = _ := by
      simp only [evFirst, MonoidalCategory.tensorHom_def, Iso.trans_hom, whiskerLeftIso_hom,
        Iso.refl_hom]
      monoidal

/-- A morphism from two pairs, read on the list of their letters, removes the inner letters
turned, carrying the endomorphisms of the first letters. -/
theorem eq_crossed_of_reading (K : (A ⊗ B) ⊗ (A ⊗ B) ⟶ 𝟙_ C) (e : A ⊗ B ⟶ 𝟙_ C) (f f' : A ⟶ A)
    (h : (((α_ (A ⊗ B) (A ⊗ B) (𝟙_ C)) ≪≫
          whiskerLeftIso (A ⊗ B) (α_ A B (𝟙_ C) ≪≫ whiskerLeftIso A (Iso.refl _) ≪≫ Iso.refl _) ≪≫
          (α_ A B (A ⊗ B ⊗ 𝟙_ C) ≪≫ whiskerLeftIso A (Iso.refl _) ≪≫ Iso.refl _)).inv ≫
        K ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ =
      A ◁ swap B A (B ⊗ 𝟙_ C) ≫ A ◁ evFirst (f' ▷ B ≫ e) (B ⊗ 𝟙_ C) ≫
        evFirst (f ▷ B ≫ e) (𝟙_ C)) :
    K = (α_ (A ⊗ B) A B).inv ≫ ((A ⊗ B) ◁ f' ≫
      ((α_ A B A).hom ≫ A ◁ ((β_ B A).hom ≫ e) ≫ (ρ_ A).hom) ≫ f) ▷ B ≫ e := by
  rw [Category.comp_id, Iso.inv_comp_eq] at h
  have hnat : (A ⊗ B) ◁ f' ≫ ((α_ A B A).hom ≫ A ◁ ((β_ B A).hom ≫ e) ≫ (ρ_ A).hom) =
      (α_ A B A).hom ≫ A ◁ ((β_ B A).hom ≫ f' ▷ B ≫ e) ≫ (ρ_ A).hom := by
    rw [← BraidedCategory.braiding_naturality_right_assoc]
    monoidal
  rw [← cancel_epi (ρ_ _).hom]
  simp only [Category.assoc] at hnat ⊢
  rw [reassoc_of% hnat]
  calc _ = K ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by simp [unitors_equal]
    _ = _ := h
    _ = _ := by
      simp only [evFirst, swap, Iso.trans_hom, whiskerLeftIso_hom, Iso.refl_hom]
      monoidal

end Readings

end CobordismLow.TwistedComposites
