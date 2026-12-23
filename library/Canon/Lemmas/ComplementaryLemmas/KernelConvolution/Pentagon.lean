import Canon.Lemmas.ComplementaryLemmas.KernelConvolution.Associator

/-!
# The pentagon for the action of kernels

The two ways to identify `((K * L) * M) · G` with `K · (L · (M · G))` agree, since both are
compatible with the maps to `K ⊗ (L ⊗ (M ⊗ G))`.
-/

universe v u v₁ u₁

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal AlgebraicGeometry Limits

noncomputable section

namespace ComplementaryLemmas.KernelConvolution

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {X S : C} {f : X ⟶ S} {W Q : C}
  {a : W ⟶ X} {b : W ⟶ Q} {g : Q ⟶ S} {F : SheafFormalism.{v, u, v₁, u₁} C}

namespace IsComposite

/-- Composable kernels have a composite. -/
lemma exists_comp {T : C} {u₁ u₂ : T ⟶ pullback f f}
    (h : u₁ ≫ pullback.snd f f = u₂ ≫ pullback.fst f f) :
    ∃ u : T ⟶ pullback f f, IsComposite f (pullback.fst f f) (pullback.snd f f) u₁ u₂ u := by
  have e : (u₁ ≫ pullback.fst f f) ≫ f = (u₂ ≫ pullback.snd f f) ≫ f := by
    rw [Category.assoc, pullback.condition, reassoc_of% h, pullback.condition, Category.assoc]
  exact ⟨pullback.lift _ _ e, (pullback.lift_fst _ _ _).symm, h, (pullback.lift_snd _ _ _).symm⟩

/-- Composition is associative. -/
lemma assoc {T : C} {u₁ u₂ u₃ u₁₂ u₂₃ u : T ⟶ pullback f f}
    (h₁₂ : IsComposite f (pullback.fst f f) (pullback.snd f f) u₁ u₂ u₁₂)
    (h₂₃ : IsComposite f (pullback.fst f f) (pullback.snd f f) u₂ u₃ u₂₃)
    (h : IsComposite f (pullback.fst f f) (pullback.snd f f) u₁₂ u₃ u) :
    IsComposite f (pullback.fst f f) (pullback.snd f f) u₁ u₂₃ u :=
  ⟨h₁₂.fst.trans h.fst, h₁₂.snd.trans h₂₃.fst, h₂₃.rest.symm.trans h.rest⟩

end IsComposite

namespace Action

variable (A : Action f (pullback.fst f f) (pullback.snd f f) F) (B : Action f a b F)

include A in
/-- Maps to `K · (L · (M · G))` are determined by their composites with the maps to
`K ⊗ (L ⊗ (M ⊗ G))`. -/
lemma hom_ext_three (hW : IsPullback a b f g) {K L M : F.D (pullback f f)} {G N : F.D W}
    {x y : N ⟶ (B.act.obj K).obj ((B.act.obj L).obj ((B.act.obj M).obj G))}
    (H : ∀ {T : C} {u₁ u₂ u₃ : T ⟶ pullback f f} {w₀ w₁ w₂ w₃ : T ⟶ W}
      (h₁ : IsComposite f a b u₁ w₁ w₀) (h₂ : IsComposite f a b u₂ w₂ w₁)
      (h₃ : IsComposite f a b u₃ w₃ w₂),
      (F.pull w₀).map x ≫ B.ev h₁ K _ ≫ (𝟙 _ ⊗ₘ B.evRight h₂ h₃ L M G) =
        (F.pull w₀).map y ≫ B.ev h₁ K _ ≫ (𝟙 _ ⊗ₘ B.evRight h₂ h₃ L M G)) :
    x = y := by
  obtain ⟨T, u₁, u₂, u, w₀, w₁, w₂, h, h₁, h₂, hr, -, -⟩ := exists_universal_triple A B hW
  obtain ⟨T', φ, u₃, w₃, h₃, sq⟩ := exists_step hW w₂
  have e := B.extend ((hr K L ((B.act.obj M).obj G)).comp_iso (α_ _ _ _).inv) h₃ sq
    ((pullIso F rfl K ⊗ᵢ pullIso F rfl L) ≪≫ Functor.Monoidal.μIso (F.pull φ) _ _)
    (e' := B.evRight (h₁.pull φ) (h₂.pull φ) K L _ ≫ (α_ _ _ _).inv) (by
      have e₁ := B.evRight_pull φ K L ((B.act.obj M).obj G) h₁ h₂
      have e₂ := associativity_inv (F.pull φ) ((F.pull u₁).obj K) ((F.pull u₂).obj L)
        ((F.pull w₂).obj ((B.act.obj M).obj G))
      rw [← tensorHom_id, ← id_tensorHom] at e₂
      have e₃ := associator_inv_naturality (pullIso F (rfl : φ ≫ u₁ = φ ≫ u₁) K).hom
        (pullIso F (rfl : φ ≫ u₂ = φ ≫ u₂) L).hom
        (pullIso F (rfl : φ ≫ w₂ = φ ≫ w₂) ((B.act.obj M).obj G)).hom
      rw [← cancel_mono (δ (F.pull φ) _ _ ⊗ₘ 𝟙 _)]
      simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.trans_hom, tensorIso_hom,
        Functor.Monoidal.μIso_hom, Functor.Monoidal.μ_δ, Category.comp_id, ← e₃, reassoc_of% e₁, e₂,
        Functor.map_comp])
  refine (e.comp_iso (α_ _ _ _).hom).hom_ext ?_
  have e₄ := H (h₁.pull φ) (h₂.pull φ) h₃
  have e₅ := MonoidalCategory.associator_naturality (𝟙 ((F.pull (φ ≫ u₁)).obj K))
    (𝟙 ((F.pull (φ ≫ u₂)).obj L)) (B.ev h₃ M G)
  rw [id_tensorHom_id] at e₅
  simp only [evRight, Category.assoc, e₅, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom,
    Category.comp_id] at e₄ ⊢
  exact e₄

/-- The pentagon for the action on sheaves on `W`. -/
theorem pentagon (hW : IsPullback a b f g) (K L M : F.D (pullback f f)) (G : F.D W) :
    B.map (associator A A (IsPullback.of_hasPullback f f) K L M).hom (𝟙 G) ≫
        (associator A B hW K ((A.act.obj L).obj M) G).hom ≫
          B.map (𝟙 K) (associator A B hW L M G).hom =
      (associator A B hW ((A.act.obj K).obj L) M G).hom ≫
        (associator A B hW K L ((B.act.obj M).obj G)).hom := by
  refine hom_ext_three A B hW fun {T u₁ u₂ u₃ w₀ w₁ w₂ w₃} h₁ h₂ h₃ => ?_
  obtain ⟨u₁₂, k₁₂⟩ := IsComposite.exists_comp (h₁.snd.trans h₂.fst.symm)
  obtain ⟨u₂₃, k₂₃⟩ := IsComposite.exists_comp (h₂.snd.trans h₃.fst.symm)
  have h₁₂ := k₁₂.trans h₁ h₂
  have h₂₃ := k₂₃.trans h₂ h₃
  obtain ⟨u, k⟩ := IsComposite.exists_comp (h₁₂.snd.trans h₃.fst.symm)
  have k' := IsComposite.assoc k₁₂ k₂₃ k
  have h := k.trans h₁₂ h₃
  have e₁ := associator_ev A B hW L M G k₂₃ h₂ h₃ h₂₃
  have e₂ := associator_ev A B hW K ((A.act.obj L).obj M) G k' h₁ h₂₃ h
  have e₃ := associator_ev A A (IsPullback.of_hasPullback f f) K L M k₁₂ k' k₂₃ k
  have e₄ := associator_ev A B hW ((A.act.obj K).obj L) M G k h₁₂ h₃ h
  have e₅ := associator_ev A B hW K L ((B.act.obj M).obj G) k₁₂ h₁ h₂ h₁₂
  have s₁ : B.ev h₁ K _ ≫ (𝟙 _ ⊗ₘ B.evRight h₂ h₃ L M G) =
      B.evRight h₁ h₂ K L _ ≫ (𝟙 _ ⊗ₘ 𝟙 _ ⊗ₘ B.ev h₃ M G) := by
    rw [evRight, evRight, Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]
  have s₂ : A.evLeft B k₁₂ h₁₂ K L _ ≫ (𝟙 _ ⊗ₘ 𝟙 _ ⊗ₘ B.ev h₃ M G) =
      B.evRight h₁₂ h₃ ((A.act.obj K).obj L) M G ≫ (A.ev k₁₂ K L ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom := by
    rw [evLeft, evRight, Category.assoc, Category.assoc, Category.assoc,
      ← MonoidalCategory.associator_naturality, id_tensorHom_id, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp only [Category.comp_id, Category.id_comp]
  have s₃ : B.ev h₁ K _ ≫ (𝟙 _ ⊗ₘ A.evLeft B k₂₃ h₂₃ L M G) =
      B.evRight h₁ h₂₃ K ((A.act.obj L).obj M) G ≫
        (𝟙 _ ⊗ₘ (A.ev k₂₃ L M ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom) := by
    rw [evLeft, evRight, Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]
  have r : (F.pull w₀).map ((associator A B hW ((A.act.obj K).obj L) M G).hom ≫
      (associator A B hW K L ((B.act.obj M).obj G)).hom) ≫ B.ev h₁ K _ ≫
        (𝟙 _ ⊗ₘ B.evRight h₂ h₃ L M G) = B.ev h _ G ≫ (A.ev k _ M ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom ≫
          (A.ev k₁₂ K L ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom := by
    rw [s₁, Functor.map_comp_assoc, reassoc_of% e₅, s₂, reassoc_of% e₄, evLeft]
    simp only [Category.assoc]
  have e₆ : (F.pull w₀).map (B.map (𝟙 K) (associator A B hW L M G).hom) ≫ B.ev h₁ K _ ≫
      (𝟙 _ ⊗ₘ B.evRight h₂ h₃ L M G) = B.ev h₁ K _ ≫ (𝟙 _ ⊗ₘ A.evLeft B k₂₃ h₂₃ L M G) := by
    rw [map_ev_assoc, tensorHom_comp_tensorHom, e₁, CategoryTheory.Functor.map_id, Category.comp_id]
  have e₇ : (𝟙 ((F.pull u₁).obj K) ⊗ₘ (A.ev k₂₃ L M ⊗ₘ 𝟙 ((F.pull w₃).obj G)) ≫ (α_ _ _ _).hom) =
      (𝟙 _ ⊗ₘ (A.ev k₂₃ L M ⊗ₘ 𝟙 _)) ≫ (𝟙 _ ⊗ₘ (α_ _ _ _).hom) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  rw [r, Functor.map_comp_assoc, Functor.map_comp_assoc, e₆, s₃, reassoc_of% e₂, evLeft,
    Category.assoc, Category.assoc, map_ev_assoc, CategoryTheory.Functor.map_id, e₇,
    ← MonoidalCategory.associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.comp_id]
  have e₈ := MonoidalCategory.associator_naturality (A.ev k₁₂ K L) (𝟙 ((F.pull u₃).obj M))
    (𝟙 ((F.pull w₃).obj G))
  have e₉ := MonoidalCategory.pentagon ((F.pull u₁).obj K) ((F.pull u₂).obj L) ((F.pull u₃).obj M)
    ((F.pull w₃).obj G)
  rw [id_tensorHom_id] at e₈
  rw [← tensorHom_id, ← id_tensorHom] at e₉
  rw [evRight, evLeft] at e₃
  rw [Category.assoc, e₃, ← reassoc_of% e₈, ← e₉]
  simp only [tensorHom_comp_tensorHom_assoc, Category.comp_id]

end Action

end ComplementaryLemmas.KernelConvolution
