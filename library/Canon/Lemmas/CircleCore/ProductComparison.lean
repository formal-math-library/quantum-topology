/-
Braided categories with the same products are equivalent.
-/
import Canon.Lemmas.CategoryTheory.BraidedOfTensorator
import Canon.Lemmas.CategoryTheory.BraidedTensorator

/-!
# Comparing products

Let `V` and `V'` be equivalences from a category `S` to braided categories `B` and `B'`. If the
products of `B` and `B'` agree on enough pairs of objects of `S`, then `B` and `B'` are equivalent
as braided categories.

## Main results

* `AdditionalLemmas.CircleCore.exists_braided_of_products`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {S B B' : Type*} [Category* S] [Category* B] [MonoidalCategory B] [Category* B']
  [MonoidalCategory B'] {V : S ⥤ B} {V' : S ⥤ B'} {H : B ⥤ B'} (e : V ⋙ H ≅ V')

/-- The comparison of two products of the same pair of objects. -/
def compareProducts {s₁ s₂ s : S} (π : V.obj s₁ ⊗ V.obj s₂ ≅ V.obj s)
    (π' : V'.obj s₁ ⊗ V'.obj s₂ ≅ V'.obj s) :
    H.obj (V.obj s₁) ⊗ H.obj (V.obj s₂) ≅ H.obj (V.obj s₁ ⊗ V.obj s₂) :=
  (e.app s₁ ⊗ᵢ e.app s₂) ≪≫ π' ≪≫ (e.app s).symm ≪≫ H.mapIso π.symm

/-- The comparison is natural where the products are. -/
theorem compareProducts_naturality {s₁ s₂ s t₁ t₂ t : S} {π : V.obj s₁ ⊗ V.obj s₂ ≅ V.obj s}
    {π' : V'.obj s₁ ⊗ V'.obj s₂ ≅ V'.obj s} {ρ : V.obj t₁ ⊗ V.obj t₂ ≅ V.obj t}
    {ρ' : V'.obj t₁ ⊗ V'.obj t₂ ≅ V'.obj t} {f₁ : s₁ ⟶ t₁} {f₂ : s₂ ⟶ t₂} {f : s ⟶ t}
    (h : (V.map f₁ ⊗ₘ V.map f₂) ≫ ρ.hom = π.hom ≫ V.map f)
    (h' : (V'.map f₁ ⊗ₘ V'.map f₂) ≫ ρ'.hom = π'.hom ≫ V'.map f) :
    (H.map (V.map f₁) ⊗ₘ H.map (V.map f₂)) ≫ (compareProducts e ρ ρ').hom =
      (compareProducts e π π').hom ≫ H.map (V.map f₁ ⊗ₘ V.map f₂) := by
  have h₁ : π.inv ≫ (V.map f₁ ⊗ₘ V.map f₂) = V.map f ≫ ρ.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₂ {s t : S} (f : s ⟶ t) : H.map (V.map f) ≫ e.hom.app t = e.hom.app s ≫ V'.map f :=
    e.hom.naturality f
  have h₃ {s t : S} (f : s ⟶ t) : e.inv.app s ≫ H.map (V.map f) = V'.map f ≫ e.inv.app t :=
    (e.inv.naturality f).symm
  simp only [compareProducts, Iso.trans_hom, tensorIso_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom, Category.assoc]
  rw [← Functor.map_comp, h₁, Functor.map_comp, reassoc_of% h₃, ← reassoc_of% h',
    tensorHom_comp_tensorHom_assoc, h₂, h₂, tensorHom_comp_tensorHom_assoc]

/-- A relation between products that is natural: morphisms between the factors give one between the
products, the same for both. -/
def IsNaturalRelation (V : S ⥤ B) (V' : S ⥤ B') (Q : ∀ {s₁ s₂ s : S},
    (V.obj s₁ ⊗ V.obj s₂ ≅ V.obj s) → (V'.obj s₁ ⊗ V'.obj s₂ ≅ V'.obj s) → Prop) : Prop :=
  ∀ {s₁ s₂ s t₁ t₂ t : S} {π : V.obj s₁ ⊗ V.obj s₂ ≅ V.obj s}
    {π' : V'.obj s₁ ⊗ V'.obj s₂ ≅ V'.obj s} {ρ : V.obj t₁ ⊗ V.obj t₂ ≅ V.obj t}
    {ρ' : V'.obj t₁ ⊗ V'.obj t₂ ≅ V'.obj t}, Q π π' → Q ρ ρ' → ∀ (f₁ : s₁ ⟶ t₁) (f₂ : s₂ ⟶ t₂),
      ∃ f : s ⟶ t, (V.map f₁ ⊗ₘ V.map f₂) ≫ ρ.hom = π.hom ≫ V.map f ∧
        (V'.map f₁ ⊗ₘ V'.map f₂) ≫ ρ'.hom = π'.hom ≫ V'.map f

variable {Q : ∀ {s₁ s₂ s : S},
    (V.obj s₁ ⊗ V.obj s₂ ≅ V.obj s) → (V'.obj s₁ ⊗ V'.obj s₂ ≅ V'.obj s) → Prop}

/-- **Products that agree on enough pairs of objects give a tensorator.** -/
theorem exists_tensorator [V.IsEquivalence] (hQ : IsNaturalRelation V V' Q)
    (h : ∀ s₁ s₂ : S, ∃ (t₁ t₂ t : S) (π : V.obj t₁ ⊗ V.obj t₂ ≅ V.obj t)
      (π' : V'.obj t₁ ⊗ V'.obj t₂ ≅ V'.obj t), Nonempty (s₁ ≅ t₁) ∧ Nonempty (s₂ ≅ t₂) ∧ Q π π') :
    ∃ μ : ∀ x y, H.obj x ⊗ H.obj y ≅ H.obj (x ⊗ y),
      (∀ {x x' y y' : B} (f : x ⟶ x') (g : y ⟶ y'),
        (H.map f ⊗ₘ H.map g) ≫ (μ x' y').hom = (μ x y).hom ≫ H.map (f ⊗ₘ g)) ∧
      ∀ {s₁ s₂ s : S} {π : V.obj s₁ ⊗ V.obj s₂ ≅ V.obj s}
        {π' : V'.obj s₁ ⊗ V'.obj s₂ ≅ V'.obj s}, Q π π' →
          μ (V.obj s₁) (V.obj s₂) = compareProducts e π π' := by
  have h' (x y : B) : ∃ (t₁ t₂ t : S) (π : V.obj t₁ ⊗ V.obj t₂ ≅ V.obj t)
      (π' : V'.obj t₁ ⊗ V'.obj t₂ ≅ V'.obj t), Nonempty (x ≅ V.obj t₁) ∧
        Nonempty (y ≅ V.obj t₂) ∧ Q π π' := by
    obtain ⟨t₁, t₂, t, π, π', ⟨i₁⟩, ⟨i₂⟩, hπ⟩ := h (V.objPreimage x) (V.objPreimage y)
    exact ⟨t₁, t₂, t, π, π', ⟨(V.objObjPreimageIso x).symm ≪≫ V.mapIso i₁⟩,
      ⟨(V.objObjPreimageIso y).symm ≪≫ V.mapIso i₂⟩, hπ⟩
  choose t₁ t₂ t π π' i₁ i₂ hπ using h'
  let μ (x y : B) : H.obj x ⊗ H.obj y ≅ H.obj (x ⊗ y) :=
    (H.mapIso (i₁ x y).some ⊗ᵢ H.mapIso (i₂ x y).some) ≪≫ compareProducts e (π x y) (π' x y) ≪≫
      H.mapIso ((i₁ x y).some ⊗ᵢ (i₂ x y).some).symm
  have key {s₁ s₂ s t₁ t₂ t : S} {π : V.obj s₁ ⊗ V.obj s₂ ≅ V.obj s}
      {π' : V'.obj s₁ ⊗ V'.obj s₂ ≅ V'.obj s} {ρ : V.obj t₁ ⊗ V.obj t₂ ≅ V.obj t}
      {ρ' : V'.obj t₁ ⊗ V'.obj t₂ ≅ V'.obj t} (h₁ : Q π π') (h₂ : Q ρ ρ')
      (g₁ : V.obj s₁ ⟶ V.obj t₁) (g₂ : V.obj s₂ ⟶ V.obj t₂) :
      (H.map g₁ ⊗ₘ H.map g₂) ≫ (compareProducts e ρ ρ').hom =
        (compareProducts e π π').hom ≫ H.map (g₁ ⊗ₘ g₂) := by
    obtain ⟨f₁, rfl⟩ := V.map_surjective g₁
    obtain ⟨f₂, rfl⟩ := V.map_surjective g₂
    obtain ⟨f, hf, hf'⟩ := hQ h₁ h₂ f₁ f₂
    exact compareProducts_naturality e hf hf'
  refine ⟨μ, fun {x x' y y'} f g => ?_, fun {s₁ s₂ s π₀ π₀'} h₀ => Iso.ext ?_⟩
  · have h₁ := key (hπ x y) (hπ x' y') ((i₁ x y).some.inv ≫ f ≫ (i₁ x' y').some.hom)
      ((i₂ x y).some.inv ≫ g ≫ (i₂ x' y').some.hom)
    simp only [μ, Iso.trans_hom, tensorIso_hom, Functor.mapIso_hom, Iso.symm_hom, tensorIso_inv]
    have h₂ : (H.map f ⊗ₘ H.map g) ≫
        (H.map (i₁ x' y').some.hom ⊗ₘ H.map (i₂ x' y').some.hom) =
          (H.map (i₁ x y).some.hom ⊗ₘ H.map (i₂ x y).some.hom) ≫
            (H.map ((i₁ x y).some.inv ≫ f ≫ (i₁ x' y').some.hom) ⊗ₘ
              H.map ((i₂ x y).some.inv ≫ g ≫ (i₂ x' y').some.hom)) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      simp only [← Functor.map_comp, Iso.hom_inv_id_assoc]
    rw [reassoc_of% h₂, reassoc_of% h₁, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  · have h₁ := key h₀ (hπ _ _) (i₁ (V.obj s₁) (V.obj s₂)).some.hom
      (i₂ (V.obj s₁) (V.obj s₂)).some.hom
    simp only [μ, Iso.trans_hom, tensorIso_hom, Functor.mapIso_hom, Iso.symm_hom, tensorIso_inv]
    rw [reassoc_of% h₁, ← Functor.map_comp]
    simp

/-- The comparison is associative where the products are. -/
theorem compareProducts_assoc {t₁ t₂ t₃ t₁₂ t₂₃ t : S} {π₁₂ : V.obj t₁ ⊗ V.obj t₂ ≅ V.obj t₁₂}
    {π₁₂' : V'.obj t₁ ⊗ V'.obj t₂ ≅ V'.obj t₁₂} {π : V.obj t₁₂ ⊗ V.obj t₃ ≅ V.obj t}
    {π' : V'.obj t₁₂ ⊗ V'.obj t₃ ≅ V'.obj t} {π₂₃ : V.obj t₂ ⊗ V.obj t₃ ≅ V.obj t₂₃}
    {π₂₃' : V'.obj t₂ ⊗ V'.obj t₃ ≅ V'.obj t₂₃} {ρ : V.obj t₁ ⊗ V.obj t₂₃ ≅ V.obj t}
    {ρ' : V'.obj t₁ ⊗ V'.obj t₂₃ ≅ V'.obj t}
    (h : π₁₂.hom ▷ V.obj t₃ ≫ π.hom = (α_ _ _ _).hom ≫ V.obj t₁ ◁ π₂₃.hom ≫ ρ.hom)
    (h' : π₁₂'.hom ▷ V'.obj t₃ ≫ π'.hom = (α_ _ _ _).hom ≫ V'.obj t₁ ◁ π₂₃'.hom ≫ ρ'.hom) :
    (compareProducts e π₁₂ π₁₂').hom ▷ H.obj (V.obj t₃) ≫ H.map π₁₂.hom ▷ H.obj (V.obj t₃) ≫
        (compareProducts e π π').hom ≫ H.map (π₁₂.inv ▷ V.obj t₃) ≫ H.map (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ H.obj (V.obj t₁) ◁ (compareProducts e π₂₃ π₂₃').hom ≫
        H.obj (V.obj t₁) ◁ H.map π₂₃.hom ≫ (compareProducts e ρ ρ').hom ≫
          H.map (V.obj t₁ ◁ π₂₃.inv) := by
  have hc {s₁ s₂ s : S} (π : V.obj s₁ ⊗ V.obj s₂ ≅ V.obj s)
      (π' : V'.obj s₁ ⊗ V'.obj s₂ ≅ V'.obj s) : (compareProducts e π π').hom ≫ H.map π.hom =
        (e.hom.app s₁ ⊗ₘ e.hom.app s₂) ≫ π'.hom ≫ e.inv.app s := by
    simp [compareProducts, ← Functor.map_comp]
  have h₁ : π.inv ≫ π₁₂.inv ▷ V.obj t₃ ≫ (α_ _ _ _).hom = ρ.inv ≫ V.obj t₁ ◁ π₂₃.inv := by
    rw [← cancel_epi π.hom, ← cancel_epi (π₁₂.hom ▷ V.obj t₃), Iso.hom_inv_id_assoc,
      reassoc_of% h]
    simp
  rw [← comp_whiskerRight_assoc, hc, ← whiskerLeft_comp_assoc, hc]
  simp only [compareProducts, Iso.trans_hom, tensorIso_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom, Category.assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, h₁, ← Functor.map_comp,
    whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [← tensorHom_comp_whiskerRight_assoc, reassoc_of% h', associator_naturality_assoc,
    tensorHom_comp_whiskerLeft_assoc]
  rfl

/-- **Braided categories with the same products are equivalent.** The equivalences `V` and `V'` give
the objects and morphisms of both. The relation `Q` holds between products of the same pair of
objects, and there is enough of it: every two or three objects are isomorphic to ones for which the
associator and the braiding are the same for both. -/
theorem exists_braided_of_products {B B' : Type*} [Category* B] [MonoidalCategory B]
    [BraidedCategory B] [Category* B'] [MonoidalCategory B'] [BraidedCategory B'] {V : S ⥤ B}
    {V' : S ⥤ B'} [V.IsEquivalence] [V'.IsEquivalence]
    {Q : ∀ {s₁ s₂ s : S},
      (V.obj s₁ ⊗ V.obj s₂ ≅ V.obj s) → (V'.obj s₁ ⊗ V'.obj s₂ ≅ V'.obj s) → Prop}
    (hQ : IsNaturalRelation V V' Q)
    (assoc : ∀ s₁ s₂ s₃ : S, ∃ (t₁ t₂ t₃ t₁₂ t₂₃ t : S)
      (π₁₂ : V.obj t₁ ⊗ V.obj t₂ ≅ V.obj t₁₂) (π₁₂' : V'.obj t₁ ⊗ V'.obj t₂ ≅ V'.obj t₁₂)
      (π : V.obj t₁₂ ⊗ V.obj t₃ ≅ V.obj t) (π' : V'.obj t₁₂ ⊗ V'.obj t₃ ≅ V'.obj t)
      (π₂₃ : V.obj t₂ ⊗ V.obj t₃ ≅ V.obj t₂₃) (π₂₃' : V'.obj t₂ ⊗ V'.obj t₃ ≅ V'.obj t₂₃)
      (ρ : V.obj t₁ ⊗ V.obj t₂₃ ≅ V.obj t) (ρ' : V'.obj t₁ ⊗ V'.obj t₂₃ ≅ V'.obj t),
      (Nonempty (s₁ ≅ t₁) ∧ Nonempty (s₂ ≅ t₂) ∧ Nonempty (s₃ ≅ t₃)) ∧
        (Q π₁₂ π₁₂' ∧ Q π π' ∧ Q π₂₃ π₂₃' ∧ Q ρ ρ') ∧
        π₁₂.hom ▷ V.obj t₃ ≫ π.hom = (α_ _ _ _).hom ≫ V.obj t₁ ◁ π₂₃.hom ≫ ρ.hom ∧
        π₁₂'.hom ▷ V'.obj t₃ ≫ π'.hom = (α_ _ _ _).hom ≫ V'.obj t₁ ◁ π₂₃'.hom ≫ ρ'.hom)
    (braid : ∀ s₁ s₂ : S, ∃ (t₁ t₂ t : S)
      (π : V.obj t₁ ⊗ V.obj t₂ ≅ V.obj t) (π' : V'.obj t₁ ⊗ V'.obj t₂ ≅ V'.obj t)
      (ρ : V.obj t₂ ⊗ V.obj t₁ ≅ V.obj t) (ρ' : V'.obj t₂ ⊗ V'.obj t₁ ≅ V'.obj t),
      (Nonempty (s₁ ≅ t₁) ∧ Nonempty (s₂ ≅ t₂)) ∧ (Q π π' ∧ Q ρ ρ') ∧
        π.hom = (β_ _ _).hom ≫ ρ.hom ∧ π'.hom = (β_ _ _).hom ≫ ρ'.hom) :
    ∃ (H : B ⥤ B') (_ : H.Braided), H.IsEquivalence ∧ Nonempty (V ⋙ H ≅ V') := by
  let H : B ⥤ B' := V.inv ⋙ V'
  let e : V ⋙ H ≅ V' := (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight V.asEquivalence.unitIso.symm V' ≪≫ V'.leftUnitor
  obtain ⟨μ, nat, hμ⟩ := exists_tensorator e hQ fun s₁ s₂ => by
    obtain ⟨t₁, t₂, t, π, π', _, _, ⟨h₁, h₂⟩, ⟨h, _⟩, _⟩ := braid s₁ s₂
    exact ⟨t₁, t₂, t, π, π', h₁, h₂, h⟩
  have natL {x x' : B} (f : x ⟶ x') (y : B) :
      H.map f ▷ H.obj y ≫ (μ x' y).hom = (μ x y).hom ≫ H.map (f ▷ y) := by
    simpa using nat f (𝟙 y)
  have natR (x : B) {y y' : B} (f : y ⟶ y') :
      H.obj x ◁ H.map f ≫ (μ x y').hom = (μ x y).hom ≫ H.map (x ◁ f) := by
    simpa using nat (𝟙 x) f
  let i (x : B) {t : S} (f : V.objPreimage x ≅ t) : x ≅ V.obj t :=
    (V.objObjPreimageIso x).symm ≪≫ V.mapIso f
  have : H.Braided := by
    refine (nonempty_braided_of_essSurj H μ natL natR (fun x y z => ?_) fun x y => ?_).some
    · obtain ⟨t₁, t₂, t₃, t₁₂, t₂₃, t, π₁₂, π₁₂', π, π', π₂₃, π₂₃', ρ, ρ', ⟨⟨i₁⟩, ⟨i₂⟩, ⟨i₃⟩⟩,
        ⟨h₁₂, h₁, h₂₃, h₂⟩, h, h'⟩ := assoc (V.objPreimage x) (V.objPreimage y) (V.objPreimage z)
      refine Functor.tensorator_assoc_of_iso H μ nat (i x i₁) (i y i₂) (i z i₃) ?_
      have hl : (μ (V.obj t₁ ⊗ V.obj t₂) (V.obj t₃)).hom = H.map π₁₂.hom ▷ H.obj (V.obj t₃) ≫
          (compareProducts e π π').hom ≫ H.map (π₁₂.inv ▷ V.obj t₃) := by
        rw [← hμ h₁, reassoc_of% natL, ← H.map_comp]
        simp
      have hr : (μ (V.obj t₁) (V.obj t₂ ⊗ V.obj t₃)).hom = H.obj (V.obj t₁) ◁ H.map π₂₃.hom ≫
          (compareProducts e ρ ρ').hom ≫ H.map (V.obj t₁ ◁ π₂₃.inv) := by
        rw [← hμ h₂, reassoc_of% natR, ← H.map_comp]
        simp
      rw [hμ h₁₂, hμ h₂₃, hl, hr, ← compareProducts_assoc e h h']
      simp only [Category.assoc]
    · obtain ⟨t₁, t₂, t, π, π', ρ, ρ', ⟨⟨i₁⟩, ⟨i₂⟩⟩, ⟨h₁, h₂⟩, h, h'⟩ :=
        braid (V.objPreimage x) (V.objPreimage y)
      refine Functor.tensorator_braiding_of_iso H μ nat (i x i₁) (i y i₂) ?_
      have h₃ : π.inv ≫ (β_ _ _).hom = ρ.inv := by
        rw [Iso.inv_comp_eq, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [hμ h₁, hμ h₂]
      simp only [compareProducts, Iso.trans_hom, tensorIso_hom, Iso.app_hom, Iso.symm_hom,
        Iso.app_inv, Functor.mapIso_hom, Category.assoc]
      rw [← H.map_comp, h₃, h', ← BraidedCategory.braiding_naturality_assoc, Category.assoc]
  exact ⟨H, this, inferInstance, ⟨e⟩⟩

end AdditionalLemmas.CircleCore

end
