import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.Splitting

/-!
# Tensor products of connected composites

A morphism from circles to the unit is a tensor product of connected composites when the legs can
be shuffled apart into connected composites, those on no leg being closed tori. These morphisms
are closed under the operations of circles applied to the first legs and under exchanges.

## Main definitions

* `CobordismLow.FramedFrobenius.IsEvalTensor`: tensor products of connected composites.

## Main results

* `CobordismLow.FramedFrobenius.IsEvalTensor.exists_head`: the component of the first leg.
* `CobordismLow.FramedFrobenius.IsEvalTensor.split_head`, `mul_head`, `one_head`, `counit_head`.
-/

open CategoryTheory MonoidalCategory Canon

namespace CobordismLow.FramedFrobenius

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- Shuffled tensor products of connected composites. -/
inductive IsEvalTensor (F : FramedFrobenius C) :
    ∀ ps : List ℤ, (F.legsObj ps ⟶ 𝟙_ C) → Prop
  /-- No leg and no component. -/
  | nil : IsEvalTensor F [] (𝟙 _)
  /-- One component shuffled with the others. -/
  | block {ps as bs : List ℤ} {u φ ψ} (hu : F.Shuffle ps as bs u) (hφ : F.IsEval as φ)
      (hψ : IsEvalTensor F bs ψ) : IsEvalTensor F ps (u ≫ (φ ⊗ₘ ψ) ≫ (λ_ (𝟙_ C)).hom)

variable {F : FramedFrobenius C}

/-- Exchanges of no legs do nothing. -/
theorem Swaps.eq_id_of_nil {ps qs : List ℤ} {g} (hg : F.Swaps ps qs g) (h : qs = []) :
    ∃ e : ps = qs, g = eqToHom (congrArg F.legsObj e) := by
  induction hg with
  | refl => exact ⟨rfl, rfl⟩
  | head => exact absurd h (List.cons_ne_nil _ _)
  | lift => exact absurd h (List.cons_ne_nil _ _)
  | comp _ _ ih ih' =>
    obtain ⟨rfl, rfl⟩ := ih' h
    obtain ⟨rfl, rfl⟩ := ih h
    exact ⟨rfl, by simp⟩

/-- Exchanges of legs. -/
theorem IsEvalTensor.comp_swaps {qs : List ℤ} {f} (hf : F.IsEvalTensor qs f) :
    ∀ {ps : List ℤ} {g}, F.Swaps ps qs g → F.IsEvalTensor ps (g ≫ f) := by
  induction hf with
  | nil =>
    intro ps g hg
    obtain ⟨rfl, rfl⟩ := hg.eq_id_of_nil rfl
    simpa using IsEvalTensor.nil
  | @block qs as bs u φ ψ hu hφ _ ih =>
    intro ps g hg
    obtain ⟨as', bs', u', ga, gb, hu', ha, hb, e⟩ := hg.exists_shuffle hu
    have e' : g ≫ u ≫ (φ ⊗ₘ ψ) ≫ (λ_ (𝟙_ C)).hom =
        u' ≫ ((ga ≫ φ) ⊗ₘ (gb ≫ ψ)) ≫ (λ_ (𝟙_ C)).hom := by
      rw [reassoc_of% e, tensorHom_comp_tensorHom_assoc]
    exact e' ▸ .block hu' (hφ.comp_swaps ha) (ih hb)

/-- The component of the first leg, with a tensor product on the other legs. -/
theorem IsEvalTensor.exists_head {p : ℤ} {ps : List ℤ} {f} (hf : F.IsEvalTensor (p :: ps) f) :
    ∃ as bs u φ ψ, F.Shuffle ps as bs u ∧ F.IsEval (p :: as) φ ∧ F.IsEvalTensor bs ψ ∧
      f = (F.X p ◁ u) ≫ (α_ _ _ _).inv ≫ (φ ⊗ₘ ψ) ≫ (λ_ (𝟙_ C)).hom := by
  suffices aux : ∀ {l : List ℤ} {g}, F.IsEvalTensor l g → ∀ {p : ℤ} {ps : List ℤ}, l = p :: ps →
      ∃ as bs u φ ψ, F.Shuffle ps as bs u ∧ F.IsEval (p :: as) φ ∧ F.IsEvalTensor bs ψ ∧
        g ≍ (F.X p ◁ u) ≫ (α_ _ _ _).inv ≫ (φ ⊗ₘ ψ) ≫ (λ_ (𝟙_ C)).hom by
    obtain ⟨as, bs, u, φ, ψ, hu, hφ, hψ, e⟩ := aux hf rfl
    exact ⟨as, bs, u, φ, ψ, hu, hφ, hψ, eq_of_heq e⟩
  intro l g hg
  induction hg with
  | nil => exact fun h => absurd h.symm (List.cons_ne_nil _ _)
  | @block l as bs u φ ψ hu hφ hψ ih =>
    intro p ps hl
    subst hl
    cases hu with
    | @left _ _ as _ u hu =>
      exact ⟨as, bs, u, φ, ψ, hu, hφ, hψ, heq_of_eq (by simp only [Category.assoc])⟩
    | @right _ _ _ bs u hu =>
      obtain ⟨cs, ds, v, φ', ψ', hv, hφ', hψ', e'⟩ := ih rfl
      obtain rfl := eq_of_heq e'
      obtain ⟨es, u', w, hu', hw, e⟩ := hu.regroup hv
      refine ⟨cs, es, u', φ', _, hu', hφ', .block hw hφ hψ', heq_of_eq ?_⟩
      have h₁ : (φ ⊗ₘ ((F.X p ◁ v) ≫ (α_ _ _ _).inv ≫ (φ' ⊗ₘ ψ') ≫ (λ_ (𝟙_ C)).hom)) =
          F.legsObj as ◁ ((F.X p ◁ v) ≫ (α_ _ _ _).inv) ≫
            (φ ⊗ₘ (φ' ⊗ₘ ψ')) ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom := by
        simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
          Category.assoc]
      rw [h₁]
      simp only [whiskerLeft_comp, Category.assoc]
      rw [← whiskerLeft_tensorCrossing_assoc, ← whiskerLeft_comp_assoc (F.X p), e]
      simp only [whiskerLeft_comp, Category.assoc]
      rw [← reassoc_of% (tensorCrossing_tensor_left (F.X p) (F.legsObj cs) (F.legsObj as)
        (F.legsObj ds)), ← reassoc_of% (tensorCrossing_naturality φ' φ ψ'), tensorCrossing_unit,
        Category.id_comp, associator_inv_naturality_right_assoc]
      congr 2
      simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id,
        Category.id_comp]

/-- A rotation of the first leg. -/
theorem IsEvalTensor.spin_head {p : ℤ} {ps : List ℤ} {f} (hf : F.IsEvalTensor (p :: ps) f)
    (n : ℤ) : F.IsEvalTensor (p :: ps) ((F.spin p n ▷ F.legsObj ps) ≫ f) := by
  obtain ⟨as, bs, u, φ, ψ, hu, hφ, hψ, rfl⟩ := hf.exists_head
  have e : (F.spin p n ▷ F.legsObj ps) ≫ (F.X p ◁ u) ≫ (α_ _ _ _).inv ≫ (φ ⊗ₘ ψ) ≫
      (λ_ (𝟙_ C)).hom = ((F.X p ◁ u) ≫ (α_ _ _ _).inv) ≫
        (((F.spin p n ▷ F.legsObj as) ≫ φ) ⊗ₘ ψ) ≫ (λ_ (𝟙_ C)).hom := by
    rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.id_comp]
    simp only [Category.assoc]
  exact e ▸ .block (hu.left p) (hφ.spin_head n) hψ

/-- A disc put on the first leg. -/
theorem IsEvalTensor.one_head {ps : List ℤ} {f} (hf : F.IsEvalTensor (0 :: ps) f) :
    F.IsEvalTensor ps ((λ_ (F.legsObj ps)).inv ≫ (F.one ▷ F.legsObj ps) ≫ f) := by
  obtain ⟨as, bs, u, φ, ψ, hu, hφ, hψ, rfl⟩ := hf.exists_head
  have e : (λ_ (F.legsObj ps)).inv ≫ (F.one ▷ F.legsObj ps) ≫ (F.X 0 ◁ u) ≫ (α_ _ _ _).inv ≫
      (φ ⊗ₘ ψ) ≫ (λ_ (𝟙_ C)).hom =
      u ≫ (((λ_ (F.legsObj as)).inv ≫ (F.one ▷ F.legsObj as) ≫ φ) ⊗ₘ ψ) ≫ (λ_ (𝟙_ C)).hom := by
    rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
    congr 1
    simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
    monoidal
  exact e ▸ .block hu hφ.one_head hψ

/-- The first leg split as a product. -/
theorem IsEvalTensor.mul_head {p q s : ℤ} {ps : List ℤ} {f} (hf : F.IsEvalTensor (s :: ps) f)
    (h : p + q = s) :
    F.IsEvalTensor (p :: q :: ps) ((α_ _ _ _).inv ≫ (F.mul h ▷ F.legsObj ps) ≫ f) := by
  obtain ⟨as, bs, u, φ, ψ, hu, hφ, hψ, rfl⟩ := hf.exists_head
  have e : (α_ _ _ _).inv ≫ (F.mul h ▷ F.legsObj ps) ≫ (F.X s ◁ u) ≫ (α_ _ _ _).inv ≫
      (φ ⊗ₘ ψ) ≫ (λ_ (𝟙_ C)).hom =
      ((F.X p ◁ ((F.X q ◁ u) ≫ (α_ _ _ _).inv)) ≫ (α_ _ _ _).inv) ≫
        (((α_ _ _ _).inv ≫ (F.mul h ▷ F.legsObj as) ≫ φ) ⊗ₘ ψ) ≫ (λ_ (𝟙_ C)).hom := by
    rw [← whisker_exchange_assoc]
    simp only [tensorHom_def, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    monoidal
  exact e ▸ .block ((hu.left q).left p) (hφ.mul_head h) hψ

/-- A new first leg with the counit. -/
theorem IsEvalTensor.counit_head {ps : List ℤ} {f} (hf : F.IsEvalTensor ps f) :
    F.IsEvalTensor (2 :: ps) ((F.counit ▷ F.legsObj ps) ≫ (λ_ (F.legsObj ps)).hom ≫ f) := by
  have hc : F.IsEval [2] ((ρ_ (F.X 2)).hom ≫ F.counit) := by
    have h := IsLegsProduct.isEval_cons (F := F) (p := 2) .one [] (add_zero 2) (by simp)
    have e : (F.X 2 ◁ F.one) ≫ F.mul (add_zero (2 : ℤ)) = (ρ_ (F.X 2)).hom := by
      rw [F.mul_eq_braiding (add_zero 2) (zero_add 2), ← whiskerLeft_comp_assoc, spin_degree_zero,
        Category.comp_id, BraidedCategory.braiding_naturality_right_assoc,
        ← cancel_epi (ρ_ (F.X 2)).inv, ← Category.assoc, rightUnitor_inv_braiding, F.cap_mul,
        Iso.inv_hom_id]
    simp only [handlesMul, eqToHom_refl, Category.id_comp] at h
    rwa [reassoc_of% e] at h
  have e : (F.counit ▷ F.legsObj ps) ≫ (λ_ (F.legsObj ps)).hom ≫ f =
      ((F.X 2 ◁ (λ_ (F.legsObj ps)).inv) ≫ (α_ _ _ _).inv) ≫
        (((ρ_ (F.X 2)).hom ≫ F.counit) ⊗ₘ f) ≫ (λ_ (𝟙_ C)).hom := by
    simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
    monoidal
  exact e ▸ .block ((Shuffle.allRight ps).left 2) hc hf

/-- The first leg split. -/
theorem IsEvalTensor.split_head {s i j p : ℤ} (h : i + j = 2) (h' : s + i = p) {ps : List ℤ} {f}
    (hf : F.IsEvalTensor (p :: j :: ps) f) :
    F.IsEvalTensor (s :: ps) ((F.splitting h h' ▷ F.legsObj ps) ≫ (α_ _ _ _).hom ≫ f) := by
  obtain ⟨as, bs, u, φ, ψ, hu, hφ, hψ, rfl⟩ := hf.exists_head
  cases hu with
  | @left _ _ as _ u hu =>
    have e : (F.splitting h h' ▷ F.legsObj ps) ≫ (α_ _ _ _).hom ≫
        (F.X p ◁ ((F.X j ◁ u) ≫ (α_ _ _ _).inv)) ≫ (α_ _ _ _).inv ≫ (φ ⊗ₘ ψ) ≫ (λ_ (𝟙_ C)).hom =
        ((F.X s ◁ u) ≫ (α_ _ _ _).inv) ≫
          (((F.splitting h h' ▷ F.legsObj as) ≫ (α_ _ _ _).hom ≫ φ) ⊗ₘ ψ) ≫
            (λ_ (𝟙_ C)).hom := by
      simp only [tensorHom_def, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc]
      monoidal
    exact e ▸ .block (hu.left s) (hφ.split_self h h') hψ
  | @right _ _ _ bs u hu =>
    obtain ⟨cs, ds, v, φ', ψ', hv, hφ', hψ', rfl⟩ := hψ.exists_head
    obtain ⟨es, u', w, hu', hw, e⟩ := hu.regroup_assoc hv
    have e₁ : (F.splitting h h' ▷ F.legsObj ps) ≫ (α_ _ _ _).hom ≫
        (F.X p ◁ ((F.X j ◁ u) ≫ tensorCrossing _ _ _)) ≫ (α_ _ _ _).inv ≫
          (φ ⊗ₘ ((F.X j ◁ v) ≫ (α_ _ _ _).inv ≫ (φ' ⊗ₘ ψ') ≫ (λ_ (𝟙_ C)).hom)) ≫
            (λ_ (𝟙_ C)).hom =
        ((F.X s ◁ u') ≫ (α_ _ _ _).inv) ≫
          (((F.splitting h h' ▷ F.legsObj es) ≫ (α_ _ _ _).hom ≫
            ((F.X p ◁ ((F.X j ◁ w) ≫ tensorCrossing _ _ _)) ≫ (α_ _ _ _).inv) ≫ (φ ⊗ₘ φ') ≫
              (λ_ (𝟙_ C)).hom) ⊗ₘ ψ') ≫ (λ_ (𝟙_ C)).hom := by
      have h₁ : (φ ⊗ₘ ((F.X j ◁ v) ≫ (α_ _ _ _).inv ≫ (φ' ⊗ₘ ψ') ≫ (λ_ (𝟙_ C)).hom)) =
          F.legsObj (p :: as) ◁ (F.X j ◁ v) ≫ F.legsObj (p :: as) ◁ (α_ _ _ _).inv ≫
            (φ ⊗ₘ (φ' ⊗ₘ ψ')) ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom := by
        simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
      rw [h₁]
      simp only [whiskerLeft_comp, Category.assoc]
      rw [← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc (F.X p)
        (tensorCrossing _ _ _), ← whiskerLeft_tensorCrossing, ← whiskerLeft_comp_assoc (F.X p),
        ← whiskerLeft_comp_assoc (F.X j), e]
      simp only [tensorHom_def, tensorCrossing, comp_whiskerRight, whiskerLeft_comp,
        Category.assoc]
      rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc]
      monoidal
    exact e₁ ▸ .block (hu'.left s) (hφ.split_join h h' hw hφ') hψ'

end CobordismLow.FramedFrobenius
