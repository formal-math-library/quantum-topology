import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence

/-!
# Lifts up to homotopy against maps of Kan complexes

A weak equivalence of Kan complexes lifts against a monomorphism up to a homotopy that is constant
on the subobject.  Conversely a map of Kan complexes with such lifts against the boundaries of the
simplices is a weak equivalence.

## Main results

* `CobordismProgram.KanLifts.exists_lift_homotopy_rel`: the lifts.
* `CobordismProgram.KanLifts.isWeakEquivalence_of_lifts`: the criterion.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra Opposite Limits HigherCat

open scoped SSet.modelCategoryQuillen

namespace CobordismProgram.KanLifts

variable {A B K M X : SSet.{u}}

/-- An anodyne extension of Kan complexes has a retraction, homotopic to the identity by a
homotopy that is constant on the subobject. -/
theorem exists_retraction_homotopy [SSet.KanComplex A] [SSet.KanComplex B] (i : A ⟶ B)
    (hi : SSet.anodyneExtensions i) :
    ∃ (r : B ⟶ A) (D : B ⊗ Δ[1] ⟶ B), i ≫ r = 𝟙 A ∧ SSet.ι₀ ≫ D = 𝟙 B ∧
      SSet.ι₁ ≫ D = r ≫ i ∧ i ▷ Δ[1] ≫ D = fst _ _ ≫ i := by
  obtain ⟨r, hr⟩ := exists_extension_of_anodyneExtensions hi (𝟙 A)
  have : Mono (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι := inferInstance
  have : HasLiftingProperty i
      ((MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app B) :=
    hasLiftingProperty_pre_swap _ _ B (hasLiftingProperty_pre_app_of_anodyneExtensions _ hi B)
  have sq : CommSq (curry ((β_ _ A).hom ≫ fst _ _ ≫ i)) i
      ((MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app B)
      (curry (boundaryOneTensorDesc (𝟙 B) (r ≫ i))) := by
    refine ⟨uncurry_injective ?_⟩
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_pre, uncurry_curry,
      whisker_exchange_assoc, ← uncurry_eq, uncurry_curry, whiskerLeft_boundaryOneTensorDesc,
      Category.comp_id, reassoc_of% hr, boundary_ι_whiskerRight_comp]
    congr 1
  have hl := congrArg uncurry sq.fac_left
  have hr' := congrArg uncurry sq.fac_right
  rw [uncurry_natural_left, uncurry_curry] at hl
  rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq,
    uncurry_curry] at hr'
  obtain ⟨e₀, e₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hr'
  refine ⟨r, (β_ B _).hom ≫ uncurry sq.lift, hr, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ e₀
    ext n x
    rfl
  · refine Eq.trans ?_ e₁
    ext n x
    rfl
  · rw [BraidedCategory.braiding_naturality_left_assoc, hl, SymmetricCategory.symmetry_assoc]

/-- A weak equivalence of Kan complexes lifts against a monomorphism up to a homotopy which is
constant on the subobject. -/
theorem exists_lift_homotopy_rel [SSet.KanComplex A] [SSet.KanComplex B] (f : A ⟶ B)
    (hf : IsWeakEquivalence f) (i : K ⟶ M) [Mono i] (a : K ⟶ A) (b : M ⟶ B)
    (h : a ≫ f = i ≫ b) :
    ∃ (g : M ⟶ A) (T : M ⊗ Δ[1] ⟶ B), i ≫ g = a ∧ SSet.ι₀ ≫ T = b ∧ SSet.ι₁ ≫ T = g ≫ f ∧
      i ▷ Δ[1] ≫ T = fst _ _ ≫ a ≫ f := by
  obtain ⟨Z, j, p, hjp, hj, hp⟩ := exists_anodyne_fibration f
  have := kanComplex_of_fibration p
  have hjw := IsWeakEquivalence.of_anodyneExtensions hj
  have hpw : IsWeakEquivalence p := hjw.of_comp_left (hjp.symm ▸ hf)
  have := hasLiftingProperty_of_fibration_of_isWeakEquivalence hpw i
  have sq : CommSq (a ≫ j) i p b := ⟨by rw [Category.assoc, hjp, h]⟩
  obtain ⟨r, D, hjr, hD₀, hD₁, hD⟩ := exists_retraction_homotopy j hj
  refine ⟨sq.lift ≫ r, sq.lift ▷ Δ[1] ≫ D ≫ p, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, sq.fac_left, Category.assoc, hjr, Category.comp_id]
  · rw [SSet.ι₀_comp_assoc, reassoc_of% hD₀, sq.fac_right]
  · rw [SSet.ι₁_comp_assoc, reassoc_of% hD₁, hjp, Category.assoc]
  · rw [← comp_whiskerRight_assoc, sq.fac_left, comp_whiskerRight_assoc, reassoc_of% hD, hjp,
      whiskerRight_fst_assoc]

/-- A map of Kan complexes is a weak equivalence when it lifts against the boundary of every
simplex up to a homotopy which is constant on the boundary. -/
theorem isWeakEquivalence_of_lifts [SSet.KanComplex A] [SSet.KanComplex B] (g : A ⟶ B)
    (h : ∀ (l : ℕ) (σ : (∂Δ[l] : SSet.{u}) ⟶ A) (τ : Δ[l] ⟶ B), σ ≫ g = ∂Δ[l].ι ≫ τ →
      ∃ (L : Δ[l] ⟶ A) (G : Δ[l] ⊗ Δ[1] ⟶ B), ∂Δ[l].ι ≫ L = σ ∧ SSet.ι₀ ≫ G = τ ∧
        SSet.ι₁ ≫ G = L ≫ g ∧ ∂Δ[l].ι ▷ Δ[1] ≫ G = fst _ _ ≫ σ ≫ g) :
    IsWeakEquivalence g := by
  obtain ⟨Z, i, p, fac, hi, hp⟩ := exists_anodyne_fibration g
  have := kanComplex_of_fibration p
  have hiw := IsWeakEquivalence.of_anodyneExtensions hi
  obtain ⟨r, D, -, hD₀, hD₁, -⟩ := exists_retraction_homotopy i hi
  rw [← fac]
  refine hiw.comp (isWeakEquivalence_of_rlp_monomorphisms ?_)
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨l⟩
  refine ⟨fun {σ τ} w => ?_⟩
  -- move the boundary into the source
  obtain ⟨T, -, hT, hT₀⟩ := exists_lift_cylinder_of_mono ∂Δ[l].ι
    (p := terminal.from B) (terminal.from _) (σ ▷ Δ[1] ≫ D ≫ p) 0 τ
    (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _)
    (w.w.symm.trans (Eq.symm (by
      change SSet.ι₀ ≫ _ = _
      rw [SSet.ι₀_comp_assoc, reassoc_of% hD₀])))
  have hσ : (σ ≫ r) ≫ g = ∂Δ[l].ι ≫ SSet.ι₁ ≫ T := by
    rw [← SSet.ι₁_comp_assoc, hT, SSet.ι₁_comp_assoc, reassoc_of% hD₁, fac, Category.assoc]
  obtain ⟨L, G, hL, hG₀, hG₁, hG⟩ := h l (σ ≫ r) (SSet.ι₁ ≫ T) hσ
  -- undo the two homotopies by covering them
  obtain ⟨G₁, hG₁', hG₁₀, -⟩ := exists_lift_cylinder_of_mono ∂Δ[l].ι (p := p)
    G (fst _ _ ≫ (σ ≫ r) ≫ i) 1 (L ≫ i)
    (by rw [hG]; simp only [Category.assoc, fac])
    (by rw [Category.assoc, fac, ← hG₁]; rfl)
    (by rw [lift_fst_assoc, Category.id_comp, reassoc_of% hL, Category.assoc])
  have hL₁ : ∂Δ[l].ι ≫ SSet.ι₀ ≫ G₁ = (σ ≫ r) ≫ i := by
    rw [← SSet.ι₀_comp_assoc, hG₁₀, SSet.ι₀_fst_assoc]
  obtain ⟨G₂, hG₂, hG₂₀, -⟩ := exists_lift_cylinder_of_mono ∂Δ[l].ι (p := p)
    T (σ ▷ _ ≫ D) 1 (SSet.ι₀ ≫ G₁) (by rw [hT, Category.assoc])
    (by rw [Category.assoc, hG₁', hG₀]; rfl)
    (by
      change _ = SSet.ι₁ ≫ _
      rw [hL₁, SSet.ι₁_comp_assoc, hD₁, Category.assoc])
  refine CommSq.HasLift.mk' ⟨SSet.ι₀ ≫ G₂, ?_, ?_⟩
  · rw [← SSet.ι₀_comp_assoc, hG₂₀, SSet.ι₀_comp_assoc, hD₀, Category.comp_id]
  · rw [Category.assoc, hG₂]
    exact hT₀

end CobordismProgram.KanLifts
