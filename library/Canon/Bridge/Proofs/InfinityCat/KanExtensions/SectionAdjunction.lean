import Canon.HomologyTheories.Proofs.Currying.AdjointEquivalenceCriterion

/-!
# Adjunctions from a section with a counit

If `ρ : M ⟶ X` has a section `L` and a transformation from `ρ ≫ L` to the identity whose images
under `ρ` and at `L` are identities, and `j : M ⟶ Z` has a section `r` and a transformation from
the identity to `j ≫ r` whose images under `j` and at `r` are identities, then `L ≫ j` is left
adjoint to `r ≫ ρ`.

## Main results

* `InfinityCat.KanExtensions.exists_adjunction_of_section`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)
open HomologyTheories

universe u

noncomputable section

namespace InfinityCat.KanExtensions

variable {X M : SSet.{u}} [SSet.Quasicategory M]

/-- Transformations which are equal have the same class. -/
theorem cylinderHom_congr {g g' : X ⟶ M} {a a' : X ⊗ Δ[1] ⟶ M} (h : a = a')
    {a₀ : SSet.ι₀ ≫ a = g} {a₁ : SSet.ι₁ ≫ a = g'} {a₀' : SSet.ι₀ ≫ a' = g}
    {a₁' : SSet.ι₁ ≫ a' = g'} : cylinderHom a a₀ a₁ = cylinderHom a' a₀' a₁' := by
  subst h
  rfl

/-- A transformation with the class of the identity keeps it after whiskering on the inside. -/
theorem cylinderHom_whiskerRight_eq_id {W : SSet.{u}} (w : W ⟶ X) {g : X ⟶ M}
    {a : X ⊗ Δ[1] ⟶ M} {a₀ : SSet.ι₀ ≫ a = g} {a₁ : SSet.ι₁ ≫ a = g}
    (ha : cylinderHom a a₀ a₁ = 𝟙 _) {g' : W ⟶ M} (hg : w ≫ g = g')
    (h₀ : SSet.ι₀ ≫ w ▷ Δ[1] ≫ a = g') (h₁ : SSet.ι₁ ≫ w ▷ Δ[1] ≫ a = g') :
    cylinderHom (w ▷ Δ[1] ≫ a) h₀ h₁ = 𝟙 _ := by
  have h := cylinderHom_whiskerRight_comp w (SSet.ι₀_fst_assoc _ g) (SSet.ι₁_fst_assoc _ g)
    (SSet.ι₀_fst_assoc _ g) (SSet.ι₁_fst_assoc _ g) a₀ a₁ hg hg hg
    (by rw [ha, cylinderHom_fst, Category.id_comp])
  simp only [CartesianMonoidalCategory.whiskerRight_fst_assoc, hg, cylinderHom_fst,
    Category.id_comp] at h
  exact h.symm

/-- A transformation with the class of the identity keeps it after whiskering on the outside. -/
theorem cylinderHom_postcomp_eq_id {Z : SSet.{u}} [SSet.Quasicategory Z] (φ : M ⟶ Z)
    {g : X ⟶ M} {a : X ⊗ Δ[1] ⟶ M} {a₀ : SSet.ι₀ ≫ a = g} {a₁ : SSet.ι₁ ≫ a = g}
    (ha : cylinderHom a a₀ a₁ = 𝟙 _) {g' : X ⟶ Z} (hg : g ≫ φ = g')
    (h₀ : SSet.ι₀ ≫ a ≫ φ = g') (h₁ : SSet.ι₁ ≫ a ≫ φ = g') :
    cylinderHom (a ≫ φ) h₀ h₁ = 𝟙 _ := by
  have h := cylinderHom_postcomp_comp φ (SSet.ι₀_fst_assoc _ g) (SSet.ι₁_fst_assoc _ g)
    (SSet.ι₀_fst_assoc _ g) (SSet.ι₁_fst_assoc _ g) a₀ a₁ hg hg hg
    (by rw [ha, cylinderHom_fst, Category.id_comp])
  simp only [Category.assoc, hg, cylinderHom_fst, Category.id_comp] at h
  exact h.symm

/-- A constant transformation has the class of the identity. -/
theorem cylinderHom_eq_id_of_eq {g : X ⟶ M} {a : X ⊗ Δ[1] ⟶ M} (h : a = fst _ _ ≫ g)
    (a₀ : SSet.ι₀ ≫ a = g) (a₁ : SSet.ι₁ ≫ a = g) : cylinderHom a a₀ a₁ = 𝟙 _ :=
  (cylinderHom_congr h (a₀' := SSet.ι₀_fst_assoc _ g) (a₁' := SSet.ι₁_fst_assoc _ g)).trans
    (cylinderHom_fst g _ _)

/-- A section with a counit, followed by a coreflection, gives an adjunction. -/
theorem exists_adjunction_of_section {A B : SSet.QCat.{u}} (ρ : M ⟶ A.obj) (L : A.obj ⟶ M)
    (j : M ⟶ B.obj) (r : B.obj ⟶ M) (ε T : M ⊗ Δ[1] ⟶ M)
    (hL : L ≫ ρ = 𝟙 _) (hr : r ≫ j = 𝟙 _) (ε₀ : SSet.ι₀ ≫ ε = ρ ≫ L) (ε₁ : SSet.ι₁ ≫ ε = 𝟙 M)
    (T₀ : SSet.ι₀ ≫ T = 𝟙 M) (T₁ : SSet.ι₁ ≫ T = j ≫ r)
    (ερ₀ : SSet.ι₀ ≫ ε ≫ ρ = ρ) (ερ₁ : SSet.ι₁ ≫ ε ≫ ρ = ρ)
    (Lε₀ : SSet.ι₀ ≫ L ▷ Δ[1] ≫ ε = L) (Lε₁ : SSet.ι₁ ≫ L ▷ Δ[1] ≫ ε = L)
    (hερ : have := A.property; cylinderHom (ε ≫ ρ) ερ₀ ερ₁ = 𝟙 _)
    (hLε : cylinderHom (L ▷ Δ[1] ≫ ε) Lε₀ Lε₁ = 𝟙 _)
    (hTj : T ≫ j = fst _ _ ≫ j) (hrT : r ▷ Δ[1] ≫ T = fst _ _ ≫ r)
    (F : A ⟶ B) (G : B ⟶ A) (hF : F.hom = L ≫ j) (hG : G.hom = r ≫ ρ) :
    ∃ adj : InfinityCat.Adjunction F G, adj.unit = L ▷ Δ[1] ≫ T ≫ ρ := by
  have := A.property
  have := B.property
  have u₀ : SSet.ι₀ ≫ L ▷ Δ[1] ≫ T ≫ ρ = 𝟙 A.obj := by
    rw [SSet.ι₀_comp_assoc, reassoc_of% T₀, hL]
  have u₁ : SSet.ι₁ ≫ L ▷ Δ[1] ≫ T ≫ ρ = F.hom ≫ G.hom := by
    rw [SSet.ι₁_comp_assoc, reassoc_of% T₁, hF, hG, Category.assoc]
  have c₀ : SSet.ι₀ ≫ r ▷ Δ[1] ≫ ε ≫ j = G.hom ≫ F.hom := by
    rw [SSet.ι₀_comp_assoc, reassoc_of% ε₀, hF, hG, Category.assoc]
  have c₁ : SSet.ι₁ ≫ r ▷ Δ[1] ≫ ε ≫ j = 𝟙 B.obj := by
    rw [SSet.ι₁_comp_assoc, reassoc_of% ε₁, hr]
  have left : cylinderHom ((L ▷ Δ[1] ≫ T ≫ ρ) ≫ F.hom) (f := F.hom)
        (g := (F.hom ≫ G.hom) ≫ F.hom)
        (by rw [← Category.assoc, u₀, Category.id_comp]) (by rw [← Category.assoc, u₁]) ≫
      cylinderHom (F.hom ▷ Δ[1] ≫ r ▷ Δ[1] ≫ ε ≫ j) (g := F.hom)
        (by rw [SSet.ι₀_comp_assoc, c₀, Category.assoc])
        (by rw [SSet.ι₁_comp_assoc, c₁, Category.comp_id]) = 𝟙 _ := by
    have h := cylinderHom_interchange_of_eq (η := L ▷ Δ[1] ≫ T) (m := ε ≫ j)
      (φ₀ := L) (φ₁ := L ≫ j ≫ r) (k := ρ ≫ L ≫ j) (k' := j)
      (by rw [SSet.ι₀_comp_assoc, T₀, Category.comp_id]) (by rw [SSet.ι₁_comp_assoc, T₁])
      (by rw [reassoc_of% ε₀]) (by rw [reassoc_of% ε₁])
      (t₀₀ := F.hom) (t₀₁ := F.hom) (t₁₀ := (F.hom ≫ G.hom) ≫ F.hom) (t₁₁ := F.hom)
      (by rw [hF, reassoc_of% hL]) hF.symm
      (by rw [hF, hG]; simp only [Category.assoc])
      (by rw [hF, Category.assoc, Category.assoc, hr, Category.comp_id])
    have h₁ := cylinderHom_postcomp_eq_id j hLε hF.symm
      (by rw [Category.assoc, SSet.ι₀_comp_assoc, reassoc_of% ε₀, hF, reassoc_of% hL])
      (by rw [Category.assoc, SSet.ι₁_comp_assoc, reassoc_of% ε₁, hF])
    have h₂ : ∀ p₀ p₁, cylinderHom ((L ▷ Δ[1] ≫ T) ≫ j) (f := F.hom) (g := F.hom) p₀ p₁ = 𝟙 _ :=
      cylinderHom_eq_id_of_eq (by
        rw [Category.assoc, hTj, hF, CartesianMonoidalCategory.whiskerRight_fst_assoc])
    refine Eq.trans (congrArg₂ (· ≫ ·) (cylinderHom_congr ?_) (cylinderHom_congr ?_))
      (h.symm.trans ((congrArg₂ (· ≫ ·) ((cylinderHom_congr ?_).trans h₁) (h₂ _ _)).trans
        (Category.id_comp _)))
    · simp only [hF, Category.assoc]
    · simp only [hF, comp_whiskerRight, Category.assoc]
    · simp only [Category.assoc]
  have right : cylinderHom (G.hom ▷ Δ[1] ≫ L ▷ Δ[1] ≫ T ≫ ρ) (f := G.hom)
        (g := G.hom ≫ F.hom ≫ G.hom)
        (by rw [SSet.ι₀_comp_assoc, u₀, Category.comp_id]) (by rw [SSet.ι₁_comp_assoc, u₁]) ≫
      cylinderHom ((r ▷ Δ[1] ≫ ε ≫ j) ≫ G.hom) (g := G.hom)
        (by rw [← Category.assoc, c₀, Category.assoc])
        (by rw [← Category.assoc, c₁, Category.id_comp]) = 𝟙 _ := by
    have h := cylinderHom_interchange_of_eq (η := r ▷ Δ[1] ≫ ε) (m := T ≫ ρ)
      (φ₀ := r ≫ ρ ≫ L) (φ₁ := r) (k := ρ) (k' := j ≫ r ≫ ρ)
      (by rw [SSet.ι₀_comp_assoc, ε₀]) (by rw [SSet.ι₁_comp_assoc, ε₁, Category.comp_id])
      (by rw [reassoc_of% T₀]) (by rw [reassoc_of% T₁])
      (t₀₀ := G.hom) (t₀₁ := G.hom ≫ F.hom ≫ G.hom) (t₁₀ := G.hom) (t₁₁ := G.hom)
      (by rw [hG, Category.assoc, Category.assoc, hL, Category.comp_id])
      (by rw [hF, hG]; simp only [Category.assoc]) hG.symm
      (by rw [hG, reassoc_of% hr])
    have h₁ := cylinderHom_whiskerRight_eq_id r hερ hG.symm
      (by rw [SSet.ι₀_comp_assoc, ερ₀, hG]) (by rw [SSet.ι₁_comp_assoc, ερ₁, hG])
    have h₂ : ∀ p₀ p₁, cylinderHom (r ▷ Δ[1] ≫ T ≫ ρ) (f := G.hom) (g := G.hom) p₀ p₁ = 𝟙 _ :=
      cylinderHom_eq_id_of_eq (by rw [reassoc_of% hrT, hG])
    refine Eq.trans (congrArg₂ (· ≫ ·) (cylinderHom_congr ?_) (cylinderHom_congr ?_))
      (h.trans ((congrArg₂ (· ≫ ·) ((cylinderHom_congr ?_).trans h₁) (h₂ _ _)).trans
        (Category.id_comp _)))
    · simp only [hG, comp_whiskerRight, Category.assoc]
    · simp only [hG, Category.assoc]
    · simp only [Category.assoc]
  obtain ⟨σ, σ₂, σ₀, σ₁⟩ := (cylinderHom_comp_iff _ _ _ _ (SSet.ι₀_fst_assoc _ F.hom)
    (SSet.ι₁_fst_assoc _ F.hom)).1 (left.trans (cylinderHom_fst F.hom _ _).symm)
  obtain ⟨τ, τ₂, τ₀, τ₁⟩ := (cylinderHom_comp_iff _ _ _ _ (SSet.ι₀_fst_assoc _ G.hom)
    (SSet.ι₁_fst_assoc _ G.hom)).1 (right.trans (cylinderHom_fst G.hom _ _).symm)
  exact ⟨{ unit := L ▷ Δ[1] ≫ T ≫ ρ
           counit := r ▷ Δ[1] ≫ ε ≫ j
           ι₀_unit := u₀
           ι₁_unit := u₁
           ι₀_counit := c₀
           ι₁_counit := c₁
           left_triangle := ⟨σ, σ₂, σ₀, σ₁⟩
           right_triangle := ⟨τ, τ₂, τ₀, τ₁⟩ }, rfl⟩

end InfinityCat.KanExtensions
