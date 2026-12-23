import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Counit

/-!
# Transformations out of left extended families

For a map `f : C ⟶ D` and a quasicategory with colimits of the diagrams on the slices
`C ×_D D_{/d}`, a class of transformations from a left extended family to any family on the
collage of `f` is determined by its restriction to `C`, and every class on `C` is a restriction.

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.17.

## Main results

* `InfinityCat.KanExtensions.exists_cylinderHom_sourceRestriction_eq`
* `InfinityCat.KanExtensions.cylinderHom_eq_of_sourceRestriction_eq`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage)
open SSet.mapCollage (inclSource inclBase)
open HomologyTheories

universe u

noncomputable section

namespace InfinityCat.KanExtensions

section Classes

variable {W X M Z : SSet.{u}} [SSet.Quasicategory M]

/-- Transformations of one class keep a common class after composition on the outside. -/
theorem cylinderHom_postcomp_congr [SSet.Quasicategory Z] (φ : M ⟶ Z) {g h : X ⟶ M}
    {a a' : X ⊗ Δ[1] ⟶ M} {a₀ : SSet.ι₀ ≫ a = g} {a₁ : SSet.ι₁ ≫ a = h}
    {a₀' : SSet.ι₀ ≫ a' = g} {a₁' : SSet.ι₁ ≫ a' = h}
    (e : cylinderHom a a₀ a₁ = cylinderHom a' a₀' a₁') {g' h' : X ⟶ Z} (hg : g ≫ φ = g')
    (hh : h ≫ φ = h') :
    cylinderHom (a ≫ φ) (f := g') (g := h') (by rw [← Category.assoc, a₀, hg])
        (by rw [← Category.assoc, a₁, hh]) =
      cylinderHom (a' ≫ φ) (by rw [← Category.assoc, a₀', hg])
        (by rw [← Category.assoc, a₁', hh]) := by
  have k := cylinderHom_postcomp_comp φ (SSet.ι₀_fst_assoc _ g) (SSet.ι₁_fst_assoc _ g) a₀ a₁
    a₀' a₁' hg hg hh (by rw [cylinderHom_fst, Category.id_comp, e])
  simp only [Category.assoc, hg, cylinderHom_fst, Category.id_comp] at k
  exact k

/-- Transformations of one class keep a common class after composition on the inside. -/
theorem cylinderHom_whiskerRight_congr (w : W ⟶ X) {g h : X ⟶ M}
    {a a' : X ⊗ Δ[1] ⟶ M} {a₀ : SSet.ι₀ ≫ a = g} {a₁ : SSet.ι₁ ≫ a = h}
    {a₀' : SSet.ι₀ ≫ a' = g} {a₁' : SSet.ι₁ ≫ a' = h}
    (e : cylinderHom a a₀ a₁ = cylinderHom a' a₀' a₁') {g' h' : W ⟶ M} (hg : w ≫ g = g')
    (hh : w ≫ h = h') :
    cylinderHom (w ▷ Δ[1] ≫ a) (f := g') (g := h') (by rw [SSet.ι₀_comp_assoc, a₀, hg])
        (by rw [SSet.ι₁_comp_assoc, a₁, hh]) =
      cylinderHom (w ▷ Δ[1] ≫ a') (by rw [SSet.ι₀_comp_assoc, a₀', hg])
        (by rw [SSet.ι₁_comp_assoc, a₁', hh]) := by
  have k := cylinderHom_whiskerRight_comp w (SSet.ι₀_fst_assoc _ g) (SSet.ι₁_fst_assoc _ g) a₀ a₁
    a₀' a₁' hg hg hh (by rw [cylinderHom_fst, Category.id_comp, e])
  simp only [CartesianMonoidalCategory.whiskerRight_fst_assoc, hg, cylinderHom_fst,
    Category.id_comp] at k
  exact k

end Classes

variable {C D E Y : SSet.{u}} {f : C ⟶ D} [SSet.Quasicategory C] [SSet.Quasicategory D]
  [SSet.Quasicategory E] [SSet.Quasicategory Y]

/-- At a left extended family the counit is invertible. -/
theorem isIso_counit_of_isLeftExtended (hE : ∀ F : C ⟶ E, HasColimitsAlong f F)
    {L : (ihom C).obj E ⟶ (ihom (mapCollage f)).obj E}
    (hL : L ≫ sourceRestriction f E = 𝟙 _) (hext : IsLeftExtended f (MonoidalClosed.uncurry L))
    {ε : (ihom (mapCollage f)).obj E ⊗ Δ[1] ⟶ (ihom (mapCollage f)).obj E}
    (ε₀ : SSet.ι₀ ≫ ε = sourceRestriction f E ≫ L) (ε₁ : SSet.ι₁ ≫ ε = 𝟙 _)
    (hεL : cylinderHom (L ▷ Δ[1] ≫ ε) (f := L) (g := L)
      (by rw [SSet.ι₀_comp_assoc, ε₀, ← Category.assoc, hL, Category.id_comp])
      (by rw [SSet.ι₁_comp_assoc, ε₁, Category.comp_id]) = 𝟙 _)
    {g : Y ⟶ (ihom (mapCollage f)).obj E} (hg : IsLeftExtended f (MonoidalClosed.uncurry g))
    (h₀ : SSet.ι₀ ≫ g ▷ Δ[1] ≫ ε = g ≫ sourceRestriction f E ≫ L)
    (h₁ : SSet.ι₁ ≫ g ▷ Δ[1] ≫ ε = g) : IsIso (cylinderHom (g ▷ Δ[1] ≫ ε) h₀ h₁) := by
  have := SSet.mapCollage.quasicategory f
  let ρ := sourceRestriction f E
  have hLρ : L ≫ ρ = 𝟙 _ := hL
  have hGH : inclSource f ▷ Y ≫ MonoidalClosed.uncurry g =
      inclSource f ▷ Y ≫ MonoidalClosed.uncurry (g ≫ ρ ≫ L) := by
    rw [← uncurry_pre_app, ← uncurry_pre_app]
    simp only [Category.assoc, ρ, hL, Category.comp_id]
  obtain ⟨G₀, a, b, hG₀, a₀, a₁, b₀, b₁, ha, hb⟩ :=
    exists_isLeftExtended_span hGH fun _ ↦ hE _
  have hH : IsLeftExtended f (MonoidalClosed.uncurry (g ≫ ρ ≫ L)) := by
    rw [← Category.assoc, uncurry_natural_left]
    exact hext.comp (g ≫ ρ)
  let A := curryTransformation a
  let B := curryTransformation b
  have A₀ : SSet.ι₀ ≫ A = MonoidalClosed.curry G₀ := by rw [ι₀_curryTransformation, a₀]
  have A₁ : SSet.ι₁ ≫ A = g := by rw [ι₁_curryTransformation, a₁, curry_uncurry]
  have B₀ : SSet.ι₀ ≫ B = MonoidalClosed.curry G₀ := by rw [ι₀_curryTransformation, b₀]
  have B₁ : SSet.ι₁ ≫ B = g ≫ ρ ≫ L := by rw [ι₁_curryTransformation, b₁, curry_uncurry]
  have iA := isIso_cylinderHom A A₀ A₁ (isInvertibleTransformation_curryTransformation a
    (isInvertibleTransformation_of_isLeftExtended a ha (a₀ ▸ hG₀) (a₁ ▸ hg)))
  have iB := isIso_cylinderHom B B₀ B₁ (isInvertibleTransformation_curryTransformation b
    (isInvertibleTransformation_of_isLeftExtended b hb (b₀ ▸ hG₀) (b₁ ▸ hH)))
  obtain ⟨φ, φ₀, φ₁, hφ⟩ :=
    exists_cylinderHom_eq (inv (cylinderHom B B₀ B₁) ≫ cylinderHom A A₀ A₁)
  have eA : A ≫ ρ = fst _ _ ≫ g ≫ ρ :=
    (curryTransformation_sourceRestriction f a _ ha).trans
      (by rw [← uncurry_pre_app, curry_uncurry])
  have eB : B ≫ ρ = fst _ _ ≫ g ≫ ρ :=
    (curryTransformation_sourceRestriction f b _ hb).trans
      (by rw [← uncurry_pre_app, curry_uncurry])
  have hG₀ρ : MonoidalClosed.curry G₀ ≫ ρ = g ≫ ρ := by
    rw [← A₀, Category.assoc, eA, SSet.ι₀_fst_assoc]
  have hgρ : (g ≫ ρ ≫ L) ≫ ρ = g ≫ ρ := by simp only [Category.assoc, hLρ, Category.comp_id]
  have hφρ : cylinderHom (φ ≫ ρ) (f := g ≫ ρ) (g := g ≫ ρ)
      (by rw [← Category.assoc, φ₀, hgρ]) (by rw [← Category.assoc, φ₁]) = 𝟙 _ := by
    have h := cylinderHom_postcomp_comp ρ B₀ B₁ φ₀ φ₁ A₀ A₁ hG₀ρ hgρ rfl
      (by rw [hφ, IsIso.hom_inv_id_assoc])
    simp only [eA, eB] at h
    rw [cylinderHom_fst (g ≫ ρ), Category.id_comp] at h
    exact h
  have hnat := cylinderHom_interchange_of_eq φ₀ φ₁ ε₀ ε₁ (t₀₀ := g ≫ ρ ≫ L)
    (t₀₁ := g ≫ ρ ≫ L) (t₁₀ := g ≫ ρ ≫ L) (t₁₁ := g)
    (by simp only [Category.assoc, ρ, reassoc_of% hL])
    (Category.comp_id _) rfl (Category.comp_id _)
  have h₀' : cylinderHom ((g ≫ ρ ≫ L) ▷ Δ[1] ≫ ε) (f := g ≫ ρ ≫ L) (g := g ≫ ρ ≫ L)
      (by rw [SSet.ι₀_comp_assoc, ε₀]; simp only [Category.assoc, ρ, reassoc_of% hL])
      (by rw [SSet.ι₁_comp_assoc, ε₁, Category.comp_id]) = 𝟙 _ :=
    (cylinderHom_congr (by
      rw [← Category.assoc g, comp_whiskerRight, Category.assoc])).trans
      (cylinderHom_whiskerRight_eq_id (g ≫ ρ) hεL (Category.assoc _ _ _)
        (by rw [SSet.ι₀_comp_assoc, SSet.ι₀_comp_assoc, ε₀]
            simp only [Category.assoc, ρ, reassoc_of% hL])
        (by rw [SSet.ι₁_comp_assoc, SSet.ι₁_comp_assoc, ε₁, Category.comp_id, Category.assoc]))
  have h₁' := cylinderHom_postcomp_eq_id L hφρ (g' := g ≫ ρ ≫ L) (Category.assoc _ _ _)
    (by rw [Category.assoc, reassoc_of% φ₀]; simp only [ρ, reassoc_of% hL])
    (by rw [Category.assoc, reassoc_of% φ₁])
  have e : cylinderHom (g ▷ Δ[1] ≫ ε) h₀ h₁ = cylinderHom φ φ₀ φ₁ := by
    refine (Category.id_comp _).symm.trans (Eq.trans ?_ (Category.id_comp _))
    refine (congrArg (· ≫ _) ((cylinderHom_congr (Category.assoc φ ρ L).symm).trans h₁')).symm.trans
      (hnat.symm.trans ?_)
    exact congrArg₂ (· ≫ ·) h₀' (cylinderHom_congr (Category.comp_id _))
  rw [e, hφ]
  infer_instance

variable (hE : ∀ F : C ⟶ E, HasColimitsAlong f F)
  {g h : Y ⟶ (ihom (mapCollage f)).obj E} (hg : IsLeftExtended f (MonoidalClosed.uncurry g))

include hE hg

/-- A class of transformations on the source from a left extended family is the restriction of
one on the collage. -/
theorem exists_cylinderHom_sourceRestriction_eq {g' h' : Y ⟶ (ihom C).obj E}
    (hg' : g ≫ sourceRestriction f E = g') (hh' : h ≫ sourceRestriction f E = h')
    (b : Y ⊗ Δ[1] ⟶ (ihom C).obj E) (b₀ : SSet.ι₀ ≫ b = g') (b₁ : SSet.ι₁ ≫ b = h') :
    ∃ (a : Y ⊗ Δ[1] ⟶ (ihom (mapCollage f)).obj E) (a₀ : SSet.ι₀ ≫ a = g)
      (a₁ : SSet.ι₁ ≫ a = h),
      cylinderHom (a ≫ sourceRestriction f E) (f := g') (g := h')
          (by rw [← Category.assoc, a₀, hg']) (by rw [← Category.assoc, a₁, hh']) =
        cylinderHom b b₀ b₁ := by
  subst hg' hh'
  obtain ⟨L, hL, hext⟩ := exists_section f hE
  obtain ⟨ε, ε₀, ε₁, hερ, hεL⟩ := exists_counit f hE hL hext
  let ρ := sourceRestriction f E
  have hLρ : L ≫ ρ = 𝟙 _ := hL
  have eg₀ : SSet.ι₀ ≫ g ▷ Δ[1] ≫ ε = g ≫ ρ ≫ L := by rw [SSet.ι₀_comp_assoc, ε₀]
  have eg₁ : SSet.ι₁ ≫ g ▷ Δ[1] ≫ ε = g := by rw [SSet.ι₁_comp_assoc, ε₁, Category.comp_id]
  have eh₀ : SSet.ι₀ ≫ h ▷ Δ[1] ≫ ε = h ≫ ρ ≫ L := by rw [SSet.ι₀_comp_assoc, ε₀]
  have eh₁ : SSet.ι₁ ≫ h ▷ Δ[1] ≫ ε = h := by rw [SSet.ι₁_comp_assoc, ε₁, Category.comp_id]
  have bL₀ : SSet.ι₀ ≫ b ≫ L = g ≫ ρ ≫ L := by rw [reassoc_of% b₀]
  have bL₁ : SSet.ι₁ ≫ b ≫ L = h ≫ ρ ≫ L := by rw [reassoc_of% b₁]
  have := isIso_counit_of_isLeftExtended hE hL hext ε₀ ε₁ hεL hg eg₀ eg₁
  obtain ⟨c, c₀, c₁, hc⟩ := exists_cylinderHom_eq
    (cylinderHom (b ≫ L) bL₀ bL₁ ≫ cylinderHom (h ▷ Δ[1] ≫ ε) eh₀ eh₁)
  obtain ⟨a, a₀, a₁, ha⟩ := exists_cylinderHom_eq
    (inv (cylinderHom (g ▷ Δ[1] ≫ ε) eg₀ eg₁) ≫ cylinderHom c c₀ c₁)
  refine ⟨a, a₀, a₁, ?_⟩
  have k₁ := cylinderHom_postcomp_comp ρ bL₀ bL₁ eh₀ eh₁ c₀ c₁ (f' := g ≫ ρ) (g' := h ≫ ρ)
    (k' := h ≫ ρ) (by simp only [Category.assoc, hLρ, Category.comp_id])
    (by simp only [Category.assoc, hLρ, Category.comp_id]) rfl hc.symm
  have k₂ := cylinderHom_postcomp_comp ρ eg₀ eg₁ a₀ a₁ c₀ c₁ (f' := g ≫ ρ) (g' := g ≫ ρ)
    (k' := h ≫ ρ) (by simp only [Category.assoc, hLρ, Category.comp_id]) rfl rfl
    (by rw [ha, IsIso.hom_inv_id_assoc])
  have hid : ∀ (k : Y ⟶ (ihom (mapCollage f)).obj E) (p₀ : SSet.ι₀ ≫ (k ▷ Δ[1] ≫ ε) ≫ ρ = k ≫ ρ)
      (p₁ : SSet.ι₁ ≫ (k ▷ Δ[1] ≫ ε) ≫ ρ = k ≫ ρ),
      cylinderHom ((k ▷ Δ[1] ≫ ε) ≫ ρ) p₀ p₁ = 𝟙 _ := fun k p₀ p₁ ↦
    (cylinderHom_congr (Category.assoc _ _ _)).trans
      (cylinderHom_whiskerRight_eq_id k hερ rfl
        (by rw [← Category.assoc (k ▷ Δ[1])]; exact p₀)
        (by rw [← Category.assoc (k ▷ Δ[1])]; exact p₁))
  rw [hid g, Category.id_comp] at k₂
  rw [hid h, Category.comp_id] at k₁
  refine (cylinderHom_congr rfl).trans (k₂.trans (k₁.symm.trans (cylinderHom_congr ?_)))
  rw [Category.assoc, hLρ, Category.comp_id]

/-- Classes of transformations from a left extended family with one restriction to the source
are equal. -/
theorem cylinderHom_eq_of_sourceRestriction_eq {g' h' : Y ⟶ (ihom C).obj E}
    (hg' : g ≫ sourceRestriction f E = g') (hh' : h ≫ sourceRestriction f E = h')
    {a a' : Y ⊗ Δ[1] ⟶ (ihom (mapCollage f)).obj E}
    {a₀ : SSet.ι₀ ≫ a = g} {a₁ : SSet.ι₁ ≫ a = h} {a₀' : SSet.ι₀ ≫ a' = g}
    {a₁' : SSet.ι₁ ≫ a' = h}
    (e : cylinderHom (a ≫ sourceRestriction f E) (f := g') (g := h')
          (by rw [← Category.assoc, a₀, hg']) (by rw [← Category.assoc, a₁, hh']) =
        cylinderHom (a' ≫ sourceRestriction f E) (by rw [← Category.assoc, a₀', hg'])
          (by rw [← Category.assoc, a₁', hh'])) :
    cylinderHom a a₀ a₁ = cylinderHom a' a₀' a₁' := by
  subst hg' hh'
  obtain ⟨L, hL, hext⟩ := exists_section f hE
  obtain ⟨ε, ε₀, ε₁, -, hεL⟩ := exists_counit f hE hL hext
  let ρ := sourceRestriction f E
  have eg₀ : SSet.ι₀ ≫ g ▷ Δ[1] ≫ ε = g ≫ ρ ≫ L := by rw [SSet.ι₀_comp_assoc, ε₀]
  have eg₁ : SSet.ι₁ ≫ g ▷ Δ[1] ≫ ε = g := by rw [SSet.ι₁_comp_assoc, ε₁, Category.comp_id]
  have := isIso_counit_of_isLeftExtended hE hL hext ε₀ ε₁ hεL hg eg₀ eg₁
  refine (cancel_epi (cylinderHom (g ▷ Δ[1] ≫ ε) eg₀ eg₁)).1 ?_
  have n := cylinderHom_interchange_of_eq a₀ a₁ ε₀ ε₁ (t₀₀ := g ≫ ρ ≫ L) (t₀₁ := g)
    (t₁₀ := h ≫ ρ ≫ L) (t₁₁ := h) rfl (Category.comp_id _) rfl (Category.comp_id _)
  have n' := cylinderHom_interchange_of_eq a₀' a₁' ε₀ ε₁ (t₀₀ := g ≫ ρ ≫ L) (t₀₁ := g)
    (t₁₀ := h ≫ ρ ≫ L) (t₁₁ := h) rfl (Category.comp_id _) rfl (Category.comp_id _)
  have k := cylinderHom_postcomp_congr L e (g' := g ≫ ρ ≫ L) (h' := h ≫ ρ ≫ L)
    (Category.assoc _ _ _) (Category.assoc _ _ _)
  simp only [Category.assoc] at k
  refine (congrArg (_ ≫ ·) (cylinderHom_congr (Category.comp_id _).symm)).trans
    (n.trans (Eq.trans ?_ (n'.symm.trans
      (congrArg (_ ≫ ·) (cylinderHom_congr (Category.comp_id _))))))
  exact congrArg (· ≫ _) k

end InfinityCat.KanExtensions
