import Canon.Bridge.Proofs.InfinityCat.KanExtensions.SectionAdjunction
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Universality
import Canon.Lemmas.InfinityCat.FunctorTransformations

/-!
# Restriction to the source of the collage and left Kan extension

For a map `f : C ⟶ D` and a quasicategory with colimits of the diagrams on the slices
`C ×_D D_{/d}`, restriction from the collage of `f` to `C` has a section given by pointwise left
Kan extensions, and a counit whose restriction to `C` and whose value on the section are the
identity.

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.17.

## Main results

* `InfinityCat.KanExtensions.exists_section`
* `InfinityCat.KanExtensions.exists_counit`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage)
open SSet.mapCollage (inclSource inclBase)
open HomologyTheories

universe u

noncomputable section

namespace InfinityCat.KanExtensions

variable {C D E : SSet.{u}} (f : C ⟶ D)

/-- Restriction along the inclusion of the source in the collage. -/
abbrev sourceRestriction (E : SSet.{u}) : (ihom (mapCollage f)).obj E ⟶ (ihom C).obj E :=
  (MonoidalClosed.pre (inclSource f)).app E

theorem fibreIncl_whiskerLeft {M Y Y' : SSet.{u}} (g : Y' ⟶ Y) (y : Y' _⦋0⦌) :
    fibreIncl (M := M) y ≫ M ◁ g = fibreIncl (g.app _ y) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp [fibreIncl, SSet.const_comp]

variable [SSet.Quasicategory E]

variable {f} in
/-- A reparametrised left extended family is left extended. -/
theorem IsLeftExtended.comp {Y Y' : SSet.{u}} {G : mapCollage f ⊗ Y ⟶ E} (hG : IsLeftExtended f G)
    (g : Y' ⟶ Y) : IsLeftExtended f (mapCollage f ◁ g ≫ G) := fun d y ↦ by
  rw [← Category.assoc, fibreIncl_whiskerLeft]
  exact hG d _

/-- A family of transformations as a transformation of maps into the functors. -/
abbrev curryTransformation {M Y : SSet.{u}} (a : (M ⊗ Y) ⊗ Δ[1] ⟶ E) :
    Y ⊗ Δ[1] ⟶ (ihom M).obj E :=
  MonoidalClosed.curry ((α_ M Y Δ[1]).inv ≫ a)

omit [SSet.Quasicategory E] in
theorem ι₀_curryTransformation {M Y : SSet.{u}} (a : (M ⊗ Y) ⊗ Δ[1] ⟶ E) :
    SSet.ι₀ ≫ curryTransformation a = MonoidalClosed.curry (SSet.ι₀ ≫ a) := by
  rw [curryTransformation, ← curry_natural_left, ← Category.assoc]
  refine congrArg (fun x ↦ MonoidalClosed.curry (x ≫ a)) ?_
  refine CartesianMonoidalCategory.hom_ext _ _
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;> simp [SSet.comp_const]

omit [SSet.Quasicategory E] in
theorem ι₁_curryTransformation {M Y : SSet.{u}} (a : (M ⊗ Y) ⊗ Δ[1] ⟶ E) :
    SSet.ι₁ ≫ curryTransformation a = MonoidalClosed.curry (SSet.ι₁ ≫ a) := by
  rw [curryTransformation, ← curry_natural_left, ← Category.assoc]
  refine congrArg (fun x ↦ MonoidalClosed.curry (x ≫ a)) ?_
  refine CartesianMonoidalCategory.hom_ext _ _
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;> simp [SSet.comp_const]

omit [SSet.Quasicategory E] in
theorem whiskerRight_curryTransformation {M Y Y' : SSet.{u}} (g : Y' ⟶ Y)
    (a : (M ⊗ Y) ⊗ Δ[1] ⟶ E) :
    g ▷ Δ[1] ≫ curryTransformation a = curryTransformation ((M ◁ g) ▷ Δ[1] ≫ a) := by
  rw [curryTransformation, ← curry_natural_left, associator_inv_naturality_middle_assoc]

theorem isInvertibleTransformation_curryTransformation {M Y : SSet.{u}}
    (a : (M ⊗ Y) ⊗ Δ[1] ⟶ E) (ha : IsInvertibleTransformation a) :
    IsInvertibleTransformation (curryTransformation a) := by
  refine isInvertibleTransformation_ihom _ ?_
  rwa [uncurry_curry, Iso.hom_inv_id_assoc]

omit [SSet.Quasicategory E] in
/-- A transformation constant on the source is constant after restriction to it. -/
theorem curryTransformation_sourceRestriction {Y : SSet.{u}} (a : (mapCollage f ⊗ Y) ⊗ Δ[1] ⟶ E)
    (F : C ⊗ Y ⟶ E) (ha : (inclSource f ▷ Y) ▷ Δ[1] ≫ a = fst _ _ ≫ F) :
    curryTransformation a ≫ sourceRestriction f E = fst _ _ ≫ MonoidalClosed.curry F := by
  rw [curryTransformation, curry_pre_app, ← curry_natural_left,
    associator_inv_naturality_left_assoc, ha, ← Category.assoc]
  exact congrArg (fun x ↦ MonoidalClosed.curry (x ≫ F))
    (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

variable [SSet.Quasicategory C] [SSet.Quasicategory D] (hE : ∀ F : C ⟶ E, HasColimitsAlong f F)

include hE in
/-- Restriction to the source has a section of pointwise left Kan extensions. -/
theorem exists_section :
    ∃ L : (ihom C).obj E ⟶ (ihom (mapCollage f)).obj E,
      L ≫ sourceRestriction f E = 𝟙 _ ∧ IsLeftExtended f (MonoidalClosed.uncurry L) := by
  obtain ⟨G, hG, hext⟩ := exists_isLeftExtended f
    (MonoidalClosed.uncurry (𝟙 ((ihom C).obj E))) fun _ ↦ hE _
  refine ⟨MonoidalClosed.curry G, ?_, by rwa [uncurry_curry]⟩
  rw [curry_pre_app, hG, curry_uncurry]

include hE in
/-- The counit of restriction to the source and left Kan extension: its restriction to the
source and its value on left Kan extensions are identities. -/
theorem exists_counit {L : (ihom C).obj E ⟶ (ihom (mapCollage f)).obj E}
    (hL : L ≫ sourceRestriction f E = 𝟙 _) (hext : IsLeftExtended f (MonoidalClosed.uncurry L)) :
    ∃ (ε : (ihom (mapCollage f)).obj E ⊗ Δ[1] ⟶ (ihom (mapCollage f)).obj E)
      (ε₀ : SSet.ι₀ ≫ ε = sourceRestriction f E ≫ L) (ε₁ : SSet.ι₁ ≫ ε = 𝟙 _),
      cylinderHom (ε ≫ sourceRestriction f E) (f := sourceRestriction f E)
          (g := sourceRestriction f E)
          (by rw [← Category.assoc, ε₀, Category.assoc, hL, Category.comp_id])
          (by rw [← Category.assoc, ε₁, Category.id_comp]) = 𝟙 _ ∧
        cylinderHom (L ▷ Δ[1] ≫ ε) (f := L) (g := L)
          (by rw [SSet.ι₀_comp_assoc, ε₀, ← Category.assoc, hL, Category.id_comp])
          (by rw [SSet.ι₁_comp_assoc, ε₁, Category.comp_id]) = 𝟙 _ := by
  have := SSet.mapCollage.quasicategory f
  let ρ := sourceRestriction f E
  let Y := (ihom (mapCollage f)).obj E
  have hGH : inclSource f ▷ Y ≫ MonoidalClosed.uncurry (𝟙 Y) =
      inclSource f ▷ Y ≫ MonoidalClosed.uncurry (ρ ≫ L) := by
    rw [← uncurry_pre_app, ← uncurry_pre_app, Category.id_comp, Category.assoc, hL,
      Category.comp_id]
  obtain ⟨G₀, a, b, hG₀, a₀, a₁, b₀, b₁, ha, hb⟩ :=
    exists_isLeftExtended_span hGH fun _ ↦ hE _
  have hH : IsLeftExtended f (MonoidalClosed.uncurry (ρ ≫ L)) := by
    rw [uncurry_natural_left]
    exact hext.comp ρ
  let g₀ := MonoidalClosed.curry G₀
  let A := curryTransformation a
  let B := curryTransformation b
  have A₀ : SSet.ι₀ ≫ A = g₀ := by rw [ι₀_curryTransformation, a₀]
  have A₁ : SSet.ι₁ ≫ A = 𝟙 Y := by rw [ι₁_curryTransformation, a₁, curry_uncurry]
  have B₀ : SSet.ι₀ ≫ B = g₀ := by rw [ι₀_curryTransformation, b₀]
  have B₁ : SSet.ι₁ ≫ B = ρ ≫ L := by rw [ι₁_curryTransformation, b₁, curry_uncurry]
  have := isIso_cylinderHom B B₀ B₁ (isInvertibleTransformation_curryTransformation b
    (isInvertibleTransformation_of_isLeftExtended b hb (b₀ ▸ hG₀) (b₁ ▸ hH)))
  obtain ⟨ε, ε₀, ε₁, hε⟩ :=
    exists_cylinderHom_eq (inv (cylinderHom B B₀ B₁) ≫ cylinderHom A A₀ A₁)
  have hcomp : cylinderHom B B₀ B₁ ≫ cylinderHom ε ε₀ ε₁ = cylinderHom A A₀ A₁ := by
    rw [hε, IsIso.hom_inv_id_assoc]
  have eA : A ≫ ρ = fst _ _ ≫ ρ :=
    (curryTransformation_sourceRestriction f a _ ha).trans
      (by rw [← uncurry_pre_app, curry_uncurry, Category.id_comp])
  have eB : B ≫ ρ = fst _ _ ≫ ρ :=
    (curryTransformation_sourceRestriction f b _ hb).trans
      (by rw [← uncurry_pre_app, curry_uncurry, Category.id_comp])
  have hg : g₀ ≫ ρ = ρ := by
    rw [← A₀, Category.assoc, eA, SSet.ι₀_fst_assoc]
  have hρ : cylinderHom (ε ≫ ρ) (f := ρ) (g := ρ)
      (by rw [← Category.assoc, ε₀, Category.assoc, hL, Category.comp_id])
      (by rw [← Category.assoc, ε₁, Category.id_comp]) = 𝟙 _ := by
    have h := cylinderHom_postcomp_comp ρ B₀ B₁ ε₀ ε₁ A₀ A₁ hg
      (g' := ρ) (by rw [Category.assoc, hL, Category.comp_id]) (Category.id_comp ρ) hcomp
    simp only [eA, eB] at h
    rw [cylinderHom_fst ρ, Category.id_comp] at h
    exact h
  refine ⟨ε, ε₀, ε₁, hρ, ?_⟩
  have hW : IsLeftExtended f ((mapCollage f ◁ L) ≫ MonoidalClosed.uncurry (𝟙 Y)) := by
    rwa [← uncurry_natural_left, Category.comp_id]
  have hinv : ∀ (c : (mapCollage f ⊗ Y) ⊗ Δ[1] ⟶ E) (K : C ⊗ Y ⟶ E),
      (inclSource f ▷ Y) ▷ Δ[1] ≫ c = fst _ _ ≫ K → SSet.ι₀ ≫ c = G₀ →
      IsLeftExtended f ((mapCollage f ◁ L) ≫ SSet.ι₁ ≫ c) →
      IsInvertibleTransformation (L ▷ Δ[1] ≫ curryTransformation c) := fun c K hc c₀ hc₁ ↦ by
    rw [whiskerRight_curryTransformation]
    refine isInvertibleTransformation_curryTransformation _
      (isInvertibleTransformation_of_isLeftExtended (F := C ◁ L ≫ K) _ ?_ ?_ ?_)
    · rw [← comp_whiskerRight_assoc, ← whisker_exchange, comp_whiskerRight_assoc, hc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]
    · rw [SSet.ι₀_comp_assoc, c₀]
      exact hG₀.comp L
    · rwa [SSet.ι₁_comp_assoc]
  have e₀ : SSet.ι₀ ≫ L ▷ Δ[1] ≫ ε = L := by
    rw [SSet.ι₀_comp_assoc, ε₀, ← Category.assoc, hL, Category.id_comp]
  have e₁ : SSet.ι₁ ≫ L ▷ Δ[1] ≫ ε = L := by rw [SSet.ι₁_comp_assoc, ε₁, Category.comp_id]
  have iA := isIso_cylinderHom (L ▷ Δ[1] ≫ A) (f := L ≫ g₀) (g := L)
    (by rw [SSet.ι₀_comp_assoc, A₀]) (by rw [SSet.ι₁_comp_assoc, A₁, Category.comp_id])
    (hinv a _ ha a₀ (a₁ ▸ hW))
  have iB := isIso_cylinderHom (L ▷ Δ[1] ≫ B) (f := L ≫ g₀) (g := L)
    (by rw [SSet.ι₀_comp_assoc, B₀])
    (by rw [SSet.ι₁_comp_assoc, B₁, ← Category.assoc, hL, Category.id_comp])
    (hinv b _ hb b₀ (b₁ ▸ hH.comp L))
  have h := cylinderHom_whiskerRight_comp L B₀ B₁ ε₀ ε₁ A₀ A₁ rfl (g' := L)
    (by rw [← Category.assoc, hL, Category.id_comp]) (Category.comp_id L) hcomp
  have iE : IsIso (cylinderHom (L ▷ Δ[1] ≫ ε) e₀ e₁) := by
    have e : cylinderHom (L ▷ Δ[1] ≫ ε) e₀ e₁ = CategoryTheory.inv
        (cylinderHom (L ▷ Δ[1] ≫ B) _ _) ≫ cylinderHom (L ▷ Δ[1] ≫ A) _ _ :=
      (IsIso.eq_inv_comp _).2 h
    rw [e]
    infer_instance
  -- naturality of the counit along itself
  have hnat := cylinderHom_interchange_of_eq e₀ e₁ ε₀ ε₁ (t₀₀ := L) (t₀₁ := L) (t₁₀ := L)
    (t₁₁ := L) (by rw [← Category.assoc, hL, Category.id_comp]) (Category.comp_id _)
    (by rw [← Category.assoc, hL, Category.id_comp]) (Category.comp_id _)
  have hL' : L ≫ ρ = 𝟙 _ := hL
  have ερ₀ : SSet.ι₀ ≫ ε ≫ ρ = ρ := by
    rw [← Category.assoc, ε₀, Category.assoc, hL', Category.comp_id]
  have ερ₁ : SSet.ι₁ ≫ ε ≫ ρ = ρ := by rw [← Category.assoc, ε₁, Category.id_comp]
  have hρL := cylinderHom_whiskerRight_eq_id L hρ hL'
    (by rw [SSet.ι₀_comp_assoc, ερ₀, hL']) (by rw [SSet.ι₁_comp_assoc, ερ₁, hL'])
  have hid := cylinderHom_postcomp_eq_id L hρL (Category.id_comp L)
    (by rw [Category.assoc, SSet.ι₀_comp_assoc, Category.assoc, reassoc_of% ερ₀,
      reassoc_of% hL'])
    (by rw [Category.assoc, SSet.ι₁_comp_assoc, Category.assoc, reassoc_of% ερ₁,
      reassoc_of% hL'])
  refine (cancel_epi (cylinderHom (L ▷ Δ[1] ≫ ε) e₀ e₁)).1 (Eq.trans ?_
    (Category.comp_id _).symm)
  refine (congrArg (cylinderHom (L ▷ Δ[1] ≫ ε) e₀ e₁ ≫ ·)
    (cylinderHom_congr (Category.comp_id _).symm)).trans (hnat.trans ?_)
  exact (congrArg (· ≫ cylinderHom (L ▷ Δ[1] ≫ ε) e₀ e₁)
    ((cylinderHom_congr (by simp only [Category.assoc])).trans hid)).trans (Category.id_comp _)

end InfinityCat.KanExtensions
