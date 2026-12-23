import Canon.Lemmas.CategoryTheory.Monoidal.LinearExtension

/-!
# The linearity hypothesis of an extended evaluation, transferred along a monoidal functor

The compatibility of `ψ : T M ⟶ a ⊗ M` with restriction, which
`CategoryTheory.exists_linear_lifts` asks for, holds when `M` and `ψ` are the images, under
monoidal functors commuting with restriction, of an object `X` and a map with the same property.
The second lemma computes the extended evaluation below the restriction.

## Main results

* `CategoryTheory.linear_compat_of_square`: the compatibility.
* `CategoryTheory.isIso_of_extension`: invertibility of the extended evaluation after a unit.
-/

universe v v' v'' u u' u''

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-- Compatibility with restriction is transferred along monoidal functors. -/
theorem linear_compat_of_square {B₁ B₂ A₁ A₂ : Type u} [Category.{v} B₁] [Category.{v} B₂]
    [Category.{v} A₁] [Category.{v} A₂] [MonoidalCategory B₁] [MonoidalCategory B₂]
    [MonoidalCategory A₁] [MonoidalCategory A₂]
    (Mb : B₁ ⥤ A₁) [Mb.Monoidal] (Mk : B₂ ⥤ A₂) [Mk.Monoidal]
    (PB : B₁ ⥤ B₂) [PB.Monoidal] (PA : A₁ ⥤ A₂) [PA.Monoidal]
    (SB : B₂ ⥤ B₂) [SB.Monoidal] (SA : A₂ ⥤ A₂) [SA.Monoidal]
    (γ : Mb ⋙ PA ⟶ PB ⋙ Mk) [NatTrans.IsMonoidal γ]
    (σ : Mk ⋙ SA ⟶ SB ⋙ Mk) [NatTrans.IsMonoidal σ]
    {X Y x : B₁} {xk J₀ J₁ : B₂} {T : A₁} (τ : T ⟶ Mb.obj Y) (ψ₀ : Y ⟶ x ⊗ X)
    (cB : PB.obj x ⟶ xk) (π : PB.obj X ⟶ J₀ ⊗ J₁) (ζ₀ : SB.obj J₀ ⟶ xk ⊗ J₀)
    (j₁ : SB.obj J₁ ⟶ J₁) (ω : PB.obj Y ⟶ SB.obj (PB.obj X))
    (hω : ω ≫ SB.map π ≫ δ SB J₀ J₁ ≫ (ζ₀ ⊗ₘ j₁) ≫ (α_ xk J₀ J₁).hom =
      PB.map ψ₀ ≫ δ PB x X ≫ (cB ⊗ₘ π))
    (wM : PA.obj T ⟶ SA.obj (PA.obj (Mb.obj X)))
    (hwM : wM ≫ SA.map (γ.app X) ≫ σ.app (PB.obj X) = PA.map τ ≫ γ.app Y ≫ Mk.map ω) :
    PA.map (τ ≫ Mb.map ψ₀ ≫ δ Mb x X) ≫ δ PA (Mb.obj x) (Mb.obj X) ≫
        ((γ.app x ≫ Mk.map cB) ⊗ₘ (γ.app X ≫ Mk.map π ≫ δ Mk J₀ J₁)) =
      wM ≫ SA.map (γ.app X ≫ Mk.map π ≫ δ Mk J₀ J₁) ≫ δ SA (Mk.obj J₀) (Mk.obj J₁) ≫
        ((σ.app J₀ ≫ Mk.map ζ₀ ≫ δ Mk xk J₀) ⊗ₘ (σ.app J₁ ≫ Mk.map j₁)) ≫
          (α_ (Mk.obj xk) (Mk.obj J₀) (Mk.obj J₁)).hom := by
  have hγ : δ PA (Mb.obj x) (Mb.obj X) ≫ (γ.app x ⊗ₘ γ.app X) =
      PA.map (μ Mb x X) ≫ γ.app (x ⊗ X) ≫ Mk.map (δ PB x X) ≫ δ Mk (PB.obj x) (PB.obj X) := by
    have h := NatTrans.IsMonoidal.tensor (τ := γ) x X
    simp only [Functor.comp_obj, comp_μ, Category.assoc] at h
    rw [← cancel_epi (μ PA (Mb.obj x) (Mb.obj X)), Functor.Monoidal.μ_δ_assoc, reassoc_of% h,
      ← Functor.map_comp_assoc, Functor.Monoidal.μ_δ, Functor.map_id, Category.id_comp,
      Functor.Monoidal.μ_δ, Category.comp_id]
  have hσ : SA.map (δ Mk J₀ J₁) ≫ δ SA (Mk.obj J₀) (Mk.obj J₁) ≫ (σ.app J₀ ⊗ₘ σ.app J₁) =
      σ.app (J₀ ⊗ J₁) ≫ Mk.map (δ SB J₀ J₁) ≫ δ Mk (SB.obj J₀) (SB.obj J₁) := by
    have h := NatTrans.IsMonoidal.tensor (τ := σ) J₀ J₁
    simp only [Functor.comp_obj, comp_μ, Category.assoc] at h
    rw [← cancel_epi (SA.map (μ Mk J₀ J₁)), ← Functor.map_comp_assoc, Functor.Monoidal.μ_δ,
      Functor.map_id, Category.id_comp, ← cancel_epi (μ SA (Mk.obj J₀) (Mk.obj J₁)),
      Functor.Monoidal.μ_δ_assoc, reassoc_of% h, ← Functor.map_comp_assoc,
      Functor.Monoidal.μ_δ, Functor.map_id, Category.id_comp, Functor.Monoidal.μ_δ,
      Category.comp_id]
  have hγn := γ.naturality ψ₀
  simp only [Functor.comp_obj, Functor.comp_map] at hγn
  have hσn := σ.naturality π
  simp only [Functor.comp_obj, Functor.comp_map] at hσn
  rw [← tensorHom_comp_tensorHom, reassoc_of% hγ]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc PA (δ Mb x X), Functor.Monoidal.δ_μ, Functor.map_id,
    Category.id_comp, reassoc_of% hγn]
  have hsplit : ((σ.app J₀ ≫ Mk.map ζ₀ ≫ δ Mk xk J₀) ⊗ₘ (σ.app J₁ ≫ Mk.map j₁)) =
      (σ.app J₀ ⊗ₘ σ.app J₁) ≫ (Mk.map ζ₀ ⊗ₘ Mk.map j₁) ≫ δ Mk xk J₀ ▷ Mk.obj J₁ := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  rw [hsplit]
  simp only [Category.assoc]
  rw [reassoc_of% hσ, reassoc_of% hσn, reassoc_of% hwM]
  refine congrArg (PA.map τ ≫ ·) (congrArg (γ.app Y ≫ ·) ?_)
  have hω' := congrArg Mk.map hω
  simp only [Functor.map_comp] at hω'
  rw [δ_natural_assoc, Functor.OplaxMonoidal.associativity, reassoc_of% hω',
    tensorHom_def' (Mk.map cB), MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [δ_natural_right_assoc, whisker_exchange, δ_natural_left_assoc, tensorHom_def' cB π,
    Functor.map_comp_assoc]

/-- An extended evaluation is invertible after a unit as soon as the evaluation is. -/
theorem isIso_of_extension {A : Type u} [Category.{v} A] [MonoidalCategory A] [SymmetricCategory A]
    {a N G M₁ hH mM : A} (φH : hH ≅ N ⊗ G) (φM : mM ≅ N ⊗ M₁) (ev : a ⊗ G ⟶ M₁)
    (u : 𝟙_ A ≅ N) (e : 𝟙_ A ⟶ G) (L : a ⊗ hH ⟶ mM)
    (hL : L ≫ φM.hom = a ◁ φH.hom ≫ (α_ a N G).inv ≫ (β_ a N).hom ▷ G ≫ (α_ N a G).hom ≫ N ◁ ev)
    (he : IsIso (a ◁ e ≫ ev)) :
    IsIso (a ◁ ((λ_ (𝟙_ A)).inv ≫ (u.hom ⊗ₘ e) ≫ φH.inv) ≫ L) := by
  have hL' : L = a ◁ φH.hom ≫ (α_ a N G).inv ≫ (β_ a N).hom ▷ G ≫ (α_ N a G).hom ≫ N ◁ ev ≫
      φM.inv := by
    rw [← cancel_mono φM.hom, hL]; simp
  have : a ◁ ((λ_ (𝟙_ A)).inv ≫ (u.hom ⊗ₘ e) ≫ φH.inv) ≫ L =
      (λ_ (a ⊗ 𝟙_ A)).inv ≫ u.hom ▷ (a ⊗ 𝟙_ A) ≫ N ◁ (a ◁ e ≫ ev) ≫ φM.inv := by
    rw [hL']
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      whiskerLeft_inv_hom_assoc, tensorHom_def u.hom e]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc]
    have hu : a ◁ u.hom ▷ 𝟙_ A ≫ (α_ a N (𝟙_ A)).inv ≫ (β_ a N).hom ▷ 𝟙_ A =
        (α_ a (𝟙_ A) (𝟙_ A)).inv ≫ ((ρ_ a).hom ≫ (λ_ a).inv) ▷ 𝟙_ A ≫ (u.hom ▷ a) ▷ 𝟙_ A := by
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
        BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
    rw [reassoc_of% hu, associator_naturality_left_assoc]
    monoidal
  rw [this]
  infer_instance

end CategoryTheory
