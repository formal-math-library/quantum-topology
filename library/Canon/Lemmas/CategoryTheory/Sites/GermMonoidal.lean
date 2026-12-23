import Canon.Lemmas.CategoryTheory.Sites.PushforwardMonoidal
import Mathlib.CategoryTheory.Sites.Point.Monoidal

/-!
# Germs of tensor products of sections

The fibre of a sheaf at a point of a site is a monoidal functor. We show that the germ of a tensor
product of sections of sheaves is the tensor product of the germs.
-/

universe w v

open CategoryTheory Limits Opposite MonoidalCategory Functor LaxMonoidal OplaxMonoidal

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CategoryTheory

attribute [local instance] Sheaf.monoidalCategory laxMonoidalSheafToPresheaf

variable {D : Type*} [Category* D] {K : GrothendieckTopology D} {A : Type*} [Category.{v} A]
  (Φ : GrothendieckTopology.Point.{w} K) [HasColimitsOfSize.{w, w} A] [HasProducts.{w} A]

/-- The isomorphism between the fibres of a sheaf and of the sheaf associated to it. -/
theorem presheafToSheafCompSheafFiberIso_hom_app [HasWeakSheafify K A] (G : Sheaf K A) :
    (Φ.presheafToSheafCompSheafFiberIso A).hom.app G.obj =
      Φ.sheafFiber.map ((sheafificationAdjunction K A).counit.app G) := by
  rw [← cancel_epi ((Φ.presheafToSheafCompSheafFiberIso A).inv.app G.obj), Iso.inv_hom_id_app]
  have h := congrArg Φ.presheafFiber.map
    ((sheafificationAdjunction K A).right_triangle_components G)
  rw [Functor.map_comp, Functor.map_id] at h
  exact h.symm

variable [LocallySmall.{w} D] [MonoidalCategory A] [HasWeakSheafify K A]
  [(K.W (A := A)).IsMonoidal] [∀ X : A, PreservesFilteredColimitsOfSize.{w, w} (tensorLeft X)]
  [∀ X : A, PreservesFilteredColimitsOfSize.{w, w} (tensorRight X)]

/-- The tensor product of the fibres of sheaves is the one of the fibres of presheaves. -/
theorem μ_presheafFiber_comp_map_μ (G₁ G₂ : Sheaf K A) :
    μ Φ.presheafFiber G₁.obj G₂.obj ≫ Φ.presheafFiber.map (μ (sheafToPresheaf K A) G₁ G₂) =
      μ Φ.sheafFiber G₁ G₂ := by
  let θ := Φ.presheafToSheafCompSheafFiberIso A
  let adj := sheafificationAdjunction K A
  have h₁ := NatTrans.IsMonoidal.tensor (τ := θ.hom) G₁.obj G₂.obj
  have h₂ := θ.hom.naturality (μ (sheafToPresheaf K A) G₁ G₂)
  have h₃ := μ_natural Φ.sheafFiber (adj.counit.app G₁) (adj.counit.app G₂)
  have h₄ : Φ.sheafFiber.map (μ (presheafToSheaf K A) G₁.obj G₂.obj) ≫
      Φ.sheafFiber.map ((presheafToSheaf K A).map (μ (sheafToPresheaf K A) G₁ G₂)) ≫
        Φ.sheafFiber.map (adj.counit.app (G₁ ⊗ G₂)) =
          Φ.sheafFiber.map (adj.counit.app G₁ ⊗ₘ adj.counit.app G₂) := by
    rw [← Functor.map_comp, ← Functor.map_comp, adj.map_μ_comp_counit_app_tensor]
    exact congrArg Φ.sheafFiber.map (Monoidal.μ_δ_assoc _ _ _ _)
  simp only [adj, ← presheafToSheafCompSheafFiberIso_hom_app Φ] at h₃ h₄
  rw [← cancel_epi (θ.hom.app G₁.obj ⊗ₘ θ.hom.app G₂.obj), ← reassoc_of% h₁, comp_μ,
    Category.assoc]
  refine Eq.trans (congrArg (μ Φ.sheafFiber _ _ ≫ ·) ?_) h₃.symm
  exact (congrArg (_ ≫ ·) h₂.symm).trans h₄

/-- The fibre of the unit sheaf is the fibre of the unit presheaf. -/
theorem ε_presheafFiber_comp_map_ε :
    ε Φ.presheafFiber ≫ Φ.presheafFiber.map (ε (sheafToPresheaf K A)) = ε Φ.sheafFiber := by
  let θ := Φ.presheafToSheafCompSheafFiberIso A
  let adj := sheafificationAdjunction K A
  have h₁ := NatTrans.IsMonoidal.unit (τ := θ.hom)
  have h₂ := θ.hom.naturality (ε (sheafToPresheaf K A))
  have h₃ : Φ.sheafFiber.map (ε (presheafToSheaf K A)) ≫
      Φ.sheafFiber.map ((presheafToSheaf K A).map (ε (sheafToPresheaf K A))) ≫
        Φ.sheafFiber.map (adj.counit.app (𝟙_ _)) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, adj.map_ε_comp_counit_app_unit, Monoidal.ε_η,
      Functor.map_id]
  simp only [adj, ← presheafToSheafCompSheafFiberIso_hom_app Φ] at h₃
  rw [← h₁, comp_ε, Category.assoc, Category.assoc]
  refine Eq.trans (congrArg (ε Φ.sheafFiber ≫ ·) ?_) (Category.comp_id _)
  exact (congrArg (_ ≫ ·) h₂.symm).trans h₃

/-- The germ of a tensor product of sections is the tensor product of the germs. -/
theorem μ_comp_toPresheafFiber_comp_δ (G₁ G₂ : Sheaf K A) (W : D) (w : Φ.fiber.obj W) :
    (μ (sheafToPresheaf K A) G₁ G₂).app (op W) ≫ Φ.toPresheafFiber W w (G₁ ⊗ G₂).obj ≫
      δ Φ.sheafFiber G₁ G₂ = Φ.toPresheafFiber W w G₁.obj ⊗ₘ Φ.toPresheafFiber W w G₂.obj := by
  have h₁ := Φ.toPresheafFiber_naturality (μ (sheafToPresheaf K A) G₁ G₂) W w
  have h₂ := Φ.tensorHom_comp_toPresheafFiber_μ W w G₁.obj G₂.obj
  have h₃ : μ Φ.presheafFiber G₁.obj G₂.obj ≫
      Φ.presheafFiber.map (μ (sheafToPresheaf K A) G₁ G₂) ≫ δ Φ.sheafFiber G₁ G₂ = 𝟙 _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ δ Φ.sheafFiber G₁ G₂)
      (μ_presheafFiber_comp_map_μ Φ G₁ G₂)).trans (Monoidal.μ_δ _ _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ δ Φ.sheafFiber G₁ G₂) h₁.symm).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (· ≫ Φ.presheafFiber.map _ ≫ _) h₂.symm).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans (Category.comp_id _))

/-- The germ of the unit section. -/
theorem ε_comp_toPresheafFiber_comp_η (W : D) (w : Φ.fiber.obj W) :
    (ε (sheafToPresheaf K A)).app (op W) ≫ Φ.toPresheafFiber W w (𝟙_ (Sheaf K A)).obj ≫
      η Φ.sheafFiber = 𝟙 (𝟙_ A) := by
  have h₁ := Φ.toPresheafFiber_naturality (ε (sheafToPresheaf K A)) W w
  have h₂ := Φ.toPresheafFiber_ε (A := A) W w
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ η Φ.sheafFiber) h₁.symm).trans ?_)
  refine (congrArg (fun f ↦ (f ≫ Φ.presheafFiber.map _) ≫ η Φ.sheafFiber) h₂.symm).trans ?_
  exact (congrArg (· ≫ η Φ.sheafFiber) (ε_presheafFiber_comp_map_ε Φ)).trans (Monoidal.ε_η _)

/-- Maps out of the fibre of a tensor product are determined on the germs of tensor products of
sections. -/
theorem sheafFiber_tensor_hom_ext {G₁ G₂ : Sheaf K A} {M : A}
    {f g : Φ.sheafFiber.obj (G₁ ⊗ G₂) ⟶ M}
    (h : ∀ (W : D) (w : Φ.fiber.obj W),
      (μ (sheafToPresheaf K A) G₁ G₂).app (op W) ≫ Φ.toPresheafFiber W w (G₁ ⊗ G₂).obj ≫ f =
        (μ (sheafToPresheaf K A) G₁ G₂).app (op W) ≫ Φ.toPresheafFiber W w (G₁ ⊗ G₂).obj ≫ g) :
    f = g := by
  have h₁ := μ_presheafFiber_comp_map_μ Φ G₁ G₂
  have : IsIso (Φ.presheafFiber.map (μ (sheafToPresheaf K A) G₁ G₂)) :=
    @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ inferInstance
      (inferInstanceAs (IsIso (μ Φ.sheafFiber G₁ G₂))) h₁
  refine (cancel_epi (Φ.presheafFiber.map (μ (sheafToPresheaf K A) G₁ G₂))).1
    (Φ.presheafFiber_hom_ext fun W w ↦ ?_)
  have h₂ := Φ.toPresheafFiber_naturality (μ (sheafToPresheaf K A) G₁ G₂) W w
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) h₂).trans ?_)
  refine ((Category.assoc _ _ _).trans ((h W w).trans (Category.assoc _ _ _).symm)).trans ?_
  exact (congrArg (· ≫ g) h₂.symm).trans (Category.assoc _ _ _)

/-- Maps out of the fibre of the unit sheaf are determined on the germ of the unit section. -/
theorem sheafFiber_unit_hom_ext {M : A} {f g : Φ.sheafFiber.obj (𝟙_ (Sheaf K A)) ⟶ M}
    (h : ∀ (W : D) (w : Φ.fiber.obj W),
      (ε (sheafToPresheaf K A)).app (op W) ≫ Φ.toPresheafFiber W w (𝟙_ (Sheaf K A)).obj ≫ f =
        (ε (sheafToPresheaf K A)).app (op W) ≫ Φ.toPresheafFiber W w (𝟙_ (Sheaf K A)).obj ≫ g) :
    f = g := by
  have h₁ := ε_presheafFiber_comp_map_ε Φ (A := A)
  have : IsIso (Φ.presheafFiber.map (ε (sheafToPresheaf K A))) :=
    @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ inferInstance
      (inferInstanceAs (IsIso (ε Φ.sheafFiber))) h₁
  refine (cancel_epi (Φ.presheafFiber.map (ε (sheafToPresheaf K A)))).1
    (Φ.presheafFiber_hom_ext fun W w ↦ ?_)
  have h₂ := Φ.toPresheafFiber_naturality (ε (sheafToPresheaf K A)) W w
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) h₂).trans ?_)
  refine ((Category.assoc _ _ _).trans ((h W w).trans (Category.assoc _ _ _).symm)).trans ?_
  exact (congrArg (· ≫ g) h₂.symm).trans (Category.assoc _ _ _)

end CategoryTheory
