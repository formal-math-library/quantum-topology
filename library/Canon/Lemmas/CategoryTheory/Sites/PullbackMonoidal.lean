import Canon.Lemmas.CategoryTheory.Sites.GermMonoidal
import Mathlib.CategoryTheory.Sites.Point.Comap

/-!
# The pullback of sheaves is a monoidal functor

Let `F` be a continuous functor between sites. The direct image of sheaves along `F` is a lax
monoidal functor, so that its left adjoint, the pullback, has comparison maps from the pullback of a
tensor product to the tensor product of the pullbacks. We show that they are isomorphisms at every
point, and that the pullback is a braided monoidal functor if they are isomorphisms.

## Main results

* `CategoryTheory.sheafFiberComapIso_comp_δ`: the fibre of a pullback and tensor products.
* `CategoryTheory.isIso_sheafFiber_map_δ`: the comparison maps are isomorphisms at every point.
* `CategoryTheory.braidedSheafPullback`: the pullback of sheaves is braided.
-/

universe w v

open CategoryTheory Limits Opposite MonoidalCategory Functor LaxMonoidal OplaxMonoidal

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CategoryTheory

/-- A diagram chase. -/
theorem comp_eq_of_squares {A : Type*} [Category* A] {T T₁ T₂ T₃ T₄ T₅ T₆ T₇ T₈ T₉ E : A}
    {m : T ⟶ T₁} {g : T₁ ⟶ T₂} {θ : T₂ ⟶ T₃} {d : T₃ ⟶ T₄} {e : T₄ ⟶ E} {u : T₁ ⟶ T₅} {g₁ : T₅ ⟶ T₃}
    {d' : T₅ ⟶ T₆} {g₂ : T₆ ⟶ T₄} {p : T₁ ⟶ T₇} {q : T₇ ⟶ T₆} {p' : T ⟶ T₈} {m' : T₈ ⟶ T₇}
    {m'' : T₈ ⟶ T₆} {k : T₈ ⟶ E} {c : T₂ ⟶ T₉} {k' : T ⟶ T₉} {t : T₉ ⟶ E}
    (h₁ : g ≫ θ = u ≫ g₁) (h₂ : g₁ ≫ d = d' ≫ g₂) (h₃ : u ≫ d' = p ≫ q) (h₄ : p' ≫ m' = m ≫ p)
    (h₅ : m' ≫ q = m'') (h₆ : m'' ≫ g₂ ≫ e = k) (h₇ : m ≫ g ≫ c = k') (h₈ : p' ≫ k = k' ≫ t) :
    m ≫ g ≫ θ ≫ d ≫ e = m ≫ g ≫ c ≫ t := by
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, ← reassoc_of% h₄, reassoc_of% h₅, h₆, h₈,
    ← h₇, Category.assoc, Category.assoc]

section Unit

variable {D : Type*} [Category* D] {K : GrothendieckTopology D} {A : Type*} [Category.{v} A]
  (Φ : GrothendieckTopology.Point.{w} K) [HasColimitsOfSize.{w, w} A] [HasProducts.{w} A]

/-- The germs of a section, as a section of a skyscraper sheaf. -/
theorem skyscraperSheafAdjunction_unit_app_π (G : Sheaf K A) (V : D) (v : Φ.fiber.obj V) :
    (Φ.skyscraperSheafAdjunction.unit.app G).hom.app (op V) ≫
        Pi.π (fun _ : Φ.fiber.obj V ↦ Φ.sheafFiber.obj G) v = Φ.toPresheafFiber V v G.obj := by
  have h₁ := Φ.skyscraperSheafAdjunction_homEquiv_apply_hom (𝟙 (Φ.sheafFiber.obj G))
  have h₂ := Φ.skyscraperPresheafHomEquiv_app_π (𝟙 (Φ.sheafFiber.obj G)) V v
  refine Eq.trans (congrArg (· ≫ Pi.π (fun _ : Φ.fiber.obj V ↦ Φ.sheafFiber.obj G) v) ?_)
    (h₂.trans (Category.comp_id _))
  refine Eq.trans ?_ (congr_app h₁ (op V))
  exact congrArg (fun f : G ⟶ Φ.skyscraperSheaf (Φ.sheafFiber.obj G) ↦ f.hom.app (op V))
    (Φ.skyscraperSheafAdjunction.homEquiv_id G).symm

end Unit

attribute [local instance] Sheaf.monoidalCategory Sheaf.braidedCategory laxMonoidalSheafToPresheaf
  laxMonoidalSheafPushforward laxBraidedSheafToPresheaf laxBraidedSheafPushforward

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} {A : Type*} [Category.{v} A] [F.IsContinuous J K]
  [(F.sheafPushforwardContinuous A J K).IsRightAdjoint]

/-- The germ of the pullback of a section. -/
theorem toPresheafFiber_sheafFiberComapIso (Φ : GrothendieckTopology.Point.{w} K)
    [HasColimitsOfSize.{w, w} A] [HasProducts.{w} A] (hF : CoverPreserving J K F)
    [RepresentablyFlat F] [InitiallySmall.{w} (F ⋙ Φ.fiber).Elements] (G : Sheaf J A) (V : C)
    (v : Φ.fiber.obj (F.obj V)) :
    (Φ.comap F hF).toPresheafFiber V v G.obj ≫ (Φ.sheafFiberComapIso F hF A).hom.app G =
      ((F.sheafAdjunctionContinuous A J K).unit.app G).hom.app (op V) ≫
        Φ.toPresheafFiber (F.obj V) v ((F.sheafPullback A J K).obj G).obj := by
  let G' := (F.sheafPullback A J K).obj G
  let θ := (Φ.sheafFiberComapIso F hF A).hom.app G
  have h₁ := skyscraperSheafAdjunction_unit_app_π (Φ.comap F hF) G V v
  have h₂ := skyscraperSheafAdjunction_unit_app_π Φ G' (F.obj V) v
  have h₃ := unit_conjugateEquiv_symm
    ((F.sheafAdjunctionContinuous A J K).comp Φ.skyscraperSheafAdjunction)
    (Φ.comap F hF).skyscraperSheafAdjunction
      (Φ.skyscraperSheafFunctorCompSheafPushforwardContinuous F hF A).hom G
  have h₄ := congrArg (fun f ↦ f.hom.app (op V) ≫ Pi.π (fun _ ↦ Φ.sheafFiber.obj G') v)
    ((Category.comp_id (((F.sheafAdjunctionContinuous A J K).comp
      Φ.skyscraperSheafAdjunction).unit.app G)).symm.trans h₃)
  have h₅ : ((Φ.comap F hF).skyscraperSheafFunctor.map θ).hom.app (op V) ≫
      Pi.π (fun _ ↦ Φ.sheafFiber.obj G') v = Pi.π (fun _ ↦ (Φ.comap F hF).sheafFiber.obj G) v ≫ θ :=
    Pi.map_π (fun _ ↦ θ) v
  have h₆ := congr_app (congrArg (·.hom) (Adjunction.comp_unit_app
    (F.sheafAdjunctionContinuous A J K) Φ.skyscraperSheafAdjunction G)) (op V)
  refine (congrArg (· ≫ θ) h₁.symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h₅.symm).trans ((Category.assoc _ _ _).symm.trans (h₄.symm.trans ?_))))
  exact (congrArg (· ≫ _) h₆).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂))

variable [MonoidalCategory A] [HasWeakSheafify J A] [HasWeakSheafify K A]
  [(J.W (A := A)).IsMonoidal] [(K.W (A := A)).IsMonoidal]

/-- The pullback of sheaves is an oplax monoidal functor. -/
@[implicit_reducible]
def oplaxMonoidalSheafPullback : (F.sheafPullback A J K).OplaxMonoidal :=
  (F.sheafAdjunctionContinuous A J K).leftAdjointOplaxMonoidal

attribute [local instance] oplaxMonoidalSheafPullback

instance isMonoidal_sheafAdjunctionContinuous : (F.sheafAdjunctionContinuous A J K).IsMonoidal :=
  inferInstance

section Fiber

variable [LocallySmall.{w} C] [LocallySmall.{w} D] (Φ : GrothendieckTopology.Point.{w} K)
  [HasColimitsOfSize.{w, w} A] [HasProducts.{w} A]
  [∀ X : A, PreservesFilteredColimitsOfSize.{w, w} (tensorLeft X)]
  [∀ X : A, PreservesFilteredColimitsOfSize.{w, w} (tensorRight X)]
  (hF : CoverPreserving J K F) [RepresentablyFlat F] [InitiallySmall.{w} (F ⋙ Φ.fiber).Elements]

/-- The fibre of a pullback is compatible with tensor products. -/
theorem sheafFiberComapIso_comp_δ (G H : Sheaf J A) :
    (Φ.sheafFiberComapIso F hF A).hom.app (G ⊗ H) ≫
        Φ.sheafFiber.map (δ (F.sheafPullback A J K) G H) ≫ δ Φ.sheafFiber _ _ =
      δ (Φ.comap F hF).sheafFiber G H ≫ ((Φ.sheafFiberComapIso F hF A).hom.app G ⊗ₘ
        (Φ.sheafFiberComapIso F hF A).hom.app H) := by
  refine sheafFiber_tensor_hom_ext (Φ.comap F hF) fun V v ↦ ?_
  let adj := F.sheafAdjunctionContinuous A J K
  have h₁ := toPresheafFiber_sheafFiberComapIso (J := J) Φ hF (G ⊗ H) V v
  have h₂ := toPresheafFiber_sheafFiberComapIso (J := J) Φ hF G V v
  have h₃ := toPresheafFiber_sheafFiberComapIso (J := J) Φ hF H V v
  have h₄ := μ_comp_toPresheafFiber_comp_δ (Φ.comap F hF) G H V v
  have h₅ := μ_comp_toPresheafFiber_comp_δ Φ ((F.sheafPullback A J K).obj G)
    ((F.sheafPullback A J K).obj H) (F.obj V) v
  have h₆ := congr_app (congrArg (·.hom) (adj.unit_app_tensor_comp_map_δ G H)) (op V)
  have h₇ := congr_app (μ_natural (sheafToPresheaf J A) (adj.unit.app G) (adj.unit.app H)) (op V)
  have h₈ := congr_app (μ_sheafPushforward F (J := J) ((F.sheafPullback A J K).obj G)
    ((F.sheafPullback A J K).obj H)) (op V)
  have h₉ := Φ.toPresheafFiber_naturality (δ (F.sheafPullback A J K) G H).hom (F.obj V) v
  have h : ((adj.unit.app G).hom.app (op V) ⊗ₘ (adj.unit.app H).hom.app (op V)) ≫
      (Φ.toPresheafFiber (F.obj V) v ((F.sheafPullback A J K).obj G).obj ⊗ₘ
        Φ.toPresheafFiber (F.obj V) v ((F.sheafPullback A J K).obj H).obj) =
      ((Φ.comap F hF).toPresheafFiber V v G.obj ⊗ₘ (Φ.comap F hF).toPresheafFiber V v H.obj) ≫
        ((Φ.sheafFiberComapIso F hF A).hom.app G ⊗ₘ (Φ.sheafFiberComapIso F hF A).hom.app H) :=
    (tensorHom_comp_tensorHom _ _ _ _).trans ((congrArg₂ (· ⊗ₘ ·) h₂.symm h₃.symm).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm)
  exact comp_eq_of_squares h₁ h₉ h₆ h₇ h₈ h₅ h₄ h

/-- The fibre of a pullback is compatible with the units. -/
theorem sheafFiberComapIso_comp_η :
    (Φ.sheafFiberComapIso F hF A).hom.app (𝟙_ (Sheaf J A)) ≫
        Φ.sheafFiber.map (η (F.sheafPullback A J K)) ≫ η Φ.sheafFiber =
      η (Φ.comap F hF).sheafFiber := by
  refine sheafFiber_unit_hom_ext (Φ.comap F hF) fun V v ↦ ?_
  let adj := F.sheafAdjunctionContinuous A J K
  have h₁ := toPresheafFiber_sheafFiberComapIso (J := J) (A := A) Φ hF (𝟙_ _) V v
  have h₂ := ε_comp_toPresheafFiber_comp_η (Φ.comap F hF) (A := A) V v
  have h₃ := ε_comp_toPresheafFiber_comp_η Φ (A := A) (F.obj V) v
  have h₄ := congr_app (congrArg (·.hom) adj.unit_app_unit_comp_map_η) (op V)
  have h₅ := congr_app (ε_sheafPushforward F (J := J) (K := K) (A := A)) (op V)
  have h₆ := Φ.toPresheafFiber_naturality (η (F.sheafPullback A J K)).hom (F.obj V) v
  refine (comp_eq_of_squares (t := 𝟙 _) h₁ h₆ (h₄.trans (Category.comp_id _).symm)
    (Category.id_comp _) ((Category.comp_id _).trans h₅) h₃ h₂ rfl).trans ?_
  exact congrArg (_ ≫ _ ≫ ·) (Category.comp_id _)

include hF

/-- The pullback of a tensor product is the tensor product of the pullbacks, at every point. -/
theorem isIso_sheafFiber_map_δ (G H : Sheaf J A) :
    IsIso (Φ.sheafFiber.map (δ (F.sheafPullback A J K) G H)) := by
  have := (congrArg IsIso (sheafFiberComapIso_comp_δ (J := J) Φ hF G H)).mpr inferInstance
  have := IsIso.of_isIso_comp_left ((Φ.sheafFiberComapIso F hF A).hom.app (G ⊗ H))
    (Φ.sheafFiber.map (δ (F.sheafPullback A J K) G H) ≫ δ Φ.sheafFiber _ _)
  exact IsIso.of_isIso_comp_right _ (δ Φ.sheafFiber _ _)

/-- The pullback of the unit is the unit, at every point. -/
theorem isIso_sheafFiber_map_η : IsIso (Φ.sheafFiber.map (η (F.sheafPullback A J K))) := by
  have := (congrArg IsIso (sheafFiberComapIso_comp_η (J := J) (A := A) Φ hF)).mpr inferInstance
  have := IsIso.of_isIso_comp_left ((Φ.sheafFiberComapIso F hF A).hom.app (𝟙_ (Sheaf J A)))
    (Φ.sheafFiber.map (η (F.sheafPullback A J K)) ≫ η Φ.sheafFiber)
  exact IsIso.of_isIso_comp_right _ (η Φ.sheafFiber)

end Fiber

variable (F J K A) [BraidedCategory A] [IsIso (η (F.sheafPullback A J K))]
  [∀ G H, IsIso (δ (F.sheafPullback A J K) G H)]

/-- The pullback of sheaves is a braided functor if its comparison maps are isomorphisms. -/
@[instance_reducible]
def braidedSheafPullback : (F.sheafPullback A J K).Braided where
  toMonoidal := .ofOplaxMonoidal _
  braided G H :=
    letI := Monoidal.ofOplaxMonoidal (F.sheafPullback A J K)
    μ_braiding_of_δ _ ((F.sheafAdjunctionContinuous A J K).δ_braiding G H)

end CategoryTheory
