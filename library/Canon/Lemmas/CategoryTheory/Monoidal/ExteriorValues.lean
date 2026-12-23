import Canon.Lemmas.CategoryTheory.Monoidal.PlacedMaps

/-!
# Maps from products of represented graded systems

Let symmetric monoidal categories with pullback functors be given over the objects of a category,
and let `U` be a monoid object.  A morphism from the product of two objects with degrees to an
object over `U` is an arrow from the exterior product to the pullback along the product of the
degrees.  This is natural in all three objects.

## Main definitions and results

* `CategoryTheory.GradedSystem.exteriorValue`: the arrow of a morphism, with
  `CategoryTheory.GradedSystem.bijective_exteriorValue`.
* `CategoryTheory.GradedSystem.exteriorValue_tensorHom_comp`: naturality in the two objects.
* `CategoryTheory.GradedSystem.exists_placedMap`: morphisms between objects with degrees are arrows
  to pullbacks.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory.GradedSystem

open Limits MonoidalCategory CartesianMonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal TensorPullback

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {U A B V : S} {d : A ⟶ U} {c : 𝒜 A} {d₁ : B ⟶ U} {c₁ : 𝒜 B}

/-- A morphism between the systems of two objects comes from an arrow to a pullback. -/
theorem exists_placedMap (φ : placed F d c ⟶ placed F d₁ c₁) {r : A ⟶ B} (hr : φ.index (𝟙 A) = r) :
    ∃ (w : r ≫ d₁ = d) (f : c ⟶ (F.map r).obj c₁), φ = placedMap r w f := by
  have w : r ≫ d₁ = d := by
    rw [← hr]
    exact (φ.degree_index (𝟙 A)).trans (Category.id_comp d)
  have hr' : 𝟙 A ≫ r = r := Category.id_comp r
  refine ⟨w, (F.map (𝟙 A)).preimage (valueAt φ hr ≫ (F.comp hr').inv.app c₁),
    hom_ext_valueAt (isUniversal_placed d c) hr hr' ?_⟩
  rw [valueAt_placedMap w _ hr', Functor.map_preimage]
  exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((F.comp hr').inv_hom_id_app c₁)).trans
    (Category.comp_id _))).symm

/-- The values of a morphism are compatible with restrictions. -/
theorem valueAt_restrict {X Y : GradedSystem.{v₁} F U} (φ : X ⟶ Y) (s : A ⟶ B) {i : X.index B}
    {i' : X.index A} {j : Y.index B} {j' : Y.index A} (h : X.restrict s i = i')
    (k : Y.restrict s j = j') (hi : φ.index i = j) (hi' : φ.index i' = j') :
    valueAt φ hi' = (X.iso s h).inv ≫ (F.map s).map (valueAt φ hi) ≫ (Y.iso s k).hom := by
  subst hi hi'
  rw [Iso.eq_inv_comp, valueAt, valueAt, eqToHom_refl, eqToHom_refl, Category.comp_id,
    Category.comp_id]
  exact (φ.naturality s h k).symm

section Universal

variable {X : GradedSystem.{v₁} F U} {i : X.index A}

theorem valueAt_ofIsUniversal (hi : X.IsUniversal i) {s : B ⟶ A} {j : X.index B}
    (h : X.restrict s i = j) : valueAt (ofIsUniversal hi).hom (i := s) h = (X.iso s h).hom := by
  subst h
  exact Category.comp_id _

theorem idIso_comp_iso (h : X.restrict (𝟙 A) i = i) :
    (F.idIso (X.obj i)).hom ≫ (X.iso (𝟙 A) h).hom = 𝟙 _ := by
  refine (F.map (𝟙 A)).map_injective ?_
  rw [Functor.map_comp, F.map_idIso_id, Functor.map_id, ← cancel_mono (X.iso (𝟙 A) h).hom,
    Category.assoc, X.iso_comp (Category.id_comp (𝟙 A)) h h h, Iso.inv_hom_id_app_assoc,
    Category.id_comp]

/-- The arrow of an endomorphism of a system with a universal index. -/
theorem comp_iso_eq_valueAt (hi : X.IsUniversal i) (ψ : X ⟶ X) {s : A ⟶ A}
    {w : s ≫ X.degree i = X.degree i} {f : X.obj i ⟶ (F.map s).obj (X.obj i)}
    (h : placedMap s w f ≫ (ofIsUniversal hi).hom = (ofIsUniversal hi).hom ≫ ψ) {j : X.index A}
    (hj : X.restrict s i = j) (hψ : ψ.index i = j) : f ≫ (X.iso s hj).hom = valueAt ψ hψ := by
  have h₀ : 𝟙 A ≫ s = s := Category.id_comp s
  have h₁ : X.restrict (𝟙 A) i = i := by
    obtain ⟨r, hr, -⟩ := hi i
    rw [← hr, ← X.restrict_comp, Category.id_comp]
  have h₂ : (placedMap s w f ≫ (ofIsUniversal hi).hom).index (𝟙 A) = j :=
    (congrArg (X.restrict · i) h₀).trans hj
  have h₃ : ((ofIsUniversal hi).hom ≫ ψ).index (𝟙 A) = j := h ▸ h₂
  have h₄ : valueAt (placedMap s w f ≫ (ofIsUniversal hi).hom) h₂ =
      valueAt ((ofIsUniversal hi).hom ≫ ψ) h₃ := by
    congr 1
  have h₅ : ((F.map (𝟙 A)).map f ≫ (F.comp h₀).hom.app (X.obj i)) ≫ (X.iso s hj).hom =
      (X.iso (𝟙 A) h₁).hom ≫ valueAt ψ hψ :=
    (congrArg₂ (· ≫ ·) (valueAt_placedMap w f h₀) (valueAt_ofIsUniversal hi hj)).symm.trans
      ((valueAt_comp (placedMap s w f) (ofIsUniversal hi).hom h₀ hj h₂).symm.trans (h₄.trans
        ((valueAt_comp (ofIsUniversal hi).hom ψ h₁ hψ h₃).trans
          (congrArg (· ≫ _) (valueAt_ofIsUniversal hi h₁)))))
  rw [← Category.id_comp (valueAt ψ hψ), ← idIso_comp_iso h₁, Category.assoc, ← h₅,
    Category.assoc, reassoc_of% F.idIso_naturality f, reassoc_of% F.idIso_comp s h₀]

end Universal

attribute [local instance] Hom.monoid

variable [CartesianMonoidalCategory S] [MonObj U] {t : V ⟶ A} {t₁ : V ⟶ B}

theorem isUniversal_of_isLimit (hV : IsLimit (BinaryFan.mk t t₁)) :
    (placed F d c ⊗ placed F d₁ c₁).IsUniversal (E := V) (t, t₁) := fun T j => by
  let s := BinaryFan.mk (P := T) j.1 j.2
  refine ⟨hV.lift s, Prod.ext (hV.fac s ⟨.left⟩) (hV.fac s ⟨.right⟩), fun f hf => ?_⟩
  have h₁ : f ≫ t = j.1 := congrArg (fun l => l.1) hf
  have h₂ : f ≫ t₁ = j.2 := congrArg (fun l => l.2) hf
  exact BinaryFan.IsLimit.hom_ext hV (h₁.trans (hV.fac s ⟨.left⟩).symm)
    (h₂.trans (hV.fac s ⟨.right⟩).symm)

variable {m : V ⟶ U} (hm : (t ≫ d) * (t₁ ≫ d₁) = m) {e e' : 𝒜 U}

/-- The arrow of a morphism from a product. -/
def exteriorValue (φ : placed F d c ⊗ placed F d₁ c₁ ⟶ placed F (𝟙 U) e) :
    (F.map t).obj c ⊗ (F.map t₁).obj c₁ ⟶ (F.map m).obj e :=
  valueAt φ (i := (t, t₁)) (j := m) ((index_eq φ _).trans hm)

/-- **Morphisms from a product** are arrows from the exterior product. -/
theorem bijective_exteriorValue (hV : IsLimit (BinaryFan.mk t t₁)) (c : 𝒜 A) (c₁ : 𝒜 B) (e : 𝒜 U) :
    Function.Bijective (exteriorValue (F := F) hm (c := c) (c₁ := c₁) (e := e)) := by
  subst hm
  exact bijective_value (isUniversal_of_isLimit hV) e

theorem exteriorValue_comp (φ : placed F d c ⊗ placed F d₁ c₁ ⟶ placed F (𝟙 U) e) (g : e ⟶ e') :
    exteriorValue hm (φ ≫ ((overBase F U).map g).hom) = exteriorValue hm φ ≫ (F.map m).map g :=
  (valueAt_comp φ ((overBase F U).map g).hom _ rfl _).trans (congrArg (_ ≫ ·) (Category.comp_id _))

variable {A' B' V' : S} {d' : A' ⟶ U} {c' : 𝒜 A'} {d₁' : B' ⟶ U} {c₁' : 𝒜 B'} {t' : V' ⟶ A'}
  {t₁' : V' ⟶ B'} {m' : V' ⟶ U} (hm' : (t' ≫ d') * (t₁' ≫ d₁') = m') {r : A ⟶ A'} (w : r ≫ d' = d)
  (f : c ⟶ (F.map r).obj c') {r₁ : B ⟶ B'} (w₁ : r₁ ≫ d₁' = d₁) (f₁ : c₁ ⟶ (F.map r₁).obj c₁')
  {s : V ⟶ V'} (ht : s ≫ t' = t ≫ r) (ht₁ : s ≫ t₁' = t₁ ≫ r₁)

include hm hm' w w₁ ht ht₁ in
theorem comp_eq_of_mul_eq : s ≫ m' = m := by
  rw [← hm, ← hm', MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ht, ht₁, Category.assoc,
    Category.assoc, w, w₁]

/-- **The arrow of a morphism behind maps of the two objects.** -/
theorem exteriorValue_tensorHom_comp
    (φ : placed F d' c' ⊗ placed F d₁' c₁' ⟶ placed F (𝟙 U) e) :
    exteriorValue hm ((placedMap r w f ⊗ₘ placedMap r₁ w₁ f₁) ≫ φ) =
      (squareArrow ht f ⊗ₘ squareArrow ht₁ f₁) ≫ μ (F.map s) _ _ ≫
        (F.map s).map (exteriorValue hm' φ) ≫
          (F.comp (comp_eq_of_mul_eq hm hm' w w₁ ht ht₁)).hom.app e := by
  have hs := comp_eq_of_mul_eq hm hm' w w₁ ht ht₁
  have h : (placed F d' c' ⊗ placed F d₁' c₁').restrict s (t', t₁') = (t ≫ r, t₁ ≫ r₁) :=
    Prod.ext ht ht₁
  have hm₂ : ((t ≫ r) ≫ d') * ((t₁ ≫ r₁) ≫ d₁') = m := by
    rw [Category.assoc, Category.assoc, w, w₁, hm]
  have hφ : φ.index (t ≫ r, t₁ ≫ r₁) = m := (index_eq φ _).trans hm₂
  have h₁ : valueAt φ hφ = ((F.comp ht).inv.app c' ⊗ₘ (F.comp ht₁).inv.app c₁') ≫
      μ (F.map s) _ _ ≫ (F.map s).map (exteriorValue hm' φ) ≫ (F.comp hs).hom.app e :=
    (valueAt_restrict φ s h hs _ hφ).trans (Category.assoc _ _ _)
  have h₂ : valueAt (placedMap r w f ⊗ₘ placedMap r₁ w₁ f₁) (i := (t, t₁))
      (j := (t ≫ r, t₁ ≫ r₁)) rfl = ((F.map t).map f ≫ (F.comp rfl).hom.app c') ⊗ₘ
        ((F.map t₁).map f₁ ≫ (F.comp rfl).hom.app c₁') :=
    (valueAt_tensorHom (placedMap r w f) (placedMap r₁ w₁ f₁) rfl rfl).trans
      (congrArg₂ (· ⊗ₘ ·) (valueAt_placedMap w f rfl) (valueAt_placedMap w₁ f₁ rfl))
  refine (valueAt_comp (placedMap r w f ⊗ₘ placedMap r₁ w₁ f₁) φ (i := (t, t₁))
    (j := (t ≫ r, t₁ ≫ r₁)) rfl hφ _).trans ((congrArg₂ (· ≫ ·) h₂ h₁).trans ?_)
  refine (tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans (congrArg (· ≫ _) ?_)
  exact congrArg₂ (· ⊗ₘ ·) (Category.assoc _ _ _) (Category.assoc _ _ _)

end CategoryTheory.GradedSystem

end
