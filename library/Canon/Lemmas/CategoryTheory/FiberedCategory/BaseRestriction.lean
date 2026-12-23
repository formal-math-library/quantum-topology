/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.FiberedCategory.CartesianAlong

/-!
# Cartesian arrows and restriction of the base

Whether a square of the base of `π : 𝒳 ⥤ 𝒮` preserves cartesian arrows can be seen after restriction
to a category that contains the square.

## Main definitions and results

* `CategoryTheory.Functor.IsRestriction`: restriction along a functor to the base.
* `CategoryTheory.Functor.IsRestriction.preservesCartesianAlong`
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Functor

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {𝒮' : Type u₃} [Category.{v₃} 𝒮'] {𝒳' : Type u₄} [Category.{v₄} 𝒳']

/-- The functor `J` makes `π'` the restriction of `π` along `M`: the objects and arrows over
those of `𝒮'` are the same. -/
structure IsRestriction (π : 𝒳 ⥤ 𝒮) (π' : 𝒳' ⥤ 𝒮') (M : 𝒮' ⥤ 𝒮) (J : 𝒳' ⥤ 𝒳) : Prop where
  /-- The functor lies over `M`. -/
  isHomLift {R S : 𝒮'} {f : R ⟶ S} {a b : 𝒳'} (φ : a ⟶ b) (h : π'.IsHomLift f φ) :
    π.IsHomLift (M.map f) (J.map φ)
  /-- Arrows over an arrow of `𝒮'` come from one arrow. -/
  existsUnique {R S : 𝒮'} {f : R ⟶ S} {a b : 𝒳'} (ha : π'.obj a = R) (hb : π'.obj b = S)
    (φ : J.obj a ⟶ J.obj b) (h : π.IsHomLift (M.map f) φ) :
    ∃! ψ : a ⟶ b, π'.IsHomLift f ψ ∧ J.map ψ = φ
  /-- Objects over an object of `𝒮'` come from an object. -/
  exists_obj {R : 𝒮'} (c : 𝒳) (hc : π.obj c = M.obj R) : ∃ a, π'.obj a = R ∧ J.obj a = c

namespace IsRestriction

variable {π : 𝒳 ⥤ 𝒮} {π' : 𝒳' ⥤ 𝒮'} {M : 𝒮' ⥤ 𝒮} {J : 𝒳' ⥤ 𝒳} (h : IsRestriction π π' M J)
  {R S R' S' : 𝒮'} {f : R ⟶ S}
include h

/-- Two arrows over the same arrow with the same image are equal. -/
theorem ext (f : R ⟶ S) {a b : 𝒳'} {φ ψ : a ⟶ b} (hφ : π'.IsHomLift f φ) (hψ : π'.IsHomLift f ψ)
    (e : J.map φ = J.map ψ) : φ = ψ :=
  (h.existsUnique (IsHomLift.domain_eq π' f φ) (IsHomLift.codomain_eq π' f φ) (J.map ψ)
    (h.isHomLift ψ hψ)).unique ⟨hφ, e⟩ ⟨hψ, rfl⟩

/-- An arrow is cartesian if its image is. -/
theorem isCartesian_of_map {a c : 𝒳'} {φ : a ⟶ c} (hφ : π'.IsHomLift f φ)
    (hJ : π.IsCartesian (M.map f) (J.map φ)) : π'.IsCartesian f φ := by
  refine { universal_property := fun {b} κ hκ => ?_ }
  have hκ' := h.isHomLift κ hκ
  let r := IsCartesian.map π (M.map f) (J.map φ) (J.map κ)
  obtain ⟨n, ⟨hn, hn'⟩, -⟩ := h.existsUnique (f := 𝟙 R) (IsHomLift.domain_eq π' f κ)
    (IsHomLift.domain_eq π' f φ) r (by rw [M.map_id]; infer_instance)
  refine ⟨n, ⟨hn, h.ext f (isHomLift_comp_of_id_left n φ) hκ ?_⟩, fun s ⟨hs, hs'⟩ =>
    h.ext (𝟙 R) hs hn ?_⟩
  · rw [J.map_comp, hn', IsCartesian.fac]
  · have := h.isHomLift s hs
    rw [M.map_id] at this
    rw [hn']
    exact IsCartesian.map_uniq π (M.map f) (J.map φ) _ _ (by rw [← J.map_comp, hs'])

/-- The image of a cartesian arrow is cartesian. -/
theorem isCartesian_map {a c : 𝒳'} {φ : a ⟶ c} (hφ : π'.IsCartesian f φ) :
    π.IsCartesian (M.map f) (J.map φ) := by
  have hl := h.isHomLift (f := f) φ inferInstance
  refine { universal_property := fun {b} κ hκ => ?_ }
  obtain ⟨b, hb, rfl⟩ := h.exists_obj b (IsHomLift.domain_eq π (M.map f) κ)
  obtain ⟨κ, ⟨hκ₁, rfl⟩, -⟩ := h.existsUnique hb (IsHomLift.codomain_eq π' f φ) κ hκ
  let r := IsCartesian.map π' f φ κ
  have hr := h.isHomLift (f := 𝟙 R) r inferInstance
  rw [M.map_id] at hr
  refine ⟨J.map r, ⟨hr, by rw [← J.map_comp, IsCartesian.fac]⟩, fun s ⟨hs, hs'⟩ => ?_⟩
  obtain ⟨s, ⟨hs₁, rfl⟩, -⟩ := h.existsUnique (f := 𝟙 R) hb (IsHomLift.domain_eq π' f φ) s
    (by rwa [M.map_id])
  exact congrArg J.map (IsCartesian.map_uniq π' f φ κ s (h.ext f (isHomLift_comp_of_id_left s φ) hκ₁
    (by rw [J.map_comp, hs'])))

/-- An arrow is cocartesian if its image is. -/
theorem isStronglyCocartesian_of_map {a c : 𝒳'} {φ : a ⟶ c} (hφ : π'.IsHomLift f φ)
    (hJ : π.IsStronglyCocartesian (M.map f) (J.map φ)) : π'.IsStronglyCocartesian f φ := by
  refine { universal_property' := fun {b} g κ hκ => ?_ }
  have hb := IsHomLift.codomain_eq π' (f ≫ g) κ
  have hκ' := h.isHomLift κ hκ
  let r := IsStronglyCocartesian.map π (M.map f) (J.map φ) (M.map_comp f g) (J.map κ)
  have hr : J.map φ ≫ r = J.map κ := IsStronglyCocartesian.fac π (M.map f) (J.map φ) _ _
  obtain ⟨n, ⟨hn, hn'⟩, -⟩ := h.existsUnique (f := g) (IsHomLift.codomain_eq π' f φ) hb r
    inferInstance
  refine ⟨n, ⟨hn, h.ext (f ≫ g) inferInstance hκ ?_⟩, fun s ⟨hs, hs'⟩ => h.ext g hs hn ?_⟩
  · rw [J.map_comp, hn', hr]
  · have := h.isHomLift s hs
    have := h.isHomLift n hn
    exact IsStronglyCocartesian.ext π (M.map f) (J.map φ) (M.map g)
      (by rw [← J.map_comp, hs', hn', hr])

/-- **A square preserves cartesian arrows if it does so after restriction.** -/
theorem preservesCartesianAlong {u : R ⟶ R'} {v : S ⟶ S'} {f' : R' ⟶ S'} (w : f ≫ v = u ≫ f')
    (hp : π'.PreservesCartesianAlong f u v f') :
    π.PreservesCartesianAlong (M.map f) (M.map u) (M.map v) (M.map f') := by
  intro a c φ hφ a₁ c₁ χa χc φ₁ hχa hχc hφ₁ hs
  obtain ⟨a, ha, rfl⟩ := h.exists_obj a (IsHomLift.domain_eq π (M.map f) φ)
  obtain ⟨c, hc, rfl⟩ := h.exists_obj c (IsHomLift.codomain_eq π (M.map f) φ)
  obtain ⟨a₁, ha₁, rfl⟩ := h.exists_obj a₁ (IsHomLift.domain_eq π (M.map f') φ₁)
  obtain ⟨c₁, hc₁, rfl⟩ := h.exists_obj c₁ (IsHomLift.codomain_eq π (M.map f') φ₁)
  obtain ⟨φ, ⟨lφ, rfl⟩, -⟩ := h.existsUnique (f := f) ha hc φ inferInstance
  obtain ⟨φ₁, ⟨lφ₁, rfl⟩, -⟩ := h.existsUnique ha₁ hc₁ φ₁ hφ₁
  obtain ⟨χa, ⟨la, rfl⟩, -⟩ := h.existsUnique (f := u) ha ha₁ χa inferInstance
  obtain ⟨χc, ⟨lc, rfl⟩, -⟩ := h.existsUnique (f := v) hc hc₁ χc inferInstance
  refine h.isCartesian_map (hp φ (h.isCartesian_of_map lφ hφ) χa χc φ₁
    (h.isStronglyCocartesian_of_map la hχa) (h.isStronglyCocartesian_of_map lc hχc) lφ₁ ?_)
  exact h.ext (u ≫ f') inferInstance (w ▸ inferInstance) (by rw [J.map_comp, hs, J.map_comp])

end IsRestriction

end CategoryTheory.Functor
