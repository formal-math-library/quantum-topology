import Canon.CategoryTheory.Monoidal.DavydovYetter
import Mathlib.CategoryTheory.Monoidal.Linear

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] (k : Type w) [CommRing k]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- `δ¹ ∘ δ⁰ = 0`: the first instance of `δ ∘ δ = 0` for the Davydov–Yetter differential
(EGNO §7.22), for every `0`-family (every one is a `0`-cochain).
Catalogue: qt-def-davydov-yetter-cohomology. -/
theorem davydovYetterDifferential_one_comp_zero :
    davydovYetterDifferential C k 1 ∘ₗ davydovYetterDifferential C k 0 = 0 := by
  have hwl : ∀ (X : C) {Y Z : C} (a b : Y ⟶ Z), X ◁ (a - b) = X ◁ a - X ◁ b := fun X _ _ a b => by
    rw [eq_sub_iff_add_eq, ← MonoidalPreadditive.whiskerLeft_add, sub_add_cancel]
  have hwr : ∀ {Y Z : C} (a b : Y ⟶ Z) (X : C), (a - b) ▷ X = a ▷ X - b ▷ X := fun a b X => by
    rw [eq_sub_iff_add_eq, ← MonoidalPreadditive.add_whiskerRight, sub_add_cancel]
  have h0 : ∀ (g : DavydovYetterFamily C 0) (Y : Fin 1 → C),
      davydovYetterDifferential C k 0 g Y =
        (ρ_ (Y 0)).inv ≫ Y 0 ◁ g (fun i => Y i.succ) ≫ (ρ_ (Y 0)).hom -
          (λ_ (Y 0)).inv ≫ g (fun i => Y i.castSucc) ▷ Y 0 ≫ (λ_ (Y 0)).hom := by
    intro g Y
    simp [davydovYetterDifferential, consFace, snocFace, Linear.homCongr_apply,
      Functor.mapLinearMap]
    erw [Functor.mapAddHom_apply, Functor.mapAddHom_apply]
    rfl
  have h1 : ∀ (h : DavydovYetterFamily C 1) (X : Fin 2 → C),
      davydovYetterDifferential C k 1 h X =
        (show X 0 ⊗ X 1 ⟶ X 0 ⊗ X 1 from X 0 ◁ h (fun i => X i.succ)) -
          (show X 0 ⊗ X 1 ⟶ X 0 ⊗ X 1 from h (Fin.cons (X 0 ⊗ X 1) fun j => X j.succ.succ)) +
          (show X 0 ⊗ X 1 ⟶ X 0 ⊗ X 1 from h (fun i => X i.castSucc) ▷ X 1) := by
    intro h X
    simp [davydovYetterDifferential, consFace, snocFace, mergeFace, Linear.homCongr_apply,
      Functor.mapLinearMap, tupleConsIso, tupleSnocIso, mergeIso, mergeTuple]
    erw [Functor.mapAddHom_apply, Functor.mapAddHom_apply]
    try erw [LinearMap.comp_apply]
    try erw [LinearEquiv.coe_coe]
    try erw [Linear.homCongr_apply]
    try erw [LinearMap.proj_apply]
    repeat erw [Iso.symm_inv]
    repeat erw [Iso.symm_hom]
    repeat erw [Iso.refl_inv]
    repeat erw [Iso.refl_hom]
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    erw [← sub_eq_add_neg]
    rfl
  refine LinearMap.ext fun g => funext fun X => ?_
  obtain ⟨t, ht⟩ : ∃ t : 𝟙_ C ⟶ 𝟙_ C, ∀ Y : Fin 0 → C, g Y = t :=
    ⟨g Fin.elim0, fun Y => by rw [Subsingleton.elim Y Fin.elim0]⟩
  have key : davydovYetterDifferential C k 0 g (Fin.cons (X 0 ⊗ X 1) fun j => X j.succ.succ) =
      (ρ_ (X 0 ⊗ X 1)).inv ≫ (X 0 ⊗ X 1) ◁ t ≫ (ρ_ (X 0 ⊗ X 1)).hom -
        (λ_ (X 0 ⊗ X 1)).inv ≫ t ▷ (X 0 ⊗ X 1) ≫ (λ_ (X 0 ⊗ X 1)).hom := by
    rw [h0, ht, ht]
    rfl
  rw [LinearMap.comp_apply, h1]
  erw [key, h0, h0]
  simp only [ht]
  erw [hwl, hwr]
  have e1 : X 0 ◁ ((ρ_ (X 1)).inv ≫ X 1 ◁ t ≫ (ρ_ (X 1)).hom) =
      (ρ_ (X 0 ⊗ X 1)).inv ≫ (X 0 ⊗ X 1) ◁ t ≫ (ρ_ (X 0 ⊗ X 1)).hom := by
    monoidal
  have e2 : X 0 ◁ ((λ_ (X 1)).inv ≫ t ▷ X 1 ≫ (λ_ (X 1)).hom) =
      ((ρ_ (X 0)).inv ≫ X 0 ◁ t ≫ (ρ_ (X 0)).hom) ▷ X 1 := by
    monoidal
  have e3 : (λ_ (X 0 ⊗ X 1)).inv ≫ t ▷ (X 0 ⊗ X 1) ≫ (λ_ (X 0 ⊗ X 1)).hom =
      ((λ_ (X 0)).inv ≫ t ▷ X 0 ≫ (λ_ (X 0)).hom) ▷ X 1 := by
    monoidal
  erw [e1, e2, e3]
  simp only [LinearMap.zero_apply, Pi.zero_apply]
  abel!

/-- `δ⁰ = 0` when every endomorphism of the unit object is a scalar multiple of its identity
(the hypothesis `End(𝟙) = k`, surjectivity half only; no field, no simplicity asked).
Catalogue: qt-def-davydov-yetter-cohomology. -/
theorem davydovYetterDifferential_zero_eq_zero
    (hs : ∀ t : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, t = c • 𝟙 (𝟙_ C)) :
    davydovYetterDifferential C k 0 = 0 := by
  refine LinearMap.ext fun g => ?_
  obtain ⟨c, hc⟩ := hs (g Fin.elim0)
  have hg : g = fun _ => c • 𝟙 _ := funext fun Z => by
    rw [Subsingleton.elim Z Fin.elim0]
    exact hc
  rw [hg, LinearMap.zero_apply]
  funext X
  simp [davydovYetterDifferential, consFace, snocFace, Linear.homCongr_apply,
    Functor.mapLinearMap]
  erw [Functor.mapAddHom_apply, Functor.mapAddHom_apply]
  simp

/-- No `1`-coboundaries when every endomorphism of the unit object is a scalar multiple of its
identity: the `1`-coboundaries `δ⁰(C⁰)` are `⊥`, so in degree `1` the quotient of the cocycles
by the coboundaries is by the zero submodule.
Catalogue: qt-def-davydov-yetter-cohomology. -/
theorem davydovYetterCoboundaries_one_eq_bot
    (hs : ∀ t : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, t = c • 𝟙 (𝟙_ C)) :
    davydovYetterCoboundaries C k 1 = ⊥ := by
  show (davydovYetterCochains C k 0).map (davydovYetterDifferential C k 0) = ⊥
  rw [davydovYetterDifferential_zero_eq_zero C k hs, Submodule.map_zero]

end CategoryTheory.MonoidalCategory
