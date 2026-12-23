/-
Isomorphisms of 2-categories have inverses.
-/
import Canon.Bicategory.Isomorphism

/-!
# Isomorphisms of 2-categories have inverses

A strict 2-functor has an inverse strict 2-functor exactly when it is bijective on objects, on
1-morphisms and on 2-morphisms.

* `CategoryTheory.StrictPseudofunctor.isIsomorphism_iff_exists_inverse`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.StrictPseudofunctor

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Two strict pseudofunctors with the same values on objects, 1-morphisms and 2-morphisms are
equal. -/
theorem ext_of_heq {F G : StrictPseudofunctor B C} (h₀ : ∀ a, F.obj a = G.obj a)
    (h₁ : ∀ {a b : B} (f : a ⟶ b), HEq (F.map f) (G.map f))
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), HEq (F.map₂ η) (G.map₂ η)) : F = G := by
  obtain ⟨⟨⟨⟨⟨⟨obj, map⟩, map₂⟩, _, _⟩, mapId, mapComp, _, _, _, _, _⟩, _, hId⟩, _, hComp⟩ := F
  obtain ⟨⟨⟨⟨⟨⟨obj', map'⟩, map₂'⟩, _, _⟩, mapId', mapComp', _, _, _, _, _⟩, _, hId'⟩, _,
    hComp'⟩ := G
  obtain rfl : obj = obj' := funext h₀
  obtain rfl : @map = @map' := by
    funext a b f
    exact eq_of_heq (h₁ f)
  obtain rfl : @map₂ = @map₂' := by
    funext a b f g η
    exact eq_of_heq (h₂ η)
  obtain rfl : mapId = mapId' := by
    funext a
    exact (hId a).trans (hId' a).symm
  obtain rfl : @mapComp = @mapComp' := by
    funext a b c f g
    exact (hComp f g).trans (hComp' f g).symm
  rfl

private theorem conj_heq {a b : C} {f g f' g' : a ⟶ b} (hf : f' = f) (hg : g = g') (η : f ⟶ g) :
    HEq (eqToHom hf ≫ η ≫ eqToHom hg) η :=
  (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

section

variable (Φ : StrictPseudofunctor B C) {a b c d : B} {a' b' c' d' : C} (ha : Φ.obj a = a')
  (hb : Φ.obj b = b') (hc : Φ.obj c = c') (hd : Φ.obj d = d')

include ha

private theorem id_heq : HEq (𝟙 a') (Φ.map (𝟙 a)) := by
  subst ha
  rw [Φ.map_id]

include hb

private theorem id₂_heq {f : a ⟶ b} {f' : a' ⟶ b'} (hf : HEq (Φ.map f) f') :
    HEq (𝟙 f') (Φ.map₂ (𝟙 f)) := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  rw [Φ.map₂_id]

private theorem comp₂_heq {f g h : a ⟶ b} {f' g' h' : a' ⟶ b'} (hf : HEq (Φ.map f) f')
    (hg : HEq (Φ.map g) g') (hh : HEq (Φ.map h) h') {η : f ⟶ g} {θ : g ⟶ h} {η' : f' ⟶ g'}
    {θ' : g' ⟶ h'} (hη : HEq (Φ.map₂ η) η') (hθ : HEq (Φ.map₂ θ) θ') :
    HEq (η' ≫ θ') (Φ.map₂ (η ≫ θ)) := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hh
  obtain rfl := eq_of_heq hη
  obtain rfl := eq_of_heq hθ
  rw [Φ.map₂_comp]

private theorem leftUnitor_heq {f : a ⟶ b} {f' : a' ⟶ b'} (hf : HEq (Φ.map f) f') :
    HEq (λ_ f').hom (Φ.map₂ (λ_ f).hom) := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  rw [Φ.map₂_left_unitor, Φ.mapComp_eq_eqToIso, Φ.mapId_eq_eqToIso, eqToIso.hom, eqToIso.hom,
    eqToHom_whiskerRight, eqToHom_trans_assoc]
  exact (eqToHom_comp_heq _ _).symm

private theorem rightUnitor_heq {f : a ⟶ b} {f' : a' ⟶ b'} (hf : HEq (Φ.map f) f') :
    HEq (ρ_ f').hom (Φ.map₂ (ρ_ f).hom) := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  rw [Φ.map₂_right_unitor, Φ.mapComp_eq_eqToIso, Φ.mapId_eq_eqToIso, eqToIso.hom, eqToIso.hom,
    whiskerLeft_eqToHom, eqToHom_trans_assoc]
  exact (eqToHom_comp_heq _ _).symm

include hc

private theorem comp_heq {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (hf : HEq (Φ.map f) f') (hg : HEq (Φ.map g) g') : HEq (f' ≫ g') (Φ.map (f ≫ g)) := by
  subst ha hb hc
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rw [Φ.map_comp]

private theorem whiskerLeft_heq {f : a ⟶ b} {g h : b ⟶ c} {f' : a' ⟶ b'} {g' h' : b' ⟶ c'}
    (hf : HEq (Φ.map f) f') (hg : HEq (Φ.map g) g') (hh : HEq (Φ.map h) h') {η : g ⟶ h}
    {η' : g' ⟶ h'} (hη : HEq (Φ.map₂ η) η') : HEq (f' ◁ η') (Φ.map₂ (f ◁ η)) := by
  subst ha hb hc
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hh
  obtain rfl := eq_of_heq hη
  rw [Φ.map₂_whisker_left, Φ.mapComp_eq_eqToIso, Φ.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
  exact (conj_heq _ (Φ.map_comp f h).symm _).symm

private theorem whiskerRight_heq {f g : a ⟶ b} {h : b ⟶ c} {f' g' : a' ⟶ b'} {h' : b' ⟶ c'}
    (hf : HEq (Φ.map f) f') (hg : HEq (Φ.map g) g') (hh : HEq (Φ.map h) h') {η : f ⟶ g}
    {η' : f' ⟶ g'} (hη : HEq (Φ.map₂ η) η') : HEq (η' ▷ h') (Φ.map₂ (η ▷ h)) := by
  subst ha hb hc
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hh
  obtain rfl := eq_of_heq hη
  rw [Φ.map₂_whisker_right, Φ.mapComp_eq_eqToIso, Φ.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
  exact (conj_heq _ (Φ.map_comp g h).symm _).symm

include hd

private theorem associator_heq {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    {h' : c' ⟶ d'} (hf : HEq (Φ.map f) f') (hg : HEq (Φ.map g) g') (hh : HEq (Φ.map h) h') :
    HEq (α_ f' g' h').hom (Φ.map₂ (α_ f g h).hom) := by
  subst ha hb hc hd
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hh
  rw [Φ.map₂_associator]
  simp only [Φ.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight,
    whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_trans]
  exact (conj_heq _ (by simp only [Φ.map_comp]) _).symm

end

section

variable {Φ : StrictPseudofunctor B C}

private theorem exists_map_heq
    (h : ∀ a b : B, Function.Surjective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b))) {a b : B}
    {a' b' : C} (ha : Φ.obj a = a') (hb : Φ.obj b = b') (f' : a' ⟶ b') :
    ∃ f : a ⟶ b, HEq (Φ.map f) f' := by
  subst ha hb
  obtain ⟨f, rfl⟩ := h a b f'
  exact ⟨f, HEq.rfl⟩

private theorem exists_map₂_heq
    (h : ∀ (a b : B) (f g : a ⟶ b), Function.Surjective (Φ.map₂ : (f ⟶ g) → (Φ.map f ⟶ Φ.map g)))
    {a b : B} {a' b' : C} (ha : Φ.obj a = a') (hb : Φ.obj b = b') {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (hf : HEq (Φ.map f) f') (hg : HEq (Φ.map g) g') (η' : f' ⟶ g') :
    ∃ η : f ⟶ g, HEq (Φ.map₂ η) η' := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain ⟨η, rfl⟩ := h a b f g η'
  exact ⟨η, HEq.rfl⟩

private theorem heq_of_map_heq
    (h : ∀ a b : B, Function.Injective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b))) {a b a' b' : B}
    (ha : a = a') (hb : b = b') {f : a ⟶ b} {f' : a' ⟶ b'} (hf : HEq (Φ.map f) (Φ.map f')) :
    HEq f f' := by
  subst ha hb
  exact heq_of_eq (h _ _ (eq_of_heq hf))

private theorem heq_of_map₂_heq
    (h : ∀ (a b : B) (f g : a ⟶ b), Function.Injective (Φ.map₂ : (f ⟶ g) → (Φ.map f ⟶ Φ.map g)))
    {a b a' b' : B} (ha : a = a') (hb : b = b') {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : HEq f f')
    (hg : HEq g g') {η : f ⟶ g} {η' : f' ⟶ g'} (hη : HEq (Φ.map₂ η) (Φ.map₂ η')) : HEq η η' := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact heq_of_eq (h _ _ _ _ (eq_of_heq hη))

/-- An isomorphism of 2-categories has an inverse. -/
private theorem exists_inverse (h : Φ.IsIsomorphism) :
    ∃ Ψ : StrictPseudofunctor C B,
      Φ.comp Ψ = StrictPseudofunctor.id B ∧ Ψ.comp Φ = StrictPseudofunctor.id C := by
  have i₁ := fun a b => (h.2.1 a b).1
  have i₂ := fun a b f g => (h.2.2 a b f g).1
  choose o ho using h.1.2
  choose m hm using fun {a b : C} (f : a ⟶ b) =>
    exists_map_heq (fun a b => (h.2.1 a b).2) (ho a) (ho b) f
  choose t ht using fun {a b : C} {f g : a ⟶ b} (η : f ⟶ g) =>
    exists_map₂_heq (fun a b f g => (h.2.2 a b f g).2) (ho a) (ho b) (hm f) (hm g) η
  have hid (a : C) : m (𝟙 a) = 𝟙 (o a) :=
    i₁ _ _ (eq_of_heq ((hm (𝟙 a)).trans (id_heq Φ (ho a))))
  have hcomp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) : m (f ≫ g) = m f ≫ m g :=
    i₁ _ _ (eq_of_heq ((hm (f ≫ g)).trans (comp_heq Φ (ho a) (ho b) (ho c) (hm f) (hm g))))
  have key {a b : C} {f g : a ⟶ b} {f' g' : o a ⟶ o b} (hf : m f = f') (hg : m g = g') (η : f ⟶ g)
      {θ : f' ⟶ g'} (hθ : HEq η (Φ.map₂ θ)) : HEq (t η) θ :=
    heq_of_map₂_heq i₂ rfl rfl (heq_of_eq hf) (heq_of_eq hg) ((ht η).trans hθ)
  exact ⟨.mk'
    { obj := o
      map := m
      map₂ := t
      map₂_id := fun f => eq_of_heq (key rfl rfl _ (id₂_heq Φ (ho _) (ho _) (hm f)))
      map₂_comp := fun η θ => eq_of_heq (key rfl rfl _
        (comp₂_heq Φ (ho _) (ho _) (hm _) (hm _) (hm _) (ht η) (ht θ)))
      map_id := hid
      map_comp := hcomp
      map₂_whisker_left := fun f _ _ η => eq_of_heq ((key (hcomp _ _) (hcomp _ _) _
        (whiskerLeft_heq Φ (ho _) (ho _) (ho _) (hm f) (hm _) (hm _) (ht η))).trans
          (conj_heq _ _ _).symm)
      map₂_whisker_right := fun η g => eq_of_heq ((key (hcomp _ _) (hcomp _ _) _
        (whiskerRight_heq Φ (ho _) (ho _) (ho _) (hm _) (hm _) (hm g) (ht η))).trans
          (conj_heq _ _ _).symm)
      map₂_left_unitor := fun f => eq_of_heq ((key (by rw [hcomp, hid]) rfl _
        (leftUnitor_heq Φ (ho _) (ho _) (hm f))).trans (eqToHom_comp_heq _ _).symm)
      map₂_right_unitor := fun f => eq_of_heq ((key (by rw [hcomp, hid]) rfl _
        (rightUnitor_heq Φ (ho _) (ho _) (hm f))).trans (eqToHom_comp_heq _ _).symm)
      map₂_associator := fun f g k => eq_of_heq ((key (by rw [hcomp, hcomp])
        (by rw [hcomp, hcomp]) _ (associator_heq Φ (ho _) (ho _) (ho _) (ho _) (hm f) (hm g)
          (hm k))).trans (conj_heq _ _ _).symm) },
    ext_of_heq (fun b => h.1.1 (ho _))
      (fun f => heq_of_map_heq i₁ (h.1.1 (ho _)) (h.1.1 (ho _)) (hm _))
      (fun η => heq_of_map₂_heq i₂ (h.1.1 (ho _)) (h.1.1 (ho _))
        (heq_of_map_heq i₁ (h.1.1 (ho _)) (h.1.1 (ho _)) (hm _))
        (heq_of_map_heq i₁ (h.1.1 (ho _)) (h.1.1 (ho _)) (hm _)) (ht _)),
    ext_of_heq ho hm ht⟩

/-- If both composites of two strict pseudofunctors are isomorphisms, so is the first one. -/
private theorem isIsomorphism_of_comp {Ψ : StrictPseudofunctor C B} (h : (Φ.comp Ψ).IsIsomorphism)
    (h' : (Ψ.comp Φ).IsIsomorphism) : Φ.IsIsomorphism := by
  refine ⟨⟨fun a b hab => h.1.1 (congrArg Ψ.obj hab), fun c => ?_⟩,
    fun a b => ⟨fun f g hfg => (h.2.1 a b).1 (congrArg Ψ.map hfg), fun g => ?_⟩,
    fun a b f g => ⟨fun η θ hηθ => (h.2.2 a b f g).1 (congrArg Ψ.map₂ hηθ), fun θ => ?_⟩⟩
  · obtain ⟨d, hd⟩ := h'.1.2 c
    exact ⟨Ψ.obj d, hd⟩
  · obtain ⟨f, hf⟩ := (h.2.1 a b).2 (Ψ.map g)
    exact ⟨f, (h'.2.1 _ _).1 (congrArg Φ.map hf)⟩
  · obtain ⟨η, hη⟩ := (h.2.2 a b f g).2 (Ψ.map₂ θ)
    exact ⟨η, (h'.2.2 _ _ _ _).1 (congrArg Φ.map₂ hη)⟩

end

/-- A strict pseudofunctor is an isomorphism of 2-categories exactly when it has an inverse: a
strict pseudofunctor in the other direction such that both composites are the identities. -/
theorem isIsomorphism_iff_exists_inverse (Φ : StrictPseudofunctor B C) :
    Φ.IsIsomorphism ↔ ∃ Ψ : StrictPseudofunctor C B,
      Φ.comp Ψ = StrictPseudofunctor.id B ∧ Ψ.comp Φ = StrictPseudofunctor.id C := by
  refine ⟨exists_inverse, fun ⟨Ψ, h, h'⟩ => isIsomorphism_of_comp (Ψ := Ψ) ?_ ?_⟩
  · rw [h]
    exact ⟨Function.bijective_id, fun _ _ => Function.bijective_id,
      fun _ _ _ _ => Function.bijective_id⟩
  · rw [h']
    exact ⟨Function.bijective_id, fun _ _ => Function.bijective_id,
      fun _ _ _ _ => Function.bijective_id⟩

end CategoryTheory.StrictPseudofunctor
