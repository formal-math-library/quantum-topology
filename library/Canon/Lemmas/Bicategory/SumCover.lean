/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.FoamCategories.SkewHoweEquivalence

/-!
# 2-functors are determined by their values on summands

Let every 1-morphism of a bicategory be a summand of a finite sum of 1-morphisms of a family, as in
a bicategory of formal sums. Then a 2-functor that preserves sums of 2-morphisms is determined, up
to equivalence, by its values on the family, on the 2-morphisms between its members, and on
identities and composites of members.

## Main results

* `CategoryTheory.CoversBySums`: every object is a summand of a finite sum of members of a family.
* `CategoryTheory.CoversBySums.natTrans_ext`, `CategoryTheory.CoversBySums.exists_iso`: the members
  of such a family determine natural transformations of additive functors, and isomorphisms on them
  extend.
* `CategoryTheory.CoversBySums.nonempty_equivalence`: 2-functors with the same values on the members
  are equivalent.
-/

open CategoryTheory Bicategory Supplements.SkewHowe FurtherTheory.SkewHowe

open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory

/-- Every object is a summand of a finite sum of members of the family `w`: its identity is a
finite sum of maps through members. -/
def CoversBySums {X I : Type*} [Category X] [Preadditive X] (w : I → X) : Prop :=
  ∀ M : X, ∃ (J : Type) (_ : Fintype J) (i : J → I) (p : ∀ j, M ⟶ w (i j)) (q : ∀ j, w (i j) ⟶ M),
    ∑ j, p j ≫ q j = 𝟙 M

namespace CoversBySums

section Functor

variable {X D I : Type*} [Category X] [Preadditive X] [Category D] [Preadditive D] {w : I → X}
  (hw : CoversBySums w) {A A' : X ⥤ D} [A'.Additive]
include hw

/-- **Natural transformations that agree on the members of the family are equal.** -/
theorem natTrans_ext {α β : A ⟶ A'} (h : ∀ i, α.app (w i) = β.app (w i)) : α = β := by
  ext M
  obtain ⟨J, _, i, p, q, e⟩ := hw M
  have key (γ : A ⟶ A') : γ.app M = ∑ j, A.map (p j) ≫ γ.app (w (i j)) ≫ A'.map (q j) := by
    simp only [← γ.naturality, ← Functor.map_comp_assoc]
    simp only [γ.naturality, ← Preadditive.comp_sum, ← Functor.map_sum, e,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [key, key]
  simp only [h]

/-- A natural family of maps on the members extends. -/
theorem exists_natTrans [A.Additive] (β : ∀ i, A.obj (w i) ⟶ A'.obj (w i))
    (hβ : ∀ {i j} (f : w i ⟶ w j), A.map f ≫ β j = β i ≫ A'.map f) :
    ∃ θ : A ⟶ A', ∀ i, θ.app (w i) = β i := by
  choose J hJ i p q e using hw
  have key {M : X} {l : I} (g : M ⟶ w l) :
      A.map g ≫ β l = ∑ j, A.map (p M j) ≫ β (i M j) ≫ A'.map (q M j ≫ g) := by
    simp only [← hβ, ← A.map_comp_assoc, ← Preadditive.sum_comp, ← A.map_sum, ← Category.assoc, e,
      Category.id_comp]
  refine ⟨⟨fun M => ∑ j, A.map (p M j) ≫ β (i M j) ≫ A'.map (q M j), fun M N f => ?_⟩, fun l => ?_⟩
  · calc A.map f ≫ ∑ j, A.map (p N j) ≫ β (i N j) ≫ A'.map (q N j)
        = ∑ j, (A.map (f ≫ p N j) ≫ β (i N j)) ≫ A'.map (q N j) := by
          simp [Preadditive.comp_sum]
      _ = ∑ j, ∑ l, A.map (p M l) ≫ β (i M l) ≫ A'.map (q M l ≫ f ≫ p N j ≫ q N j) := by
          simp only [key, Preadditive.sum_comp, Category.assoc, ← A'.map_comp]
      _ = ∑ l, A.map (p M l) ≫ β (i M l) ≫ A'.map (q M l ≫ f) := by
          rw [Finset.sum_comm]
          simp only [← Preadditive.comp_sum, ← A'.map_sum, e, Category.comp_id]
      _ = _ := by simp [Preadditive.sum_comp]
  · simpa using (key (𝟙 (w l))).symm

/-- **Natural isomorphisms on the members extend.** -/
theorem exists_iso [A.Additive] (β : ∀ i, A.obj (w i) ≅ A'.obj (w i))
    (hβ : ∀ {i j} (f : w i ⟶ w j), A.map f ≫ (β j).hom = (β i).hom ≫ A'.map f) :
    ∃ θ : A ≅ A', ∀ i, θ.hom.app (w i) = (β i).hom := by
  obtain ⟨θ, hθ⟩ := hw.exists_natTrans (fun i => (β i).hom) hβ
  obtain ⟨κ, hκ⟩ := hw.exists_natTrans (fun i => (β i).inv) fun {i j} f => by
    rw [Iso.comp_inv_eq, Category.assoc, hβ, Iso.inv_hom_id_assoc]
  exact ⟨⟨θ, κ, hw.natTrans_ext fun i => by simp [hθ, hκ], hw.natTrans_ext fun i => by
    simp [hθ, hκ]⟩, hθ⟩

end Functor

section Pseudofunctor

variable {B C : Type*} [Bicategory B] [Bicategory C]

section Transport

variable (F : B ⥤ᵖ C) {o : B → C} (h : ∀ a, F.obj a = o a)

/-- The functor of `F` on 1-morphisms, read between given objects. -/
abbrev mapTo (a b : B) : (a ⟶ b) ⥤ (o a ⟶ o b) :=
  F.mapFunctor a b ⋙ FoamCat.Sl2.homCongr (h a) (h b)

/-- The image of a composite is natural in the second factor. -/
theorem mapCompTo_whiskerLeft {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    (mapTo F h a c).map (f ◁ η) ≫ (mapCompTo F h f g').hom =
      (mapCompTo F h f g).hom ≫ (mapTo F h a b).obj f ◁ (mapTo F h b c).map η := by
  obtain rfl : F.obj = o := funext h
  exact map₂_whiskerLeft_mapComp F f η

/-- The image of a composite is natural in the first factor. -/
theorem mapCompTo_whiskerRight {a b c : B} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    (mapTo F h a c).map (η ▷ g) ≫ (mapCompTo F h f' g).hom =
      (mapCompTo F h f g).hom ≫ (mapTo F h a b).map η ▷ (mapTo F h b c).obj g := by
  obtain rfl : F.obj = o := funext h
  exact map₂_whiskerRight_mapComp F η g

end Transport

variable [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : C, Preadditive (a ⟶ b)] [LocallyPreadditive C]
  {F G : B ⥤ᵖ C} {o : B → C} {hF : ∀ a, F.obj a = o a} {hG : ∀ a, G.obj a = o a}
  [∀ a b, (mapTo F hF a b).Additive] [∀ a b, (mapTo G hG a b).Additive] {I : B → B → Type*}
  {w : ∀ {a b}, I a b → (a ⟶ b)} (hw : ∀ a b, CoversBySums (w (a := a) (b := b)))

omit [∀ a b, (mapTo F hF a b).Additive] in
include hw in
/-- Isomorphisms that respect composites of members respect all composites. -/
theorem iso_comp (θ : ∀ a b, mapTo F hF a b ≅ mapTo G hG a b)
    (h : ∀ {a b c} (x : I a b) (y : I b c),
      (θ a c).hom.app (w x ≫ w y) ≫ (mapCompTo G hG (w x) (w y)).hom =
        (mapCompTo F hF (w x) (w y)).hom ≫ (θ a b).hom.app (w x) ▷ _ ≫ _ ◁ (θ b c).hom.app (w y))
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (θ a c).hom.app (f ≫ g) ≫ (mapCompTo G hG f g).hom =
      (mapCompTo F hF f g).hom ≫ (θ a b).hom.app f ▷ _ ≫ _ ◁ (θ b c).hom.app g := by
  have a₁ (g : b ⟶ c) : (mapTo G hG a b ⋙ postcomp (o a) ((mapTo G hG b c).obj g)).Additive :=
    ⟨fun {_ _ _ _} => (congrArg (· ▷ _) (mapTo G hG a b).map_add).trans
      (LocallyPreadditive.add_whiskerRight _ _ _)⟩
  have a₂ (f : a ⟶ b) : (mapTo G hG b c ⋙ precomp (o c) ((mapTo G hG a b).obj f)).Additive :=
    ⟨fun {_ _ _ _} => (congrArg (_ ◁ ·) (mapTo G hG b c).map_add).trans
      (LocallyPreadditive.whiskerLeft_add _ _ _)⟩
  have n₁ (g : b ⟶ c) {f f' : a ⟶ b} (η : f ⟶ f') :
      (mapTo F hF a c).map (η ▷ g) ≫ (θ a c).hom.app (f' ≫ g) ≫ (mapCompTo G hG f' g).hom =
        ((θ a c).hom.app (f ≫ g) ≫ (mapCompTo G hG f g).hom) ≫
          (mapTo G hG a b).map η ▷ (mapTo G hG b c).obj g := by
    rw [(θ a c).hom.naturality_assoc, mapCompTo_whiskerRight, Category.assoc]
  have n₂ (g : b ⟶ c) {f f' : a ⟶ b} (η : f ⟶ f') :
      (mapTo F hF a c).map (η ▷ g) ≫ (mapCompTo F hF f' g).hom ≫
          (θ a b).hom.app f' ▷ _ ≫ _ ◁ (θ b c).hom.app g =
        ((mapCompTo F hF f g).hom ≫ (θ a b).hom.app f ▷ _ ≫ _ ◁ (θ b c).hom.app g) ≫
          (mapTo G hG a b).map η ▷ (mapTo G hG b c).obj g := by
    rw [← Category.assoc, mapCompTo_whiskerRight]
    simp only [Category.assoc, whisker_exchange]
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, (θ a b).hom.naturality]
  have n₃ (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
      (mapTo F hF a c).map (f ◁ η) ≫ (θ a c).hom.app (f ≫ g') ≫ (mapCompTo G hG f g').hom =
        ((θ a c).hom.app (f ≫ g) ≫ (mapCompTo G hG f g).hom) ≫
          (mapTo G hG a b).obj f ◁ (mapTo G hG b c).map η := by
    rw [(θ a c).hom.naturality_assoc, mapCompTo_whiskerLeft, Category.assoc]
  have n₄ (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
      (mapTo F hF a c).map (f ◁ η) ≫ (mapCompTo F hF f g').hom ≫
          (θ a b).hom.app f ▷ _ ≫ _ ◁ (θ b c).hom.app g' =
        ((mapCompTo F hF f g).hom ≫ (θ a b).hom.app f ▷ _ ≫ _ ◁ (θ b c).hom.app g) ≫
          (mapTo G hG a b).obj f ◁ (mapTo G hG b c).map η := by
    rw [← Category.assoc, mapCompTo_whiskerLeft]
    simp only [Category.assoc, whisker_exchange_assoc, ← whiskerLeft_comp]
    rw [(θ b c).hom.naturality]
  refine congrFun (congrArg NatTrans.app ((hw b c).natTrans_ext
    (A := precomp c f ⋙ mapTo F hF a c)
    (A' := mapTo G hG b c ⋙ precomp (o c) ((mapTo G hG a b).obj f))
    (α := ⟨_, fun _ _ η => n₃ f η⟩) (β := ⟨_, fun _ _ η => n₄ f η⟩) fun y => ?_)) g
  exact congrFun (congrArg NatTrans.app ((hw a b).natTrans_ext
    (A := postcomp a (w y) ⋙ mapTo F hF a c)
    (A' := mapTo G hG a b ⋙ postcomp (o a) ((mapTo G hG b c).obj (w y)))
    (α := ⟨_, fun _ _ η => n₁ _ η⟩) (β := ⟨_, fun _ _ η => n₂ _ η⟩) fun x => h x y)) f

include hw in
/-- **Two 2-functors with the same values on the members of the family are equivalent**: on
2-morphisms between members, on identities and on composites of members. -/
theorem nonempty_equivalence {L : ∀ {a b}, I a b → (o a ⟶ o b)}
    (ι : ∀ {a b} (x : I a b), (mapTo F hF a b).obj (w x) ≅ L x)
    (κ : ∀ {a b} (x : I a b), (mapTo G hG a b).obj (w x) ≅ L x)
    (hmap : ∀ {a b} {x y : I a b} (η : w x ⟶ w y),
      (ι x).inv ≫ (mapTo F hF a b).map η ≫ (ι y).hom =
        (κ x).inv ≫ (mapTo G hG a b).map η ≫ (κ y).hom)
    (hid : ∀ a, ∃ (x : I a a) (s : w x ⟶ 𝟙 a), IsIso s ∧
      (ι x).inv ≫ (mapTo F hF a a).map s ≫ (mapIdTo F hF a).hom =
        (κ x).inv ≫ (mapTo G hG a a).map s ≫ (mapIdTo G hG a).hom)
    (hcomp : ∀ {a b c} (x : I a b) (y : I b c), ∃ (z : I a c) (s : w z ⟶ w x ≫ w y), IsIso s ∧
      (ι z).inv ≫ (mapTo F hF a c).map s ≫ (mapCompTo F hF (w x) (w y)).hom ≫
          (ι x).hom ▷ _ ≫ L x ◁ (ι y).hom =
        (κ z).inv ≫ (mapTo G hG a c).map s ≫ (mapCompTo G hG (w x) (w y)).hom ≫
          (κ x).hom ▷ _ ≫ L x ◁ (κ y).hom) : Nonempty (F ≌ G) := by
  choose θ hθ using fun a b => (hw a b).exists_iso (A := mapTo F hF a b) (A' := mapTo G hG a b)
    (fun x => ι x ≪≫ (κ x).symm) fun η => conj_natural _ _ _ _ (hmap η)
  refine nonempty_equivalence_of_iso hF hG θ (fun a => ?_) (iso_comp hw θ fun {a b c} x y => ?_)
  · obtain ⟨x, s, _, e⟩ := hid a
    rw [← cancel_epi ((mapTo F hF a a).map s), (θ a a).hom.naturality_assoc, hθ, Iso.trans_hom,
      Iso.symm_hom, Category.assoc, ← e, Iso.hom_inv_id_assoc]
  · obtain ⟨z, s, _, e⟩ := hcomp x y
    rw [hθ a b, hθ b c]
    exact comp_of_eq_ends (((θ a c).hom.naturality s).trans (congrArg (· ≫ _) (hθ a c z))) e

end Pseudofunctor

end CoversBySums

end CategoryTheory
