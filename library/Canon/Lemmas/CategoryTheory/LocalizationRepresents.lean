import Canon.Lemmas.StableHomotopy.LocalizationTools

/-!
# Representing functors on a localized category

A contravariant functor `Φ` on a category with weak equivalences that sends weak equivalences to
bijections extends to the localized category. This file gives a criterion for an object with an
element of `Φ` to represent the extension, and a way to check it: when `Φ` is the restriction
along a right adjoint `S` of a functor `P`, every element of `P` is the restriction of one element
along a morphism, and two morphisms that give the same element are identified by localization.

## Main statements

* `CategoryTheory.Localization.Construction.bijective_of_represents`: the criterion.
-/

universe w w' v u v' u'

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

namespace Localization.Construction

variable {W : MorphismProperty C} (Φ : W.Localization ⥤ (Type w)ᵒᵖ)

/-- The pullback of an element of a contravariant functor on a localized category. -/
abbrev pull {A B : W.Localization} (φ : A ⟶ B) (x : (Φ.obj B).unop) : (Φ.obj A).unop :=
  (Φ.map φ).unop x

theorem pull_id {A : W.Localization} (x : (Φ.obj A).unop) : pull Φ (𝟙 A) x = x :=
  congrArg (fun f : Φ.obj A ⟶ Φ.obj A => f.unop x) (Φ.map_id A)

theorem pull_comp {A B E : W.Localization} (φ : A ⟶ B) (ψ : B ⟶ E) (x : (Φ.obj E).unop) :
    pull Φ (φ ≫ ψ) x = pull Φ φ (pull Φ ψ x) :=
  congrArg (fun f : Φ.obj A ⟶ Φ.obj E => f.unop x) (Φ.map_comp φ ψ)

variable {Φ} in
/-- Functions between the values of two contravariant functors on a localized category that are
natural for the morphisms of `C` are natural for all morphisms. -/
theorem apply_pull_of_natural {Ψ : W.Localization ⥤ (Type w')ᵒᵖ}
    (β : ∀ X : C, (Φ.obj (W.Q.obj X)).unop → (Ψ.obj (W.Q.obj X)).unop)
    (hβ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (x : (Φ.obj (W.Q.obj Y)).unop),
      β X (pull Φ (W.Q.map f) x) = pull Ψ (W.Q.map f) (β Y x))
    {X Y : C} (φ : W.Q.obj X ⟶ W.Q.obj Y) (x : (Φ.obj (W.Q.obj Y)).unop) :
    β X (pull Φ φ x) = pull Ψ φ (β Y x) := by
  let β' : ∀ A : W.Localization, (Φ.obj A).unop → (Ψ.obj A).unop := fun A x =>
    β ((objEquiv W).symm A) x
  let P : MorphismProperty W.Localization := fun A B ψ =>
    ∀ x : (Φ.obj B).unop, β' A (pull Φ ψ x) = pull Ψ ψ (β' B x)
  have hPc : P.IsStableUnderComposition := ⟨fun {A B E} f g hf hg x => by
    rw [pull_comp, hf, hg, pull_comp]⟩
  have hP : P = ⊤ := by
    refine morphismProperty_eq_top P (fun X Y f x => hβ f x) (fun X Y w hw x => ?_)
    have h := hβ w (pull Φ (wInv w hw) x)
    rw [← pull_comp, show W.Q.map w ≫ wInv w hw = 𝟙 _ from (wIso w hw).hom_inv_id, pull_id] at h
    refine Eq.symm ((congrArg (pull Ψ (wInv w hw)) h).trans ?_)
    rw [← pull_comp, show wInv w hw ≫ W.Q.map w = 𝟙 _ from (wIso w hw).inv_hom_id, pull_id]
    rfl
  have hφ : P φ := by rw [hP]; trivial
  exact hφ x

/-- A criterion for the image `W.Q.obj Z` of an object to represent a contravariant functor `Φ` on
the localized category: an element `t` of `Φ (Q Z)` and functions `θ X : Φ (Q X) → (Q X ⟶ Q Z)`
that are natural for the morphisms of `C`, send `t` to the identity and satisfy
`Φ (θ X x) t = x`. -/
theorem bijective_of_represents (Z : C) (t : (Φ.obj (W.Q.obj Z)).unop)
    (θ : ∀ X : C, (Φ.obj (W.Q.obj X)).unop → (W.Q.obj X ⟶ W.Q.obj Z))
    (hθ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (x : (Φ.obj (W.Q.obj Y)).unop),
      W.Q.map f ≫ θ Y x = θ X (pull Φ (W.Q.map f) x))
    (ht : θ Z t = 𝟙 _) (hev : ∀ (X : C) (x : (Φ.obj (W.Q.obj X)).unop), pull Φ (θ X x) t = x)
    (X : C) : Function.Bijective fun φ : W.Q.obj X ⟶ W.Q.obj Z => pull Φ φ t :=
  Function.bijective_iff_has_inverse.2 ⟨θ X, fun φ =>
    (apply_pull_of_natural (Ψ := (yoneda.obj (W.Q.obj Z)).rightOp) θ
      (fun _ _ f x => (hθ f x).symm) φ t).trans
        ((congrArg (φ ≫ ·) ht).trans (Category.comp_id φ)), hev X⟩

/-- The extension of a functor to the localized category on a morphism of `C`. -/
theorem pull_lift_map (P : C ⥤ (Type w)ᵒᵖ) (hP : W.IsInvertedBy P) {X Y : C} (f : X ⟶ Y)
    (x : (P.obj Y).unop) : pull (lift P hP) (W.Q.map f) x = (P.map f).unop x :=
  congrArg (fun g : P.obj X ⟶ P.obj Y => g.unop x)
    ((Functor.congr_hom (fac P hP) f).trans ((Category.id_comp _).trans (Category.comp_id _)))

section Adjunction

variable {L : D ⥤ C} {S : C ⥤ D} (adj : L ⊣ S) (hε : ∀ X, W (adj.counit.app X))
  (P : D ⥤ (Type w)ᵒᵖ) (hPS : W.IsInvertedBy (S ⋙ P)) (hη : ∀ E, IsIso (P.map (adj.unit.app E)))
  {T : D} (t₀ : (P.obj T).unop)
  (hsurj : ∀ (E : D) (c : (P.obj E).unop), ∃ g : E ⟶ T, (P.map g).unop t₀ = c)
  (hinj : ∀ (E : D) (g g' : E ⟶ T), (P.map g).unop t₀ = (P.map g').unop t₀ →
    W.Q.map (L.map g) = W.Q.map (L.map g'))
  {Z : C} (j : S.obj Z ⟶ T) (hj : W (L.map j))

include adj hε hη hsurj hinj hj

/-- Let `L ⊣ S` be an adjunction whose counit consists of weak equivalences and `P` a contravariant
functor that sends the unit, and the images under `S` of weak equivalences, to bijections. Suppose
that every element of `P` is the restriction of one element `t₀` along a morphism to `T`, and that
localization identifies two morphisms that restrict `t₀` to the same element. If `j : S Z ⟶ T`
becomes a weak equivalence, then `Z` with the restriction of `t₀` represents the extension of
`P ∘ S` to the localized category. -/
theorem bijective_of_adjunction (X : C) :
    Function.Bijective fun φ : W.Q.obj X ⟶ W.Q.obj Z =>
      pull (lift (S ⋙ P) hPS) φ ((P.map j).unop t₀) := by
  have iε : ∀ X, IsIso (W.Q.map (adj.counit.app X)) := fun X => W.Q_inverts _ (hε X)
  have ij : IsIso (W.Q.map (L.map j)) := W.Q_inverts _ hj
  have inj : ∀ {E E' : D} (f : E ⟶ E'), IsIso (P.map f) →
      Function.Injective fun x : (P.obj E').unop => (P.map f).unop x := fun f hf =>
    ((isIso_iff_bijective _).1 (inferInstanceAs (IsIso (P.map f).unop))).1
  choose g hg using hsurj
  let κ : W.Q.obj (L.obj T) ⟶ W.Q.obj Z := inv (W.Q.map (L.map j)) ≫ W.Q.map (adj.counit.app Z)
  let θ : ∀ X : C, (P.obj (S.obj X)).unop → (W.Q.obj X ⟶ W.Q.obj Z) := fun X c =>
    inv (W.Q.map (adj.counit.app X)) ≫ W.Q.map (L.map (g _ c)) ≫ κ
  have hθ : ∀ (X : C) (f : S.obj X ⟶ T),
      θ X ((P.map f).unop t₀) = inv (W.Q.map (adj.counit.app X)) ≫ W.Q.map (L.map f) ≫ κ :=
    fun X f => congrArg (fun a => inv (W.Q.map (adj.counit.app X)) ≫ a ≫ κ)
      (hinj _ _ _ (hg _ _))
  have comp : ∀ {E E' E'' : D} (f : E ⟶ E') (f' : E' ⟶ E'') (x : (P.obj E'').unop),
      (P.map (f ≫ f')).unop x = (P.map f).unop ((P.map f').unop x) := fun f f' x =>
    congrArg (fun a : P.obj _ ⟶ P.obj _ => a.unop x) (P.map_comp f f')
  let Φ := lift (S ⋙ P) hPS
  have hΦ : ∀ {X Y : C} (f : X ⟶ Y) (x : (P.obj (S.obj Y)).unop),
      pull Φ (W.Q.map f) x = (P.map (S.map f)).unop x := pull_lift_map (S ⋙ P) hPS
  refine bijective_of_represents Φ Z ((P.map j).unop t₀) θ (fun X Y f x => ?_) ?_ (fun X x => ?_) X
  · have e : (P.map (S.map f)).unop x = (P.map (S.map f ≫ g _ x)).unop t₀ :=
      (congrArg (P.map (S.map f)).unop (hg _ x).symm).trans (comp _ _ _).symm
    refine Eq.trans ?_ ((congrArg (θ X) ((hΦ f x).trans e)).trans (hθ X _)).symm
    change W.Q.map f ≫ inv (W.Q.map (adj.counit.app Y)) ≫ W.Q.map (L.map (g _ x)) ≫ κ = _
    rw [IsIso.eq_inv_comp, L.map_comp, W.Q.map_comp, Category.assoc, ← W.Q.map_comp_assoc,
      ← adj.counit_naturality f, W.Q.map_comp_assoc, IsIso.hom_inv_id_assoc]
  · exact (hθ Z j).trans (by
      rw [IsIso.inv_comp_eq, IsIso.hom_inv_id_assoc]
      exact (Category.comp_id _).symm)
  · have triangle : ∀ (X : C) (y : (P.obj (S.obj X)).unop),
        (P.map (adj.unit.app (S.obj X))).unop ((P.map (S.map (adj.counit.app X))).unop y) = y :=
      fun X y => (comp _ _ y).symm.trans
        ((congrArg (fun a => (P.map a).unop y) (adj.right_triangle_components X)).trans
          (congrArg (fun a : P.obj _ ⟶ P.obj _ => a.unop y) (P.map_id _)))
    let u : (P.obj (S.obj (L.obj T))).unop := pull Φ κ ((P.map j).unop t₀)
    have square : ∀ {X : C} (f : S.obj X ⟶ T), (P.map (adj.unit.app (S.obj X))).unop
        ((P.map (S.map (L.map f))).unop u) = (P.map f).unop ((P.map (adj.unit.app T)).unop u) :=
      fun f => (comp _ _ u).symm.trans
        ((congrArg (fun a => (P.map a).unop u) (adj.unit_naturality f)).trans (comp _ _ u))
    have pj : IsIso (P.map j) := by
      have h := hη T
      have h' := hη (S.obj Z)
      have h'' : IsIso (P.map (S.map (L.map j))) := hPS _ hj
      have : IsIso (P.map j ≫ P.map (adj.unit.app T)) := by
        rw [← P.map_comp, ← adj.unit_naturality j, P.map_comp]
        infer_instance
      exact IsIso.of_isIso_comp_right _ (P.map (adj.unit.app T))
    have hu : (P.map (adj.unit.app T)).unop u = t₀ := by
      refine inj j pj ((square j).symm.trans (Eq.trans (congrArg _ ?_) (triangle Z _)))
      refine (hΦ (L.map j) u).symm.trans ((pull_comp Φ _ κ _).symm.trans ?_)
      rw [IsIso.hom_inv_id_assoc]
      exact hΦ _ _
    refine inj _ (hPS _ (hε X)) (inj _ (hη _) ?_)
    refine Eq.trans (congrArg _ ?_) (((square (g _ x)).trans
      ((congrArg _ hu).trans (hg _ x))).trans (triangle X x).symm)
    refine (hΦ _ _).symm.trans ((pull_comp Φ _ (θ X x) _).symm.trans ?_)
    refine (congrArg (fun a : W.Q.obj (L.obj (S.obj X)) ⟶ W.Q.obj Z => pull Φ a ((P.map j).unop t₀))
      (IsIso.hom_inv_id_assoc (W.Q.map (adj.counit.app X)) _)).trans ?_
    exact (pull_comp Φ _ κ _).trans (hΦ _ _)

end Adjunction

end Localization.Construction

end CategoryTheory
