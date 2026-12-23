/-
The sections of a pseudofunctor of two variables at a degenerate witness.
-/
import Canon.Lemmas.BraidedDualizability.Duals.PairedPseudofunctor
import Canon.Lemmas.BraidedDualizability.ThreeCells.EndFunctor
import Canon.Lemmas.BraidedDualizability.ThreeCells.ProductBraiding

/-!
# Sections of pseudofunctors of two variables

A pseudofunctor of two variables given by a span is an equivalence on the endomorphisms in one
variable at the identity in the other, as soon as there are endomorphisms in the apex whose
images are, in this variable and in the target, all of them and in the other variable identities.
-/

noncomputable section

namespace BraidedDualizability.ThreeCells

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ v u

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]

/-- Composition with an equivalence on the right is an equivalence. -/
theorem isEquivalence_postcomp (a : D) {b c : D} (e : b ≌ c) :
    (postcomp a e.hom).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (postcomp a e.hom) (postcomp a e.inv)
    (NatIso.ofComponents (fun f => (ρ_ f).symm ≪≫ whiskerLeftIso f e.unit ≪≫ (α_ _ _ _).symm)
      fun {f g} η => by
        change η ≫ (ρ_ g).inv ≫ g ◁ e.unit.hom ≫ (α_ g e.hom e.inv).inv =
          ((ρ_ f).inv ≫ f ◁ e.unit.hom ≫ (α_ f e.hom e.inv).inv) ≫ η ▷ e.hom ▷ e.inv
        calc _ = 𝟙 _ ⊗≫ (η ▷ 𝟙 b ≫ g ◁ e.unit.hom) ⊗≫ 𝟙 _ := by bicategory
          _ = _ := by rw [← whisker_exchange]; bicategory)
    (NatIso.ofComponents (fun f => α_ _ _ _ ≪≫ whiskerLeftIso f e.counit ≪≫ ρ_ f)
      fun {f g} η => by
        change η ▷ e.inv ▷ e.hom ≫ (α_ g e.inv e.hom).hom ≫ g ◁ e.counit.hom ≫ (ρ_ g).hom =
          ((α_ f e.inv e.hom).hom ≫ f ◁ e.counit.hom ≫ (ρ_ f).hom) ≫ η
        calc _ = 𝟙 _ ⊗≫ (η ▷ (e.inv ≫ e.hom) ≫ g ◁ e.counit.hom) ⊗≫ 𝟙 _ := by bicategory
          _ = _ := by rw [← whisker_exchange]; bicategory)).isEquivalence_functor

/-- Composition with an equivalence on the left is an equivalence. -/
theorem isEquivalence_precomp (c : D) {a b : D} (e : a ≌ b) :
    (precomp c e.hom).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (precomp c e.hom) (precomp c e.inv)
    (NatIso.ofComponents (fun f => (λ_ f).symm ≪≫ whiskerRightIso e.counit.symm f ≪≫ α_ _ _ _)
      fun {f g} η => by
        change η ≫ (λ_ g).inv ≫ e.counit.inv ▷ g ≫ (α_ e.inv e.hom g).hom =
          ((λ_ f).inv ≫ e.counit.inv ▷ f ≫ (α_ e.inv e.hom f).hom) ≫ e.inv ◁ e.hom ◁ η
        calc _ = 𝟙 _ ⊗≫ (𝟙 b ◁ η ≫ e.counit.inv ▷ g) ⊗≫ 𝟙 _ := by bicategory
          _ = _ := by rw [whisker_exchange]; bicategory)
    (NatIso.ofComponents (fun f => (α_ _ _ _).symm ≪≫ whiskerRightIso e.unit.symm f ≪≫ λ_ f)
      fun {f g} η => by
        change e.hom ◁ e.inv ◁ η ≫ (α_ e.hom e.inv g).inv ≫ e.unit.inv ▷ g ≫ (λ_ g).hom =
          ((α_ e.hom e.inv f).inv ≫ e.unit.inv ▷ f ≫ (λ_ f).hom) ≫ η
        calc _ = 𝟙 _ ⊗≫ ((e.hom ≫ e.inv) ◁ η ≫ e.unit.inv ▷ g) ⊗≫ 𝟙 _ := by bicategory
          _ = _ := by rw [whisker_exchange]; bicategory)).isEquivalence_functor

variable (P : A ⥤ᵖ B) (Q : A ⥤ᵖ C) (R : A ⥤ᵖ D)
  [∀ a a', ((P.pairing Q).mapFunctor a a').IsEquivalence]
  (g : B × C → A) (e : ∀ p, Bicategory.Equivalence ((P.pairing Q).obj (g p)) p)

omit [∀ a a', ((P.pairing Q).mapFunctor a a').IsEquivalence] in
/-- The image of a commutative square of whiskered 2-morphisms. -/
theorem map₂_square {w x y z : A} {p q : w ⟶ x} {r : x ⟶ z} {l : w ⟶ y} {u v : y ⟶ z}
    (X : p ⟶ q) (η : u ⟶ v) (nu : p ≫ r ≅ l ≫ u) (nv : q ≫ r ≅ l ≫ v)
    (h : X ▷ r ≫ nv.hom = nu.hom ≫ l ◁ η) :
    R.map₂ X ▷ R.map r ≫ (R.mapComp q r).inv ≫ R.map₂ nv.hom ≫ (R.mapComp l v).hom =
      ((R.mapComp p r).inv ≫ R.map₂ nu.hom ≫ (R.mapComp l u).hom) ≫ R.map l ◁ R.map₂ η := by
  have h' := congrArg R.map₂ h
  simp only [PrelaxFunctor.map₂_comp, R.map₂_whisker_right, R.map₂_whisker_left,
    Category.assoc] at h'
  rw [← cancel_epi (R.mapComp p r).hom, ← cancel_mono (R.mapComp l v).inv]
  simpa using h'

/-- The pseudofunctor of two variables on the images of endomorphisms of the apex. -/
theorem isEquivalence_pairPseudofunctor_comp {t : A} {Z : Type u} [Category.{v} Z]
    (L : Z ⥤ (t ⟶ t)) (hR : (L ⋙ endFunctor R t).IsEquivalence) :
    (L ⋙ endFunctor (P.pairing Q) t ⋙
      endFunctor (pairPseudofunctor P Q R g e) ((P.pairing Q).obj t)).IsEquivalence := by
  obtain ⟨E, hE⟩ := exists_equivalence_pairPseudofunctorApp P Q R g e t
  let X := (pairPseudofunctor P Q R g e).obj ((P.pairing Q).obj t)
  let Ψ := L ⋙ endFunctor (P.pairing Q) t ⋙
      endFunctor (pairPseudofunctor P Q R g e) ((P.pairing Q).obj t)
  let W := Pseudofunctor.Whitehead.unitTrans (P.pairing Q) g e
  have i : (endFunctor (P.pairing Q) t ⋙
      endFunctor (pairPseudofunctor P Q R g e) ((P.pairing Q).obj t)) ⋙
        postcomp X (pairPseudofunctorApp P Q R g e t) ≅
      endFunctor R t ⋙ precomp (R.obj t) (pairPseudofunctorApp P Q R g e t) :=
    NatIso.ofComponents (fun u => pairPseudofunctorSquare P Q R g e u) fun {u v} η => by
      change R.map₂ (((P.pairing Q).comp
          (Pseudofunctor.Whitehead.inverse (P.pairing Q) g e)).map₂ η) ▷ R.map (W.app t) ≫
        (R.mapComp _ _).inv ≫ R.map₂ (W.naturality v).hom ≫ (R.mapComp _ _).hom =
          ((R.mapComp _ _).inv ≫ R.map₂ (W.naturality u).hom ≫ (R.mapComp _ _).hom) ≫
            R.map (W.app t) ◁ R.map₂ η
      exact map₂_square R _ _ _ _ (W.naturality_naturality η)
  have h1 : (postcomp X E.hom).IsEquivalence := isEquivalence_postcomp X E
  have h2 : (precomp (R.obj t) E.hom).IsEquivalence := isEquivalence_precomp _ E
  rw [hE] at h1 h2
  have j : Ψ ⋙ postcomp X (pairPseudofunctorApp P Q R g e t) ≅
      (L ⋙ endFunctor R t) ⋙ precomp (R.obj t) (pairPseudofunctorApp P Q R g e t) :=
    Functor.associator L _ _ ≪≫ Functor.isoWhiskerLeft L i ≪≫ (Functor.associator _ _ _).symm
  have h3 := Functor.isEquivalence_of_iso j.symm
  exact Functor.isEquivalence_of_comp_right Ψ (postcomp X (pairPseudofunctorApp P Q R g e t))

attribute [local instance] endFunctorMonoidal PrTensor.sectLMonoidal PrTensor.sectRMonoidal

/-- The left section of the pseudofunctor of two variables is an equivalence. -/
theorem isEquivalence_sectL_pairPseudofunctor {t : A} {Z : Type u} [Category.{v} Z]
    (L : Z ⥤ (t ⟶ t)) (hP : (L ⋙ endFunctor P t).IsEquivalence)
    (hR : (L ⋙ endFunctor R t).IsEquivalence)
    (hQ : Nonempty (L ⋙ endFunctor Q t ≅ (Functor.const Z).obj (𝟙 (Q.obj t)))) :
    (CategoryTheory.Prod.sectL (P.obj t ⟶ P.obj t) (𝟙 (Q.obj t)) ⋙
      endFunctor (pairPseudofunctor P Q R g e) ((P.pairing Q).obj t)).IsEquivalence := by
  obtain ⟨q⟩ := hQ
  have j : L ⋙ endFunctor (P.pairing Q) t ≅
      (L ⋙ endFunctor P t) ⋙ CategoryTheory.Prod.sectL (P.obj t ⟶ P.obj t) (𝟙 (Q.obj t)) :=
    NatIso.ofComponents (fun z => Iso.prod (Iso.refl _) (q.app z)) fun {z z'} f => by
      refine Prod.ext ?_ ?_
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · exact q.hom.naturality f
  have h := isEquivalence_pairPseudofunctor_comp P Q R g e L hR
  have := Functor.isEquivalence_of_iso ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight j (endFunctor (pairPseudofunctor P Q R g e) _) ≪≫
      Functor.associator _ _ _)
  have hc : ((L ⋙ endFunctor P t) ⋙ CategoryTheory.Prod.sectL (P.obj t ⟶ P.obj t) (𝟙 (Q.obj t)) ⋙
      endFunctor (pairPseudofunctor P Q R g e) ((P.pairing Q).obj t)).IsEquivalence := this
  exact Functor.isEquivalence_of_comp_left (L ⋙ endFunctor P t) _

/-- The right section of the pseudofunctor of two variables is an equivalence. -/
theorem isEquivalence_sectR_pairPseudofunctor {t : A} {Z : Type u} [Category.{v} Z]
    (L : Z ⥤ (t ⟶ t)) (hQ : (L ⋙ endFunctor Q t).IsEquivalence)
    (hR : (L ⋙ endFunctor R t).IsEquivalence)
    (hP : Nonempty (L ⋙ endFunctor P t ≅ (Functor.const Z).obj (𝟙 (P.obj t)))) :
    (CategoryTheory.Prod.sectR (𝟙 (P.obj t)) (Q.obj t ⟶ Q.obj t) ⋙
      endFunctor (pairPseudofunctor P Q R g e) ((P.pairing Q).obj t)).IsEquivalence := by
  obtain ⟨q⟩ := hP
  have j : L ⋙ endFunctor (P.pairing Q) t ≅
      (L ⋙ endFunctor Q t) ⋙ CategoryTheory.Prod.sectR (𝟙 (P.obj t)) (Q.obj t ⟶ Q.obj t) :=
    NatIso.ofComponents (fun z => Iso.prod (q.app z) (Iso.refl _)) fun {z z'} f => by
      refine Prod.ext ?_ ?_
      · exact q.hom.naturality f
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
  have h := isEquivalence_pairPseudofunctor_comp P Q R g e L hR
  have := Functor.isEquivalence_of_iso ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight j (endFunctor (pairPseudofunctor P Q R g e) _) ≪≫
      Functor.associator _ _ _)
  have hc : ((L ⋙ endFunctor Q t) ⋙ CategoryTheory.Prod.sectR (𝟙 (P.obj t)) (Q.obj t ⟶ Q.obj t) ⋙
      endFunctor (pairPseudofunctor P Q R g e) ((P.pairing Q).obj t)).IsEquivalence := this
  exact Functor.isEquivalence_of_comp_left (L ⋙ endFunctor Q t) _

open MonoidalCategory in
/-- When both sections are equivalences, the endomorphisms of the first image are braided. -/
theorem nonempty_braidedCategory_pairPseudofunctor (t : A)
    (hL : (CategoryTheory.Prod.sectL (P.obj t ⟶ P.obj t) (𝟙 (Q.obj t)) ⋙
      endFunctor (pairPseudofunctor P Q R g e) ((P.pairing Q).obj t)).IsEquivalence)
    (hR : (CategoryTheory.Prod.sectR (𝟙 (P.obj t)) (Q.obj t ⟶ Q.obj t) ⋙
      endFunctor (pairPseudofunctor P Q R g e) ((P.pairing Q).obj t)).IsEquivalence) :
    Nonempty (BraidedCategory (P.obj t ⟶ P.obj t)) := by
  let F : (P.obj t ⟶ P.obj t) × (Q.obj t ⟶ Q.obj t) ⥤
      ((pairPseudofunctor P Q R g e).obj ((P.pairing Q).obj t) ⟶
        (pairPseudofunctor P Q R g e).obj ((P.pairing Q).obj t)) :=
    endFunctor (pairPseudofunctor P Q R g e) ((P.pairing Q).obj t)
  let : F.Monoidal := endFunctorMonoidal (pairPseudofunctor P Q R g e) ((P.pairing Q).obj t)
  have : (CategoryTheory.Prod.sectL (P.obj t ⟶ P.obj t) (𝟙_ (Q.obj t ⟶ Q.obj t)) ⋙
      F).IsEquivalence := hL
  have : (CategoryTheory.Prod.sectR (𝟙_ (P.obj t ⟶ P.obj t)) (Q.obj t ⟶ Q.obj t) ⋙
      F).IsEquivalence := hR
  obtain ⟨_⟩ := nonempty_braidedCategory_of_product F
  exact ⟨BraidedCategory.ofFullyFaithful
    (CategoryTheory.Prod.sectL (P.obj t ⟶ P.obj t) (𝟙_ (Q.obj t ⟶ Q.obj t)) ⋙ F)⟩

end BraidedDualizability.ThreeCells
