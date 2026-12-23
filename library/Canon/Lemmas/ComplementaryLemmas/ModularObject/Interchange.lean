/-
Interchangers of a quasistrict symmetric monoidal 2-category are inverted by the braiding.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Quasistrict.Monad

/-!
# Interchangers and the braiding

In a quasistrict symmetric monoidal 2-category, the braiding `β_{f,g}` of two 1-morphisms is given
by the interchangers. It follows that the inverse of the interchanger of `f` and `g` is the
interchanger of `g` and `f`, put between two braidings. Since the 2-cells compared here have sources
and targets that are equal but not syntactically so, they are compared by heterogeneous equality.

## Main results

* `ComplementaryLemmas.Quasistrict.bNat_heq_left`, `ComplementaryLemmas.Quasistrict.bNat_heq_right`: the two
  formulas for `β_{f,g}`.
* `ComplementaryLemmas.Quasistrict.inv_interchangor_heq`: the inverse of an interchanger.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.Quasistrict

variable {M : Type u} [Bicategory.{w, v} M]

/-- The functoriality 2-cells of the tensor product with swapped factors are those of the tensor
product. -/
theorem swap_mapComp_hom (T : M × M ⥤ᵖ M) {A A' A'' B B' B'' : M} (f : A ⟶ A') (f' : A' ⟶ A'')
    (g : B ⟶ B') (g' : B' ⟶ B'') :
    (((CategoryTheory.Bicategory.Prod.swap M M).toPseudofunctor.comp T).mapComp (f ×ₘ g)
      (f' ×ₘ g')).hom = (T.mapComp (g ×ₘ f) (g' ×ₘ f')).hom := by
  change T.map₂ (𝟙 _) ≫ (T.mapComp (g ×ₘ f) (g' ×ₘ f')).hom = _
  rw [PrelaxFunctor.map₂_id]
  exact Category.id_comp _

/-- The braiding of two composites is the composite of the braidings. -/
theorem bNat_comp {S : TensorAssociator M} (β : Braiding S) {A A' A'' B B' B'' : M} (f : A ⟶ A')
    (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') :
    (β.bNat (f ≫ f') (g ≫ g')).hom ≫ β.bApp A B ◁ (S.tensor.mapComp (g ×ₘ f) (g' ×ₘ f')).hom =
      (S.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom ▷ β.bApp A'' B'' ≫ (α_ _ _ _).hom ≫
        S.tensorHom f g ◁ (β.bNat f' g').hom ≫ (α_ _ _ _).inv ≫
          (β.bNat f g).hom ▷ S.tensorHom g' f' ≫ (α_ _ _ _).hom := by
  have h := β.hom.naturality_comp (f ×ₘ g) (f' ×ₘ g')
  rw [swap_mapComp_hom] at h
  exact h

/-- Braidings of equal 1-morphisms are equal. -/
theorem bNat_congr {S : TensorAssociator M} (β : Braiding S) {A A' B B' : M} {f f' : A ⟶ A'}
    {g g' : B ⟶ B'} (hf : f = f') (hg : g = g') :
    (β.bNat f g).hom ≍ (β.bNat f' g').hom := by
  subst hf hg
  rfl

/-- Whiskering on the left respects heterogeneous equality. -/
theorem whiskerLeft_heq {a b c : M} (f : a ⟶ b) {g g' h h' : b ⟶ c} {η : g ⟶ h} {η' : g' ⟶ h'}
    (hg : g = g') (hh : h = h') (hη : η ≍ η') : f ◁ η ≍ f ◁ η' := by
  subst hg hh
  cases hη
  rfl

/-- Whiskering on the right respects heterogeneous equality. -/
theorem whiskerRight_heq {a b c : M} {g g' h h' : a ⟶ b} {η : g ⟶ h} {η' : g' ⟶ h'}
    (hg : g = g') (hh : h = h') (hη : η ≍ η') (f : b ⟶ c) : η ▷ f ≍ η' ▷ f := by
  subst hg hh
  cases hη
  rfl

/-- Inverses respect heterogeneous equality. -/
theorem inv_heq {C : Type*} [Category* C] {a b a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'} [IsIso f]
    [IsIso f'] (ha : a = a') (hb : b = b') (h : f ≍ f') : inv f ≍ inv f' := by
  subst ha hb
  cases h
  rfl

variable [Bicategory.Strict M] {S : TensorAssociator M}

/-- Interchangers are invertible. -/
instance isIso_interchangor {A A' B B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    IsIso (interchangor S f g) := by
  unfold interchangor
  infer_instance

/-- The interchanger is the inverse of a functoriality 2-cell of the tensor product. -/
theorem interchangor_heq (hc : S.tensor.IsCubical) {A A' B B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    interchangor S f g ≍ (S.tensor.mapComp (𝟙 A ×ₘ g) (f ×ₘ 𝟙 B')).inv := by
  obtain ⟨e, he⟩ := hc.2.1 f (𝟙 B) g
  rw [interchangor, he, eqToIso.hom, eqToHom_trans]
  exact comp_eqToHom_heq _ _

/-- The target of the interchanger of `f` and `g` is the tensor product of the composites. -/
theorem tensorHom_comp_tensorHom (hc : S.tensor.IsCubical) {A A' B B' : M} (f : A ⟶ A')
    (g : B ⟶ B') : S.tensorHom f (𝟙 B) ≫ S.tensorHom (𝟙 A') g =
      S.tensor.map ((𝟙 A ×ₘ g) ≫ (f ×ₘ 𝟙 B')) := by
  obtain ⟨e, -⟩ := hc.2.1 f (𝟙 B) g
  refine e.symm.trans (congrArg S.tensor.map (Prod.hom_ext ?_ ?_))
  · exact (Strict.comp_id f).trans (Strict.id_comp f).symm
  · exact (Strict.id_comp g).trans (Strict.comp_id g).symm

/-- The inverse of an interchanger is a functoriality 2-cell of the tensor product. -/
theorem inv_interchangor_heq_mapComp (hc : S.tensor.IsCubical) {A A' B B' : M} (f : A ⟶ A')
    (g : B ⟶ B') :
    inv (interchangor S f g) ≍ (S.tensor.mapComp (𝟙 A ×ₘ g) (f ×ₘ 𝟙 B')).hom := by
  refine (inv_heq rfl (tensorHom_comp_tensorHom hc f g) (interchangor_heq hc f g)).trans ?_
  rw [IsIso.Iso.inv_inv]

/-- Whiskering with a composite is whiskering twice. -/
theorem whiskerRight_comp_heq {a b c d : M} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    η ▷ (g ≫ h) ≍ η ▷ g ▷ h := by
  rw [Bicategory.whiskerRight_comp, Strict.associator_eqToIso, Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- Whiskering with an identity changes nothing. -/
theorem whiskerRight_id_heq {a b : M} {f f' : a ⟶ b} (η : f ⟶ f') : η ▷ 𝟙 b ≍ η := by
  rw [Bicategory.whiskerRight_id, Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

variable
  {π : Pentagonator S} {hπ : π.Associahedron} {U : TensorUnit S} {ν : TwoUnitors U}
  {Sm : SymmetricMonoidalBicategory S π hπ U ν}

/-- The braiding of two 1-morphisms is an interchanger after the braiding of their sources. -/
theorem bNat_heq_left (h : IsQuasistrict Sm) {A A' B B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    (Sm.braiding.bNat f g).hom ≍ Sm.braiding.bApp A B ◁ interchangor S g f := by
  have hc := h.isGrayMonoid.isCubical
  obtain ⟨e, he⟩ := hc.2.1 f (𝟙 B) g
  obtain ⟨e₁, he₁⟩ := h.bNat_id_left A' g
  obtain ⟨e₂, he₂⟩ := h.bNat_id_right f B
  have key := bNat_comp Sm.braiding f (𝟙 A') (𝟙 B) g
  rw [he, he₁, he₂, Strict.associator_eqToIso, Strict.associator_eqToIso,
    Strict.associator_eqToIso] at key
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight, whiskerLeft_eqToHom,
    eqToHom_trans] at key
  rw [← whiskerLeftIso_hom, ← Iso.eq_comp_inv, whiskerLeftIso_inv] at key
  refine (bNat_congr _ (Strict.comp_id f).symm (Strict.id_comp g).symm).trans ?_
  rw [key]
  refine (eqToHom_comp_heq _ _).trans ?_
  exact (whiskerLeft_heq _ rfl (tensorHom_comp_tensorHom hc g f) (interchangor_heq hc g f)).symm

/-- The braiding of two 1-morphisms is the inverse of an interchanger before the braiding of their
targets. -/
theorem bNat_heq_right (h : IsQuasistrict Sm) {A A' B B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    (Sm.braiding.bNat f g).hom ≍ inv (interchangor S f g) ▷ Sm.braiding.bApp A' B' := by
  have hc := h.isGrayMonoid.isCubical
  obtain ⟨e, he⟩ := hc.2.1 g (𝟙 A) f
  obtain ⟨e₁, he₁⟩ := h.bNat_id_left A g
  obtain ⟨e₂, he₂⟩ := h.bNat_id_right f B'
  have key := bNat_comp Sm.braiding (𝟙 A) f g (𝟙 B')
  rw [he, he₁, he₂, Strict.associator_eqToIso, Strict.associator_eqToIso,
    Strict.associator_eqToIso] at key
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight, whiskerLeft_eqToHom,
    eqToHom_trans] at key
  rw [comp_eqToHom_iff] at key
  refine (bNat_congr _ (Strict.id_comp f).symm (Strict.comp_id g).symm).trans ?_
  rw [key]
  simp only [Category.assoc, eqToHom_trans]
  refine (comp_eqToHom_heq _ _).trans ?_
  exact (whiskerRight_heq (tensorHom_comp_tensorHom hc f g) rfl
    (inv_interchangor_heq_mapComp hc f g) _).symm

/-- Braiding twice changes nothing. -/
theorem bApp_comp_bApp (h : IsQuasistrict Sm) (A B : M) :
    Sm.braiding.bApp A B ≫ Sm.braiding.bApp B A = 𝟙 _ := by
  obtain ⟨e, -⟩ := h.fullTwist_eq A B
  exact e

/-- The braiding is strictly natural in its first factor. -/
theorem tensorHom_id_bApp (h : IsQuasistrict Sm) {A A' : M} (f : A ⟶ A') (B : M) :
    S.tensorHom f (𝟙 B) ≫ Sm.braiding.bApp A' B =
      Sm.braiding.bApp A B ≫ S.tensorHom (𝟙 B) f := by
  obtain ⟨e, -⟩ := h.bNat_id_right f B
  exact e

/-- The braiding is strictly natural in its second factor. -/
theorem tensorHom_bApp_id (h : IsQuasistrict Sm) (A : M) {B B' : M} (g : B ⟶ B') :
    S.tensorHom (𝟙 A) g ≫ Sm.braiding.bApp A B' =
      Sm.braiding.bApp A B ≫ S.tensorHom g (𝟙 A) := by
  obtain ⟨e, -⟩ := h.bNat_id_left A g
  exact e

/-- The inverse of the interchanger of `f` and `g` is the interchanger of `g` and `f` between two
braidings. -/
theorem inv_interchangor_heq (h : IsQuasistrict Sm) {A A' B B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    inv (interchangor S f g) ≍
      (Sm.braiding.bApp A B ◁ interchangor S g f) ▷ Sm.braiding.bApp B' A' := by
  refine ((whiskerRight_heq ?_ ?_ ((bNat_heq_left h f g).symm.trans (bNat_heq_right h f g))
    (Sm.braiding.bApp B' A')).trans ?_).symm
  · rw [← Strict.assoc, ← tensorHom_id_bApp h, Strict.assoc, ← tensorHom_bApp_id h, Strict.assoc]
  · rw [← Strict.assoc, ← tensorHom_bApp_id h, Strict.assoc, ← tensorHom_id_bApp h, Strict.assoc]
  refine (whiskerRight_comp_heq _ _ _).symm.trans ?_
  rw [bApp_comp_bApp h]
  exact whiskerRight_id_heq _

end ComplementaryLemmas.Quasistrict
