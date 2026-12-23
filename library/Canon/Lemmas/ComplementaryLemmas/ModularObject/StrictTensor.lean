/-
The tensor product of a quasistrict symmetric monoidal 2-category is strict beside an object.
-/
import Canon.Lemmas.ComplementaryLemmas.ModularObject.Interchange

/-!
# Tensoring with an object in a quasistrict symmetric monoidal 2-category

In a quasistrict symmetric monoidal 2-category tensoring with a fixed object is a strict 2-functor,
strictly associative and unital. Objects that are equal need not be so by definition, so morphisms
are compared by heterogeneous equality.

* `ComplementaryLemmas.Quasistrict.tensorLeft₂`: a 2-morphism tensored with an object on the left.
* `ComplementaryLemmas.Quasistrict.tensorHom_assoc`, `tensorHom_id_comp`, `tensorHom_unit`: the laws on
  1-morphisms.
* `ComplementaryLemmas.Quasistrict.tensorLeft₂_comp`, `tensorLeft₂_whiskerLeft`,
  `tensorLeft₂_whiskerRight`, `tensorLeft₂_unit`: the laws on 2-morphisms.
* `ComplementaryLemmas.Quasistrict.interchangor_heq_whisker`: an interchanger is the inverse of that of the
  other order, between two braidings.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.Quasistrict

variable {M : Type u} [Bicategory.{w, v} M]

/-- Composition respects heterogeneous equality. -/
theorem comp_heq {a b c a' b' c' : M} {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (ha : a = a') (hb : b = b') (hc : c = c') (hf : f ≍ f') (hg : g ≍ g') : f ≫ g ≍ f' ≫ g' := by
  subst ha hb hc hf hg
  rfl

/-- The tensor product of 1-morphisms respects heterogeneous equality. -/
theorem tensorHom_heq (S : TensorAssociator M) {A A' B B' C C' D D' : M} {f : A ⟶ A'} {g : B ⟶ B'}
    {f' : C ⟶ C'} {g' : D ⟶ D'} (hA : A = C) (hA' : A' = C') (hB : B = D) (hB' : B' = D')
    (hf : f ≍ f') (hg : g ≍ g') : S.tensorHom f g ≍ S.tensorHom f' g' := by
  subst hA hA' hB hB' hf hg
  rfl

/-- Whiskering on the left respects heterogeneous equality in both factors. -/
theorem whiskerLeft_heq_heq {a b c a' b' c' : M} {f : a ⟶ b} {f' : a' ⟶ b'} {g h : b ⟶ c}
    {g' h' : b' ⟶ c'} {η : g ⟶ h} {η' : g' ⟶ h'} (ha : a = a') (hb : b = b') (hc : c = c')
    (hf : f ≍ f') (hg : g ≍ g') (hh : h ≍ h') (hη : η ≍ η') : f ◁ η ≍ f' ◁ η' := by
  subst ha hb hc hf hg hh hη
  rfl

/-- Whiskering on the right respects heterogeneous equality in both factors. -/
theorem whiskerRight_heq_heq {a b c a' b' c' : M} {f : b ⟶ c} {f' : b' ⟶ c'} {g h : a ⟶ b}
    {g' h' : a' ⟶ b'} {η : g ⟶ h} {η' : g' ⟶ h'} (ha : a = a') (hb : b = b') (hc : c = c')
    (hf : f ≍ f') (hg : g ≍ g') (hh : h ≍ h') (hη : η ≍ η') : η ▷ f ≍ η' ▷ f' := by
  subst ha hb hc hf hg hh hη
  rfl

/-- Two 2-morphisms are inverse when they agree with two that are inverse. -/
theorem comp_eq_id_of_heq {a b a' b' : M} {f g : a ⟶ b} {f' g' : a' ⟶ b'} {η : f ⟶ g} {θ : g ⟶ f}
    {η' : f' ⟶ g'} {θ' : g' ⟶ f'} (ha : a = a') (hb : b = b') (hf : f ≍ f') (hg : g ≍ g')
    (hη : η ≍ η') (hθ : θ ≍ θ') (h : η' ≫ θ' = 𝟙 f') : η ≫ θ = 𝟙 f := by
  subst ha hb hf hg hη hθ
  exact h

/-- A 2-morphism tensored with an object on the left. -/
abbrev tensorLeft₂ (S : TensorAssociator M) (A : M) {B B' : M} {f g : B ⟶ B'} (η : f ⟶ g) :
    S.tensorHom (𝟙 A) f ⟶ S.tensorHom (𝟙 A) g :=
  S.tensor.map₂ (f := 𝟙 A ×ₘ f) (g := 𝟙 A ×ₘ g) (𝟙 (𝟙 A) ×ₘ η)

/-- Tensoring with an object respects heterogeneous equality. -/
theorem tensorLeft₂_heq (S : TensorAssociator M) {A A' B B' C C' : M} {f g : B ⟶ B'}
    {f' g' : C ⟶ C'} {η : f ⟶ g} {η' : f' ⟶ g'} (hA : A = A') (hB : B = C) (hB' : B' = C')
    (hf : f ≍ f') (hg : g ≍ g') (h : η ≍ η') : tensorLeft₂ S A η ≍ tensorLeft₂ S A' η' := by
  subst hA hB hB' hf hg h
  rfl

/-- Tensoring with an object respects vertical composition. -/
theorem tensorLeft₂_comp (S : TensorAssociator M) (A : M) {B B' : M} {f g h : B ⟶ B'} (η : f ⟶ g)
    (θ : g ⟶ h) : tensorLeft₂ S A η ≫ tensorLeft₂ S A θ = tensorLeft₂ S A (η ≫ θ) := by
  refine (PrelaxFunctor.map₂_comp _ _ _).symm.trans (congrArg S.tensor.map₂ ?_)
  exact Prod.ext (Category.id_comp _) rfl

/-- Tensoring an identity with an object gives an identity. -/
theorem tensorLeft₂_id (S : TensorAssociator M) (A : M) {B B' : M} (f : B ⟶ B') :
    tensorLeft₂ S A (𝟙 f) = 𝟙 _ := PrelaxFunctor.map₂_id _ _

variable {S : TensorAssociator M}

/-- The tensor product of two identities is an identity. -/
theorem tensorHom_id_id (hc : S.tensor.IsCubical) (A B : M) :
    S.tensorHom (𝟙 A) (𝟙 B) = 𝟙 (S.tensorObj A B) := (hc.1 (A, B)).fst

variable [Bicategory.Strict M]

/-- A 1-morphism followed by an identity is that 1-morphism. -/
theorem comp_id_heq {a b c : M} (f : a ⟶ b) {g : b ⟶ c} (h : b = c) (hg : g ≍ 𝟙 b) : f ≫ g ≍ f := by
  subst h hg
  exact heq_of_eq (Strict.comp_id f)

/-- An identity followed by a 1-morphism is that 1-morphism. -/
theorem id_comp_heq {a b c : M} {g : a ⟶ b} (h : a = b) (hg : g ≍ 𝟙 a) (f : b ⟶ c) : g ≫ f ≍ f := by
  subst h hg
  exact heq_of_eq (Strict.id_comp f)

/-- Tensoring with an object is strictly functorial. -/
theorem tensorHom_id_comp (hc : S.tensor.IsCubical) (A : M) {B B' B'' : M} (f : B ⟶ B')
    (g : B' ⟶ B'') : S.tensorHom (𝟙 A) (f ≫ g) = S.tensorHom (𝟙 A) f ≫ S.tensorHom (𝟙 A) g := by
  obtain ⟨e, -⟩ := hc.2.1 (𝟙 A) f g
  exact (congrArg S.tensor.map (Prod.hom_ext (Strict.id_comp _).symm rfl :
    (𝟙 A ×ₘ f ≫ g) = (𝟙 A ×ₘ f) ≫ (𝟙 A ×ₘ g))).trans e

/-- Tensoring 1-morphisms is strictly associative. -/
theorem tensorHom_assoc {π : Pentagonator S} {U : TensorUnit S} {ν : TwoUnitors U}
    (h : IsGrayMonoid S π ν) {A A' B B' C C' : M} (f : A ⟶ A') (g : B ⟶ B') (k : C ⟶ C') :
    S.tensorHom (S.tensorHom f g) k ≍ S.tensorHom f (S.tensorHom g k) := by
  obtain ⟨e, -⟩ := h.assocNat f g k
  rw [h.assocApp, h.assocApp] at e
  exact ((comp_eqToHom_heq _ _).symm.trans (heq_of_eq e)).trans (eqToHom_comp_heq _ _)

/-- Whiskering on the left goes through the tensor product with an object. -/
theorem tensorLeft₂_whiskerLeft (hc : S.tensor.IsCubical) (A : M) {B B' B'' : M} (f : B ⟶ B')
    {g h : B' ⟶ B''} (η : g ⟶ h) :
    tensorLeft₂ S A (f ◁ η) ≍ S.tensorHom (𝟙 A) f ◁ tensorLeft₂ S A η := by
  obtain ⟨e₁, he₁⟩ := hc.2.1 (𝟙 A) f g
  obtain ⟨e₂, he₂⟩ := hc.2.1 (𝟙 A) f h
  have key := S.tensor.map₂_whisker_left (𝟙 A ×ₘ f) (g := 𝟙 A ×ₘ g) (h := 𝟙 A ×ₘ h)
    (𝟙 (𝟙 A) ×ₘ η)
  rw [he₁, he₂] at key
  have e : ∀ k : A ⟶ A, k = 𝟙 A → tensorLeft₂ S A (f ◁ η) ≍
      S.tensor.map₂ (f := k ×ₘ f ≫ g) (g := k ×ₘ f ≫ h) (𝟙 k ×ₘ f ◁ η) := by
    rintro _ rfl
    rfl
  refine ((e (𝟙 A ≫ 𝟙 A) (Strict.id_comp _)).trans (heq_of_eq ?_)).trans
    ((heq_of_eq key).trans ((eqToHom_comp_heq _ e₁).trans (comp_eqToHom_heq _ e₂.symm)))
  exact congrArg S.tensor.map₂ (Prod.ext (Bicategory.whiskerLeft_id _ _).symm rfl)

/-- Whiskering on the right goes through the tensor product with an object. -/
theorem tensorLeft₂_whiskerRight (hc : S.tensor.IsCubical) (A : M) {B B' B'' : M} {f g : B ⟶ B'}
    (η : f ⟶ g) (h : B' ⟶ B'') :
    tensorLeft₂ S A (η ▷ h) ≍ tensorLeft₂ S A η ▷ S.tensorHom (𝟙 A) h := by
  obtain ⟨e₁, he₁⟩ := hc.2.1 (𝟙 A) f h
  obtain ⟨e₂, he₂⟩ := hc.2.1 (𝟙 A) g h
  have key := S.tensor.map₂_whisker_right (f := 𝟙 A ×ₘ f) (g := 𝟙 A ×ₘ g) (𝟙 (𝟙 A) ×ₘ η)
    (𝟙 A ×ₘ h)
  rw [he₁, he₂] at key
  have e : ∀ k : A ⟶ A, k = 𝟙 A → tensorLeft₂ S A (η ▷ h) ≍
      S.tensor.map₂ (f := k ×ₘ f ≫ h) (g := k ×ₘ g ≫ h) (𝟙 k ×ₘ η ▷ h) := by
    rintro _ rfl
    rfl
  refine ((e (𝟙 A ≫ 𝟙 A) (Strict.id_comp _)).trans (heq_of_eq ?_)).trans
    ((heq_of_eq key).trans ((eqToHom_comp_heq _ e₁).trans (comp_eqToHom_heq _ e₂.symm)))
  exact congrArg S.tensor.map₂ (Prod.ext (Bicategory.id_whiskerRight _ _).symm rfl)

/-- Whiskering with an identity on the right, up to an equality of objects. -/
theorem whiskerRight_eqToHom_heq {B B' C : M} {f g : B ⟶ B'} (η : f ⟶ g) (h : B' = C) :
    η ▷ eqToHom h ≍ η := by
  subst h
  exact whiskerRight_id_heq η

/-- Whiskering with an identity on the left, up to an equality of objects. -/
theorem eqToHom_whiskerLeft_heq {B B' C : M} {f g : B ⟶ B'} (η : f ⟶ g) (h : C = B) :
    eqToHom h ◁ η ≍ η := by
  subst h
  rw [eqToHom_refl, Bicategory.id_whiskerLeft, Strict.leftUnitor_eqToIso,
    Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- Tensoring with the unit object changes nothing. -/
theorem tensorLeft₂_unit {π : Pentagonator S} {U : TensorUnit S} {ν : TwoUnitors U}
    (h : IsGrayMonoid S π ν) {B B' : M} {f g : B ⟶ B'} (η : f ⟶ g) :
    tensorLeft₂ S U.unit η ≍ η := by
  obtain ⟨e₁, he₁⟩ := h.lNat f
  obtain ⟨e₂, he₂⟩ := h.lNat g
  have key : tensorLeft₂ S U.unit η ▷ U.lApp B' ≫ (U.lNat g).hom =
      (U.lNat f).hom ≫ U.lApp B ◁ η := U.leftUnitor.hom.naturality_naturality η
  rw [he₁, he₂, eqToIso.hom, eqToIso.hom] at key
  have h₁ := (comp_eqToHom_heq (tensorLeft₂ S U.unit η ▷ U.lApp B') e₂).symm.trans
    ((heq_of_eq key).trans (eqToHom_comp_heq _ e₁))
  rw [h.lApp, h.lApp] at h₁
  exact (whiskerRight_eqToHom_heq _ _).symm.trans (h₁.trans (eqToHom_whiskerLeft_heq _ _))

/-- Tensoring a 1-morphism with the unit object changes nothing. -/
theorem tensorHom_unit {π : Pentagonator S} {U : TensorUnit S} {ν : TwoUnitors U}
    (h : IsGrayMonoid S π ν) {B B' : M} (f : B ⟶ B') :
    S.tensorHom (𝟙 U.unit) f ≍ f := by
  obtain ⟨e, -⟩ := h.lNat f
  rw [h.lApp, h.lApp] at e
  exact (comp_eqToHom_heq _ _).symm.trans ((heq_of_eq e).trans (eqToHom_comp_heq _ _))

variable {π : Pentagonator S} {hπ : π.Associahedron} {U : TensorUnit S} {ν : TwoUnitors U}
  {Sm : SymmetricMonoidalBicategory S π hπ U ν}

/-- Between two braidings, `f ⊗ 1` and then `1 ⊗ g` is `1 ⊗ f` and then `g ⊗ 1`. -/
theorem bApp_between (h : IsQuasistrict Sm) {A A' B B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    (Sm.braiding.bApp B A ≫ S.tensorHom f (𝟙 B) ≫ S.tensorHom (𝟙 A') g) ≫
      Sm.braiding.bApp A' B' = S.tensorHom (𝟙 B) f ≫ S.tensorHom g (𝟙 A') := by
  rw [← Strict.assoc, ← tensorHom_bApp_id h, Strict.assoc, Strict.assoc,
    ← Strict.assoc (Sm.braiding.bApp _ _), ← tensorHom_id_bApp h, Strict.assoc, bApp_comp_bApp h,
    Strict.comp_id]

/-- Between two braidings, `1 ⊗ g` and then `f ⊗ 1` is `g ⊗ 1` and then `1 ⊗ f`. -/
theorem bApp_between' (h : IsQuasistrict Sm) {A A' B B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    (Sm.braiding.bApp B A ≫ S.tensorHom (𝟙 A) g ≫ S.tensorHom f (𝟙 B')) ≫
      Sm.braiding.bApp A' B' = S.tensorHom g (𝟙 A) ≫ S.tensorHom (𝟙 B') f := by
  rw [← Strict.assoc, ← tensorHom_id_bApp h, Strict.assoc, Strict.assoc,
    ← Strict.assoc (Sm.braiding.bApp _ _), ← tensorHom_bApp_id h, Strict.assoc, bApp_comp_bApp h,
    Strict.comp_id]

/-- The interchanger of `f` and `g` is the inverse of that of `g` and `f` between two braidings. -/
theorem interchangor_heq_whisker (h : IsQuasistrict Sm) {A A' B B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    interchangor S f g ≍
      (Sm.braiding.bApp A B ◁ inv (interchangor S g f)) ▷ Sm.braiding.bApp B' A' := by
  have h₁ := inv_heq (bApp_between' h g f).symm (bApp_between h g f).symm
    (inv_interchangor_heq h f g)
  rw [IsIso.inv_inv, inv_whiskerRight, inv_whiskerLeft] at h₁
  exact h₁

end ComplementaryLemmas.Quasistrict
