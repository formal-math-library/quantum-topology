/-
Tests for pseudonatural transformations (`CategoryTheory.PseudonaturalTransformation`).
-/
import Canon.CategoryTheory.Bicategory.PseudonaturalTransformation
import Canon.Lemmas.CategoryTheory.Bicategory.StrongTransLocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# Tests for pseudonatural transformations

* The data and the laws in the form of the source: the 2-morphism `σ_f` from `G f ∘ σ_a` to
  `σ_b ∘ F f` (`twoCell`), its naturality in `f`, the composition condition and the unit
  condition; conversely such data with these laws make a pseudonatural transformation
  (`ofTwoCell`), with the same 2-morphisms.
* Pseudonatural transformations are the 1-morphisms of Mathlib's bicategory of pseudofunctors;
  the identity transformation and the composite of two, with their components.
* Between the pseudofunctors induced by two functors of ordinary categories, the pseudonatural
  transformations are the natural transformations of the functors.
* From the point to the ordered set `ℕ`: there is a pseudonatural transformation from the
  constant at `m` to the constant at `n` exactly if `m ≤ n`; so there is one from `0` to `1` and
  none from `1` to `0`.
-/

namespace CategoryTheory

namespace PseudonaturalTransformationSanity

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

section General

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {F G H : Pseudofunctor A B}

/-- The 2-morphism `σ_f : G(f) ∘ σ_a ⇒ σ_b ∘ F(f)` of the source, an isomorphism. -/
def twoCell (σ : PseudonaturalTransformation F G) {a b : A} (f : a ⟶ b) :
    σ.app a ≫ G.map f ≅ F.map f ≫ σ.app b :=
  (σ.naturality f).symm

/-- The 2-morphisms `σ_f` are natural in `f`: for `η : f ⇒ f'`, first `σ_f` and then `F(η)`
whiskered by `σ_b` is `G(η)` whiskered by `σ_a` and then `σ_{f'}`. -/
theorem twoCell_naturality (σ : PseudonaturalTransformation F G) {a b : A} {f f' : a ⟶ b}
    (η : f ⟶ f') :
    (twoCell σ f).hom ≫ F.map₂ η ▷ σ.app b = σ.app a ◁ G.map₂ η ≫ (twoCell σ f').hom := by
  have h := σ.naturality_naturality η
  simp only [twoCell, Iso.symm_hom]
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact h

/-- The composition condition of the source: on `(G g ∘ G f) ∘ σ_a`, the composition
constraint of `G` followed by `σ_{g ∘ f}` equals the composite of an associator, `σ_f`, an
associator, `σ_g`, an associator and the composition constraint of `F`. -/
theorem twoCell_comp (σ : PseudonaturalTransformation F G) {a b c : A} (f : a ⟶ b)
    (g : b ⟶ c) :
    σ.app a ◁ (G.mapComp f g).inv ≫ (twoCell σ (f ≫ g)).hom =
      (α_ _ _ _).inv ≫ (twoCell σ f).hom ▷ G.map g ≫ (α_ _ _ _).hom ≫
        F.map f ◁ (twoCell σ g).hom ≫ (α_ _ _ _).inv ≫ (F.mapComp f g).inv ▷ σ.app c := by
  have e : σ.naturality (f ≫ g) ≪≫ whiskerLeftIso (σ.app a) (G.mapComp f g) =
      whiskerRightIso (F.mapComp f g) (σ.app c) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (F.map f) (σ.naturality g) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (σ.naturality f) (G.map g) ≪≫ α_ _ _ _ :=
    Iso.ext (by simp)
  have h := congrArg Iso.inv e
  simpa [twoCell] using h

/-- The unit condition of the source: on `I ∘ σ_a`, the unit constraint of `G`, then
`σ_{I_a}`, then the inverse unit constraint of `F` give the left unitor followed by the inverse
right unitor of `σ_a` (in diagrammatic order: the right unitor followed by the inverse left
unitor). -/
theorem twoCell_id (σ : PseudonaturalTransformation F G) (a : A) :
    σ.app a ◁ (G.mapId a).inv ≫ (twoCell σ (𝟙 a)).hom ≫ (F.mapId a).hom ▷ σ.app a =
      (ρ_ (σ.app a)).hom ≫ (λ_ (σ.app a)).inv := by
  have e : σ.naturality (𝟙 a) ≪≫ whiskerLeftIso (σ.app a) (G.mapId a) =
      whiskerRightIso (F.mapId a) (σ.app a) ≪≫ λ_ (σ.app a) ≪≫ (ρ_ (σ.app a)).symm :=
    Iso.ext (by simp)
  have h := congrArg Iso.inv e
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv,
    Category.assoc] at h
  simp only [twoCell, Iso.symm_hom]
  rw [← Category.assoc, h]
  simp

/-- Conversely, data in the form of the source make a pseudonatural transformation: 1-morphisms
`s a`, invertible 2-morphisms `t f : G(f) ∘ s_a ⇒ s_b ∘ F(f)` natural in `f`, with the
composition condition and the unit condition. -/
def ofTwoCell (s : ∀ a : A, F.obj a ⟶ G.obj a)
    (t : ∀ {a b : A} (f : a ⟶ b), s a ≫ G.map f ≅ F.map f ≫ s b)
    (nat : ∀ {a b : A} {f f' : a ⟶ b} (η : f ⟶ f'),
      (t f).hom ≫ F.map₂ η ▷ s b = s a ◁ G.map₂ η ≫ (t f').hom)
    (comp : ∀ {a b c : A} (f : a ⟶ b) (g : b ⟶ c),
      s a ◁ (G.mapComp f g).inv ≫ (t (f ≫ g)).hom =
        (α_ _ _ _).inv ≫ (t f).hom ▷ G.map g ≫ (α_ _ _ _).hom ≫
          F.map f ◁ (t g).hom ≫ (α_ _ _ _).inv ≫ (F.mapComp f g).inv ▷ s c)
    (unit : ∀ a : A, s a ◁ (G.mapId a).inv ≫ (t (𝟙 a)).hom ≫ (F.mapId a).hom ▷ s a =
      (ρ_ (s a)).hom ≫ (λ_ (s a)).inv) :
    PseudonaturalTransformation F G where
  app := s
  naturality f := (t f).symm
  naturality_naturality {a b f g} η := by
    simp only [Iso.symm_hom]
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact nat η
  naturality_id a := by
    have e : whiskerLeftIso (s a) (G.mapId a).symm ≪≫ t (𝟙 a) ≪≫
        whiskerRightIso (F.mapId a) (s a) = ρ_ (s a) ≪≫ (λ_ (s a)).symm :=
      Iso.ext (by simpa using unit a)
    have h := congrArg Iso.inv e
    simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv,
      Category.assoc] at h
    simp only [Iso.symm_hom]
    rw [← cancel_epi ((F.mapId a).inv ▷ s a), ← h]
    simp
  naturality_comp {a b c} f g := by
    have e : whiskerLeftIso (s a) (G.mapComp f g).symm ≪≫ t (f ≫ g) =
        (α_ _ _ _).symm ≪≫ whiskerRightIso (t f) (G.map g) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (F.map f) (t g) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (F.mapComp f g).symm (s c) :=
      Iso.ext (by simpa using comp f g)
    have h := congrArg Iso.inv e
    simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv,
      Category.assoc] at h
    simp only [Iso.symm_hom]
    exact h

/-- The transformation made from data in the form of the source has these data as its
1-morphisms and its 2-morphisms `σ_f`. -/
theorem ofTwoCell_app_and_twoCell (s : ∀ a : A, F.obj a ⟶ G.obj a)
    (t : ∀ {a b : A} (f : a ⟶ b), s a ≫ G.map f ≅ F.map f ≫ s b)
    (nat : ∀ {a b : A} {f f' : a ⟶ b} (η : f ⟶ f'),
      (t f).hom ≫ F.map₂ η ▷ s b = s a ◁ G.map₂ η ≫ (t f').hom)
    (comp : ∀ {a b c : A} (f : a ⟶ b) (g : b ⟶ c),
      s a ◁ (G.mapComp f g).inv ≫ (t (f ≫ g)).hom =
        (α_ _ _ _).inv ≫ (t f).hom ▷ G.map g ≫ (α_ _ _ _).hom ≫
          F.map f ◁ (t g).hom ≫ (α_ _ _ _).inv ≫ (F.mapComp f g).inv ▷ s c)
    (unit : ∀ a : A, s a ◁ (G.mapId a).inv ≫ (t (𝟙 a)).hom ≫ (F.mapId a).hom ▷ s a =
      (ρ_ (s a)).hom ≫ (λ_ (s a)).inv) {a b : A} (f : a ⟶ b) :
    (ofTwoCell s t nat comp unit).app a = s a ∧
      twoCell (ofTwoCell s t nat comp unit) f = t f :=
  ⟨rfl, rfl⟩

/-- Pseudonatural transformations from `F` to `G` are the 1-morphisms from `F` to `G` in
Mathlib's bicategory of pseudofunctors, strong transformations and modifications. -/
theorem pseudonaturalTransformation_eq_hom : PseudonaturalTransformation F G = (F ⟶ G) :=
  rfl

/-- Example: the identity transformation of `F` has the identity 1-morphisms as components, and
its 2-morphism `σ_f` is the left unitor followed by the inverse right unitor. -/
theorem id_app_and_twoCell {a b : A} (f : a ⟶ b) :
    (Pseudofunctor.StrongTrans.id F : PseudonaturalTransformation F F).app a = 𝟙 (F.obj a) ∧
      (twoCell (Pseudofunctor.StrongTrans.id F : PseudonaturalTransformation F F) f).hom =
        (λ_ (F.map f)).hom ≫ (ρ_ (F.map f)).inv :=
  ⟨rfl, rfl⟩

/-- The composite of two pseudonatural transformations has the composite components. -/
theorem vcomp_app (σ : PseudonaturalTransformation F G) (τ : PseudonaturalTransformation G H)
    (a : A) :
    (Pseudofunctor.StrongTrans.vcomp σ τ : PseudonaturalTransformation F H).app a =
      σ.app a ≫ τ.app a :=
  rfl

end General

section Functors

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}

/-- Example: a natural transformation of functors is a pseudonatural transformation of the
pseudofunctors induced between the locally discrete bicategories, with the same components. -/
def ofNatTrans (α : F ⟶ G) :
    PseudonaturalTransformation F.toPseudofunctor G.toPseudofunctor :=
  NatTrans.toStrongTrans α

/-- The components of the pseudonatural transformation of a natural transformation. -/
theorem ofNatTrans_app (α : F ⟶ G) (c : C) : ((ofNatTrans α).app ⟨c⟩).as = α.app c :=
  rfl

/-- Between the pseudofunctors induced by two functors, pseudonatural transformations are the
same as natural transformations of the functors: taking components is a bijection. -/
theorem bijective_toNatTrans :
    Function.Bijective fun σ : PseudonaturalTransformation F.toPseudofunctor G.toPseudofunctor =>
      Pseudofunctor.StrongTrans.toNatTrans σ :=
  Pseudofunctor.StrongTrans.toNatTrans_bijective

end Functors

/-- Example and non-example: from the point to the ordered set `ℕ`, there is a pseudonatural
transformation from the constant at `m` to the constant at `n` exactly if `m ≤ n`. -/
theorem nonempty_const_iff (m n : ℕ) :
    Nonempty (PseudonaturalTransformation
      ((Functor.const (Discrete PUnit.{1})).obj m).toPseudofunctor
      ((Functor.const (Discrete PUnit.{1})).obj n).toPseudofunctor) ↔ m ≤ n :=
  nonempty_strongTrans_const_iff m n

/-- Example: there is a pseudonatural transformation from the constant at `0` to the constant
at `1`. -/
theorem nonempty_const_zero_one :
    Nonempty (PseudonaturalTransformation
      ((Functor.const (Discrete PUnit.{1})).obj (0 : ℕ)).toPseudofunctor
      ((Functor.const (Discrete PUnit.{1})).obj (1 : ℕ)).toPseudofunctor) :=
  (nonempty_const_iff 0 1).2 zero_le_one

/-- Non-example: there is no pseudonatural transformation from the constant at `1` to the
constant at `0`: the direction matters. -/
theorem isEmpty_const_one_zero :
    IsEmpty (PseudonaturalTransformation
      ((Functor.const (Discrete PUnit.{1})).obj (1 : ℕ)).toPseudofunctor
      ((Functor.const (Discrete PUnit.{1})).obj (0 : ℕ)).toPseudofunctor) :=
  not_nonempty_iff.1 fun h => absurd ((nonempty_const_iff 1 0).1 h) (by decide)

end PseudonaturalTransformationSanity

end CategoryTheory
