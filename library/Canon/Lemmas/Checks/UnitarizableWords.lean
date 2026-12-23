import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.UnitaryTransport
import Canon.TensorCat.Unitarizable
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Unitarizable fusion categories carry a positive dagger on bracketed words

A fusion category is unitarizable when it admits a compatible positive dagger. In a category in
which different tensor products happen to be the same object, for instance in a skeletal one, the
associator is an automorphism of one object and need not be unitary for any dagger, although the
category is equivalent to a unitary one. The bracketed words of objects have the same morphisms
and no such coincidences, and on them the notion is the literal one:
`TensorCat.IsUnitarizable X` holds exactly when the words of objects of `X` are a fusion category
with a compatible positive dagger.

## Main definitions

* `Checks.BracketedWords X`: the bracketed words of objects of `X`, with the morphisms between
  their tensor products.
* `Checks.BracketedWords.read G`: words read letter by letter in the target of a monoidal functor
  `G`, a functor that sends products of words to tensor products on the nose.

## Main results

* `Checks.BracketedWords.isUnitarizable_iff`: a category is unitarizable if and only if the
  bracketed words of its objects admit a compatible positive dagger.
-/

universe v u v' u'

namespace Checks

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

/-- The bracketed words of objects of `X`. A morphism of words is a morphism between the tensor
products that they stand for. -/
def BracketedWords (X : Type u) [Category.{v} X] [MonoidalCategory X] : Type u :=
  InducedCategory X (FreeMonoidalCategory.projectObj (id : X → X))

namespace BracketedWords

section Monoidal

variable (X : Type u) [Category.{v} X] [MonoidalCategory X]

instance : Category.{v} (BracketedWords X) :=
  inferInstanceAs (Category.{v} (InducedCategory X (FreeMonoidalCategory.projectObj (id : X → X))))

/-- The tensor product that a word stands for. -/
def value : BracketedWords X ⥤ X :=
  inducedFunctor (FreeMonoidalCategory.projectObj (id : X → X))

instance : (value X).Full :=
  InducedCategory.full _

instance : (value X).Faithful :=
  InducedCategory.faithful _

instance : (value X).EssSurj :=
  ⟨fun x => ⟨FreeMonoidalCategory.of x, ⟨Iso.refl x⟩⟩⟩

instance : (value X).IsEquivalence where

/-- Two words are multiplied by writing one after the other in a pair of brackets. -/
instance : MonoidalCategoryStruct (BracketedWords X) where
  tensorObj w w' := FreeMonoidalCategory.tensor w w'
  whiskerLeft w _ _ f := ⟨(value X).obj w ◁ (value X).map f⟩
  whiskerRight f w := ⟨(value X).map f ▷ (value X).obj w⟩
  tensorHom f g := ⟨(value X).map f ⊗ₘ (value X).map g⟩
  tensorUnit := FreeMonoidalCategory.unit
  associator w w' w'' := InducedCategory.isoMk
    (α_ ((value X).obj w) ((value X).obj w') ((value X).obj w''))
  leftUnitor w := InducedCategory.isoMk (λ_ ((value X).obj w))
  rightUnitor w := InducedCategory.isoMk (ρ_ ((value X).obj w))

/-- The value of words respects all the operations of a monoidal category. -/
def valueData : Monoidal.InducingFunctorData (value X) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  whiskerRight_eq _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  tensorHom_eq _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  associator_eq w w' w'' := by
    have h : ∀ a b c : X, (α_ a b c).hom = (((Iso.refl ((a ⊗ b) ⊗ c)).symm ≪≫
        ((Iso.refl (a ⊗ b)).symm ⊗ᵢ Iso.refl c)) ≪≫ α_ a b c ≪≫
          ((Iso.refl a ⊗ᵢ Iso.refl (b ⊗ c)) ≪≫ Iso.refl (a ⊗ b ⊗ c))).hom := by simp
    exact h _ _ _
  leftUnitor_eq w := by
    have h : ∀ a : X, (λ_ a).hom = (((Iso.refl (𝟙_ X ⊗ a)).symm ≪≫
        ((Iso.refl (𝟙_ X)).symm ⊗ᵢ Iso.refl a)) ≪≫ λ_ a).hom := by simp
    exact h _
  rightUnitor_eq w := by
    have h : ∀ a : X, (ρ_ a).hom = (((Iso.refl (a ⊗ 𝟙_ X)).symm ≪≫
        (Iso.refl a ⊗ᵢ (Iso.refl (𝟙_ X)).symm)) ≪≫ ρ_ a).hom := by simp
    exact h _

instance : MonoidalCategory (BracketedWords X) :=
  Monoidal.induced (value X) (valueData X)

instance : (value X).Monoidal :=
  Monoidal.fromInducedMonoidal (value X) (valueData X)

end Monoidal

section Reading

variable {X : Type u} [Category.{v} X] [MonoidalCategory X] {U : Type u'} [Category.{v'} U]
  [MonoidalCategory U] (G : X ⥤ U) [G.Monoidal]

/-- A word read in `U` letter by letter is isomorphic to the image of its value. -/
def readIso : ∀ w : FreeMonoidalCategory X,
    FreeMonoidalCategory.projectObj G.obj w ≅ G.obj ((value X).obj w)
  | .of x => Iso.refl (G.obj x)
  | .unit => εIso G
  | .tensor w w' => (readIso w ⊗ᵢ readIso w') ≪≫ μIso G ((value X).obj w) ((value X).obj w')

/-- Words read in `U` letter by letter, through the functor `G` on the letters. -/
def read : BracketedWords X ⥤ U where
  obj w := FreeMonoidalCategory.projectObj G.obj w
  map {w w'} f := (readIso G w).hom ≫ G.map ((value X).map f) ≫ (readIso G w').inv
  map_id w := by simp
  map_comp f g := by simp

section Isos

variable {A A' B B' D : X} {P P' Q Q' R : U} (p : P ≅ G.obj A) (p' : P' ≅ G.obj A')
  (q : Q ≅ G.obj B) (q' : Q' ≅ G.obj B') (r : R ≅ G.obj D)

/-- A morphism moved to copies of the images, tensored with an object on the right. -/
theorem comp_map_comp_whiskerRight (f : A ⟶ A') :
    (p.hom ≫ G.map f ≫ p'.inv) ▷ Q =
      ((p ⊗ᵢ q) ≪≫ μIso G A B).hom ≫ G.map (f ▷ B) ≫ ((p' ⊗ᵢ q) ≪≫ μIso G A' B).inv := by
  simp only [Iso.trans_hom, Iso.trans_inv, tensorIso_hom, tensorIso_inv, μIso_hom, μIso_inv,
    Category.assoc]
  rw [← μ_natural_left_assoc, μ_δ_assoc]
  simp [tensorHom_def', whisker_exchange_assoc]

/-- A morphism moved to copies of the images, tensored with an object on the left. -/
theorem whiskerLeft_comp_map_comp (f : B ⟶ B') :
    P ◁ (q.hom ≫ G.map f ≫ q'.inv) =
      ((p ⊗ᵢ q) ≪≫ μIso G A B).hom ≫ G.map (A ◁ f) ≫ ((p ⊗ᵢ q') ≪≫ μIso G A B').inv := by
  simp only [Iso.trans_hom, Iso.trans_inv, tensorIso_hom, tensorIso_inv, μIso_hom, μIso_inv,
    Category.assoc]
  rw [← μ_natural_right_assoc, μ_δ_assoc]
  simp [tensorHom_def, ← whisker_exchange_assoc]

/-- The associator of copies of the images is the image of the associator. -/
theorem associator_eq_comp_map :
    (α_ P Q R).hom =
      ((((p ⊗ᵢ q) ≪≫ μIso G A B) ⊗ᵢ r) ≪≫ μIso G (A ⊗ B) D).hom ≫ G.map (α_ A B D).hom ≫
        ((p ⊗ᵢ ((q ⊗ᵢ r) ≪≫ μIso G B D)) ≪≫ μIso G A (B ⊗ D)).inv := by
  have h₁ : ((p.hom ⊗ₘ q.hom) ≫ μ G A B) ⊗ₘ r.hom =
      ((p.hom ⊗ₘ q.hom) ⊗ₘ r.hom) ≫ μ G A B ▷ G.obj D := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have h₂ : p.inv ⊗ₘ (δ G B D ≫ (q.inv ⊗ₘ r.inv)) =
      G.obj A ◁ δ G B D ≫ (p.inv ⊗ₘ (q.inv ⊗ₘ r.inv)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  simp only [Iso.trans_hom, Iso.trans_inv, tensorIso_hom, tensorIso_inv, μIso_hom, μIso_inv,
    Category.assoc, h₁, h₂]
  rw [Functor.LaxMonoidal.associativity_assoc, μ_δ_assoc, whiskerLeft_μ_δ_assoc,
    associator_naturality_assoc]
  simp

/-- The left unitor of a copy of an image is the image of the left unitor. -/
theorem leftUnitor_eq_comp_map :
    (λ_ P).hom = ((εIso G ⊗ᵢ p) ≪≫ μIso G (𝟙_ X) A).hom ≫ G.map (λ_ A).hom ≫ p.inv := by
  simp only [Iso.trans_hom, tensorIso_hom, μIso_hom, εIso_hom, Category.assoc,
    tensorHom_def' (ε G) p.hom]
  rw [← Functor.LaxMonoidal.left_unitality_assoc]
  simp

/-- The right unitor of a copy of an image is the image of the right unitor. -/
theorem rightUnitor_eq_comp_map :
    (ρ_ P).hom = ((p ⊗ᵢ εIso G) ≪≫ μIso G A (𝟙_ X)).hom ≫ G.map (ρ_ A).hom ≫ p.inv := by
  simp only [Iso.trans_hom, tensorIso_hom, μIso_hom, εIso_hom, Category.assoc,
    tensorHom_def p.hom (ε G)]
  rw [← Functor.LaxMonoidal.right_unitality_assoc]
  simp

end Isos

/-- Reading letter by letter sends products of words to tensor products on the nose. -/
def readCore : (read G).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left {w w'} _ z :=
    (Category.comp_id _).trans ((comp_map_comp_whiskerRight G (readIso G w) (readIso G w')
      (readIso G z) _).trans (Category.id_comp _).symm)
  μIso_hom_natural_right {w w'} z _ :=
    (Category.comp_id _).trans ((whiskerLeft_comp_map_comp G (readIso G z) (readIso G w)
      (readIso G w') _).trans (Category.id_comp _).symm)
  associativity w w' w'' := by
    have h : ∀ {P Q R : U} {f : (P ⊗ Q) ⊗ R ⟶ P ⊗ Q ⊗ R}, f = (α_ P Q R).hom →
        𝟙 (P ⊗ Q) ▷ R ≫ 𝟙 ((P ⊗ Q) ⊗ R) ≫ f =
          (α_ P Q R).hom ≫ P ◁ 𝟙 (Q ⊗ R) ≫ 𝟙 (P ⊗ Q ⊗ R) := by
      rintro P Q R f rfl
      simp
    exact h (associator_eq_comp_map G (readIso G w) (readIso G w') (readIso G w'')).symm
  left_unitality w := by
    have h : ∀ {P : U} {f : 𝟙_ U ⊗ P ⟶ P}, f = (λ_ P).hom →
        (λ_ P).hom = 𝟙 (𝟙_ U) ▷ P ≫ 𝟙 (𝟙_ U ⊗ P) ≫ f := by
      rintro P f rfl
      simp
    exact h (leftUnitor_eq_comp_map G (readIso G w)).symm
  right_unitality w := by
    have h : ∀ {P : U} {f : P ⊗ 𝟙_ U ⟶ P}, f = (ρ_ P).hom →
        (ρ_ P).hom = P ◁ 𝟙 (𝟙_ U) ≫ 𝟙 (P ⊗ 𝟙_ U) ≫ f := by
      rintro P f rfl
      simp
    exact h (rightUnitor_eq_comp_map G (readIso G w)).symm

instance : (read G).Monoidal :=
  (readCore G).toMonoidal

instance [G.Full] : (read G).Full where
  map_surjective {w w'} f := by
    obtain ⟨g, hg⟩ := G.map_surjective ((readIso G w).inv ≫ f ≫ (readIso G w').hom)
    obtain ⟨g, rfl⟩ := (value X).map_surjective g
    have h : ∀ {P P' Q Q' : U} (p : P ≅ Q) (p' : P' ≅ Q') (f : P ⟶ P'),
        p.hom ≫ (p.inv ≫ f ≫ p'.hom) ≫ p'.inv = f := by simp
    exact ⟨g, (congrArg (fun t => (readIso G w).hom ≫ t ≫ (readIso G w').inv) hg).trans
      (h _ _ f)⟩

instance [G.Faithful] : (read G).Faithful where
  map_injective {w w'} f g h := by
    refine (value X).map_injective (G.map_injective ?_)
    simpa [read] using h

end Reading

section Unitary

variable (X : Type u) [Category.{v} X] [Preadditive X] [Linear ℂ X] [MonoidalCategory X]

instance : Preadditive (BracketedWords X) :=
  inferInstanceAs (Preadditive (InducedCategory X (FreeMonoidalCategory.projectObj (id : X → X))))

instance : Linear ℂ (BracketedWords X) :=
  inferInstanceAs (Linear ℂ (InducedCategory X (FreeMonoidalCategory.projectObj (id : X → X))))

instance : (value X).Additive where

instance : (value X).Linear ℂ where

variable {X} in
instance {U : Type u'} [Category.{v'} U] [Preadditive U] [MonoidalCategory U] (G : X ⥤ U)
    [G.Monoidal] [G.Additive] : (read G).Additive where
  map_add {w w' f g} := by
    change _ ≫ G.map ((value X).map (f + g)) ≫ _ = _
    rw [Functor.map_add, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
    rfl

variable {X} in
instance {U : Type u'} [Category.{v'} U] [Preadditive U] [Linear ℂ U] [MonoidalCategory U]
    (G : X ⥤ U) [G.Monoidal] [G.Linear ℂ] : (read G).Linear ℂ where
  map_smul {w w'} f r := by
    change _ ≫ G.map ((value X).map (r • f)) ≫ _ = _
    rw [Functor.map_smul, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
    rfl

/-- The words of objects of `X` are tensor equivalent to `X`. -/
theorem isTensorEquivalent : IsTensorEquivalent ℂ (BracketedWords X) X :=
  ⟨value X, inferInstance, IsTensorFunctor.of_instances (value X), inferInstance⟩

/-- A category is unitarizable if and only if the bracketed words of its objects, with the same
morphisms, are a fusion category that admits a compatible positive dagger. -/
theorem isUnitarizable_iff : IsUnitarizable X ↔
    ∃ (_ : IsFusion ℂ (BracketedWords X)) (_ : DaggerCategory (BracketedWords X)),
      IsCStarFusion (BracketedWords X) := by
  constructor
  · rintro ⟨U, _, _, _, _, _, _, hU, he⟩
    obtain ⟨G, _, hG, _⟩ := he.symm
    have := hG.1
    have := hG.2.1
    have hX : IsFusion ℂ (BracketedWords X) := (he.trans (isTensorEquivalent X).symm).isFusion
    let d : DaggerCategory (BracketedWords X) := DaggerCategory.transport (read G)
    refine ⟨hX, d, { IsUnitaryFusion.transport (read G) (dagger_id _) (fun _ _ => dagger_id _) with
      cstarPositive := fun w w' f => ?_ }⟩
    obtain ⟨g, hg⟩ := hU.cstarPositive ((read G).map f)
    obtain ⟨g, rfl⟩ := (read G).map_surjective g
    refine ⟨g, (read G).map_injective ?_⟩
    rw [Functor.map_comp, Functor.map_comp, DaggerCategory.map_dagger_transport,
      DaggerCategory.map_dagger_transport, hg]
  · rintro ⟨h, d, hd⟩
    exact ⟨BracketedWords X, _, _, _, _, h, d, hd, isTensorEquivalent X⟩

end Unitary

end BracketedWords

end Checks
