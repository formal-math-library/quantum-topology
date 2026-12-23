/-
The universal property of the term model of the free symmetric monoidal category.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.FreeSymmetric.Basic
import Canon.CategoryTheory.Monoidal.Free.StrongBraidedFunctor
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# The universal property of `FreeSymmetricMonoidalCategory G`

For every symmetric monoidal category `C`, restriction along the inclusion of the generators
`ι : Discrete G ⥤ FreeSymmetricMonoidalCategory G` is an equivalence from the category of strong
symmetric monoidal functors `FreeSymmetricMonoidalCategory G ⥤ C` and monoidal transformations to
the category of functors `Discrete G ⥤ C`.

## Main results

* `CategoryTheory.FreeSymmetricMonoidalCategory.extend`: the monoidal transformation between two
  symmetric monoidal functors out of the term model with prescribed components at the
  generators.
* `CategoryTheory.FreeSymmetricMonoidalCategory.isEquivalence_restrict_ι`: the universal
  property.
* `CategoryTheory.FreeSymmetricMonoidalCategory.projectStrong`, `extendHom`, `hom_ext`: the
  extension of a function on generators, the monoidal transformation with given components at
  the generators, and its uniqueness, in the category of strong symmetric monoidal functors.
-/

universe v' u u'

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal

/-- The component at an object of an isomorphism of strong symmetric monoidal functors. -/
def StrongBraidedFunctor.appIso {M : Type*} [Category M] [MonoidalCategory M] [BraidedCategory M]
    {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {Φ Ψ : StrongBraidedFunctor M C} (e : Φ ≅ Ψ) (X : M) : Φ.obj.obj X ≅ Ψ.obj.obj X where
  hom := (StrongBraidedFunctor.toNatTrans e.hom).app X
  inv := (StrongBraidedFunctor.toNatTrans e.inv).app X
  hom_inv_id := by
    rw [← NatTrans.comp_app, ← StrongBraidedFunctor.toNatTrans_comp, e.hom_inv_id]
    rfl
  inv_hom_id := by
    rw [← NatTrans.comp_app, ← StrongBraidedFunctor.toNatTrans_comp, e.inv_hom_id]
    rfl

section Tensorator

/-- Naturality passes to inverses. -/
lemma naturality_inv {M : Type*} [Category M] {C : Type*} [Category C] {A B : M ⥤ C} {X Y : M}
    (e : X ≅ Y) {a : A.obj X ⟶ B.obj X} {a' : A.obj Y ⟶ B.obj Y}
    (h : A.map e.hom ≫ a' = a ≫ B.map e.hom) : A.map e.inv ≫ a = a' ≫ B.map e.inv := by
  have h₁ : A.map e.inv ≫ A.map e.hom = 𝟙 _ := by rw [← A.map_comp, e.inv_hom_id, A.map_id]
  have h₂ : B.map e.hom ≫ B.map e.inv = 𝟙 _ := by rw [← B.map_comp, e.hom_inv_id, B.map_id]
  calc A.map e.inv ≫ a = A.map e.inv ≫ a ≫ B.map e.hom ≫ B.map e.inv := by
        rw [h₂, Category.comp_id]
    _ = A.map e.inv ≫ (A.map e.hom ≫ a') ≫ B.map e.inv := by rw [h, Category.assoc]
    _ = a' ≫ B.map e.inv := by rw [Category.assoc, reassoc_of% h₁]

variable {M : Type*} [Category M] [MonoidalCategory M]
  {C : Type*} [Category C] [MonoidalCategory C]
  (A B : M ⥤ C) [A.LaxMonoidal] [B.LaxMonoidal]

/-- The component at `X ⊗ Y` that monoidality forces on a transformation `A ⟶ B` with
components `a` at `X` and `b` at `Y`. -/
noncomputable def tensorComponent [∀ X Y, IsIso (μ A X Y)] {X Y : M} (a : A.obj X ⟶ B.obj X)
    (b : A.obj Y ⟶ B.obj Y) : A.obj (X ⊗ Y) ⟶ B.obj (X ⊗ Y) :=
  inv (μ A X Y) ≫ (a ⊗ₘ b) ≫ μ B X Y

/-- The component at the unit that monoidality forces on a transformation `A ⟶ B`. -/
noncomputable def unitComponent [IsIso (ε A)] : A.obj (𝟙_ M) ⟶ B.obj (𝟙_ M) :=
  inv (ε A) ≫ ε B

variable {A B}

@[reassoc (attr := simp)]
lemma ε_unitComponent [IsIso (ε A)] : ε A ≫ unitComponent A B = ε B := by
  simp [unitComponent]

variable [∀ X Y, IsIso (μ A X Y)]

@[reassoc (attr := simp)]
lemma μ_tensorComponent {X Y : M} (a : A.obj X ⟶ B.obj X) (b : A.obj Y ⟶ B.obj Y) :
    μ A X Y ≫ tensorComponent A B a b = (a ⊗ₘ b) ≫ μ B X Y := by
  simp [tensorComponent]

/-- The forced components are natural in the left factor. -/
lemma map_whiskerRight_tensorComponent {X X' : M} (f : X ⟶ X') (Y : M)
    {a : A.obj X ⟶ B.obj X} {a' : A.obj X' ⟶ B.obj X'} (b : A.obj Y ⟶ B.obj Y)
    (h : A.map f ≫ a' = a ≫ B.map f) :
    A.map (f ▷ Y) ≫ tensorComponent A B a' b = tensorComponent A B a b ≫ B.map (f ▷ Y) := by
  rw [← cancel_epi (μ A X Y), ← μ_natural_left_assoc, μ_tensorComponent, μ_tensorComponent_assoc,
    ← μ_natural_left, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, h, Category.id_comp, Category.comp_id]

/-- The forced components are natural in the right factor. -/
lemma map_whiskerLeft_tensorComponent (X : M) {Y Y' : M} (f : Y ⟶ Y')
    (a : A.obj X ⟶ B.obj X) {b : A.obj Y ⟶ B.obj Y} {b' : A.obj Y' ⟶ B.obj Y'}
    (h : A.map f ≫ b' = b ≫ B.map f) :
    A.map (X ◁ f) ≫ tensorComponent A B a b' = tensorComponent A B a b ≫ B.map (X ◁ f) := by
  rw [← cancel_epi (μ A X Y), ← μ_natural_right_assoc, μ_tensorComponent, μ_tensorComponent_assoc,
    ← μ_natural_right, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, h, Category.id_comp, Category.comp_id]

/-- The forced components commute with the associators. -/
lemma map_associator_tensorComponent {X Y Z : M} (a : A.obj X ⟶ B.obj X) (b : A.obj Y ⟶ B.obj Y)
    (c : A.obj Z ⟶ B.obj Z) :
    A.map (α_ X Y Z).hom ≫ tensorComponent A B a (tensorComponent A B b c) =
      tensorComponent A B (tensorComponent A B a b) c ≫ B.map (α_ X Y Z).hom := by
  rw [← cancel_epi (μ A (X ⊗ Y) Z), ← cancel_epi (μ A X Y ▷ A.obj Z), associativity_assoc,
    μ_tensorComponent, μ_tensorComponent_assoc]
  have h₁ : A.obj X ◁ μ A Y Z ≫ (a ⊗ₘ tensorComponent A B b c) =
      (a ⊗ₘ (b ⊗ₘ c)) ≫ B.obj X ◁ μ B Y Z := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      μ_tensorComponent, Category.id_comp, Category.comp_id]
  have h₂ : μ A X Y ▷ A.obj Z ≫ (tensorComponent A B a b ⊗ₘ c) =
      ((a ⊗ₘ b) ⊗ₘ c) ≫ μ B X Y ▷ B.obj Z := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      μ_tensorComponent, Category.id_comp, Category.comp_id]
  rw [reassoc_of% h₁, reassoc_of% h₂, associativity, associator_naturality_assoc]

variable [IsIso (ε A)]

/-- The forced components commute with the left unitors. -/
lemma map_leftUnitor_tensorComponent {X : M} (a : A.obj X ⟶ B.obj X) :
    A.map (λ_ X).hom ≫ a = tensorComponent A B (unitComponent A B) a ≫ B.map (λ_ X).hom := by
  rw [← cancel_epi (μ A (𝟙_ M) X), ← cancel_epi (ε A ▷ A.obj X), μ_tensorComponent_assoc]
  have h₁ : ε A ▷ A.obj X ≫ (unitComponent A B ⊗ₘ a) = (𝟙_ C ◁ a) ≫ ε B ▷ B.obj X := by
    rw [← tensorHom_id, ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, ε_unitComponent]
    simp only [Category.id_comp, Category.comp_id]
  rw [reassoc_of% h₁, ← left_unitality, ← Category.assoc, ← Category.assoc,
    Category.assoc (ε A ▷ A.obj X), ← left_unitality, leftUnitor_naturality]

/-- The forced components commute with the right unitors. -/
lemma map_rightUnitor_tensorComponent {X : M} (a : A.obj X ⟶ B.obj X) :
    A.map (ρ_ X).hom ≫ a = tensorComponent A B a (unitComponent A B) ≫ B.map (ρ_ X).hom := by
  rw [← cancel_epi (μ A X (𝟙_ M)), ← cancel_epi (A.obj X ◁ ε A), μ_tensorComponent_assoc]
  have h₁ : A.obj X ◁ ε A ≫ (a ⊗ₘ unitComponent A B) = (a ▷ 𝟙_ C) ≫ B.obj X ◁ ε B := by
    rw [← tensorHom_id, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, ε_unitComponent]
    simp only [Category.id_comp, Category.comp_id]
  rw [reassoc_of% h₁, ← right_unitality, ← Category.assoc, ← Category.assoc,
    Category.assoc (A.obj X ◁ ε A), ← right_unitality, rightUnitor_naturality]

end Tensorator

section Braiding

variable {M : Type*} [Category M] [MonoidalCategory M] [BraidedCategory M]
  {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  {A B : M ⥤ C} [A.LaxBraided] [B.LaxBraided] [∀ X Y, IsIso (μ A X Y)]

/-- The forced components commute with the braidings. -/
lemma map_braiding_tensorComponent {X Y : M} (a : A.obj X ⟶ B.obj X) (b : A.obj Y ⟶ B.obj Y) :
    A.map (β_ X Y).hom ≫ tensorComponent A B b a =
      tensorComponent A B a b ≫ B.map (β_ X Y).hom := by
  rw [← cancel_epi (μ A X Y), Functor.LaxBraided.braided_assoc, μ_tensorComponent,
    μ_tensorComponent_assoc, Functor.LaxBraided.braided, BraidedCategory.braiding_naturality_assoc]

end Braiding

namespace FreeSymmetricMonoidalCategory

variable (G : Type u)

/-- The inclusion of the generators into the free symmetric monoidal category, as a functor
from the discrete category. -/
def ι : Discrete G ⥤ FreeSymmetricMonoidalCategory G :=
  Discrete.functor of

@[simp]
lemma ι_obj (x : G) : (ι G).obj ⟨x⟩ = of x := rfl

variable {G} {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]

section Extend

omit [SymmetricCategory C] in
/-- A monoidal transformation out of the free symmetric monoidal category is determined by its
components at the generators. -/
lemma natTrans_ext {A B : FreeSymmetricMonoidalCategory G ⥤ C} [A.LaxMonoidal] [B.LaxMonoidal]
    [IsIso (ε A)] [∀ X Y, IsIso (μ A X Y)] {τ τ' : A ⟶ B} [NatTrans.IsMonoidal τ]
    [NatTrans.IsMonoidal τ'] (h : ∀ x : G, τ.app (of x) = τ'.app (of x)) : τ = τ' := by
  ext X
  induction X with
  | of x => exact h x
  | unit =>
    rw [← cancel_epi (ε A)]
    exact (NatTrans.IsMonoidal.unit (τ := τ)).trans (NatTrans.IsMonoidal.unit (τ := τ')).symm
  | tensor X Y hX hY =>
    rw [← cancel_epi (μ A X Y)]
    exact (NatTrans.IsMonoidal.tensor (τ := τ) X Y).trans
      ((NatTrans.IsMonoidal.tensor (τ := τ') X Y).trans (by rw [hX, hY])).symm

variable (A B : FreeSymmetricMonoidalCategory G ⥤ C) [A.LaxBraided] [B.LaxBraided]
  [IsIso (ε A)] [∀ X Y, IsIso (μ A X Y)]
  (a : ∀ x : G, A.obj (of x) ⟶ B.obj (of x))

/-- The components of the monoidal transformation `A ⟶ B` with components `a` at the
generators: forced at the unit and at tensor products. -/
noncomputable def extendApp : ∀ X : FreeSymmetricMonoidalCategory G, A.obj X ⟶ B.obj X
  | of x => a x
  | unit => unitComponent A B
  | tensor X Y => tensorComponent A B (extendApp X) (extendApp Y)

lemma extendApp_naturality {X Y : FreeSymmetricMonoidalCategory G} (f : X ⟶ Y) :
    A.map f ≫ extendApp A B a Y = extendApp A B a X ≫ B.map f := by
  induction f using Hom.inductionOn with
  | id X => simp
  | α_hom X Y Z => exact map_associator_tensorComponent _ _ _
  | α_inv X Y Z => exact naturality_inv (α_ X Y Z) (map_associator_tensorComponent _ _ _)
  | l_hom X => exact map_leftUnitor_tensorComponent _
  | l_inv X => exact naturality_inv (λ_ X) (map_leftUnitor_tensorComponent _)
  | ρ_hom X => exact map_rightUnitor_tensorComponent _
  | ρ_inv X => exact naturality_inv (ρ_ X) (map_rightUnitor_tensorComponent _)
  | β X Y => exact map_braiding_tensorComponent _ _
  | comp f g hf hg => rw [A.map_comp, B.map_comp, Category.assoc, hg, reassoc_of% hf]
  | whiskerLeft X f hf => exact map_whiskerLeft_tensorComponent X _ _ hf
  | whiskerRight f Z hf => exact map_whiskerRight_tensorComponent _ Z _ hf

/-- The monoidal transformation `A ⟶ B` between symmetric monoidal functors out of the free
symmetric monoidal category with components `a` at the generators. -/
noncomputable def extend : A ⟶ B where
  app := extendApp A B a
  naturality _ _ f := extendApp_naturality A B a f

@[simp]
lemma extend_app_of (x : G) : (extend A B a).app (of x) = a x := rfl

instance : NatTrans.IsMonoidal (extend A B a) where
  unit := ε_unitComponent
  tensor _ _ := μ_tensorComponent _ _

end Extend

/-- `project f` as an object of the category of strong symmetric monoidal functors. -/
def projectStrong (f : G → C) : StrongBraidedFunctor (FreeSymmetricMonoidalCategory G) C :=
  ⟨LaxBraidedFunctor.of (project f), show IsIso (𝟙 _) from inferInstance,
    fun _ _ => show IsIso (𝟙 _) from inferInstance⟩

@[simp]
lemma projectStrong_obj_of (f : G → C) (x : G) : (projectStrong f).obj.obj (of x) = f x := rfl

/-- The monoidal transformation between two strong symmetric monoidal functors out of the free
symmetric monoidal category with components `a` at the generators, as a morphism of the category
of strong symmetric monoidal functors. -/
noncomputable def extendHom (Φ Ψ : StrongBraidedFunctor (FreeSymmetricMonoidalCategory G) C)
    (a : ∀ x : G, Φ.obj.obj (of x) ⟶ Ψ.obj.obj (of x)) : Φ ⟶ Ψ :=
  haveI := Φ.property.1
  haveI := Φ.property.2
  ObjectProperty.homMk (LaxBraidedFunctor.homMk (extend Φ.obj.toFunctor Ψ.obj.toFunctor a))

@[simp]
lemma natTrans_extendHom_app_of (Φ Ψ : StrongBraidedFunctor (FreeSymmetricMonoidalCategory G) C)
    (a : ∀ x : G, Φ.obj.obj (of x) ⟶ Ψ.obj.obj (of x)) (x : G) :
    (StrongBraidedFunctor.toNatTrans (extendHom Φ Ψ a)).app (of x) = a x := rfl

/-- Two morphisms of strong symmetric monoidal functors out of the free symmetric monoidal
category with the same components at the generators are equal. -/
lemma hom_ext {Φ Ψ : StrongBraidedFunctor (FreeSymmetricMonoidalCategory G) C} {θ θ' : Φ ⟶ Ψ}
    (h : ∀ x : G, (StrongBraidedFunctor.toNatTrans θ).app (of x) =
      (StrongBraidedFunctor.toNatTrans θ').app (of x)) : θ = θ' := by
  have := Φ.property.1
  have := Φ.property.2
  have hm : NatTrans.IsMonoidal (StrongBraidedFunctor.toNatTrans θ) := θ.hom.hom.isMonoidal
  have hm' : NatTrans.IsMonoidal (StrongBraidedFunctor.toNatTrans θ') := θ'.hom.hom.isMonoidal
  have key : StrongBraidedFunctor.toNatTrans θ = StrongBraidedFunctor.toNatTrans θ' := natTrans_ext h
  ext X
  exact congrArg (fun φ => φ.app X) key

variable (G C)

/-- **The universal property of the term model.** For every symmetric monoidal category `C`,
restriction along the inclusion of the generators is an equivalence from the strong symmetric
monoidal functors `FreeSymmetricMonoidalCategory G ⥤ C` to the functors `Discrete G ⥤ C`. -/
theorem isEquivalence_restrict_ι :
    (StrongBraidedFunctor.restrict (C := C) (ι G)).IsEquivalence := by
  let R := StrongBraidedFunctor.restrict (C := C) (ι G)
  have hfaith : R.Faithful := ⟨fun {Φ Ψ θ θ'} h =>
    hom_ext fun x => congrArg (fun φ : R.obj Φ ⟶ R.obj Ψ => φ.app ⟨x⟩) h⟩
  have hfull : R.Full := ⟨fun {Φ Ψ} η => by
    refine ⟨extendHom Φ Ψ fun x => η.app ⟨x⟩, ?_⟩
    ext ⟨x⟩
    rfl⟩
  have hess : R.EssSurj := ⟨fun P => by
    exact ⟨projectStrong fun x => P.obj ⟨x⟩, ⟨Discrete.natIso fun ⟨x⟩ => Iso.refl _⟩⟩⟩
  exact { }

end FreeSymmetricMonoidalCategory

end CategoryTheory
