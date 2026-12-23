/-
Isomorphisms of monoidal functors that are given on states.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.CategoryTheory.Monoidal.Free.Basic

/-!
# Isomorphisms of monoidal functors that are given on states

Let `F` and `G` be monoidal functors on a category `C` in which objects have right duals.  A family
of isomorphisms `F(X) ≅ G(X)` which respects the monoidal structures and carries the image `F(m)` of
every morphism `m` out of the unit to `G(m)` is natural for all morphisms.

## Main results

* `ComplementaryLemmas.eq_of_coevaluation_comp`: a morphism out of an object with a dual is determined by
  its composite with the coevaluation.
* `ComplementaryLemmas.map_comp_eq_of_states`: naturality for a morphism, from two states.
* `ComplementaryLemmas.exists_isMonoidal_of_states`: a family of isomorphisms at the objects with a given
  property, extended to their tensor products, comes from a monoidal natural isomorphism as soon as
  it respects the states.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace ComplementaryLemmas

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- Two morphisms out of an object `X` with a right dual `Y` are equal if they agree after the
coevaluation of `(X, Y)`. -/
theorem eq_of_coevaluation_comp {X Y Z : D} [ExactPairing X Y] {u v : X ⟶ Z}
    (h : η_ X Y ≫ u ▷ Y = η_ X Y ≫ v ▷ Y) : u = v := by
  have key : ∀ w : X ⟶ Z, w = (λ_ X).inv ≫ (η_ X Y ≫ w ▷ Y) ▷ X ≫ (α_ Z Y X).hom ≫
      Z ◁ ε_ X Y ≫ (ρ_ Z).hom := by
    intro w
    rw [comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      ExactPairing.evaluation_coevaluation_assoc]
    simp
  rw [key u, key v, h]

variable (F G : C ⥤ D) [F.Monoidal] [G.Monoidal]

/-- Let `Y` be a right dual of `X` in `C`, and let `a`, `a'` and `b` be morphisms from `F` to `G`
at `X`, `Y` and `Z`, with `a'` an isomorphism.  If `a ⊗ a'` carries the state of the coevaluation
under `F` to that under `G`, and `b ⊗ a'` does so for the coevaluation followed by `f : X ⟶ Z`, then
`a` and `b` are natural for `f`. -/
theorem map_comp_eq_of_states {X Y Z : C} [ExactPairing X Y] (f : X ⟶ Z) (a : F.obj X ⟶ G.obj X)
    (a' : F.obj Y ≅ G.obj Y) (b : F.obj Z ⟶ G.obj Z)
    (h : ε F ≫ F.map (η_ X Y) ≫ δ F X Y ≫ (a ⊗ₘ a'.hom) = ε G ≫ G.map (η_ X Y) ≫ δ G X Y)
    (hf : ε F ≫ F.map (η_ X Y ≫ f ▷ Y) ≫ δ F Z Y ≫ (b ⊗ₘ a'.hom) =
      ε G ≫ G.map (η_ X Y ≫ f ▷ Y) ≫ δ G Z Y) :
    F.map f ≫ b = a ≫ G.map f := by
  let _ := Functor.Monoidal.mapExactPairing F X Y
  refine eq_of_coevaluation_comp (Y := F.obj Y) ?_
  rw [← cancel_mono (G.obj Z ◁ a'.hom)]
  have hc : η_ (F.obj X) (F.obj Y) = ε F ≫ F.map (η_ X Y) ≫ δ F X Y := rfl
  have hl : ε F ≫ F.map (η_ X Y ≫ f ▷ Y) ≫ δ F Z Y ≫ (b ⊗ₘ a'.hom) =
      (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ (F.map f ≫ b) ▷ F.obj Y ≫ G.obj Z ◁ a'.hom := by
    rw [F.map_comp, tensorHom_def]
    simp only [Category.assoc, comp_whiskerRight, δ_natural_left_assoc]
  have hr : ε G ≫ G.map (η_ X Y ≫ f ▷ Y) ≫ δ G Z Y =
      (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ (a ≫ G.map f) ▷ F.obj Y ≫ G.obj Z ◁ a'.hom := by
    have h' := h =≫ (G.map f ▷ G.obj Y)
    simp only [Category.assoc] at h'
    rw [G.map_comp, Category.assoc, ← δ_natural_left, ← h', tensorHom_def]
    simp only [Category.assoc, comp_whiskerRight, whisker_exchange]
  rw [hc]
  simp only [Category.assoc] at hl hr ⊢
  rw [← hl, ← hr, hf]

section Products

variable {P : C → Prop}

/-- The tensor product of objects with the property `P`, with the brackets of the formal product. -/
abbrev productObj (w : FreeMonoidalCategory {X : C // P X}) : C :=
  FreeMonoidalCategory.projectObj (·.1) w

/-- Isomorphisms `a` from `F` to `G` at the objects with the property `P`, extended to their tensor
products: on a product the extension is the tensor product, up to the structure isomorphisms of the
functors. -/
def productIso (a : ∀ X, P X → (F.obj X ≅ G.obj X)) :
    ∀ w : FreeMonoidalCategory {X : C // P X}, F.obj (productObj w) ≅ G.obj (productObj w)
  | .of X => a X.1 X.2
  | .unit => (Functor.Monoidal.εIso F).symm ≪≫ Functor.Monoidal.εIso G
  | .tensor w w' => (Functor.Monoidal.μIso F _ _).symm ≪≫ (productIso a w ⊗ᵢ productIso a w') ≪≫
      Functor.Monoidal.μIso G _ _

variable {F G} {a : ∀ X, P X → (F.obj X ≅ G.obj X)}

/-- If the extension of `a` carries the states of `F` to those of `G`, then it is natural for the
morphisms between products, provided every object has a right dual and is isomorphic to a product of
objects with the property `P`. -/
theorem productIso_naturality [RightRigidCategory C]
    (hP : ∀ X : C, ∃ w : FreeMonoidalCategory {X : C // P X}, Nonempty (X ≅ productObj w))
    (ha : ∀ (w : FreeMonoidalCategory {X : C // P X}) (m : 𝟙_ C ⟶ productObj w),
      ε F ≫ F.map m ≫ (productIso F G a w).hom = ε G ≫ G.map m)
    (w w' : FreeMonoidalCategory {X : C // P X}) (f : productObj w ⟶ productObj w') :
    F.map f ≫ (productIso F G a w').hom = (productIso F G a w).hom ≫ G.map f := by
  obtain ⟨v, ⟨i⟩⟩ := hP (productObj w)ᘁ
  let _ : ExactPairing (productObj w) (productObj v) := exactPairingCongrRight i.symm
  have key : ∀ (z : FreeMonoidalCategory {X : C // P X}) (m : 𝟙_ C ⟶ productObj z ⊗ productObj v),
      ε F ≫ F.map m ≫ δ F _ _ ≫ ((productIso F G a z).hom ⊗ₘ (productIso F G a v).hom) =
        ε G ≫ G.map m ≫ δ G _ _ := by
    intro z m
    have h := ha (.tensor z v) m =≫ δ G _ _
    change (ε F ≫ F.map m ≫ δ F _ _ ≫ ((productIso F G a z).hom ⊗ₘ (productIso F G a v).hom) ≫
      μ G _ _) ≫ δ G _ _ = (ε G ≫ G.map m) ≫ δ G _ _ at h
    simpa using h
  exact map_comp_eq_of_states F G f _ (productIso F G a v) _ (key w _) (key w' _)

/-- If the extension of `a` carries the states of `F` to those of `G`, then it comes from a monoidal
natural isomorphism of `F` with `G`, provided every object has a right dual and is isomorphic to a
product of objects with the property `P`. -/
theorem exists_isMonoidal_of_states [RightRigidCategory C]
    (hP : ∀ X : C, ∃ w : FreeMonoidalCategory {X : C // P X}, Nonempty (X ≅ productObj w))
    (ha : ∀ (w : FreeMonoidalCategory {X : C // P X}) (m : 𝟙_ C ⟶ productObj w),
      ε F ≫ F.map m ≫ (productIso F G a w).hom = ε G ≫ G.map m) :
    ∃ φ : F ≅ G, NatTrans.IsMonoidal φ.hom ∧
      ∀ w : FreeMonoidalCategory {X : C // P X}, φ.app (productObj w) = productIso F G a w := by
  have nat := productIso_naturality hP ha
  choose w hw using hP
  let i (X : C) : X ≅ productObj (w X) := (hw X).some
  let φ : F ≅ G := NatIso.ofComponents
    (fun X => F.mapIso (i X) ≪≫ productIso F G a (w X) ≪≫ (G.mapIso (i X)).symm) fun {X Y} f => by
      have h := nat (w X) (w Y) ((i X).inv ≫ f ≫ (i Y).hom)
      simp only [Functor.map_comp, Category.assoc] at h
      have h' := F.map (i X).hom ≫= h =≫ G.map (i Y).inv
      simpa using h'
  have happ : ∀ (v : FreeMonoidalCategory {X : C // P X}) (X : C) (j : X ≅ productObj v),
      φ.hom.app X = F.map j.hom ≫ (productIso F G a v).hom ≫ G.map j.inv := by
    intro v X j
    have h := nat (w X) v ((i X).inv ≫ j.hom)
    simp only [Functor.map_comp, Category.assoc] at h
    have h' := F.map (i X).hom ≫= h =≫ G.map j.inv
    simpa [φ] using h'.symm
  refine ⟨φ, ⟨?_, fun X Y => ?_⟩, fun v => Iso.ext ?_⟩
  · have h : φ.hom.app (𝟙_ C) = F.map (𝟙 _) ≫ (η F ≫ ε G) ≫ G.map (𝟙 _) :=
      happ .unit (𝟙_ C) (Iso.refl _)
    rw [h]
    simp
  · have h : φ.hom.app (X ⊗ Y) = F.map ((i X).hom ⊗ₘ (i Y).hom) ≫ (δ F _ _ ≫
        ((productIso F G a (w X)).hom ⊗ₘ (productIso F G a (w Y)).hom) ≫ μ G _ _) ≫
          G.map ((i X).inv ⊗ₘ (i Y).inv) := happ (.tensor (w X) (w Y)) (X ⊗ Y) (i X ⊗ᵢ i Y)
    rw [h, happ (w X) X (i X), happ (w Y) Y (i Y), ← tensorHom_comp_tensorHom,
      ← tensorHom_comp_tensorHom]
    simp only [Category.assoc, μ_natural]
    rw [← μ_natural_assoc, Functor.Monoidal.μ_δ_assoc]
  · simpa using happ v (productObj v) (Iso.refl _)

end Products

end ComplementaryLemmas
