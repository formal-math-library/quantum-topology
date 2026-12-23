/-
Bimodules over monoids in sets and endomorphisms of bimodules over trivial algebras.
-/
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Bimodules over monoids in sets

* `MonoidBimodules.monHom φ`: a homomorphism of monoids as a map of algebras in sets.
* `MonoidBimodules.tensorClass P Q`: the classes of pairs in a tensor product of bimodules,
  with the actions on them.
* `MonoidBimodules.endOfUnit P f`: an endomorphism of the object of a bimodule over trivial
  algebras as an endomorphism of the bimodule.
-/

universe v u

open CategoryTheory Limits MonoidalCategory MonObj

noncomputable section

namespace MonoidBimodules

/-- A monoid as an algebra in sets. -/
abbrev monOf (M : Type) [Monoid M] : Mon (Type) where
  X := M
  mon :=
    { one := ↾fun _ => (1 : M)
      mul := ↾fun p : M × M => p.1 * p.2
      one_mul := by ext ⟨⟨⟩, x⟩; exact _root_.one_mul x
      mul_one := by ext ⟨x, ⟨⟩⟩; exact _root_.mul_one x
      mul_assoc := by ext ⟨⟨x, y⟩, z⟩; exact _root_.mul_assoc x y z }

/-- A homomorphism of monoids as a map of algebras in sets. -/
def monHom {M N : Type} [Monoid M] [Monoid N] (φ : M →* N) : monOf M ⟶ monOf N :=
  Mon.Hom.mk' (↾fun x => φ x) (by ext ⟨⟩; exact map_one φ)
    (by ext ⟨x, y⟩; exact map_mul φ x y)

/-- In a braided category tensoring on the right preserves the colimits that tensoring on
the left preserves. -/
theorem preservesColimits_tensorRight {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] (X : C) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

attribute [local instance] preservesColimits_tensorRight

variable {R S T : Mon (Type)}

/-- The class of a pair in a tensor product of bimodules in sets. -/
def tensorClass (P : Bimod R S) (Q : Bimod S T) (p : P.X × Q.X) : (P.tensorBimod Q).X :=
  coequalizer.π (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft) p

/-- The right action on the first entry moves to the left action on the second. -/
theorem tensorClass_balanced (P : Bimod R S) (Q : Bimod S T) (x : P.X) (s : S.X) (y : Q.X) :
    tensorClass P Q (P.actRight (x, s), y) = tensorClass P Q (x, Q.actLeft (s, y)) :=
  congrArg (fun f => f (((x, s), y) : (P.X × S.X) × Q.X)) (coequalizer.condition
    (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft))

/-- A balanced function of pairs descends to the tensor product. -/
theorem exists_desc (P : Bimod R S) (Q : Bimod S T) {Z : Type} (f : P.X × Q.X → Z)
    (h : ∀ (x : P.X) (s : S.X) (y : Q.X), f (P.actRight (x, s), y) = f (x, Q.actLeft (s, y))) :
    ∃ d : (P.tensorBimod Q).X → Z, ∀ p, d (tensorClass P Q p) = f p := by
  have hf : (P.actRight ▷ Q.X) ≫ ↾f = ((α_ P.X S.X Q.X).hom ≫ P.X ◁ Q.actLeft) ≫ ↾f := by
    ext ⟨⟨x, s⟩, y⟩
    exact h x s y
  exact ⟨fun z => coequalizer.desc (↾f) hf z, fun p =>
    congrArg (fun g : P.X ⊗ Q.X ⟶ Z => g p) (coequalizer.π_desc (↾f) hf)⟩

/-- The left action on classes. -/
theorem actLeft_tensorClass (P : Bimod R S) (Q : Bimod S T) (r : R.X) (x : P.X) (y : Q.X) :
    (P.tensorBimod Q).actLeft (r, tensorClass P Q (x, y)) =
      tensorClass P Q (P.actLeft (r, x), y) :=
  congrArg (fun f => f ((r, (x, y)) : R.X × (P.X × Q.X)))
    (Bimod.TensorBimod.whiskerLeft_π_actLeft P Q)

/-- The right action on classes. -/
theorem actRight_tensorClass (P : Bimod R S) (Q : Bimod S T) (x : P.X) (y : Q.X) (t : T.X) :
    (P.tensorBimod Q).actRight (tensorClass P Q (x, y), t) =
      tensorClass P Q (x, Q.actRight (y, t)) :=
  congrArg (fun f => f (((x, y), t) : (P.X × Q.X) × T.X))
    (Bimod.TensorBimod.π_tensor_id_actRight P Q)

/-- A map in the first entry on classes. -/
theorem whiskerRight_tensorClass {P P' : Bimod R S} (f : P ⟶ P') (Q : Bimod S T) (x : P.X)
    (y : Q.X) :
    (Bimod.whiskerRight f Q).hom (tensorClass P Q (x, y)) = tensorClass P' Q (f.hom x, y) := by
  have h : coequalizer.π (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft) ≫
      (Bimod.whiskerRight f Q).hom =
      f.hom ▷ Q.X ≫ coequalizer.π (P'.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P'.X ◁ Q.actLeft) :=
    ι_colimMap _ _
  exact congrArg (fun g : P.X ⊗ Q.X ⟶ (P'.tensorBimod Q).X => g (x, y)) h

/-- A map in the second entry on classes. -/
theorem whiskerLeft_tensorClass (P : Bimod R S) {Q Q' : Bimod S T} (g : Q ⟶ Q') (x : P.X)
    (y : Q.X) :
    (Bimod.whiskerLeft P g).hom (tensorClass P Q (x, y)) = tensorClass P Q' (x, g.hom y) := by
  have h : coequalizer.π (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft) ≫
      (Bimod.whiskerLeft P g).hom =
      P.X ◁ g.hom ≫ coequalizer.π (P.actRight ▷ Q'.X) ((α_ _ _ _).hom ≫ P.X ◁ Q'.actLeft) :=
    ι_colimMap _ _
  exact congrArg (fun f : P.X ⊗ Q.X ⟶ (P.tensorBimod Q').X => f (x, y)) h

/-- A map of bimodules commutes with the left action. -/
theorem hom_actLeft {P P' : Bimod R S} (e : P ⟶ P') (r : R.X) (x : P.X) :
    e.hom (P.actLeft (r, x)) = P'.actLeft (r, e.hom x) :=
  congrArg (fun f => f ((r, x) : R.X × P.X)) e.left_act_hom

/-- A map of bimodules commutes with the right action. -/
theorem hom_actRight {P P' : Bimod R S} (e : P ⟶ P') (x : P.X) (s : S.X) :
    e.hom (P.actRight (x, s)) = P'.actRight (e.hom x, s) :=
  congrArg (fun f => f ((x, s) : P.X × S.X)) e.right_act_hom

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]

/-- An endomorphism of the object of a bimodule over the trivial algebras, as an endomorphism
of the bimodule. -/
def endOfUnit (P : Bimod (Mon.trivial 𝒞) (Mon.trivial 𝒞)) (f : P.X ⟶ P.X) : P ⟶ P where
  hom := f
  left_act_hom := by
    have h : P.actLeft = (λ_ P.X).hom :=
      ((Category.id_comp _).symm.trans (congrArg (· ≫ P.actLeft) (id_whiskerRight _ _).symm)).trans
        P.one_actLeft
    rw [h]
    exact (leftUnitor_naturality f).symm
  right_act_hom := by
    have h : P.actRight = (ρ_ P.X).hom :=
      ((Category.id_comp _).symm.trans (congrArg (· ≫ P.actRight) (whiskerLeft_id _ _).symm)).trans
        P.actRight_one
    rw [h]
    exact (rightUnitor_naturality f).symm

/-- Endomorphisms of the unit object commute. -/
theorem unit_end_comm (a b : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) : a ≫ b = b ≫ a := by
  have h := whisker_exchange a b
  simp only [whiskerRight_id, id_whiskerLeft, unitors_equal, unitors_inv_equal, Category.assoc,
    Iso.inv_hom_id_assoc, cancel_epi] at h
  exact ((cancel_mono (ρ_ (𝟙_ 𝒞)).inv).1 (by simpa only [Category.assoc] using h)).symm

end MonoidBimodules

end
