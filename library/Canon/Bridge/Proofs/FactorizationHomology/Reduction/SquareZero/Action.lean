/-
A cocontinuous right action and biproducts.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SquareZero.Basic
import Canon.CategoryTheory.Monoidal.Module.Presentable
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The action on biproducts

For a right module category in `Pr k` the action is additive, linear and cocontinuous in each
variable.  So a morphism out of `(x ⊞ y) ⊙ᵣ c` is a pair of morphisms out of `x ⊙ᵣ c` and
`y ⊙ᵣ c`, and an action on a zero object is zero.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalRightAction

noncomputable section

namespace FactorizationHomology.Bridge.SquareZero

variable {k : Type w} [CommRing k] {A M : Pr.{w, v, u} k}

instance hasBinaryBiproducts_part (C : Pr.{w, v, u} k) : HasBinaryBiproducts C.carrier :=
  haveI : HasColimitsOfSize.{0, 0} C.carrier := hasColimitsOfSizeShrink.{0, 0, v, v} C.carrier
  HasBinaryBiproducts.of_hasBinaryCoproducts

variable [MonoidalCategory A.carrier] [Pr.IsTensorCategory k A]

instance monoidalPreadditive_part : MonoidalPreadditive A.carrier :=
  have hl : ∀ X : A.carrier, (tensorLeft X).Additive := fun X =>
    (Pr.IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).1 X |>.choose
  have hr : ∀ X : A.carrier, (tensorRight X).Additive := fun X =>
    (Pr.IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).2 X |>.choose
  { whiskerLeft_zero := fun {X _ _} => haveI := hl X; (tensorLeft X).map_zero _ _
    zero_whiskerRight := fun {X _ _} => haveI := hr X; (tensorRight X).map_zero _ _
    whiskerLeft_add := fun {X _ _} f g => (hl X).map_add (f := f) (g := g)
    add_whiskerRight := fun {X _ _} f g => (hr X).map_add (f := f) (g := g) }

variable [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M]

instance additive_actionLeft (m : M.carrier) : (actionLeft A.carrier m).Additive :=
  (Pr.IsRightModuleCategory.isBilinearCocontinuous_rightAction (k := k) (A := A) (M := M)).1 m
    |>.choose

instance additive_actionRight (a : A.carrier) : (actionRight M.carrier a).Additive :=
  (Pr.IsRightModuleCategory.isBilinearCocontinuous_rightAction (k := k) (A := A) (M := M)).2 a
    |>.choose

theorem add_actionHomLeft {x y : M.carrier} (f g : x ⟶ y) (c : A.carrier) :
    (f + g) ⊵ᵣ c = f ⊵ᵣ c + g ⊵ᵣ c :=
  (actionRight M.carrier c).map_add

@[simp]
theorem zero_actionHomLeft {x y : M.carrier} (c : A.carrier) :
    (0 : x ⟶ y) ⊵ᵣ c = 0 :=
  (actionRight M.carrier c).map_zero _ _

@[simp]
theorem actionHomRight_zero (m : M.carrier) {a b : A.carrier} :
    m ⊴ᵣ (0 : a ⟶ b) = 0 :=
  (actionLeft A.carrier m).map_zero _ _

open ZeroObject in
/-- Acting on the zero object gives a zero object. -/
theorem isZero_zero_action (c : A.carrier) : IsZero ((0 : M.carrier) ⊙ᵣ c) := by
  rw [IsZero.iff_id_eq_zero, ← id_actionHomLeft, (isZero_zero M.carrier).eq_of_src (𝟙 _) 0,
    zero_actionHomLeft]

variable {x y : M.carrier} {c : A.carrier} {W : M.carrier}

/-- A morphism out of the action on a biproduct. -/
def actDesc (f : x ⊙ᵣ c ⟶ W) (g : y ⊙ᵣ c ⟶ W) : (x ⊞ y) ⊙ᵣ c ⟶ W :=
  biprod.fst ⊵ᵣ c ≫ f + biprod.snd ⊵ᵣ c ≫ g

@[reassoc (attr := simp)]
theorem inl_actDesc (f : x ⊙ᵣ c ⟶ W) (g : y ⊙ᵣ c ⟶ W) :
    (biprod.inl : x ⟶ x ⊞ y) ⊵ᵣ c ≫ actDesc f g = f := by
  simp [actDesc, ← comp_actionHomLeft_assoc]

@[reassoc (attr := simp)]
theorem inr_actDesc (f : x ⊙ᵣ c ⟶ W) (g : y ⊙ᵣ c ⟶ W) :
    (biprod.inr : y ⟶ x ⊞ y) ⊵ᵣ c ≫ actDesc f g = g := by
  simp [actDesc, ← comp_actionHomLeft_assoc]

omit [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A M] in
@[reassoc (attr := simp)]
theorem inl_actionHom_map {x' y' : M.carrier} {c' : A.carrier} (p : x ⟶ x') (q : y ⟶ y')
    (h : c ⟶ c') :
    (biprod.inl : x ⟶ x ⊞ y) ⊵ᵣ c ≫ (biprod.map p q ⊙ᵣₘ h) =
      (p ⊙ᵣₘ h) ≫ biprod.inl ⊵ᵣ c' := by
  simp [← actionHom_id, ← actionHom_comp]

omit [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A M] in
@[reassoc (attr := simp)]
theorem inr_actionHom_map {x' y' : M.carrier} {c' : A.carrier} (p : x ⟶ x') (q : y ⟶ y')
    (h : c ⟶ c') :
    (biprod.inr : y ⟶ x ⊞ y) ⊵ᵣ c ≫ (biprod.map p q ⊙ᵣₘ h) =
      (q ⊙ᵣₘ h) ≫ biprod.inr ⊵ᵣ c' := by
  simp [← actionHom_id, ← actionHom_comp]

/-- Morphisms out of the action on a biproduct are determined on the two parts. -/
theorem actHom_ext {f g : (x ⊞ y) ⊙ᵣ c ⟶ W}
    (h₁ : (biprod.inl : x ⟶ x ⊞ y) ⊵ᵣ c ≫ f = (biprod.inl : x ⟶ x ⊞ y) ⊵ᵣ c ≫ g)
    (h₂ : (biprod.inr : y ⟶ x ⊞ y) ⊵ᵣ c ≫ f = (biprod.inr : y ⟶ x ⊞ y) ⊵ᵣ c ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← id_actionHomLeft, ← biprod.total,
    add_actionHomLeft]
  simp [h₁, h₂]

variable {z : M.carrier} {d : A.carrier}

/-- Morphisms out of a repeated action on a biproduct are determined on the two parts. -/
theorem actHom_ext₂ {f g : ((x ⊞ y) ⊙ᵣ c) ⊙ᵣ d ⟶ W}
    (h₁ : ((biprod.inl : x ⟶ x ⊞ y) ⊵ᵣ c) ⊵ᵣ d ≫ f = ((biprod.inl : x ⟶ x ⊞ y) ⊵ᵣ c) ⊵ᵣ d ≫ g)
    (h₂ : ((biprod.inr : y ⟶ x ⊞ y) ⊵ᵣ c) ⊵ᵣ d ≫ f = ((biprod.inr : y ⟶ x ⊞ y) ⊵ᵣ c) ⊵ᵣ d ≫ g) :
    f = g := by
  have h : 𝟙 (((x ⊞ y) ⊙ᵣ c) ⊙ᵣ d) =
      (biprod.fst ⊵ᵣ c) ⊵ᵣ d ≫ ((biprod.inl : x ⟶ x ⊞ y) ⊵ᵣ c) ⊵ᵣ d +
        (biprod.snd ⊵ᵣ c) ⊵ᵣ d ≫ ((biprod.inr : y ⟶ x ⊞ y) ⊵ᵣ c) ⊵ᵣ d := by
    simp only [← comp_actionHomLeft, ← add_actionHomLeft, biprod.total, id_actionHomLeft]
  rw [← Category.id_comp f, ← Category.id_comp g, h]
  simp [h₁, h₂]

end FactorizationHomology.Bridge.SquareZero
