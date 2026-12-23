/-
The monoidal structure of a square-zero extension.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SquareZero.Action
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SquareZero.Components

/-!
# The tensor product of a square-zero extension

The product of `(a, m)` and `(a', m')` is `(a ⊗ a', m ⊙ᵣ a' ⊞ m' ⊙ᵣ a)` and the unit is `(𝟙, 0)`.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalRightAction
open ZeroObject

noncomputable section

namespace FactorizationHomology.Bridge.SquareZero

variable {k : Type w} [CommRing k] {A M : Pr.{w, v, u} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
  [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M]

section Associator

variable (x y z : M.carrier) (a b c : A.carrier)

/-- The part in `M` of the associator of `(a, x)`, `(b, y)`, `(c, z)`, forwards. -/
def assocHom :
    (x ⊙ᵣ b ⊞ y ⊙ᵣ a) ⊙ᵣ c ⊞ z ⊙ᵣ (a ⊗ b) ⟶
      x ⊙ᵣ (b ⊗ c) ⊞ (y ⊙ᵣ c ⊞ z ⊙ᵣ b) ⊙ᵣ a :=
  biprod.desc
    (actDesc ((αᵣ x b c).inv ≫ biprod.inl)
      ((assocMid y a c).hom ≫ biprod.inl ⊵ᵣ a ≫ biprod.inr))
    ((assocLast z a b).hom ≫ biprod.inr ⊵ᵣ a ≫ biprod.inr)

/-- The part in `M` of the associator, backwards. -/
def assocInv :
    x ⊙ᵣ (b ⊗ c) ⊞ (y ⊙ᵣ c ⊞ z ⊙ᵣ b) ⊙ᵣ a ⟶
      (x ⊙ᵣ b ⊞ y ⊙ᵣ a) ⊙ᵣ c ⊞ z ⊙ᵣ (a ⊗ b) :=
  biprod.desc ((αᵣ x b c).hom ≫ biprod.inl ⊵ᵣ c ≫ biprod.inl)
    (actDesc ((assocMid y a c).inv ≫ biprod.inr ⊵ᵣ c ≫ biprod.inl)
      ((assocLast z a b).inv ≫ biprod.inr))

@[reassoc (attr := simp)]
theorem first_assocHom :
    (biprod.inl : x ⊙ᵣ b ⟶ x ⊙ᵣ b ⊞ y ⊙ᵣ a) ⊵ᵣ c ≫ biprod.inl ≫
        assocHom x y z a b c = (αᵣ x b c).inv ≫ biprod.inl := by
  simp [assocHom]

@[reassoc (attr := simp)]
theorem second_assocHom :
    (biprod.inr : y ⊙ᵣ a ⟶ x ⊙ᵣ b ⊞ y ⊙ᵣ a) ⊵ᵣ c ≫ biprod.inl ≫
        assocHom x y z a b c =
      (assocMid y a c).hom ≫ biprod.inl ⊵ᵣ a ≫ biprod.inr := by
  simp [assocHom]

omit [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A M] in
@[reassoc (attr := simp)]
theorem third_assocHom :
    biprod.inr ≫ assocHom x y z a b c =
      (assocLast z a b).hom ≫ biprod.inr ⊵ᵣ a ≫ biprod.inr := by
  simp [assocHom]

@[reassoc (attr := simp)]
theorem first_assocHom_action (d : A.carrier) :
    ((biprod.inl : x ⊙ᵣ b ⟶ x ⊙ᵣ b ⊞ y ⊙ᵣ a) ⊵ᵣ c) ⊵ᵣ d ≫ biprod.inl ⊵ᵣ d ≫
        assocHom x y z a b c ⊵ᵣ d = (αᵣ x b c).inv ⊵ᵣ d ≫ biprod.inl ⊵ᵣ d := by
  rw [← comp_actionHomLeft, ← comp_actionHomLeft, first_assocHom, comp_actionHomLeft]

@[reassoc (attr := simp)]
theorem second_assocHom_action (d : A.carrier) :
    ((biprod.inr : y ⊙ᵣ a ⟶ x ⊙ᵣ b ⊞ y ⊙ᵣ a) ⊵ᵣ c) ⊵ᵣ d ≫ biprod.inl ⊵ᵣ d ≫
        assocHom x y z a b c ⊵ᵣ d =
      (assocMid y a c).hom ⊵ᵣ d ≫ (biprod.inl ⊵ᵣ a) ⊵ᵣ d ≫ biprod.inr ⊵ᵣ d := by
  rw [← comp_actionHomLeft, ← comp_actionHomLeft, second_assocHom, comp_actionHomLeft,
    comp_actionHomLeft]

omit [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A M] in
@[reassoc (attr := simp)]
theorem first_assocInv :
    biprod.inl ≫ assocInv x y z a b c =
      (αᵣ x b c).hom ≫ biprod.inl ⊵ᵣ c ≫ biprod.inl := by
  simp [assocInv]

@[reassoc (attr := simp)]
theorem second_assocInv :
    (biprod.inl : y ⊙ᵣ c ⟶ y ⊙ᵣ c ⊞ z ⊙ᵣ b) ⊵ᵣ a ≫ biprod.inr ≫
        assocInv x y z a b c =
      (assocMid y a c).inv ≫ biprod.inr ⊵ᵣ c ≫ biprod.inl := by
  simp [assocInv]

@[reassoc (attr := simp)]
theorem third_assocInv :
    (biprod.inr : z ⊙ᵣ b ⟶ y ⊙ᵣ c ⊞ z ⊙ᵣ b) ⊵ᵣ a ≫ biprod.inr ≫
        assocInv x y z a b c = (assocLast z a b).inv ≫ biprod.inr := by
  simp [assocInv]

end Associator

omit [BraidedCategory A.carrier] in
/-- Morphisms out of the product of three pairs are determined on the three parts. -/
theorem tripleHom_ext {x y z : M.carrier} {c : A.carrier} {W : M.carrier}
    {f g : (x ⊞ y) ⊙ᵣ c ⊞ z ⟶ W}
    (h₁ : (biprod.inl : x ⟶ x ⊞ y) ⊵ᵣ c ≫ biprod.inl ≫ f =
      (biprod.inl : x ⟶ x ⊞ y) ⊵ᵣ c ≫ biprod.inl ≫ g)
    (h₂ : (biprod.inr : y ⟶ x ⊞ y) ⊵ᵣ c ≫ biprod.inl ≫ f =
      (biprod.inr : y ⟶ x ⊞ y) ⊵ᵣ c ≫ biprod.inl ≫ g)
    (h₃ : biprod.inr ≫ f = biprod.inr ≫ g) : f = g :=
  biprod.hom_ext' _ _ (actHom_ext h₁ h₂) h₃

/-- The tensor product, the unit and the constraints. -/
instance monoidalStruct : MonoidalCategoryStruct (SquareZero A M) where
  tensorObj X Y := ⟨X.fst ⊗ Y.fst, X.snd ⊙ᵣ Y.fst ⊞ Y.snd ⊙ᵣ X.fst⟩
  tensorHom f g := ⟨f.fst ⊗ₘ g.fst, biprod.map (f.snd ⊙ᵣₘ g.fst) (g.snd ⊙ᵣₘ f.fst)⟩
  whiskerLeft X _ _ g := ⟨X.fst ◁ g.fst, biprod.map (X.snd ⊴ᵣ g.fst) (g.snd ⊵ᵣ X.fst)⟩
  whiskerRight f Y := ⟨f.fst ▷ Y.fst, biprod.map (f.snd ⊵ᵣ Y.fst) (Y.snd ⊴ᵣ f.fst)⟩
  tensorUnit := ⟨𝟙_ A.carrier, 0⟩
  associator X Y Z := isoMk (α_ X.fst Y.fst Z.fst)
    { hom := assocHom X.snd Y.snd Z.snd X.fst Y.fst Z.fst
      inv := assocInv X.snd Y.snd Z.snd X.fst Y.fst Z.fst
      hom_inv_id := tripleHom_ext (by simp) (by simp) (by simp)
      inv_hom_id := biprod.hom_ext' _ _ (by simp)
        (actHom_ext (by simp) (by simp)) }
  leftUnitor X := isoMk (λ_ X.fst)
    { hom := biprod.desc 0 (ρᵣ X.snd).hom
      inv := (ρᵣ X.snd).inv ≫ biprod.inr
      hom_inv_id := biprod.hom_ext' _ _ ((isZero_zero_action X.fst).eq_of_src _ _) (by simp) }
  rightUnitor X := isoMk (ρ_ X.fst)
    { hom := biprod.desc (ρᵣ X.snd).hom 0
      inv := (ρᵣ X.snd).inv ≫ biprod.inl
      hom_inv_id := biprod.hom_ext' _ _ (by simp) ((isZero_zero_action X.fst).eq_of_src _ _) }

variable {X Y Z X' Y' : SquareZero A M}

@[simp]
theorem tensorObj_fst (X Y : SquareZero A M) : (X ⊗ Y).fst = X.fst ⊗ Y.fst :=
  rfl

@[simp]
theorem tensorObj_snd (X Y : SquareZero A M) :
    (X ⊗ Y).snd = (X.snd ⊙ᵣ Y.fst ⊞ Y.snd ⊙ᵣ X.fst) :=
  rfl

@[simp]
theorem tensorUnit_fst : (𝟙_ (SquareZero A M)).fst = 𝟙_ A.carrier :=
  rfl

@[simp]
theorem leftUnitor_hom_fst (X : SquareZero A M) : (λ_ X).hom.fst = (λ_ X.fst).hom :=
  rfl

@[simp]
theorem rightUnitor_hom_fst (X : SquareZero A M) : (ρ_ X).hom.fst = (ρ_ X.fst).hom :=
  rfl

@[simp]
theorem tensorHom_fst (f : X ⟶ X') (g : Y ⟶ Y') : (f ⊗ₘ g).fst = f.fst ⊗ₘ g.fst :=
  rfl

@[simp]
theorem tensorHom_snd (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g).snd = biprod.map (f.snd ⊙ᵣₘ g.fst) (g.snd ⊙ᵣₘ f.fst) :=
  rfl

@[simp]
theorem associator_hom_fst (X Y Z : SquareZero A M) :
    (α_ X Y Z).hom.fst = (α_ X.fst Y.fst Z.fst).hom :=
  rfl

@[simp]
theorem associator_hom_snd (X Y Z : SquareZero A M) :
    (α_ X Y Z).hom.snd = assocHom X.snd Y.snd Z.snd X.fst Y.fst Z.fst :=
  rfl

@[simp]
theorem leftUnitor_hom_snd (X : SquareZero A M) :
    (λ_ X).hom.snd = biprod.desc 0 (ρᵣ X.snd).hom :=
  rfl

@[simp]
theorem rightUnitor_hom_snd (X : SquareZero A M) :
    (ρ_ X).hom.snd = biprod.desc (ρᵣ X.snd).hom 0 :=
  rfl

@[simp]
theorem whiskerLeft_snd (X : SquareZero A M) (g : Y ⟶ Y') :
    (X ◁ g).snd = biprod.map (X.snd ⊴ᵣ g.fst) (g.snd ⊵ᵣ X.fst) :=
  rfl

@[simp]
theorem whiskerRight_snd (f : X ⟶ X') (Y : SquareZero A M) :
    (f ▷ Y).snd = biprod.map (f.snd ⊵ᵣ Y.fst) (Y.snd ⊴ᵣ f.fst) :=
  rfl

@[simp]
theorem associator_inv_snd (X Y Z : SquareZero A M) :
    (α_ X Y Z).inv.snd = assocInv X.snd Y.snd Z.snd X.fst Y.fst Z.fst :=
  rfl

omit [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A M] in
/-- The naturality of a middle part of the associator. -/
theorem assocMid_naturality {y y' : M.carrier} {a a' c c' : A.carrier} (f : y ⟶ y') (g : a ⟶ a')
    (h : c ⟶ c') :
    ((f ⊙ᵣₘ g) ⊙ᵣₘ h) ≫ (assocMid y' a' c').hom =
      (assocMid y a c).hom ≫ ((f ⊙ᵣₘ h) ⊙ᵣₘ g) := by
  rw [assocMid_hom, assocMid_hom, actionAssocIso_inv_naturality_assoc]
  simp only [Category.assoc]
  rw [← actionAssocIso_hom_naturality, ← id_actionHom, ← actionHom_comp_assoc,
    ← id_actionHom, ← actionHom_comp_assoc, BraidedCategory.braiding_naturality, Category.id_comp,
    Category.comp_id]

omit [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A M] in
/-- The naturality of a last part of the associator. -/
theorem assocLast_naturality {z z' : M.carrier} {a a' b b' : A.carrier} (f : z ⟶ z') (g : a ⟶ a')
    (h : b ⟶ b') :
    (f ⊙ᵣₘ (g ⊗ₘ h)) ≫ (assocLast z' a' b').hom =
      (assocLast z a b).hom ≫ ((f ⊙ᵣₘ h) ⊙ᵣₘ g) := by
  rw [assocLast_hom, assocLast_hom, Category.assoc, ← actionAssocIso_hom_naturality,
    ← id_actionHom, ← id_actionHom, ← actionHom_comp_assoc, ← actionHom_comp_assoc,
    BraidedCategory.braiding_naturality, Category.id_comp, Category.comp_id]

/-- The pentagon, in `M`. -/
theorem pentagon_snd (W X Y Z : SquareZero A M) :
    (((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom)).snd =
      ((α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom).snd := by
  refine biprod.hom_ext' _ _ (actHom_ext (actHom_ext₂ ?_ ?_) ?_) ?_
  all_goals simp [-comp_actionHomLeft, ← comp_actionHomLeft_assoc]
  all_goals simp [-actionHomLeft_tensor,
    actionHomLeft_assoc_inv_assoc, actionHomLeft_assocMid_assoc, actionHomLeft_assocLast_assoc]
  · exact (reassoc_of% pentagon_first W.snd X.fst Y.fst Z.fst) _
  · exact (reassoc_of% pentagon_second X.snd W.fst Y.fst Z.fst) _
  · exact (reassoc_of% pentagon_third Y.snd W.fst X.fst Z.fst) _
  · exact (reassoc_of% pentagon_last Z.snd W.fst X.fst Y.fst) _

/-- The square-zero extension is monoidal. -/
instance monoidal : MonoidalCategory (SquareZero A M) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => hom_ext (id_tensorHom_id _ _)
      (biprod.hom_ext' _ _ (by simp) (by simp)))
    (id_tensorHom := fun X _ _ f => hom_ext (id_tensorHom _ _)
      (congrArg₂ biprod.map (id_actionHom _ _) (actionHom_id _ _)))
    (tensorHom_id := fun f Y => hom_ext (tensorHom_id _ _)
      (congrArg₂ biprod.map (actionHom_id _ _) (id_actionHom _ _)))
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => hom_ext (tensorHom_comp_tensorHom _ _ _ _)
      (biprod.hom_ext' _ _ (by simp) (by simp)))
    (associator_naturality := fun f₁ f₂ f₃ => hom_ext (associator_naturality _ _ _)
      (tripleHom_ext (by simp [← actionAssocIso_inv_naturality_assoc])
        (by simp [reassoc_of% assocMid_naturality]) (by simp [reassoc_of% assocLast_naturality])))
    (leftUnitor_naturality := fun f => hom_ext (by simp)
      (biprod.hom_ext' _ _ ((isZero_zero_action _).eq_of_src _ _) (by simp)))
    (rightUnitor_naturality := fun f => hom_ext (by simp)
      (biprod.hom_ext' _ _ (by simp) ((isZero_zero_action _).eq_of_src _ _)))
    (pentagon := fun W X Y Z => hom_ext (by simp) (pentagon_snd W X Y Z))
    (triangle := fun X Y => hom_ext (by simp)
      (tripleHom_ext (by simp [← comp_actionHomLeft_assoc, -comp_actionHomLeft])
        (((actionRight M.carrier Y.fst).map_isZero (isZero_zero_action X.fst)).eq_of_src _ _)
        (by simp [← comp_actionHomLeft_assoc, -comp_actionHomLeft, reassoc_of% triangle_last])))

end FactorizationHomology.Bridge.SquareZero
