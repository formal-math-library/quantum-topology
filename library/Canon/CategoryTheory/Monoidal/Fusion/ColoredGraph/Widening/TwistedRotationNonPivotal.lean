import Canon.CategoryTheory.Monoidal.Fusion.ColoredGraph


noncomputable section

open CategoryTheory MonoidalCategory

namespace WideningProbe.TwistedRotationNonPivotal

def RankOne (_k : Type) : Type := Unit

variable (k : Type) [Field k]

instance : Category (RankOne k) where
  Hom _ _ := k
  id _ := (1 : k)
  comp f g := (f * g : k)
  id_comp f := one_mul (M := k) f
  comp_id f := mul_one (M := k) f
  assoc f g h := mul_assoc (G := k) f g h

instance : MonoidalCategory (RankOne k) where
  tensorObj _ _ := ()
  whiskerLeft := fun _ {_ _} f => f
  whiskerRight := fun {_ _} f _ => f
  tensorHom := fun {_ _ _ _} f g => (f * g : k)
  tensorUnit := ()
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := mul_one (1 : k)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    show (f₁ * f₂ : k) * (g₁ * g₂) = (f₁ * g₁) * (f₂ * g₂)
    ring
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    show (f₁ * f₂ * f₃ : k) * 1 = 1 * (f₁ * (f₂ * f₃))
    ring
  leftUnitor_naturality f := by
    show (f : k) * 1 = 1 * f
    ring
  rightUnitor_naturality f := by
    show (f : k) * 1 = 1 * f
    ring
  pentagon _ _ _ _ := by
    show (1 : k) * (1 * 1) = 1 * 1
    ring
  triangle _ _ := by
    show (1 : k) * 1 = 1
    ring

instance : Preadditive (RankOne k) where
  homGroup _ _ := inferInstanceAs (AddCommGroup k)
  add_comp _ _ _ f f' g := add_mul (R := k) f f' g
  comp_add _ _ _ f g g' := mul_add (R := k) f g g'

instance : Linear k (RankOne k) where
  homModule _ _ := inferInstanceAs (Module k k)
  smul_comp _ _ _ r f g := smul_mul_assoc (β := k) r f g
  comp_smul _ _ _ f r g := mul_smul_comm (α := k) r f g

instance : MonoidalPreadditive (RankOne k) where
  whiskerLeft_zero := by intros; rfl
  zero_whiskerRight := by intros; rfl
  whiskerLeft_add := by intros; rfl
  add_whiskerRight := by intros; rfl

instance : MonoidalLinear k (RankOne k) where
  whiskerLeft_smul := by intros; rfl
  smul_whiskerRight := by intros; rfl

@[reducible] def rankOneExactPairing (X : RankOne k) : ExactPairing X X where
  coevaluation' := (1 : k)
  evaluation' := (1 : k)
  coevaluation_evaluation' := by
    show (1 : k) * (1 * 1) = 1 * 1
    simp only [mul_one]
  evaluation_coevaluation' := by
    show (1 : k) * (1 * 1) = 1 * 1
    simp only [mul_one]

instance : LeftRigidCategory (RankOne k) where
  leftDual := fun X => { leftDual := X, exact := rankOneExactPairing k X }

def one : RankOne ℚ := ()

def pTwo : one ≅ ᘁ(ᘁone : RankOne ℚ) where
  hom := (2 : ℚ)
  inv := (1 / 2 : ℚ)
  hom_inv_id := by
    show (2 : ℚ) * (1 / 2) = 1
    norm_num
  inv_hom_id := by
    show (1 / 2 : ℚ) * 2 = 1
    norm_num

def toQ {X Y : RankOne ℚ} (f : X ⟶ Y) : ℚ := f

theorem toQ_comp {X Y Z : RankOne ℚ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toQ (f ≫ g) = toQ f * toQ g := rfl

theorem toQ_whiskerLeft (X : RankOne ℚ) {Y Z : RankOne ℚ} (f : Y ⟶ Z) :
    toQ (X ◁ f) = toQ f := rfl

theorem toQ_whiskerRight {Y Z : RankOne ℚ} (f : Y ⟶ Z) (X : RankOne ℚ) :
    toQ (f ▷ X) = toQ f := rfl

theorem toQ_id (X : RankOne ℚ) : toQ (𝟙 X) = 1 := rfl
theorem toQ_associator_hom (X Y Z : RankOne ℚ) : toQ (α_ X Y Z).hom = 1 := rfl
theorem toQ_associator_inv (X Y Z : RankOne ℚ) : toQ (α_ X Y Z).inv = 1 := rfl
theorem toQ_leftUnitor_hom (X : RankOne ℚ) : toQ (λ_ X).hom = 1 := rfl
theorem toQ_leftUnitor_inv (X : RankOne ℚ) : toQ (λ_ X).inv = 1 := rfl
theorem toQ_rightUnitor_hom (X : RankOne ℚ) : toQ (ρ_ X).hom = 1 := rfl
theorem toQ_rightUnitor_inv (X : RankOne ℚ) : toQ (ρ_ X).inv = 1 := rfl
theorem toQ_coev (X : RankOne ℚ) : toQ (η_ (ᘁX : RankOne ℚ) X) = 1 := rfl
theorem toQ_ev (X : RankOne ℚ) : toQ (ε_ (ᘁX : RankOne ℚ) X) = 1 := rfl

theorem toQ_tensorListAppendIso : ∀ l l' : List (RankOne ℚ),
    toQ (tensorListAppendIso l l').hom = 1 ∧ toQ (tensorListAppendIso l l').inv = 1
  | [], _ => ⟨rfl, rfl⟩
  | [_], [] => ⟨rfl, rfl⟩
  | [_], _ :: _ => ⟨rfl, rfl⟩
  | a :: b :: l, l' => by
    obtain ⟨h1, h2⟩ := toQ_tensorListAppendIso (b :: l) l'
    rw [tensorListAppendIso]
    refine ⟨?_, ?_⟩
    · change toQ (tensorListAppendIso (b :: l) l').hom * 1 = 1
      rw [h1, mul_one]
    · change (1 : ℚ) * toQ (tensorListAppendIso (b :: l) l').inv = 1
      rw [h2, mul_one]

theorem toQ_tensorUnit_β_inv (U : RankOne ℚ) :
    toQ ((𝟙_ (Center (RankOne ℚ))).2.β U).inv = 1 := by
  show (1 : ℚ) * 1 = 1
  norm_num

def unitCoupon : TwistedMultiplicitySpace (𝟙_ (Center (RankOne ℚ))) ([] ++ [one]) := (1 : ℚ)

theorem twistedMultiplicityRotation_pTwo :
    toQ (twistedMultiplicityRotation ℚ (𝟙_ (Center (RankOne ℚ))) [] one pTwo unitCoupon) =
      1 / 2 := by
  have hφ : toQ unitCoupon = 1 := rfl
  have hp : toQ pTwo.inv = 1 / 2 := rfl
  simp only [twistedMultiplicityRotation, rotateMultiplicity, LinearMap.coe_mk, AddHom.coe_mk,
    toQ_comp, toQ_whiskerLeft, toQ_whiskerRight, toQ_associator_hom, toQ_associator_inv,
    toQ_leftUnitor_inv, toQ_rightUnitor_hom, toQ_coev, toQ_ev, (toQ_tensorListAppendIso _ _).1,
    (toQ_tensorListAppendIso _ _).2, toQ_tensorUnit_β_inv, hφ, hp]
  show (1 : ℚ) * (1 * (1 * 1 * (1 * (1 * 1))) * (1 / 2 * 1)) * (1 * (1 * (1 * (1 * 1)))) = 1 / 2
  norm_num

theorem not_monoidal_through_pTwo :
    ¬ ∃ q : ∀ X : RankOne ℚ, X ≅ ᘁ(ᘁX : RankOne ℚ),
      (∀ X Y : RankOne ℚ, toQ (q (X ⊗ Y)).hom = toQ (q X).hom * toQ (q Y).hom) ∧
        q one = pTwo := by
  rintro ⟨q, hq, h1⟩
  have h := hq one one
  change toQ (q one).hom = toQ (q one).hom * toQ (q one).hom at h
  rw [h1] at h
  change (2 : ℚ) = 2 * 2 at h
  norm_num at h

theorem twistedMultiplicityRotation_refl :
    toQ (twistedMultiplicityRotation ℚ (𝟙_ (Center (RankOne ℚ))) [] one (Iso.refl _)
      unitCoupon) = 1 := by
  have hφ : toQ unitCoupon = 1 := rfl
  have hp : toQ (Iso.refl one).inv = 1 := rfl
  simp only [twistedMultiplicityRotation, rotateMultiplicity, LinearMap.coe_mk, AddHom.coe_mk,
    toQ_comp, toQ_whiskerLeft, toQ_whiskerRight, toQ_associator_hom, toQ_associator_inv,
    toQ_leftUnitor_inv, toQ_rightUnitor_hom, toQ_coev, toQ_ev, (toQ_tensorListAppendIso _ _).1,
    (toQ_tensorListAppendIso _ _).2, toQ_tensorUnit_β_inv, hφ, hp]
  show (1 : ℚ) * (1 * (1 * 1 * (1 * (1 * 1))) * (1 * 1)) * (1 * (1 * (1 * (1 * 1)))) = 1
  norm_num

end WideningProbe.TwistedRotationNonPivotal
