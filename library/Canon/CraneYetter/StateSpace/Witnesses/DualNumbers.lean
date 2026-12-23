/-
A ribbon category with nonzero maps between different simple objects.
-/
import Canon.CraneYetter.StateSpace

/-!
# Free graded modules over the dual numbers

The free graded modules of rank one over the dual numbers `ℚ[ε]/ε²`, with `ε` odd, form a ribbon
category with two objects. Both are simple, since no map of degree one is a monomorphism, and there
is a nonzero map from each to the other. The category has no kernels.

## Main definitions

* `CraneYetter.DualRank`: the category.

## Main results

* `CraneYetter.DualRank.isSimpleLabelling`: its two objects satisfy `CraneYetter.IsSimpleLabelling`.
* `CraneYetter.DualRank.epsilon_ne_zero`: the map `ε` between them is not zero.
-/

open CategoryTheory MonoidalCategory Limits TensorCat

noncomputable section

namespace CraneYetter

/-- The free graded modules of rank one over the dual numbers, with a generator of even or of odd
degree. -/
inductive DualRank : Type
  | even
  | odd
deriving DecidableEq

namespace DualRank

/-- The degree of a tensor product. -/
def add : DualRank → DualRank → DualRank
  | even, y => y
  | odd, even => odd
  | odd, odd => even

/-- The product of the coefficients of a map from `x` to `y` and one from `z` to `w`: it vanishes
when both are multiples of `ε`. -/
def mul (x y z w : DualRank) (f g : ℚ) : ℚ := if x ≠ y ∧ z ≠ w then 0 else f * g

instance : Category.{0} DualRank where
  Hom _ _ := ℚ
  id _ := (1 : ℚ)
  comp {x y z} f g := mul x y y z f g
  id_comp f := by simp [mul]
  comp_id f := by simp [mul]
  assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;> simp [mul_assoc, mul]

theorem comp_def {x y z : DualRank} (f : x ⟶ y) (g : y ⟶ z) : f ≫ g = mul x y y z f g := rfl

instance : Preadditive DualRank where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℚ)
  add_comp x y z f f' g := by
    simp only [comp_def, mul]
    split_ifs
    · exact (add_zero (0 : ℚ)).symm
    · exact add_mul (R := ℚ) _ _ _
  comp_add x y z f g g' := by
    simp only [comp_def, mul]
    split_ifs
    · exact (add_zero (0 : ℚ)).symm
    · exact mul_add (R := ℚ) _ _ _

instance : Linear ℚ DualRank where
  homModule _ _ := inferInstanceAs (Module ℚ ℚ)
  smul_comp x y z r f g := by
    simp only [comp_def, mul]
    split_ifs
    · exact (mul_zero (r : ℚ)).symm
    · exact mul_assoc (G := ℚ) _ _ _
  comp_smul x y z f r g := by
    simp only [comp_def, mul]
    split_ifs
    · exact (mul_zero (r : ℚ)).symm
    · exact mul_left_comm (G := ℚ) _ _ _

/-- The map with coefficient one: multiplication by `ε` between different objects. -/
def epsilon (x y : DualRank) : x ⟶ y := (1 : ℚ)

theorem epsilon_ne_zero (x y : DualRank) : epsilon x y ≠ 0 := one_ne_zero (α := ℚ)

/-- Multiples of `ε` compose to zero. -/
theorem comp_eq_zero {x y : DualRank} (h : x ≠ y) (f : x ⟶ y) (g : y ⟶ x) : f ≫ g = 0 := by
  rw [comp_def, mul, if_pos ⟨h, h.symm⟩]

theorem id_ne_zero (x : DualRank) : 𝟙 x ≠ 0 := one_ne_zero (α := ℚ)

theorem not_isIso {x y : DualRank} (h : x ≠ y) (f : x ⟶ y) : ¬ IsIso f := fun _ =>
  id_ne_zero x ((IsIso.hom_inv_id f).symm.trans (comp_eq_zero h f _))

instance (x : DualRank) : Simple x where
  mono_isIso_iff_nonzero {y} f _ := by
    constructor
    · rintro _ rfl
      exact id_ne_zero x ((IsIso.inv_hom_id (0 : y ⟶ x)).symm.trans comp_zero)
    · intro hf
      by_cases h : y = x
      · subst h
        refine ⟨((show ℚ from f)⁻¹ : ℚ), ?_, ?_⟩
        · rw [comp_def, mul, if_neg (by simp)]
          exact mul_inv_cancel₀ (G₀ := ℚ) hf
        · rw [comp_def, mul, if_neg (by simp)]
          exact inv_mul_cancel₀ (G₀ := ℚ) hf
      · exact absurd ((cancel_mono f).1
          ((comp_eq_zero (Ne.symm h) (epsilon x y) f).trans zero_comp.symm)) (epsilon_ne_zero _ _)

instance : IsSemisimple DualRank :=
  ⟨fun X => ⟨1, fun _ => X, ⟨X, fun _ => 𝟙 X, fun _ => 𝟙 X, fun i j => by
      obtain rfl := Subsingleton.elim i j
      simp⟩,
    fun _ => inferInstance, ⟨isBilimitOfTotal _ (by simp)⟩, ⟨Iso.refl X⟩⟩⟩

/-- The identity of an object, between equal ones. -/
def isoOfEq {x y : DualRank} (h : x = y) : x ≅ y where
  hom := (1 : ℚ)
  inv := (1 : ℚ)
  hom_inv_id := by
    subst h
    show mul x x x x 1 1 = 1
    simp [mul]
  inv_hom_id := by
    subst h
    show mul x x x x 1 1 = 1
    simp [mul]

theorem add_assoc' (x y z : DualRank) : add (add x y) z = add x (add y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem add_even (x : DualRank) : add x even = x := by cases x <;> rfl

theorem add_comm' (x y : DualRank) : add x y = add y x := by cases x <;> cases y <;> rfl

instance : MonoidalCategoryStruct DualRank where
  tensorObj := add
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom {x y z w} f g := mul x y z w f g
  tensorUnit := even
  associator x y z := isoOfEq (add_assoc' x y z)
  leftUnitor _ := isoOfEq rfl
  rightUnitor x := isoOfEq (add_even x)

instance : MonoidalCategory DualRank where
  tensorHom_def {x y z w} f g := by
    show mul x y z w f g = mul (add x z) (add y z) (add y z) (add y w) f g
    cases x <;> cases y <;> cases z <;> cases w <;> simp [mul, add]
  id_tensorHom_id x y := by
    show mul x x y y 1 1 = 1
    simp [mul]
  tensorHom_comp_tensorHom {x y z x' y' z'} f g h k := by
    show mul (add x x') (add y y') (add y y') (add z z') (mul x y x' y' f g) (mul y z y' z' h k) =
      mul x z x' z' (mul x y y z f h) (mul x' y' y' z' g k)
    cases x <;> cases y <;> cases z <;> cases x' <;> cases y' <;> cases z' <;>
      simp [mul, add, mul_mul_mul_comm]
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality {x y z x' y' z'} f g h := by
    show mul (add (add x y) z) (add (add x' y') z') (add (add x' y') z') (add x' (add y' z'))
        (mul (add x y) (add x' y') z z' (mul x x' y y' f g) h) 1 =
      mul (add (add x y) z) (add x (add y z)) (add x (add y z)) (add x' (add y' z')) 1
        (mul x x' (add y z) (add y' z') f (mul y y' z z' g h))
    cases x <;> cases y <;> cases z <;> cases x' <;> cases y' <;> cases z' <;>
      simp [mul, add, mul_assoc]
  leftUnitor_naturality {x y} f := by
    show mul x y y y f 1 = mul x x x y 1 f
    simp [mul]
  rightUnitor_naturality {x y} f := by
    show mul (add x even) (add y even) (add y even) y f 1 = mul (add x even) x x y 1 f
    cases x <;> cases y <;> simp [mul, add]
  pentagon x y z w := by
    show mul (add (add (add x y) z) w) (add (add x (add y z)) w) (add (add x (add y z)) w)
        (add x (add y (add z w))) 1 (mul (add (add x (add y z)) w) (add x (add (add y z) w))
          (add x (add (add y z) w)) (add x (add y (add z w))) 1 1) =
      mul (add (add (add x y) z) w) (add (add x y) (add z w)) (add (add x y) (add z w))
        (add x (add y (add z w))) 1 1
    cases x <;> cases y <;> cases z <;> cases w <;> simp [mul, add]
  triangle x y := by
    show mul (add (add x even) y) (add x (add even y)) (add x (add even y)) (add x y) 1 1 = 1
    cases x <;> cases y <;> simp [mul, add]

instance : MonoidalPreadditive DualRank where
  whiskerLeft_zero := rfl
  zero_whiskerRight := rfl
  whiskerLeft_add _ _ := rfl
  add_whiskerRight _ _ := rfl

instance : MonoidalLinear ℚ DualRank where
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight _ _ _ _ _ := rfl

instance : BraidedCategory DualRank where
  braiding x y := isoOfEq (add_comm' x y)
  braiding_naturality_right x {y z} f := by
    show mul (add x y) (add x z) (add x z) (add z x) f 1 =
      mul (add x y) (add y x) (add y x) (add z x) 1 f
    cases x <;> cases y <;> cases z <;> simp [mul, add]
  braiding_naturality_left {x y} f z := by
    show mul (add x z) (add y z) (add y z) (add z y) f 1 =
      mul (add x z) (add z x) (add z x) (add z y) 1 f
    cases x <;> cases y <;> cases z <;> simp [mul, add]
  hexagon_forward x y z := by
    show mul (add (add x y) z) (add x (add y z)) (add x (add y z)) (add y (add z x)) 1
        (mul (add x (add y z)) (add (add y z) x) (add (add y z) x) (add y (add z x)) 1 1) =
      mul (add (add x y) z) (add (add y x) z) (add (add y x) z) (add y (add z x)) 1
        (mul (add (add y x) z) (add y (add x z)) (add y (add x z)) (add y (add z x)) 1 1)
    cases x <;> cases y <;> cases z <;> simp [mul, add]
  hexagon_reverse x y z := by
    show mul (add x (add y z)) (add (add x y) z) (add (add x y) z) (add (add z x) y) 1
        (mul (add (add x y) z) (add z (add x y)) (add z (add x y)) (add (add z x) y) 1 1) =
      mul (add x (add y z)) (add x (add z y)) (add x (add z y)) (add (add z x) y) 1
        (mul (add x (add z y)) (add (add x z) y) (add (add x z) y) (add (add z x) y) 1 1)
    cases x <;> cases y <;> cases z <;> simp [mul, add]

/-- Every object is its own dual. -/
@[instance_reducible]
def selfDual (x : DualRank) : ExactPairing x x where
  coevaluation' := (1 : ℚ)
  evaluation' := (1 : ℚ)
  coevaluation_evaluation' := by
    show mul (add x even) (add x (add x x)) (add x (add x x)) (add even x) 1
        (mul (add x (add x x)) (add (add x x) x) (add (add x x) x) (add even x) 1 1) =
      mul (add x even) x x (add even x) 1 1
    cases x <;> simp [mul, add]
  evaluation_coevaluation' := by
    show mul (add even x) (add (add x x) x) (add (add x x) x) (add x even) 1
        (mul (add (add x x) x) (add x (add x x)) (add x (add x x)) (add x even) 1 1) =
      mul (add even x) x x (add x even) 1 1
    cases x <;> simp [mul, add]

instance : RightRigidCategory DualRank where
  rightDual x := { rightDual := x, exact := selfDual x }

/-- The two objects are the labels of a ribbon category, although there are nonzero maps between
them. -/
theorem isSimpleLabelling :
    IsSimpleLabelling ℚ (Iso.refl (𝟭 DualRank)) (id : DualRank → DualRank) := by
  refine ⟨⟨fun x y => ?_, fun X => rightAdjointMate_id (X := X)⟩, ⟨inferInstance, inferInstance⟩,
    inferInstance, fun _ => inferInstance, ?_, fun X _ => ⟨X, ⟨Iso.refl X⟩⟩,
    fun X => Module.finrank_self ℚ⟩
  · show (1 : ℚ) = mul (add x y) (add y x) (add y x) (add x y) 1
      (mul (add y x) (add x y) (add x y) (add x y) 1 (mul x x y y 1 1))
    cases x <;> cases y <;> simp [mul, add]
  · rintro x y ⟨e⟩
    by_contra h
    exact not_isIso h e.hom inferInstance

end DualRank

end CraneYetter
