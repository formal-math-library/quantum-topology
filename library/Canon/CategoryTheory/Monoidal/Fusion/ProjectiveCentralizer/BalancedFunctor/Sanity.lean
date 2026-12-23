import Canon.CategoryTheory.Monoidal.Fusion.ProjectiveCentralizer.BalancedFunctor
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced.Sanity

namespace BalancedFunctorSanity

open CategoryTheory MonoidalCategory CategoryTheory.RibbonBalancedSanity

universe v u v₁ u₁ v₂ u₂

/-! ### Identity and composition -/

/-- The identity functor of a balanced monoidal category is balanced. -/
theorem isBalanced_id (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [BalancedCategory C] : (𝟭 C).IsBalanced :=
  ⟨fun _ => rfl⟩

/-- The composite of two balanced functors is balanced. -/
theorem isBalanced_comp {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [BalancedCategory C] {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]
    [BalancedCategory D] {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E] [BraidedCategory E]
    [BalancedCategory E] (F : C ⥤ D) (G : D ⥤ E) [F.Braided] [G.Braided] [F.IsBalanced]
    [G.IsBalanced] : (F ⋙ G).IsBalanced :=
  ⟨fun A => by
    rw [Functor.comp_map, Functor.IsBalanced.map_twist, Functor.IsBalanced.map_twist]
    rfl⟩

/-- A balanced functor also respects the inverse twists. -/
theorem map_twist_inv {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [BalancedCategory C] {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]
    [BalancedCategory D] (F : C ⥤ D) [F.Braided] [F.IsBalanced] (A : C) :
    F.map (BalancedCategory.twist A).inv = (BalancedCategory.twist (F.obj A)).inv := by
  rw [← cancel_epi (BalancedCategory.twist (F.obj A)).hom, Iso.hom_inv_id,
    ← Functor.IsBalanced.map_twist, ← F.map_comp, Iso.hom_inv_id, F.map_id]

/-! ### Graded lines: two twists on one braided category

On the lines graded by `ℤ`, braided by `2 ^ (a c)`, both `θ_a = 2 ^ (a a)` and
`θ_a = 2 ^ (a a) 3 ^ a` are twists. -/

/-- The second twist `θ_a = 2 ^ (a a) 3 ^ a` on the lines graded by `ℤ`. -/
@[instance_reducible] noncomputable def balancedThree : BalancedCategory (Ln ℤ) :=
  mkBalZ (fun x => (2 : ℂ) ^ (x * x) * 3 ^ x)
    (fun _ => mul_ne_zero (zpow_ne_zero _ h2) (zpow_ne_zero _ (by norm_num)))
    (fun x y => by
      have h3 : (3 : ℂ) ≠ 0 := by norm_num
      have : (x + y) * (x + y) = x * y + (y * x + (x * x + y * y)) := by ring
      rw [zpow_add₀ h3, this, zpow_add₀ h2, zpow_add₀ h2, zpow_add₀ h2]
      ring)

/-- The identity functor, from the twist `2 ^ (a a)` to the twist `2 ^ (a a) 3 ^ a`, is braided
but not balanced: on the line of degree `1` the twists are `2` and `6`. -/
theorem not_isBalanced_id_ln :
    ¬ @Functor.IsBalanced (Ln ℤ) _ _ _ ribbonZ.toBalancedCategory (Ln ℤ) _ _ _ balancedThree
      (𝟭 (Ln ℤ)) _ := by
  intro h
  have h1 := congrArg v (@Functor.IsBalanced.map_twist (Ln ℤ) _ _ _ ribbonZ.toBalancedCategory
    (Ln ℤ) _ _ _ balancedThree (𝟭 (Ln ℤ)) _ h ⟨1⟩)
  have h2 : ((2 : ℂ) ^ ((1 : ℤ) * 1)) = (2 : ℂ) ^ ((1 : ℤ) * 1) * 3 ^ (1 : ℤ) := h1
  norm_num at h2

/-- A braided functor between balanced monoidal categories need not be balanced: there is a
braided monoidal category with two twists between which the identity functor is not balanced. -/
theorem exists_not_isBalanced_id :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : BraidedCategory C)
      (B₁ B₂ : BalancedCategory C), ¬ @Functor.IsBalanced C _ _ _ B₁ C _ _ _ B₂ (𝟭 C) _ :=
  ⟨Ln ℤ, _, _, _, ribbonZ.toBalancedCategory, balancedThree, not_isBalanced_id_ln⟩

/-- The identity functor is balanced also where the twist is not its own inverse: there is a
balanced monoidal category with an object whose twist differs from the inverse twist. -/
theorem exists_isBalanced_id_of_twist_ne_inv :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : BraidedCategory C)
      (B : BalancedCategory C) (X : C), (B.twist X).hom ≠ (B.twist X).inv ∧
        @Functor.IsBalanced C _ _ _ B C _ _ _ B (𝟭 C) _ := by
  refine ⟨Ln ℤ, _, _, _, ribbonZ.toBalancedCategory, ⟨1⟩, fun h => ?_, ⟨fun _ => rfl⟩⟩
  have h1 := congrArg v h
  have h2 : ((2 : ℂ) ^ ((1 : ℤ) * 1)) = ((2 : ℂ) ^ ((1 : ℤ) * 1))⁻¹ := h1
  norm_num at h2

/-! ### Reversing the degree: a balanced functor that is not an identity functor -/

/-- The functor of the lines graded by `ℤ` that reverses the degree, `⟨a⟩ ↦ ⟨-a⟩`, and keeps
the scalars. -/
def neg : Ln ℤ ⥤ Ln ℤ where
  obj X := ⟨-X.as⟩
  map f := mk (v f) fun h => v_eq_zero f fun h' => h (congrArg Neg.neg h')
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

@[simp] theorem v_neg_map {X Y : Ln ℤ} (f : X ⟶ Y) : v (neg.map f) = v f := rfl

@[simp] theorem neg_obj_as (X : Ln ℤ) : (neg.obj X).as = -X.as := rfl

/-- Reversing the degree is a monoidal functor, with the scalar `1` for the unit and for the
tensor product. -/
noncomputable instance negMonoidal : neg.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoOfEq (neg_zero (G := ℤ)).symm
      μIso := fun X Y => isoOfEq (neg_add X.as Y.as).symm
      μIso_hom_natural_left := fun f _ => hom_ext ((mul_one (v f)).trans (one_mul (v f)).symm)
      μIso_hom_natural_right := fun _ f => hom_ext ((mul_one (v f)).trans (one_mul (v f)).symm)
      associativity := fun _ _ _ => hom_ext rfl
      left_unitality := fun _ => hom_ext (show (1 : ℂ) = 1 * (1 * 1) by norm_num)
      right_unitality := fun _ => hom_ext (show (1 : ℂ) = 1 * (1 * 1) by norm_num) }

@[simp] theorem v_μ_neg (X Y : Ln ℤ) : v (Functor.LaxMonoidal.μ neg X Y) = 1 := rfl

/-- Reversing the degree is a braided functor: `2 ^ ((-a) (-c)) = 2 ^ (a c)`. -/
noncomputable instance negBraided : neg.Braided where
  braided X Y := hom_ext (by
    simp only [v_comp, v_μ_neg, v_neg_map, v_braidingZ, neg_obj_as, neg_mul_neg, one_mul, mul_one])

/-- Reversing the degree is balanced for the twist `θ_a = 2 ^ (a a)`, which takes the same value
on the degrees `a` and `-a`: a balanced functor that is not an identity functor. -/
theorem isBalanced_neg :
    @Functor.IsBalanced (Ln ℤ) _ _ _ ribbonZ.toBalancedCategory (Ln ℤ) _ _ _
      ribbonZ.toBalancedCategory neg _ :=
  ⟨fun X => hom_ext (by
    change (2 : ℂ) ^ (X.as * X.as) = 2 ^ (-X.as * -X.as)
    rw [neg_mul_neg])⟩

/-- Reversing the degree moves the line of degree `1` to a line that is not isomorphic to it. -/
theorem isEmpty_neg_obj_iso : IsEmpty (neg.obj ⟨1⟩ ≅ (⟨1⟩ : Ln ℤ)) :=
  ⟨fun e => absurd (as_eq_of_iso e) (by decide)⟩

/-- For the twist `θ_a = 2 ^ (a a) 3 ^ a` reversing the degree is braided but not balanced: on
the line of degree `1` the image of the twist is `6`, and the twist of the image is `2 / 3`. -/
theorem not_isBalanced_neg_three :
    ¬ @Functor.IsBalanced (Ln ℤ) _ _ _ balancedThree (Ln ℤ) _ _ _ balancedThree neg _ := by
  intro h
  have h1 := congrArg v (@Functor.IsBalanced.map_twist (Ln ℤ) _ _ _ balancedThree
    (Ln ℤ) _ _ _ balancedThree neg _ h ⟨1⟩)
  have h2 : (2 : ℂ) ^ ((1 : ℤ) * 1) * 3 ^ (1 : ℤ) = 2 ^ (-(1 : ℤ) * -1) * 3 ^ (-(1 : ℤ)) := h1
  norm_num at h2

/-- The third twist `θ_a = 2 ^ (a a) 3 ^ (-a)` on the lines graded by `ℤ`. -/
@[instance_reducible] noncomputable def balancedThreeInv : BalancedCategory (Ln ℤ) :=
  mkBalZ (fun x => (2 : ℂ) ^ (x * x) * 3 ^ (-x))
    (fun _ => mul_ne_zero (zpow_ne_zero _ h2) (zpow_ne_zero _ (by norm_num)))
    (fun x y => by
      have h3 : (3 : ℂ) ≠ 0 := by norm_num
      have : (x + y) * (x + y) = x * y + (y * x + (x * x + y * y)) := by ring
      rw [neg_add, zpow_add₀ h3, this, zpow_add₀ h2, zpow_add₀ h2, zpow_add₀ h2]
      ring)

/-- Reversing the degree is a balanced functor between two different balanced monoidal
categories: from the lines with the twist `2 ^ (a a) 3 ^ a` to the lines with the twist
`2 ^ (a a) 3 ^ (-a)`. -/
theorem isBalanced_neg_three_inv :
    @Functor.IsBalanced (Ln ℤ) _ _ _ balancedThree (Ln ℤ) _ _ _ balancedThreeInv neg _ :=
  @Functor.IsBalanced.mk (Ln ℤ) _ _ _ balancedThree (Ln ℤ) _ _ _ balancedThreeInv neg _
    fun X => hom_ext (by
      change (2 : ℂ) ^ (X.as * X.as) * 3 ^ X.as = 2 ^ (-X.as * -X.as) * 3 ^ (- -X.as)
      rw [neg_mul_neg, neg_neg])

/-- The identity functor between these two balanced monoidal categories is not balanced. -/
theorem not_isBalanced_id_three_inv :
    ¬ @Functor.IsBalanced (Ln ℤ) _ _ _ balancedThree (Ln ℤ) _ _ _ balancedThreeInv
      (𝟭 (Ln ℤ)) _ := by
  intro h
  have h1 := congrArg v (@Functor.IsBalanced.map_twist (Ln ℤ) _ _ _ balancedThree
    (Ln ℤ) _ _ _ balancedThreeInv (𝟭 (Ln ℤ)) _ h ⟨1⟩)
  have h2 : (2 : ℂ) ^ ((1 : ℤ) * 1) * 3 ^ (1 : ℤ) = 2 ^ ((1 : ℤ) * 1) * 3 ^ (-(1 : ℤ)) := h1
  norm_num at h2

end BalancedFunctorSanity
