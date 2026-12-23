/-
A linear Gray category with duals whose categories of parallel 1-morphisms are indiscrete.
-/
import Canon.CategoryTheory.Tricategory.Gray
import Mathlib.Algebra.Field.Basic

/-!
# An indiscrete linear Gray category with duals

For a field `k` and an abelian group `A`: one object, the elements of `A` as 1-morphisms, exactly
one 2-morphism between any two of them and the scalars as 3-morphisms. It serves as a test model in
which the type of a fold does not determine the dual of a 1-morphism.
-/

namespace DefectTQFT.IndiscreteGray

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

universe w v

/-- The 1-morphisms: the elements of `A`. -/
structure Hom₁ (k : Type w) (A : Type v) : Type v where
  /-- The underlying element. -/
  val : A

/-- The only 2-morphism between any two elements. -/
structure Arrow (k : Type w) (A : Type v) : Type

variable (k : Type w) [Field k] (A : Type v) [AddCommGroup A]

/-- The 2-cells between two 1-cells: the scalars, composed by multiplication. -/
@[instance_reducible]
def cellCategory : Category.{w} (Arrow k A) where
  Hom _ _ := k
  id _ := (1 : k)
  comp φ ψ := (φ * ψ : k)
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc

section

attribute [local instance] cellCategory

instance bicategory : Bicategory.{w, 0} (Hom₁ k A) where
  Hom _ _ := Arrow k A
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  homCategory _ _ := cellCategory k A
  whiskerLeft _ _ _ φ := φ
  whiskerRight φ _ := φ
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intro _ _ _ _ φ; exact (@mul_one k _ φ).symm.trans (one_mul _).symm
  comp_whiskerLeft := by
    intro _ _ _ _ _ _ _ _ φ; exact (@mul_one k _ φ).symm.trans (one_mul _).symm
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intro _ _ _ _ φ; exact (@mul_one k _ φ).symm.trans (one_mul _).symm
  whiskerRight_comp := by
    intro _ _ _ _ _ _ φ _ _; exact (@mul_one k _ φ).symm.trans (one_mul _).symm
  whisker_assoc := by
    intro _ _ _ _ _ _ _ φ _; exact (@mul_one k _ φ).symm.trans (one_mul _).symm
  whisker_exchange := by intro _ _ _ _ _ _ _ φ ψ; exact @mul_comm k _ ψ φ
  pentagon := by intros; exact (one_mul (1 * 1 : k))
  triangle := by intros; exact mul_one (1 : k)

end

instance strict : Bicategory.Strict (Hom₁ k A) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

variable {A}

instance preadditive (f g : Hom₁ k A) : Preadditive (f ⟶ g) where
  homGroup _ _ := inferInstanceAs (AddCommGroup k)
  add_comp _ _ _ _ _ _ := add_mul _ _ _
  comp_add _ _ _ _ _ _ := mul_add _ _ _

instance linear (f g : Hom₁ k A) : Linear k (f ⟶ g) where
  homModule _ _ := inferInstanceAs (Module k k)
  smul_comp _ _ _ _ _ _ := mul_assoc _ _ _
  comp_smul _ _ _ _ _ _ := mul_left_comm _ _ _

/-- Composition adds 1-morphisms and multiplies scalars. -/
def compFunctor : Hom₁ k A × Hom₁ k A ⥤ᵖ Hom₁ k A where
  obj p := ⟨p.1.val + p.2.val⟩
  map _ := ⟨⟩
  map₂ φ := ((φ.1 : k) * φ.2 : k)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id := by intros; exact mul_one (1 : k)
  map₂_comp := by intro _ _ _ _ _ φ ψ; exact mul_mul_mul_comm (φ.1 : k) ψ.1 φ.2 ψ.2
  map₂_whisker_left := by
    intro _ _ _ _ _ _ φ; exact (mul_one ((φ.1 : k) * φ.2)).symm.trans (one_mul _).symm
  map₂_whisker_right := by
    intro _ _ _ _ _ φ _; exact (mul_one ((φ.1 : k) * φ.2)).symm.trans (one_mul _).symm
  map₂_associator := by
    intros; exact show (1 : k) * 1 = 1 * (1 * (1 * (1 * 1))) by simp only [mul_one]
  map₂_left_unitor := by intros; exact show (1 : k) * 1 = 1 * (1 * 1) by simp only [mul_one]
  map₂_right_unitor := by intros; exact show (1 : k) * 1 = 1 * (1 * 1) by simp only [mul_one]

variable {k}

theorem pseudofunctor_ext {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Hom₁ k A}
    (h₀ : ∀ x, F.obj x = G.obj x)
    (h₂ : ∀ {x y : B} {f g : x ⟶ y} (φ : f ⟶ g), (F.map₂ φ : k) = G.map₂ φ)
    (hId : ∀ x, ((F.mapId x).hom : k) = (G.mapId x).hom)
    (hComp : ∀ {x y z : B} (f : x ⟶ y) (g : y ⟶ z),
      ((F.mapComp f g).hom : k) = (G.mapComp f g).hom) : F = G := by
  obtain ⟨⟨⟨⟨Fo, Fm⟩, Fm₂⟩, _, _⟩, Fi, Fc, _, _, _, _, _⟩ := F
  obtain ⟨⟨⟨⟨Go, Gm⟩, Gm₂⟩, _, _⟩, Gi, Gc, _, _, _, _, _⟩ := G
  obtain rfl : Fo = Go := funext h₀
  obtain rfl : @Fm = @Gm := by funext x y f; rfl
  obtain rfl : @Fm₂ = @Gm₂ := by funext x y f g φ; exact h₂ φ
  obtain rfl : Fi = Gi := funext fun x => Iso.ext (hId x)
  obtain rfl : @Fc = @Gc := by funext x y z f g; exact Iso.ext (hComp f g)
  rfl

theorem hom_heq {f g g' : Hom₁ k A} (η : f ⟶ g) (θ : f ⟶ g') : HEq η θ :=
  heq_of_eq (rfl : (η : Arrow k A) = θ)

variable (k)

/-- The scalar between two parallel 2-morphisms. -/
def cellIso {f g : Hom₁ k A} (η θ : f ⟶ g) : η ≅ θ where
  hom := (1 : k)
  inv := (1 : k)
  hom_inv_id := mul_one (1 : k)
  inv_hom_id := mul_one (1 : k)

/-- The pivotal structure: the unique 2-morphism backwards, unit and counit `1`. -/
def pivotal : StrictPivotal (Hom₁ k A) where
  dual _ := ⟨⟩
  adj _ :=
    { unit := (1 : k)
      counit := (1 : k)
      left_triangle := by (refine Eq.trans (b := 1) ?_ (Eq.symm ?_) <;>
          repeat' first | exact rfl | refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one 1))
      right_triangle := by (refine Eq.trans (b := 1) ?_ (Eq.symm ?_) <;>
          repeat' first | exact rfl | refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one 1)) }
  dual_id _ := rfl
  dual_comp _ _ := rfl
  dualCompIso_eq _ _ := Iso.ext (by (refine Eq.trans (b := 1) ?_ (Eq.symm ?_) <;>
          repeat' first | exact rfl | refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one 1)))
  dualIdIso_eq _ := Iso.ext (by (refine Eq.trans (b := 1) ?_ (Eq.symm ?_) <;>
          repeat' first | exact rfl | refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one 1)))
  dual_dual _ := rfl
  mate_mate η := by
    refine Eq.trans (b := η) ?_ (Eq.symm ?_) <;>
      repeat' first
        | exact rfl
        | (refine (congrArg₂ (· * ·) ?_ ?_).trans (one_mul _)
           on_goal 1 =>
             solve
               | repeat' first | exact rfl | refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one 1))
        | (refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one _)
           on_goal 2 =>
             solve
               | repeat' first | exact rfl | refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one 1))

variable (A)

/-- The Gray category. -/
abbrev gray : GrayCategory.{w, 0, v, 0} where
  Obj := PUnit.{1}
  Hom _ _ := Hom₁ k A
  id _ := ⟨0⟩
  comp _ _ _ := compFunctor k
  comp_isCubical _ _ _ :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  id_comp _ _ := pseudofunctor_ext
    (fun f => congrArg Hom₁.mk (zero_add f.val)) (fun _ => one_mul _)
    (fun _ => by (refine Eq.trans (b := 1) ?_ (Eq.symm ?_) <;>
          repeat' first | exact rfl | refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one 1)))
            (fun _ _ => by (refine Eq.trans (b := 1) ?_ (Eq.symm ?_) <;>
          repeat' first | exact rfl | refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one 1)))
  comp_id _ _ := pseudofunctor_ext
    (fun f => congrArg Hom₁.mk (add_zero f.val)) (fun _ => mul_one _)
    (fun _ => by (refine Eq.trans (b := 1) ?_ (Eq.symm ?_) <;>
          repeat' first | exact rfl | refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one 1)))
            (fun _ _ => by (refine Eq.trans (b := 1) ?_ (Eq.symm ?_) <;>
          repeat' first | exact rfl | refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one 1)))
  assoc _ _ _ _ := pseudofunctor_ext
    (fun f => congrArg Hom₁.mk (add_assoc f.1.1.val f.1.2.val f.2.val))
    (fun _ => mul_assoc _ _ _) (fun _ => by (refine Eq.trans (b := 1) ?_ (Eq.symm ?_) <;>
          repeat' first | exact rfl | refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one 1)))
            (fun _ _ => by (refine Eq.trans (b := 1) ?_ (Eq.symm ?_) <;>
          repeat' first | exact rfl | refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one 1)))

/-- Its duals: the negative element, and every structure cell the scalar `1`. -/
def duals : (gray k A).Duals where
  pivotal _ _ := pivotal k
  compLeft_pivotal := by intros; unfold Pseudofunctor.IsStrictPivotal; intros; rfl
  compRight_pivotal := by intros; unfold Pseudofunctor.IsStrictPivotal; intros; rfl
  sharp f := ⟨-f.val⟩
  fold _ := ⟨⟩
  sharp_sharp f := congrArg Hom₁.mk (neg_neg f.val)
  triangulator _ := cellIso k _ _
  sharp_id _ := congrArg Hom₁.mk neg_zero
  fold_id _ := hom_heq _ _
  triangulator_id _ := heq_of_eq (by (refine Eq.trans (b := 1) ?_ (Eq.symm ?_) <;>
          repeat' first | exact rfl | refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one 1)))
  sharp_comp f g := congrArg Hom₁.mk (neg_add_rev f.val g.val)
  fold_comp _ _ := hom_heq _ _
  triangulator_comp _ _ := ⟨rfl, heq_of_eq (by (refine Eq.trans (b := 1) ?_ (Eq.symm ?_) <;>
          repeat' first | exact rfl | refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one 1)))⟩
  untwist _ := ⟨rfl, rfl, heq_of_eq (by (refine Eq.trans (b := 1) ?_ (Eq.symm ?_) <;>
          repeat' first | exact rfl | refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one 1)))⟩

/-- Its compositions are linear. -/
theorem isLinear : (gray k A).IsLinear k where
  whiskerLeft _ _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  whiskerRight _ _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  compLeft _ _ := ⟨fun η θ => mul_add (1 : k) η θ, fun r η => mul_left_comm (1 : k) r η⟩
  compRight _ _ _ _ := ⟨fun η θ => add_mul (η : k) θ 1, fun r η => mul_assoc r (η : k) 1⟩

end DefectTQFT.IndiscreteGray
