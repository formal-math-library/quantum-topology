import Canon.Bicategory.Graded
import Canon.Lemmas.Bicategory.ShiftBicat
import Canon.Lemmas.GradedModule.Concentrated
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Scalars and the trivial grading on the bicategory of shifted copies of a ring

The bicategory `ShiftBicat R c` of a commutative ring `R` has one object, the integers as
1-morphisms, composed to `m + n + c`, and the elements of `R` as 2-morphisms. Its categories of
1-morphisms are `R`-linear (`ShiftBicat.homLinear`), whiskering is `R`-linear because it does
nothing, and for every `c` it is graded with all 2-morphisms in degree zero
(`ShiftBicat.trivialGrading`). For `c ≠ 0` the composite of a 1-morphism with the identity
1-morphism is another 1-morphism, so the unit constraints are not identities.
-/

universe u

namespace CategoryTheory.Bicategory.ShiftBicat

variable {R : Type u} [CommRing R] {c : ℤ}

/-- The categories of 1-morphisms of `ShiftBicat R c` are `R`-linear: a scalar multiplies a
2-morphism as in `R`. -/
instance homLinear (a b : ShiftBicat R c) : Linear R (a ⟶ b) where
  homModule _ _ := (inferInstance : Module R R)
  smul_comp _ _ _ r x y := smul_mul_assoc r (x : R) y
  comp_smul _ _ _ x r y := mul_smul_comm r (x : R) y

variable (R c) in
/-- The trivial grading of `ShiftBicat R c`: every 2-morphism has degree zero. -/
@[instance_reducible]
noncomputable def trivialGrading : Grading (ShiftBicat R c) where
  deg _ _ n := GradedModule.trivialGrading R n
  isInternal _ _ := DirectSum.Decomposition.isInternal (GradedModule.trivialGrading R)
  id_mem _ := GradedModule.mem_trivialGrading_zero (1 : R)
  comp_mem hη hθ := SetLike.mul_mem_graded (A := GradedModule.trivialGrading R) hη hθ
  whiskerLeft_mem _ _ _ _ _ hη := hη
  whiskerRight_mem _ hη := hη
  associator_hom_mem _ _ _ := GradedModule.mem_trivialGrading_zero (1 : R)
  leftUnitor_hom_mem _ := GradedModule.mem_trivialGrading_zero (1 : R)
  rightUnitor_hom_mem _ := GradedModule.mem_trivialGrading_zero (1 : R)

/-- The homogeneous parts of the trivial grading of `ShiftBicat R c` are closed under the
multiplication by scalars. -/
theorem smul_mem_trivialGrading_deg {a b : ShiftBicat R c} {f g : a ⟶ b} {n : ℤ} (r : R)
    {x : f ⟶ g} (hx : x ∈ (trivialGrading R c).deg f g n) :
    r • x ∈ (trivialGrading R c).deg f g n := by
  by_cases hn : n = 0
  · subst hn
    exact GradedModule.mem_trivialGrading_zero (r * (x : R))
  · have h0 : (x : R) = 0 := (GradedModule.mem_trivialGrading_of_ne hn).1 hx
    exact (GradedModule.mem_trivialGrading_of_ne hn).2 (by rw [h0]; exact mul_zero r)

/-- In `ShiftBicat R c` the composite of a 1-morphism `f` with the identity 1-morphism is the
integer of `f` plus `c`. -/
theorem comp_id_n {a b : ShiftBicat R c} (f : a ⟶ b) : (f ≫ 𝟙 b).n = f.n + c :=
  congrArg (· + c) (add_zero f.n)

/-- For `c ≠ 0`, the composite of a 1-morphism of `ShiftBicat R c` with the identity
1-morphism is another 1-morphism. -/
theorem comp_id_ne (hc : c ≠ 0) {a b : ShiftBicat R c} (f : a ⟶ b) : f ≫ 𝟙 b ≠ f := fun h =>
  hc (by have h1 := congrArg Hom.n h; rw [comp_id_n] at h1; omega)

end CategoryTheory.Bicategory.ShiftBicat
