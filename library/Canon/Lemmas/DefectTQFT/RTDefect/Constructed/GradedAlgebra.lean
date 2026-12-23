import Canon.Lemmas.TensorCat.GradedExtension.CyclicLift
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.Lemmas.DefectTQFT.RTDefect.TensorFrobenius

/-!
# The group algebra in the lines graded by a group of order three

In the lines graded by `ℤ/3` over the field with seven elements, braided by `(a, b) ↦ 2 ^ (a b)`,
the sum of all lines is a Δ-separable symmetric Frobenius algebra, which is not commutative.
-/

noncomputable section

namespace DefectTQFT.RTDefect.GradedAlgebra

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat TensorCat.CyclicLift
open groupCohomology VecG

/-- The category of the lines graded by the group of order three. -/
abbrev Graded : Type 1 := VecG (ZMod 7) (mulAbelianCocycles₃.toCocycle cocycle)

/-- The sum of all lines. -/
abbrev all : Graded := Obj.of (ZMod 7) _ (ZMod 3) fun a => Multiplicative.ofAdd a

/-- Morphisms are compared entry by entry. -/
@[instance_reducible]
def homDecEq (X Y : Graded) : DecidableEq (X ⟶ Y) := fun f g =>
  @decidable_of_iff _ (∀ i j, mat f i j = mat g i j)
    ⟨VecG.hom_ext, fun h _ _ => by rw [h]⟩
    (@Fintype.decidableForallFintype _ _
      (fun _ => @Fintype.decidableForallFintype _ _ (fun _ => inferInstance) inferInstance)
      inferInstance)

attribute [local instance] homDecEq

/-- The multiplication `a ⊗ b ↦ a + b`. -/
def mul : all ⊗ all ⟶ all :=
  ofMat (fun (p : ZMod 3 × ZMod 3) c => if p.1 + p.2 = c then 1 else 0) fun _ _ h =>
    if_neg fun e => h (congrArg Multiplicative.ofAdd e)

/-- The unit is the line of degree `0`. -/
def one : 𝟙_ Graded ⟶ all :=
  ofMat (fun _ (c : ZMod 3) => if c = 0 then 1 else 0) fun _ _ h =>
    if_neg fun e => h (congrArg Multiplicative.ofAdd e).symm

/-- The comultiplication `c ↦ (∑ a + b = c) a ⊗ b / 3`. -/
def comul : all ⟶ all ⊗ all :=
  ofMat (fun c (p : ZMod 3 × ZMod 3) => if p.1 + p.2 = c then 5 else 0) fun _ _ h =>
    if_neg fun e => h (congrArg Multiplicative.ofAdd e).symm

/-- The counit is three times the projection to degree `0`. -/
def counit : all ⟶ 𝟙_ Graded :=
  ofMat (fun (c : ZMod 3) _ => if c = 0 then 3 else 0) fun _ _ h =>
    if_neg fun e => h (congrArg Multiplicative.ofAdd e)

/-- The group algebra. -/
@[instance_reducible]
def frobenius : FrobeniusObj all where
  one := one
  mul := mul
  one_mul := by decide
  mul_one := by decide
  mul_assoc := by decide
  counit := counit
  comul := comul
  counit_comul := by decide
  comul_counit := by decide
  comul_assoc := by decide
  mul_comul := by decide
  mul_comul' := by decide

attribute [local instance] frobenius

/-- The group algebra is Δ-separable. -/
theorem comul_mul : Δ[all] ≫ μ[all] = 𝟙 all :=
  by decide

/-- Its pairing is symmetric for the twist. -/
theorem pairing_symm :
    (β_ all all).hom ≫ (VecG.twist cocycle).hom.app all ▷ all ≫ μ[all] ≫ ε[all] =
      μ[all] ≫ ε[all] :=
  by decide

end DefectTQFT.RTDefect.GradedAlgebra

end
