/-
The two-sided integrals of BP Hopf algebras.
-/
import Canon.CategoryTheory.Monoidal.BPHopf

/-!
# The integrals of a BP Hopf algebra are two-sided

In a BP Hopf algebra the integral form and the integral element are fixed by the invertible
antipode, which reverses the coproduct and the product.  So each integral absorbs on both sides:
the consequences `(i1')` and `(i2')` of the axioms `(i1)`, `(i2)`, `(i4)` and `(i5)`.

## Main results

* `CategoryTheory.HopfPairing.integralForm_left`.
* `CategoryTheory.BPHopfObj.comul_integral_left`, `mul_cointegral`.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace CategoryTheory.BPHopfObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- An integral form fixed by an invertible antipode which absorbs on the right absorbs on the
left. -/
theorem _root_.CategoryTheory.HopfPairing.integralForm_left [HopfObj X] (l : X ⟶ 𝟙_ C)
    (T : X ⟶ X) (hT : 𝒮[X] ≫ T = 𝟙 X) (hS : 𝒮[X] ≫ l = l)
    (hR : Δ[X] ≫ X ◁ l ≫ (ρ_ X).hom = l ≫ η[X]) :
    Δ[X] ≫ l ▷ X ≫ (λ_ X).hom = l ≫ η[X] := by
  have e : (β_ X X).hom ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ X ◁ l ≫ (ρ_ X).hom =
      l ▷ X ≫ (λ_ X).hom ≫ 𝒮[X] := by
    calc _ = (β_ X X).hom ≫ X ◁ (𝒮[X] ≫ l) ≫ (ρ_ X).hom ≫ 𝒮[X] := by
          rw [tensorHom_def', MonoidalCategory.whiskerLeft_comp]
          simp only [Category.assoc]
          rw [← whisker_exchange_assoc, rightUnitor_naturality]
      _ = (β_ X X).hom ≫ X ◁ l ≫ (ρ_ X).hom ≫ 𝒮[X] := by rw [hS]
      _ = _ := by
          rw [← BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left]
          simp
  have h : 𝒮[X] ≫ Δ[X] ≫ X ◁ l ≫ (ρ_ X).hom = l ≫ η[X] := by
    rw [hR, ← Category.assoc, hS]
  rw [← Category.assoc, HopfObj.antipode_comul X] at h
  simp only [Category.assoc, e] at h
  have h1 : η[X] ≫ T = η[X] := by
    conv_lhs => rw [← HopfObj.one_antipode X]
    rw [Category.assoc, hT, Category.comp_id]
  calc Δ[X] ≫ l ▷ X ≫ (λ_ X).hom
    _ = (Δ[X] ≫ l ▷ X ≫ (λ_ X).hom ≫ 𝒮[X]) ≫ T := by
        simp only [Category.assoc, hT, Category.comp_id]
    _ = _ := by rw [h, Category.assoc, h1]

variable (B : BPHopfObj X)

/-- **(i1').** The integral form absorbs on the left as well as on the right. -/
theorem comul_integral_left :
    letI := B.hopf
    Δ[X] ≫ B.integral ▷ X ≫ (λ_ X).hom = B.integral ≫ η[X] :=
  let := B.hopf
  HopfPairing.integralForm_left B.integral B.antipodeInv B.antipode_antipodeInv B.antipode_integral
    B.comul_integral

/-- **(i2').** The integral element absorbs on the right as well as on the left. -/
theorem mul_cointegral :
    letI := B.hopf
    (ρ_ X).inv ≫ X ◁ B.cointegral ≫ μ[X] = ε[X] ≫ B.cointegral := by
  let := B.hopf
  have h := congrArg (· ≫ 𝒮[X]) B.cointegral_mul
  simp only [Category.assoc, HopfObj.mul_antipode, B.cointegral_antipode] at h
  have e : (λ_ X).inv ≫ B.cointegral ▷ X ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom ≫ μ[X] =
      𝒮[X] ≫ (ρ_ X).inv ≫ X ◁ B.cointegral ≫ μ[X] :=
    calc _ = (λ_ X).inv ≫ ((B.cointegral ≫ 𝒮[X]) ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom ≫ μ[X] := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
      _ = ((λ_ X).inv ≫ 𝟙_ C ◁ 𝒮[X]) ≫ (B.cointegral ▷ X ≫ (β_ X X).hom) ≫ μ[X] := by
          rw [B.cointegral_antipode, tensorHom_def']
          simp
      _ = _ := by
          rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left,
            ← leftUnitor_inv_naturality]
          simp
  rw [e] at h
  calc (ρ_ X).inv ≫ X ◁ B.cointegral ≫ μ[X]
    _ = B.antipodeInv ≫ 𝒮[X] ≫ (ρ_ X).inv ≫ X ◁ B.cointegral ≫ μ[X] := by
        rw [reassoc_of% B.antipodeInv_antipode]
    _ = B.antipodeInv ≫ (𝒮[X] ≫ ε[X]) ≫ B.cointegral := by rw [h, HopfObj.antipode_counit]
    _ = _ := by rw [Category.assoc, reassoc_of% B.antipodeInv_antipode]

end CategoryTheory.BPHopfObj
