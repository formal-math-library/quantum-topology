/-
Free bimodules over a Frobenius algebra are dualizable.
-/
import Canon.Lemmas.Bimod.Free
import Canon.Lemmas.Bimod.PairingCriterion

/-!
# Free bimodules over a Frobenius algebra are dualizable

Let `A` be an algebra of a monoidal category with a form `ε : A ⟶ 𝟙` and a central copairing
`b : 𝟙 ⟶ A ⊗ A` which are inverse to each other on both sides.  Then `A` is its own dual in the
ambient category (`TensorCat.FreeBimod.frobeniusExactPairing`), and for every exact pairing of
`X` and `Y` the free bimodules `A ⊗ (X ⊗ A)` and `A ⊗ (Y ⊗ A)` are dual to each other in the
monoidal category of `A`-`A`-bimodules (`TensorCat.BimodCatB.nonempty_exactPairing_free`).

The proof feeds the pairing criterion `TensorCat.BimodCatB.nonempty_exactPairing_of_pairing`.
With the exact pairing of `A ⊗ X` and `Y ⊗ A`, the tensor product of the pairing of `A` with
itself and the pairing of `X` and `Y`, the coevaluation element is the coevaluation of `A ⊗ X`
and `Y ⊗ A` with two units of `A` inserted in the middle (`TensorCat.FreeBimod.coev`), and the
evaluation evaluates the inner factors `Y ⊗ A` and `A ⊗ X` and multiplies the two outer factors
(`TensorCat.FreeBimod.eval`).  All the identities are checked in the ambient category.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

namespace FreeBimod

open ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section UnitPair

/-- The element `1 ⊗ 1` of `A ⊗ A`. -/
def unitPair (A : C) [MonObj A] : 𝟙_ C ⟶ A ⊗ A := η[A] ≫ (ρ_ A).inv ≫ A ◁ η[A]

/-- Multiplying on the left by the two factors of `1 ⊗ 1`, one after the other, is the
identity: `1 · (1 · a) = a`. -/
theorem unitPair_mul_mul (A : C) [MonObj A] :
    unitPair A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A] = (λ_ A).hom := by
  calc unitPair A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A]
      = η[A] ▷ A ⊗≫ A ◁ (η[A] ▷ A ≫ μ[A]) ≫ μ[A] := by
        simp only [unitPair]; monoidal
    _ = η[A] ▷ A ⊗≫ A ◁ (λ_ A).hom ≫ μ[A] := by rw [one_mul]
    _ = η[A] ▷ A ≫ μ[A] := by monoidal
    _ = (λ_ A).hom := one_mul A

/-- Multiplying on the right by the two factors of `1 ⊗ 1`, one after the other, is the
identity: `(a · 1) · 1 = a`. -/
theorem mul_mul_unitPair (A : C) [MonObj A] :
    A ◁ unitPair A ≫ (α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A] = (ρ_ A).hom := by
  calc A ◁ unitPair A ≫ (α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A]
      = A ◁ η[A] ⊗≫ ((A ⊗ A) ◁ η[A] ≫ μ[A] ▷ A) ≫ μ[A] := by
        simp only [unitPair]; monoidal
    _ = A ◁ η[A] ⊗≫ (μ[A] ▷ 𝟙_ C ≫ A ◁ η[A]) ≫ μ[A] := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (A ◁ η[A] ≫ μ[A]) ⊗≫ (A ◁ η[A] ≫ μ[A]) := by monoidal
    _ = (ρ_ A).hom := by rw [mul_one]; monoidal

end UnitPair

section Pairing

variable (A : C) [MonObj A] (X Y : C) [ExactPairing (A ⊗ X) (Y ⊗ A)]

/-- The coevaluation element of the free bimodules `A ⊗ (X ⊗ A)` and `A ⊗ (Y ⊗ A)`: the
coevaluation of `A ⊗ X` and `Y ⊗ A` with two units of `A` inserted in the middle. -/
def coev : 𝟙_ C ⟶ (A ⊗ (X ⊗ A)) ⊗ (A ⊗ (Y ⊗ A)) :=
  η_ (A ⊗ X) (Y ⊗ A) ⊗≫ (A ⊗ X) ◁ unitPair A ▷ (Y ⊗ A) ⊗≫ 𝟙 _

/-- The evaluation of the free bimodules `A ⊗ (Y ⊗ A)` and `A ⊗ (X ⊗ A)` with values in `A`:
evaluate the inner factors `Y ⊗ A` and `A ⊗ X`, multiply the two outer factors. -/
def eval : (A ⊗ (Y ⊗ A)) ⊗ (A ⊗ (X ⊗ A)) ⟶ A :=
  𝟙 _ ⊗≫ A ◁ ε_ (A ⊗ X) (Y ⊗ A) ▷ A ⊗≫ μ[A]

/-- The evaluation of the free bimodules is linear on the left: `e (a n ⊗ m) = a e (n ⊗ m)`. -/
theorem eval_actLeft :
    (α_ A (A ⊗ (Y ⊗ A)) (A ⊗ (X ⊗ A))).inv ≫
        ((α_ A A (Y ⊗ A)).inv ≫ μ[A] ▷ (Y ⊗ A)) ▷ (A ⊗ (X ⊗ A)) ≫ eval A X Y =
      A ◁ eval A X Y ≫ μ[A] := by
  calc (α_ A (A ⊗ (Y ⊗ A)) (A ⊗ (X ⊗ A))).inv ≫
        ((α_ A A (Y ⊗ A)).inv ≫ μ[A] ▷ (Y ⊗ A)) ▷ (A ⊗ (X ⊗ A)) ≫ eval A X Y
      = 𝟙 _ ⊗≫ (μ[A] ▷ (((Y ⊗ A) ⊗ (A ⊗ X)) ⊗ A) ≫ A ◁ ε_ (A ⊗ X) (Y ⊗ A) ▷ A) ⊗≫ μ[A] := by
        simp only [eval]; monoidal
    _ = 𝟙 _ ⊗≫ ((A ⊗ A) ◁ ε_ (A ⊗ X) (Y ⊗ A) ▷ A ≫ μ[A] ▷ (𝟙_ C ⊗ A)) ⊗≫ μ[A] := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (A ⊗ A) ◁ ε_ (A ⊗ X) (Y ⊗ A) ▷ A ⊗≫ (μ[A] ▷ A ≫ μ[A]) := by monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ A) ◁ ε_ (A ⊗ X) (Y ⊗ A) ▷ A ⊗≫
          ((α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A]) := by rw [mul_assoc]
    _ = A ◁ eval A X Y ≫ μ[A] := by simp only [eval]; monoidal

/-- The evaluation of the free bimodules is linear on the right:
`e (n ⊗ m a) = e (n ⊗ m) a`. -/
theorem eval_actRight :
    (α_ (A ⊗ (Y ⊗ A)) (A ⊗ (X ⊗ A)) A).hom ≫
        (A ⊗ (Y ⊗ A)) ◁ ((α_ A (X ⊗ A) A).hom ≫ A ◁ ((α_ X A A).hom ≫ X ◁ μ[A])) ≫
          eval A X Y =
      eval A X Y ▷ A ≫ μ[A] := by
  calc (α_ (A ⊗ (Y ⊗ A)) (A ⊗ (X ⊗ A)) A).hom ≫
        (A ⊗ (Y ⊗ A)) ◁ ((α_ A (X ⊗ A) A).hom ≫ A ◁ ((α_ X A A).hom ≫ X ◁ μ[A])) ≫
          eval A X Y
      = 𝟙 _ ⊗≫ A ◁ (((Y ⊗ A) ⊗ (A ⊗ X)) ◁ μ[A] ≫ ε_ (A ⊗ X) (Y ⊗ A) ▷ A) ⊗≫ μ[A] := by
        simp only [eval]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (ε_ (A ⊗ X) (Y ⊗ A) ▷ (A ⊗ A) ≫ 𝟙_ C ◁ μ[A]) ⊗≫ μ[A] := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ A ◁ ε_ (A ⊗ X) (Y ⊗ A) ▷ (A ⊗ A) ⊗≫
          ((α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A]) := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ε_ (A ⊗ X) (Y ⊗ A) ▷ (A ⊗ A) ⊗≫ (μ[A] ▷ A ≫ μ[A]) := by rw [mul_assoc]
    _ = eval A X Y ▷ A ≫ μ[A] := by simp only [eval]; monoidal

/-- The evaluation of the free bimodules is balanced over `A`, `e (n a ⊗ m) = e (n ⊗ a m)`,
when the evaluation of `A ⊗ X` and `Y ⊗ A` is. -/
theorem eval_balanced
    (hp : (Y ◁ μ[A]) ▷ (A ⊗ X) ≫ ε_ (A ⊗ X) (Y ⊗ A) =
      𝟙 _ ⊗≫ (Y ⊗ A) ◁ (μ[A] ▷ X) ≫ ε_ (A ⊗ X) (Y ⊗ A)) :
    ((α_ A (Y ⊗ A) A).hom ≫ A ◁ ((α_ Y A A).hom ≫ Y ◁ μ[A])) ▷ (A ⊗ (X ⊗ A)) ≫
        eval A X Y =
      (α_ (A ⊗ (Y ⊗ A)) A (A ⊗ (X ⊗ A))).hom ≫
        (A ⊗ (Y ⊗ A)) ◁ ((α_ A A (X ⊗ A)).inv ≫ μ[A] ▷ (X ⊗ A)) ≫ eval A X Y := by
  calc ((α_ A (Y ⊗ A) A).hom ≫ A ◁ ((α_ Y A A).hom ≫ Y ◁ μ[A])) ▷ (A ⊗ (X ⊗ A)) ≫
        eval A X Y
      = 𝟙 _ ⊗≫ A ◁ ((Y ◁ μ[A]) ▷ (A ⊗ X) ≫ ε_ (A ⊗ X) (Y ⊗ A)) ▷ A ⊗≫ μ[A] := by
        simp only [eval]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (𝟙 _ ⊗≫ (Y ⊗ A) ◁ (μ[A] ▷ X) ≫ ε_ (A ⊗ X) (Y ⊗ A)) ▷ A ⊗≫ μ[A] := by
        rw [hp]
    _ = (α_ (A ⊗ (Y ⊗ A)) A (A ⊗ (X ⊗ A))).hom ≫
        (A ⊗ (Y ⊗ A)) ◁ ((α_ A A (X ⊗ A)).inv ≫ μ[A] ▷ (X ⊗ A)) ≫ eval A X Y := by
        simp only [eval]; monoidal

/-- The coevaluation element of the free bimodules is central, `a c = c a`, when the
coevaluation of `A ⊗ X` and `Y ⊗ A` is. -/
theorem coev_central
    (hq : (ρ_ A).inv ≫ A ◁ η_ (A ⊗ X) (Y ⊗ A) ⊗≫ (μ[A] ▷ X) ▷ (Y ⊗ A) =
      (λ_ A).inv ≫ η_ (A ⊗ X) (Y ⊗ A) ▷ A ⊗≫ (A ⊗ X) ◁ (Y ◁ μ[A])) :
    (ρ_ A).inv ≫ A ◁ coev A X Y ≫ (α_ A (A ⊗ (X ⊗ A)) (A ⊗ (Y ⊗ A))).inv ≫
        ((α_ A A (X ⊗ A)).inv ≫ μ[A] ▷ (X ⊗ A)) ▷ (A ⊗ (Y ⊗ A)) =
      (λ_ A).inv ≫ coev A X Y ▷ A ≫ (α_ (A ⊗ (X ⊗ A)) (A ⊗ (Y ⊗ A)) A).hom ≫
        (A ⊗ (X ⊗ A)) ◁ ((α_ A (Y ⊗ A) A).hom ≫ A ◁ ((α_ Y A A).hom ≫ Y ◁ μ[A])) := by
  calc (ρ_ A).inv ≫ A ◁ coev A X Y ≫ (α_ A (A ⊗ (X ⊗ A)) (A ⊗ (Y ⊗ A))).inv ≫
        ((α_ A A (X ⊗ A)).inv ≫ μ[A] ▷ (X ⊗ A)) ▷ (A ⊗ (Y ⊗ A))
      = (ρ_ A).inv ≫ A ◁ η_ (A ⊗ X) (Y ⊗ A) ⊗≫
          ((A ⊗ A) ◁ (X ◁ unitPair A ▷ (Y ⊗ A)) ≫
            μ[A] ▷ (X ⊗ ((A ⊗ A) ⊗ (Y ⊗ A)))) ⊗≫ 𝟙 _ := by
        simp only [coev]; monoidal
    _ = (ρ_ A).inv ≫ A ◁ η_ (A ⊗ X) (Y ⊗ A) ⊗≫
          (μ[A] ▷ (X ⊗ (𝟙_ C ⊗ (Y ⊗ A))) ≫
            A ◁ (X ◁ unitPair A ▷ (Y ⊗ A))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = ((ρ_ A).inv ≫ A ◁ η_ (A ⊗ X) (Y ⊗ A) ⊗≫ (μ[A] ▷ X) ▷ (Y ⊗ A)) ⊗≫
          (A ⊗ X) ◁ unitPair A ▷ (Y ⊗ A) ⊗≫ 𝟙 _ := by monoidal
    _ = ((λ_ A).inv ≫ η_ (A ⊗ X) (Y ⊗ A) ▷ A ⊗≫ (A ⊗ X) ◁ (Y ◁ μ[A])) ⊗≫
          (A ⊗ X) ◁ unitPair A ▷ (Y ⊗ A) ⊗≫ 𝟙 _ := by rw [hq]
    _ = (λ_ A).inv ≫ η_ (A ⊗ X) (Y ⊗ A) ▷ A ⊗≫
          ((((A ⊗ X) ⊗ 𝟙_ C) ⊗ Y) ◁ μ[A] ≫
            ((A ⊗ X) ◁ unitPair A) ▷ Y ▷ A) ⊗≫ 𝟙 _ := by monoidal
    _ = (λ_ A).inv ≫ η_ (A ⊗ X) (Y ⊗ A) ▷ A ⊗≫
          (((A ⊗ X) ◁ unitPair A) ▷ Y ▷ (A ⊗ A) ≫
            (((A ⊗ X) ⊗ (A ⊗ A)) ⊗ Y) ◁ μ[A]) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = (λ_ A).inv ≫ coev A X Y ▷ A ≫ (α_ (A ⊗ (X ⊗ A)) (A ⊗ (Y ⊗ A)) A).hom ≫
        (A ⊗ (X ⊗ A)) ◁ ((α_ A (Y ⊗ A) A).hom ≫ A ◁ ((α_ Y A A).hom ≫ Y ◁ μ[A])) := by
        simp only [coev]; monoidal

/-- The first zigzag identity of the free bimodules: `c' · e (c'' ⊗ m) = m`. -/
theorem coev_eval :
    (λ_ (A ⊗ (X ⊗ A))).inv ≫ coev A X Y ▷ (A ⊗ (X ⊗ A)) ≫
        (α_ (A ⊗ (X ⊗ A)) (A ⊗ (Y ⊗ A)) (A ⊗ (X ⊗ A))).hom ≫
          (A ⊗ (X ⊗ A)) ◁ eval A X Y ≫
            (α_ A (X ⊗ A) A).hom ≫ A ◁ ((α_ X A A).hom ≫ X ◁ μ[A]) =
      𝟙 (A ⊗ (X ⊗ A)) := by
  calc (λ_ (A ⊗ (X ⊗ A))).inv ≫ coev A X Y ▷ (A ⊗ (X ⊗ A)) ≫
        (α_ (A ⊗ (X ⊗ A)) (A ⊗ (Y ⊗ A)) (A ⊗ (X ⊗ A))).hom ≫
          (A ⊗ (X ⊗ A)) ◁ eval A X Y ≫
            (α_ A (X ⊗ A) A).hom ≫ A ◁ ((α_ X A A).hom ≫ X ◁ μ[A])
      = 𝟙 _ ⊗≫ (η_ (A ⊗ X) (Y ⊗ A) ▷ (A ⊗ X)) ▷ A ⊗≫
          (A ⊗ X) ◁ (unitPair A ▷ ((Y ⊗ A) ⊗ (A ⊗ X)) ≫
            (A ⊗ A) ◁ ε_ (A ⊗ X) (Y ⊗ A)) ▷ A ⊗≫
          (A ⊗ X) ◁ ((α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A]) ⊗≫ 𝟙 _ := by
        simp only [coev, eval]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ (A ⊗ X) (Y ⊗ A) ▷ (A ⊗ X)) ▷ A ⊗≫
          (A ⊗ X) ◁ (𝟙_ C ◁ ε_ (A ⊗ X) (Y ⊗ A) ≫ unitPair A ▷ 𝟙_ C) ▷ A ⊗≫
          (A ⊗ X) ◁ ((α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A]) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (η_ (A ⊗ X) (Y ⊗ A) ▷ (A ⊗ X) ≫ (α_ (A ⊗ X) (Y ⊗ A) (A ⊗ X)).hom ≫
            (A ⊗ X) ◁ ε_ (A ⊗ X) (Y ⊗ A)) ▷ A ⊗≫
          (A ⊗ X) ◁ (unitPair A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A]) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((λ_ (A ⊗ X)).hom ≫ (ρ_ (A ⊗ X)).inv) ▷ A ⊗≫
          (A ⊗ X) ◁ (λ_ A).hom ⊗≫ 𝟙 _ := by
        rw [evaluation_coevaluation, unitPair_mul_mul]
    _ = 𝟙 (A ⊗ (X ⊗ A)) := by monoidal

/-- The second zigzag identity of the free bimodules: `e (n ⊗ c') · c'' = n`. -/
theorem eval_coev :
    (ρ_ (A ⊗ (Y ⊗ A))).inv ≫ (A ⊗ (Y ⊗ A)) ◁ coev A X Y ≫
        (α_ (A ⊗ (Y ⊗ A)) (A ⊗ (X ⊗ A)) (A ⊗ (Y ⊗ A))).inv ≫
          eval A X Y ▷ (A ⊗ (Y ⊗ A)) ≫ (α_ A A (Y ⊗ A)).inv ≫ μ[A] ▷ (Y ⊗ A) =
      𝟙 (A ⊗ (Y ⊗ A)) := by
  calc (ρ_ (A ⊗ (Y ⊗ A))).inv ≫ (A ⊗ (Y ⊗ A)) ◁ coev A X Y ≫
        (α_ (A ⊗ (Y ⊗ A)) (A ⊗ (X ⊗ A)) (A ⊗ (Y ⊗ A))).inv ≫
          eval A X Y ▷ (A ⊗ (Y ⊗ A)) ≫ (α_ A A (Y ⊗ A)).inv ≫ μ[A] ▷ (Y ⊗ A)
      = 𝟙 _ ⊗≫ A ◁ ((Y ⊗ A) ◁ η_ (A ⊗ X) (Y ⊗ A)) ⊗≫
          A ◁ (((Y ⊗ A) ⊗ (A ⊗ X)) ◁ unitPair A ≫
            ε_ (A ⊗ X) (Y ⊗ A) ▷ (A ⊗ A)) ▷ (Y ⊗ A) ⊗≫
          ((α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A]) ▷ (Y ⊗ A) ⊗≫ 𝟙 _ := by
        simp only [coev, eval]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ((Y ⊗ A) ◁ η_ (A ⊗ X) (Y ⊗ A)) ⊗≫
          A ◁ (ε_ (A ⊗ X) (Y ⊗ A) ▷ 𝟙_ C ≫ 𝟙_ C ◁ unitPair A) ▷ (Y ⊗ A) ⊗≫
          ((α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A]) ▷ (Y ⊗ A) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ A ◁ ((Y ⊗ A) ◁ η_ (A ⊗ X) (Y ⊗ A) ≫ (α_ (Y ⊗ A) (A ⊗ X) (Y ⊗ A)).inv ≫
            ε_ (A ⊗ X) (Y ⊗ A) ▷ (Y ⊗ A)) ⊗≫
          (A ◁ unitPair A ≫ (α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A]) ▷ (Y ⊗ A) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ((ρ_ (Y ⊗ A)).hom ≫ (λ_ (Y ⊗ A)).inv) ⊗≫
          (ρ_ A).hom ▷ (Y ⊗ A) ⊗≫ 𝟙 _ := by
        rw [coevaluation_evaluation, mul_mul_unitPair]
    _ = 𝟙 (A ⊗ (Y ⊗ A)) := by monoidal

end Pairing

section Frobenius

/-- A form `ε` and a central copairing `b` of an algebra `A` which are inverse to each other on
both sides make `A` its own dual: the coevaluation is `b`, the evaluation `a ⊗ a' ↦ ε (a a')`. -/
@[instance_reducible]
def frobeniusExactPairing {A : C} [MonObj A] (ε : A ⟶ 𝟙_ C) (b : 𝟙_ C ⟶ A ⊗ A)
    (h1 : b ≫ A ◁ ε = η[A] ≫ (ρ_ A).inv) (h2 : b ≫ ε ▷ A = η[A] ≫ (λ_ A).inv)
    (h3 : (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A) : ExactPairing A A where
  coevaluation' := b
  evaluation' := μ[A] ≫ ε
  coevaluation_evaluation' := by
    calc A ◁ b ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε) ▷ A
        = (ρ_ A).hom ≫ ((ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ≫ ε ▷ A := by monoidal
      _ = (ρ_ A).hom ≫ ((λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ≫ ε ▷ A := by rw [h3]
      _ = (ρ_ A).hom ≫ (λ_ A).inv ≫ b ▷ A ⊗≫ (A ◁ μ[A] ≫ ε ▷ A) := by monoidal
      _ = (ρ_ A).hom ≫ (λ_ A).inv ≫ b ▷ A ⊗≫ (ε ▷ (A ⊗ A) ≫ 𝟙_ C ◁ μ[A]) := by
        rw [← whisker_exchange]
      _ = (ρ_ A).hom ≫ (λ_ A).inv ≫ (b ≫ ε ▷ A) ▷ A ⊗≫ μ[A] ≫ (λ_ A).inv := by monoidal
      _ = (ρ_ A).hom ≫ (λ_ A).inv ≫ (η[A] ≫ (λ_ A).inv) ▷ A ⊗≫ μ[A] ≫ (λ_ A).inv := by rw [h2]
      _ = (ρ_ A).hom ≫ (λ_ A).inv ≫ (η[A] ▷ A ≫ μ[A]) ≫ (λ_ A).inv := by monoidal
      _ = (ρ_ A).hom ≫ (λ_ A).inv := by rw [one_mul]; monoidal
  evaluation_coevaluation' := by
    calc b ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε)
        = (λ_ A).hom ≫ ((λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ≫ A ◁ ε := by monoidal
      _ = (λ_ A).hom ≫ ((ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ≫ A ◁ ε := by rw [h3]
      _ = (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ b ⊗≫ (μ[A] ▷ A ≫ A ◁ ε) := by monoidal
      _ = (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ b ⊗≫ ((A ⊗ A) ◁ ε ≫ μ[A] ▷ 𝟙_ C) := by
        rw [whisker_exchange]
      _ = (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ (b ≫ A ◁ ε) ⊗≫ μ[A] ≫ (ρ_ A).inv := by monoidal
      _ = (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ (η[A] ≫ (ρ_ A).inv) ⊗≫ μ[A] ≫ (ρ_ A).inv := by rw [h1]
      _ = (λ_ A).hom ≫ (ρ_ A).inv ≫ (A ◁ η[A] ≫ μ[A]) ≫ (ρ_ A).inv := by monoidal
      _ = (λ_ A).hom ≫ (ρ_ A).inv := by rw [mul_one]; monoidal

variable (A : C) [MonObj A] (X Y : C) [ExactPairing A A] [ExactPairing X Y]

/-- If the coevaluation of a self-dual algebra `A` is central, so is the coevaluation of
`A ⊗ X` and `Y ⊗ A`, for every exact pairing of `X` and `Y`. -/
theorem tensor_coevaluation_central
    (hb : (λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ η_ A A ≫ (α_ A A A).inv ≫ μ[A] ▷ A) :
    (ρ_ A).inv ≫ A ◁ η_ (A ⊗ X) (Y ⊗ A) ⊗≫ (μ[A] ▷ X) ▷ (Y ⊗ A) =
      (λ_ A).inv ≫ η_ (A ⊗ X) (Y ⊗ A) ▷ A ⊗≫ (A ⊗ X) ◁ (Y ◁ μ[A]) := by
  rw [ExactPairing.tensor_coevaluation]
  calc (ρ_ A).inv ≫ A ◁ (η_ A A ⊗≫ (A ◁ η_ X Y) ▷ A ⊗≫ 𝟙 _) ⊗≫ (μ[A] ▷ X) ▷ (Y ⊗ A)
      = (ρ_ A).inv ≫ A ◁ η_ A A ⊗≫
          ((A ⊗ A) ◁ (η_ X Y ▷ A) ≫ μ[A] ▷ ((X ⊗ Y) ⊗ A)) ⊗≫ 𝟙 _ := by monoidal
    _ = (ρ_ A).inv ≫ A ◁ η_ A A ⊗≫
          (μ[A] ▷ (𝟙_ C ⊗ A) ≫ A ◁ (η_ X Y ▷ A)) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = ((ρ_ A).inv ≫ A ◁ η_ A A ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ⊗≫
          A ◁ η_ X Y ▷ A ⊗≫ 𝟙 _ := by monoidal
    _ = ((λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ⊗≫
          A ◁ η_ X Y ▷ A ⊗≫ 𝟙 _ := by rw [hb]
    _ = (λ_ A).inv ≫ η_ A A ▷ A ⊗≫
          ((A ⊗ 𝟙_ C) ◁ μ[A] ≫ (A ◁ η_ X Y) ▷ A) ⊗≫ 𝟙 _ := by monoidal
    _ = (λ_ A).inv ≫ η_ A A ▷ A ⊗≫
          ((A ◁ η_ X Y) ▷ (A ⊗ A) ≫ (A ⊗ (X ⊗ Y)) ◁ μ[A]) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = (λ_ A).inv ≫ (η_ A A ⊗≫ (A ◁ η_ X Y) ▷ A ⊗≫ 𝟙 _) ▷ A ⊗≫ (A ⊗ X) ◁ (Y ◁ μ[A]) := by
        monoidal

/-- If the evaluation of a self-dual algebra `A` is balanced, so is the evaluation of `A ⊗ X`
and `Y ⊗ A`, for every exact pairing of `X` and `Y`. -/
theorem tensor_evaluation_balanced
    (hk : μ[A] ▷ A ≫ ε_ A A = (α_ A A A).hom ≫ A ◁ μ[A] ≫ ε_ A A) :
    (Y ◁ μ[A]) ▷ (A ⊗ X) ≫ ε_ (A ⊗ X) (Y ⊗ A) =
      𝟙 _ ⊗≫ (Y ⊗ A) ◁ (μ[A] ▷ X) ≫ ε_ (A ⊗ X) (Y ⊗ A) := by
  rw [ExactPairing.tensor_evaluation]
  calc (Y ◁ μ[A]) ▷ (A ⊗ X) ≫ 𝟙 _ ⊗≫ Y ◁ (ε_ A A ▷ X) ⊗≫ ε_ X Y
      = 𝟙 _ ⊗≫ Y ◁ ((μ[A] ▷ A ≫ ε_ A A) ▷ X) ⊗≫ ε_ X Y := by monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (((α_ A A A).hom ≫ A ◁ μ[A] ≫ ε_ A A) ▷ X) ⊗≫ ε_ X Y := by rw [hk]
    _ = 𝟙 _ ⊗≫ (Y ⊗ A) ◁ (μ[A] ▷ X) ≫ 𝟙 _ ⊗≫ Y ◁ (ε_ A A ▷ X) ⊗≫ ε_ X Y := by monoidal

end Frobenius

end FreeBimod

section Main

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

open ExactPairing

/-- **Free bimodules over a Frobenius algebra are dualizable.**  Let `ε : A ⟶ 𝟙` and
`b : 𝟙 ⟶ A ⊗ A` be a form and a central copairing of the algebra `A`, inverse to each other
on both sides.  An exact pairing of `X` and `Y` in the ambient category gives an exact pairing
of the free bimodules `A ⊗ (X ⊗ A)` and `A ⊗ (Y ⊗ A)` in the category of bimodules. -/
theorem BimodCatB.nonempty_exactPairing_free (A : Mon C) (ε : A.X ⟶ 𝟙_ C)
    (b : 𝟙_ C ⟶ A.X ⊗ A.X) (h1 : b ≫ A.X ◁ ε = η[A.X] ≫ (ρ_ A.X).inv)
    (h2 : b ≫ ε ▷ A.X = η[A.X] ≫ (λ_ A.X).inv)
    (h3 : (λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X)
    (X Y : C) [ExactPairing X Y] :
    Nonempty (@ExactPairing (BimodCatB A) _ _ (Bimod.free A A X) (Bimod.free A A Y)) := by
  let _ : ExactPairing A.X A.X := FreeBimod.frobeniusExactPairing ε b h1 h2 h3
  have hq := FreeBimod.tensor_coevaluation_central A.X X Y h3
  have hk : μ[A.X] ▷ A.X ≫ ε_ A.X A.X = (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] ≫ ε_ A.X A.X := by
    change μ[A.X] ▷ A.X ≫ μ[A.X] ≫ ε = (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] ≫ μ[A.X] ≫ ε
    rw [← Category.assoc, mul_assoc]
    simp only [Category.assoc]
  have hp := FreeBimod.tensor_evaluation_balanced A.X X Y hk
  exact BimodCatB.nonempty_exactPairing_of_pairing (Bimod.free A A X) (Bimod.free A A Y)
    (FreeBimod.coev A.X X Y) (FreeBimod.eval A.X X Y) (FreeBimod.coev_central A.X X Y hq)
    (FreeBimod.eval_balanced A.X X Y hp) (FreeBimod.eval_actLeft A.X X Y)
    (FreeBimod.eval_actRight A.X X Y) (FreeBimod.coev_eval A.X X Y)
    (FreeBimod.eval_coev A.X X Y)

end Main

end TensorCat
