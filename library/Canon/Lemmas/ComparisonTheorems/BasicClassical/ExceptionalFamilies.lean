import Canon.Lemmas.ComparisonTheorems.BasicClassical.EvenPart
import Canon.Lemmas.LieSuper.DTwoOneForm
import Canon.Lemmas.LieSuper.PlaneForm
import Mathlib.Algebra.Lie.Prod

/-!
# The exceptional families are metrized with reductive even part

The even part of `D(2,1;α)` is a product of three copies of `sl(2)`, and those of `F(4)` and `G(3)`
are `sl(2) × so(7)` and `sl(2) × G₂`.  On these Lie algebras the metrizing form is a combination of
trace forms, so brackets with the radical are orthogonal to all even elements, and the even part is
reductive.

## Main results

* `ComparisonTheorems.BasicClassical.exists_isMetrized_of_isDTwoOneAlpha`,
  `ComparisonTheorems.BasicClassical.exists_isMetrized_of_isFFour`,
  `ComparisonTheorems.BasicClassical.exists_isMetrized_of_isGThree`: a metrizing form, and a reductive
  even part.
-/

namespace ComparisonTheorems.BasicClassical

open LieSuperalgebraB Matrix LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K]

/-! ### The family `D(2,1;α)` -/

/-- The homomorphism from the even part of `D(2,1;α)` to the triples of matrices of size two. -/
def dTwoOneEvenHom (σ₁ σ₂ σ₃ : K) (hσ : σ₁ + σ₂ + σ₃ = 0) :
    (dTwoOne σ₁ σ₂ σ₃ hσ).part 0 →ₗ⁅K⁆
      Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K where
  toFun x := x.1.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {x y} := by
    have hx : x.1.1.2 = 0 := mem_dTwoOnePart_zero.1 x.2
    have hy : y.1.1.2 = 0 := mem_dTwoOnePart_zero.1 y.2
    change (dTwoOneBracket σ₁ σ₂ σ₃ x.1.1 y.1.1).1 = _
    simp only [dTwoOneBracket, hx, hy, swapLeft_zero, swapOuter_zero, pairFirst_zero_left,
      smul_zero, add_zero]
    rfl

variable [IsAlgClosed K]

/-- The Lie superalgebra `D(2,1;α)` with `α ≠ 0, -1` has a metrizing form, and its even part is
reductive. -/
theorem exists_isMetrized_of_isDTwoOneAlpha {L : Type*} [AddCommGroup L] [Module K L]
    {g : LieSuperalgebraB K L} {α : K} (h0 : α ≠ 0) (h1 : α ≠ -1) (h : g.IsDTwoOneAlpha α) :
    (∃ B, g.IsMetrized B) ∧ LieAlgebra.HasCentralRadical K (g.part 0) := by
  have hσ : (1 + α) + -1 + -α = 0 := by ring
  have hmet := dTwoOne_isMetrized two_ne_zero (1 + α) (-1) (-α) hσ
    (fun h2 ↦ h1 (by linear_combination h2)) (neg_ne_zero.2 one_ne_zero) (neg_ne_zero.2 h0)
  refine exists_isMetrized_of_isIsomorphic
    ((dTwoOne_isSubquotientOf (1 + α) (-1) (-α) hσ).isIsomorphic h) hmet
    (hasCentralRadical_part_zero_of_isMetrized hmet fun x y z hy ↦ ?_)
  let φ := dTwoOneEvenHom (1 + α) (-1) (-α) hσ
  have e1 := trace_lie_mul_eq_zero ((LieHom.fst K _ _).comp φ) hy x z
  have e2 := trace_lie_mul_eq_zero
    ((LieHom.fst K _ _).comp ((LieHom.snd K _ _).comp φ)) hy x z
  have e3 := trace_lie_mul_eq_zero
    ((LieHom.snd K _ _).comp ((LieHom.snd K _ _).comp φ)) hy x z
  have hz : z.1.1.2 = 0 := mem_dTwoOnePart_zero.1 z.2
  have h4 := dTwoOneAmbientForm_apply (1 + α) (-1) (-α) (⁅x, y⁆ : _).1.1 z.1.1
  rw [hz, tensorPairing_zero_right, mul_zero, sub_zero] at h4
  refine h4.trans ?_
  have e1' : (⁅x, y⁆.1.1.1.1 * z.1.1.1.1).trace = 0 := e1
  have e2' : (⁅x, y⁆.1.1.1.2.1 * z.1.1.1.2.1).trace = 0 := e2
  have e3' : (⁅x, y⁆.1.1.1.2.2 * z.1.1.1.2.2).trace = 0 := e3
  rw [e1', e2', e3', mul_zero, mul_zero, mul_zero, add_zero, add_zero]

/-! ### The exceptional Lie superalgebras `F(4)` and `G(3)` -/

/-- Let `S` be a Lie algebra of matrices and `g` a Lie superalgebra structure on `sl(2) ⊕ S ⊕ M`
with even part `sl(2) ⊕ S`.  If a form that is a combination of trace forms on the even part
metrizes `g`, then the even part is reductive. -/
theorem hasCentralRadical_of_isMetrized_pairingForm {n : ℕ}
    {S : LieSubalgebra K (Matrix (Fin n) (Fin n) K)} {M : Type*} [AddCommGroup M] [Module K M]
    [Module.Finite K M] {g : LieSuperalgebraB K ((sl (Fin 2) K × S) × M)}
    (h0 : ∀ x ∈ g.part 0, x.2 = 0)
    (hb : ∀ x ∈ g.part 0, ∀ y ∈ g.part 0, (g.bracket x y).1 = ⁅x.1, y.1⁆) {α β : K}
    {ω : LinearMap.BilinForm K M}
    (h : g.IsMetrized (pairingForm (planeEvenForm α β (traceFormOn S)) ω)) :
    LieAlgebra.HasCentralRadical K (g.part 0) := by
  refine hasCentralRadical_part_zero_of_isMetrized h fun x y z hy ↦ ?_
  let φ : g.part 0 →ₗ⁅K⁆ sl (Fin 2) K × S :=
    { toFun := fun x ↦ x.1.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {x y} ↦ hb x.1 x.2 y.1 y.2 }
  have e1 : (⁅x, y⁆.1.1.1.1 * z.1.1.1.1).trace = 0 :=
    trace_lie_mul_eq_zero ((sl (Fin 2) K).incl.comp ((LieHom.fst K _ _).comp φ)) hy x z
  have e2 : (⁅x, y⁆.1.1.2.1 * z.1.1.2.1).trace = 0 :=
    trace_lie_mul_eq_zero (S.incl.comp ((LieHom.snd K _ _).comp φ)) hy x z
  have h4 := pairingForm_apply (planeEvenForm α β (traceFormOn S)) ω ⁅x, y⁆.1 z.1
  rw [h0 z.1 z.2, map_zero, add_zero, planeEvenForm_apply, traceFormOn_apply, e1, e2, mul_zero,
    mul_zero, add_zero] at h4
  exact h4

/-- The Lie superalgebra `F(4)` has a metrizing form, and its even part is reductive. -/
theorem exists_isMetrized_of_isFFour {L : Type*} [AddCommGroup L] [Module K L]
    {g : LieSuperalgebraB K L} (h : g.IsFFour) :
    (∃ B, g.IsMetrized B) ∧ LieAlgebra.HasCentralRadical K (g.part 0) := by
  have h0 : ∀ x ∈ (fFour K).part 0, x.2 = 0 := fun x hx ↦ mem_pairingPart_zero.1 hx
  refine exists_isMetrized_of_isIsomorphic ((fFour_isFFour K).isIsomorphic h) fFour_isMetrized
    (hasCentralRadical_of_isMetrized_pairingForm h0 (fun x hx y _ ↦ ?_) fFour_isMetrized)
  have h1 := congrArg Prod.fst (pairingBracket_apply (planeAct (spinAct K))
    (planePair (dotProductBilin K K) (spinPair K) (-3)) x y)
  rwa [h0 x hx, map_zero, LinearMap.zero_apply, add_zero] at h1

/-- The Lie superalgebra `G(3)` has a metrizing form, and its even part is reductive. -/
theorem exists_isMetrized_of_isGThree {L : Type*} [AddCommGroup L] [Module K L]
    {g : LieSuperalgebraB K L} (h : g.IsGThree) :
    (∃ B, g.IsMetrized B) ∧ LieAlgebra.HasCentralRadical K (g.part 0) := by
  have h0 : ∀ x ∈ (gThree K).part 0, x.2 = 0 := fun x hx ↦ mem_pairingPart_zero.1 hx
  refine exists_isMetrized_of_isIsomorphic ((gThree_isGThree K).isIsomorphic h) gThree_isMetrized
    (hasCentralRadical_of_isMetrized_pairingForm h0 (fun x hx y _ ↦ ?_) gThree_isMetrized)
  have h1 := congrArg Prod.fst (pairingBracket_apply (planeAct (gTwoAct K))
    (planePair (dotProductBilin K K) (gTwoPair K) (-4)) x y)
  rwa [h0 x hx, map_zero, LinearMap.zero_apply, add_zero] at h1

end ComparisonTheorems.BasicClassical
