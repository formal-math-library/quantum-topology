/-
Three operators on a space of the one-holed torus: the twist, a conjugate of it and the loop.
-/
import Canon.Lemmas.BordismPresentation.ModularFunctor.TorusRelations
import Canon.Lemmas.FrobeniusSchur.Bantay

/-!
# The product of twists along two crossing curves is the loop operator

Let a space have coordinates in the spaces `Hom(𝟙, V ⊗ (j ⊗ j*))`, let `A` be diagonal with the
twists, `D` the loop operator with the entries `d(j)/r` times the loop maps, and `B` such that
`B D = D A`.  Then `A B A = (r / τ⁻) D`: this follows from the braid relation of the loop maps and
from their square commuting with the twists.

## Main definitions and results

* `BordismPresentation.IsTwistOperator`, `BordismPresentation.IsLoopOperator`.
* `BordismPresentation.IsLoopOperator.sq_twist`: the square of the loop operator commutes with
  the twists.
* `BordismPresentation.twist_conj_twist_eq_loop`.
* `BordismPresentation.comp_loop_eq_loop_comp`: the conjugate of the twists by a map `X` is that by
  the loop operator when `X²` commutes with the twists and `X` differs from the loop operator by
  one which does.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u w

noncomputable section

namespace BordismPresentation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear ℂ C] {M : Type w} [AddCommGroup M] [Module ℂ M]

/-- An endomorphism that multiplies the coordinate of `j` by the twist of `j`. -/
def IsTwistOperator (θ : 𝟭 C ≅ 𝟭 C) {H : SimpleClass C → Type*}
    [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)] (c : ∀ j, M →ₗ[ℂ] H j) (A : M →ₗ[ℂ] M) :
    Prop :=
  ∀ j x, c j (A x) = twistScalar ℂ θ j.out • c j x

/-- An endomorphism whose entries are those of the S-move on the words `[V, j, j*]`. -/
def IsLoopOperator [Fintype (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C) (V : C) (r : ℂ)
    (c : ∀ j : SimpleClass C, M →ₗ[ℂ] (𝟙_ C ⟶ tensorWord [V, j.out, (j.out)ᘁ]))
    (D : M →ₗ[ℂ] M) : Prop :=
  ∀ j x, c j (D x) =
    ∑ i, (ribbonScalarDim ℂ θ j.out / r) • (c i x ≫ loopWord θ V i.out j.out)

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [Fintype (SimpleClass C)]
  {θ : 𝟭 C ≅ 𝟭 C}

omit [IsFusion ℂ C] in
/-- Weighted sums of composites of loop words are loop words of the sums. -/
theorem sum_smul_loopWord_comp (θ : 𝟭 C ≅ 𝟭 C) (V X Z : C) (w : SimpleClass C → ℂ) :
    ∑ a : SimpleClass C, w a • (loopWord θ V X a.out ≫ loopWord θ V a.out Z) =
      V ◁ (X ◁ (ρ_ Xᘁ).hom ≫
        (∑ a : SimpleClass C, w a • (loopMap θ X a.out ≫ loopMap θ a.out Z)) ≫
          Z ◁ (ρ_ Zᘁ).inv) := by
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, whiskerLeft_sum, Linear.smul_comp,
    Linear.comp_smul, MonoidalLinear.whiskerLeft_smul]
  refine Finset.sum_congr rfl fun a _ => congrArg (w a • ·) ?_
  have key {P Q R S' T U : C} (f : P ⟶ Q) (g : Q ⟶ R) (e : R ≅ S') (g' : R ⟶ T) (k : T ⟶ U) :
      (f ≫ g ≫ e.hom) ≫ e.inv ≫ g' ≫ k = f ≫ (g ≫ g') ≫ k := by simp
  exact (whiskerLeft_comp V _ _).symm.trans
    (congrArg (V ◁ ·) (key _ _ (whiskerLeftIso a.out (ρ_ a.outᘁ).symm) _ _))

variable [DecidableEq (SimpleClass C)]

/-- The braid relation of the loop words. -/
theorem sum_dim_inv_twist_smul_loopWord_comp (h : IsModular ℂ θ) (V : C) (i j : SimpleClass C) :
    ∑ a : SimpleClass C, (ribbonScalarDim ℂ θ a.out * (twistScalar ℂ θ a.out)⁻¹) •
        (loopWord θ V i.out a.out ≫ loopWord θ V a.out j.out) =
      (gaussSum ℂ θ (-1) * (twistScalar ℂ θ i.out * twistScalar ℂ θ j.out)) •
        loopWord θ V i.out j.out := by
  rw [sum_smul_loopWord_comp, sum_dim_inv_twist_smul_loopMap_comp_out ℂ h]
  simp only [loopWord, Linear.smul_comp, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul]
  rfl

/-- The square of the loop words only pairs dual colours. -/
theorem sum_dim_smul_loopWord_comp_eq_zero (h : IsModular ℂ θ) (V : C) {i j : SimpleClass C}
    (hij : j ≠ SimpleClass.dual ℂ i) :
    ∑ a : SimpleClass C, ribbonScalarDim ℂ θ a.out •
        (loopWord θ V i.out a.out ≫ loopWord θ V a.out j.out) = 0 := by
  rw [sum_smul_loopWord_comp, sum_dim_smul_loopMap_comp_out_eq_zero ℂ h hij]
  simp only [Limits.zero_comp, Limits.comp_zero, MonoidalPreadditive.whiskerLeft_zero]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DecidableEq (SimpleClass C)] in
/-- The entries of two loop operators with weights `w` between them. -/
theorem IsLoopOperator.apply_apply {V : C} {r : ℂ}
    {c : ∀ j : SimpleClass C, M →ₗ[ℂ] (𝟙_ C ⟶ tensorWord [V, j.out, (j.out)ᘁ])}
    {D : M →ₗ[ℂ] M} (hD : IsLoopOperator θ V r c D) (w : SimpleClass C → ℂ) (j : SimpleClass C)
    (y z : M) (hz : ∀ a, c a z = w a • c a (D y)) :
    c j (D z) = ∑ i, (ribbonScalarDim ℂ θ j.out / r ^ 2) • (c i y ≫
      ∑ a : SimpleClass C, (ribbonScalarDim ℂ θ a.out * w a) •
        (loopWord θ V i.out a.out ≫ loopWord θ V a.out j.out)) := by
  rw [hD]
  simp only [hz, hD _ y, Finset.smul_sum, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  congr 1
  ring

/-- The square of the loop operator commutes with the twists. -/
theorem IsLoopOperator.sq_twist (h : IsModular ℂ θ) {V : C} {r : ℂ}
    {c : ∀ j : SimpleClass C, M →ₗ[ℂ] (𝟙_ C ⟶ tensorWord [V, j.out, (j.out)ᘁ])}
    (hc : ∀ x y, (∀ j, c j x = c j y) → x = y) {D A : M →ₗ[ℂ] M}
    (hD : IsLoopOperator θ V r c D) (hA : IsTwistOperator θ c A) (y : M) :
    D (D (A y)) = A (D (D y)) := by
  refine hc _ _ fun j => ?_
  rw [hA, hD.apply_apply (fun _ => 1) j (A y) _ (fun a => (one_smul _ _).symm),
    hD.apply_apply (fun _ => 1) j y _ (fun a => (one_smul _ _).symm), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_one]
  rcases eq_or_ne j (SimpleClass.dual ℂ i) with rfl | hij
  · rw [hA, h.1.2.twistScalar_dual_out ℂ i, Linear.smul_comp, smul_smul, smul_smul, mul_comm]
  · rw [sum_dim_smul_loopWord_comp_eq_zero h V hij]
    simp

/-- **The conjugate of the twists.**  If `P X` is the loop operator `D`, `P` commutes with the
twists `A`, so does `X²`, and `B X = X A`, then `B D = D A`. -/
theorem comp_loop_eq_loop_comp (h : IsModular ℂ θ) {V : C} {r : ℂ}
    {c : ∀ j : SimpleClass C, M →ₗ[ℂ] (𝟙_ C ⟶ tensorWord [V, j.out, (j.out)ᘁ])}
    (hc : ∀ x y, (∀ j, c j x = c j y) → x = y) {D A B : M →ₗ[ℂ] M} (X P : M ≃ₗ[ℂ] M)
    (hD : IsLoopOperator θ V r c D) (hA : IsTwistOperator θ c A)
    (hPX : ∀ x, P (X x) = D x) (hPA : ∀ x, P (A x) = A (P x))
    (hXA : ∀ x, X (X (A x)) = A (X (X x))) (hB : ∀ x, B (X x) = X (A x)) (x : M) :
    B (D x) = D (A x) := by
  set E := X.trans P with hE
  have hEx : ∀ x, E x = D x := hPX
  have hEA : ∀ x, E (E (A x)) = A (E (E x)) := fun x => by
    simpa [hEx] using hD.sq_twist h hc hA x
  have h3 : ∀ x, X (E (A x)) = A (X (E x)) := fun x => by
    apply P.injective
    rw [hPA]
    exact hEA x
  obtain ⟨y, rfl⟩ : ∃ y, E.symm (X y) = x := ⟨X.symm (E x), by simp⟩
  rw [← hEx, E.apply_symm_apply, hB, ← hEx]
  apply X.injective
  rw [h3, E.apply_symm_apply]
  exact hXA y

/-- **The twists about two crossing curves.**  With diagonal twists `A`, loop operator `D` and
`B D = D A` one has `A B A = (r / τ⁻) D`. -/
theorem twist_conj_twist_eq_loop (h : IsModular ℂ θ) {r : ℂ}
    (hr : r ^ 2 = premodularDim ℂ θ) (V : C)
    (c : ∀ j : SimpleClass C, M →ₗ[ℂ] (𝟙_ C ⟶ tensorWord [V, j.out, (j.out)ᘁ]))
    (hc : ∀ x y, (∀ j, c j x = c j y) → x = y) (A : M ≃ₗ[ℂ] M) (B : M →ₗ[ℂ] M)
    {D : M →ₗ[ℂ] M} (hD : IsLoopOperator θ V r c D) (hA : IsTwistOperator θ c A.toLinearMap)
    (hsurj : Function.Surjective D) (hBD : ∀ x, B (D x) = D (A x)) (x : M) :
    A (B (A x)) = (r / gaussSum ℂ θ (-1)) • D x := by
  have hg : gaussSum ℂ θ (-1) ≠ 0 := by
    intro h0
    have h1 := h.gaussSum_mul_gaussSum ℂ
    rw [h0, mul_zero] at h1
    exact h.premodularDim_ne_zero ℂ h1.symm
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hr
    exact h.premodularDim_ne_zero ℂ hr.symm
  have ht : ∀ j : SimpleClass C, twistScalar ℂ θ j.out ≠ 0 := fun j =>
    twistScalar_out_ne_zero ℂ θ j
  have hA' : ∀ j y, c j (A.symm y) = (twistScalar ℂ θ j.out)⁻¹ • c j y := fun j y => by
    have h1 := hA j (A.symm y)
    rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
    rw [h1, smul_smul, inv_mul_cancel₀ (ht j), one_smul]
  have hbraid : ∀ y, D (A.symm (D y)) = (gaussSum ℂ θ (-1) / r) • A (D (A y)) := fun y => by
    refine hc _ _ fun j => ?_
    rw [hD.apply_apply (fun a => (twistScalar ℂ θ a.out)⁻¹) j y _ (fun a => hA' a _), map_smul]
    change _ = _ • c j (A.toLinearMap (D (A.toLinearMap y)))
    rw [hA, hD]
    simp only [hA _ y, Finset.smul_sum, Linear.smul_comp, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_dim_inv_twist_smul_loopWord_comp h, Linear.comp_smul, smul_smul]
    congr 1
    field_simp
  have hsq : ∀ y, D (D (A.symm y)) = A.symm (D (D y)) := fun y => A.eq_symm_apply.2
    ((hD.sq_twist h hc hA (A.symm y)).symm.trans (by
      rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]))
  have hAD : ∀ y, A (D y) = (r / gaussSum ℂ θ (-1)) • D (A.symm (D (A.symm y))) := fun y => by
    rw [hbraid, A.apply_symm_apply, smul_smul, div_mul_div_cancel₀ hg, div_self hr0, one_smul]
  obtain ⟨y, rfl⟩ := hsurj x
  rw [hAD y, map_smul, map_smul, hBD, A.apply_symm_apply, hsq, A.apply_symm_apply]

end BordismPresentation

end
