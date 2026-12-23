/-
Equivariant derivations of an affine torsor.
-/
import Canon.ClassicalLanglands.AdjointComodule
import Canon.Lemmas.AffineGroup.Torsor.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# Infinitesimal automorphisms of an affine torsor

For a torsor `Spec A → Spec R` under `G = Spec H` a derivation of `A` over `R` is a map
`δ : Spec A → Lie G`, read as a linear map `H → A` with the Leibniz rule at the unit: the
derivation is `b ↦ ∑ b₀ δ(b₁)`.

## Main results

* `RightComodule.IsAlgebraCoaction.derivationOfForm`: the derivation of a linear map with the
  Leibniz rule at the unit.
-/

noncomputable section

open TensorProduct Coalgebra HopfAlgebra WithConv

universe u

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- `f ↦ f (g⁻¹ x g)`: the first tensor factor is that of `x`, the second that of `g`. -/
def inverseConjugation : H →ₐ[k] H ⊗[k] H :=
  (Algebra.TensorProduct.map (AlgHom.id k H) (antipodeAlgHom k H)).comp (conjugationAlgHom k H)

/-- `g (g⁻¹ x g) = x g` on functions. -/
theorem lift_includeRight_inverseConjugation (f : H) :
    Algebra.TensorProduct.lift (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
      inverseConjugation (fun _ _ ↦ Commute.all _ _) (comul f) = comul (R := k) f := by
  let L : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
  let Rg : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
  have hS : Points.ofAlgHom k H (Rg.comp (antipodeAlgHom k H)) =
      (Points.ofAlgHom k H Rg)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left (Points.val_injective (congrArg WithConv.ofConv ?_))
    rw [Units.val_mul, Units.val_one, Points.val_ofAlgHom, Points.val_ofAlgHom]
    exact comp_antipode_mul (toConv Rg)
  have h1 : (Algebra.TensorProduct.map (AlgHom.id k H) (antipodeAlgHom k H)).comp
      Algebra.TensorProduct.includeRight = Rg.comp (antipodeAlgHom k H) :=
    AlgHom.ext fun a ↦ by simp [Rg]
  have h2 : (Algebra.TensorProduct.map (AlgHom.id k H) (antipodeAlgHom k H)).comp
      Algebra.TensorProduct.includeLeft = L :=
    AlgHom.ext fun a ↦ by simp [L]
  have h : Points.ofAlgHom k H Rg * Points.ofAlgHom k H inverseConjugation =
      Points.ofAlgHom k H ((AlgHom.id k (H ⊗[k] H)).comp (Bialgebra.comulAlgHom k H)) := by
    rw [inverseConjugation, comp_conjugationAlgHom, h1, h2, hS, inv_inv,
      Points.ofAlgHom_comp_comul, AlgHom.id_comp, AlgHom.id_comp, mul_assoc, ← mul_assoc,
      mul_inv_cancel, one_mul]
  have := congrArg (fun g : Points k H (H ⊗[k] H) ↦ g.val.ofConv f) h
  simp only [Units.val_mul, Points.val_ofAlgHom, AlgHom.convMul_apply, AlgHom.id_comp,
    Bialgebra.comulAlgHom_apply] at this
  refine Eq.trans ?_ this
  induction comul (R := k) f with
  | zero => simp
  | tmul a b => simp [Rg]
  | add x y hx hy => simp only [map_add, hx, hy]

end HopfAlgebra

namespace RightComodule.IsAlgebraCoaction

variable {k H R A : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R] [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  {P : RightComodule k H A}

/-- The bilinear map `(a, h) ↦ a δ(h)`. -/
def formPairing (δ : H →ₗ[k] A) : A ⊗[k] H →ₗ[k] A := LinearMap.mul' k A ∘ₗ δ.lTensor A

/-- The pairing on a pure tensor. -/
@[simp]
theorem formPairing_tmul (δ : H →ₗ[k] A) (a : A) (h : H) :
    formPairing δ (a ⊗ₜ h) = a * δ h := by
  simp [formPairing]

/-- The pairing is linear in the left factor. -/
theorem formPairing_tmul_one_mul (δ : H →ₗ[k] A) (a : A) (z : A ⊗[k] H) :
    formPairing δ ((a ⊗ₜ 1) * z) = a * formPairing δ z := by
  induction z with
  | zero => simp
  | tmul b h => simp [mul_assoc]
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]

/-- A linear map `H → A` with the Leibniz rule at the unit. -/
def IsPointedDerivation (δ : H →ₗ[k] A) : Prop :=
  ∀ x y, δ (x * y) = counit (R := k) x • δ y + counit (R := k) y • δ x

/-- A pointed derivation kills `1`. -/
theorem IsPointedDerivation.map_one {δ : H →ₗ[k] A} (hδ : IsPointedDerivation δ) : δ 1 = 0 := by
  simpa using hδ 1 1

variable (hP : P.IsAlgebraCoaction)

/-- The derivation `b ↦ ∑ b₀ δ(b₁)` of a linear map with the Leibniz rule at the unit. -/
def derivationOfForm (hPR : P.IsInvariantOver R) (δ : H →ₗ[k] A) (hδ : IsPointedDerivation δ) :
    Derivation R A A :=
  Derivation.mk'
    { toFun := fun b ↦ formPairing δ (P.coact b)
      map_add' := fun a b ↦ by rw [map_add, map_add]
      map_smul' := fun r b ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, hP.coact_mul,
          show P.coact (algebraMap R A r) = algebraMap R A r ⊗ₜ 1 from hPR r,
          formPairing_tmul_one_mul, Algebra.smul_def] }
    fun a b ↦ by
      let E : A ⊗[k] H →ₐ[k] A := (Algebra.TensorProduct.rid k k A).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.counitAlgHom k H))
      have hE : ∀ z w, formPairing δ (z * w) = E z * formPairing δ w + E w * formPairing δ z := by
        intro z w
        induction z with
        | zero => simp
        | add x y hx hy => simp only [add_mul, map_add, hx, hy]; ring
        | tmul p g =>
          induction w with
          | zero => simp
          | add x y hx hy => simp only [mul_add, map_add, hx, hy]; ring
          | tmul q g' =>
            simp [E, hδ g g', Algebra.smul_def]
            ring
      have hEc : ∀ c, E (P.coact c) = c := fun c ↦ P.rid_lTensor_counit_coact c
      show formPairing δ (P.coact (a * b)) =
        a • formPairing δ (P.coact b) + b • formPairing δ (P.coact a)
      rw [hP.coact_mul, hE, hEc, hEc, smul_eq_mul, smul_eq_mul]

omit [Algebra k R] [IsScalarTower k R A] in
/-- The value of the derivation of a form. -/
@[simp]
theorem derivationOfForm_apply (hPR : P.IsInvariantOver R) (δ : H →ₗ[k] A)
    (hδ : IsPointedDerivation δ) (b : A) :
    hP.derivationOfForm hPR δ hδ b = formPairing δ (P.coact b) :=
  rfl

end RightComodule.IsAlgebraCoaction
