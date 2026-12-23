import Canon.Hopf.FRT.Bialgebra
import Canon.FurtherTheorems.QuantumMatrixGroups.Convolution
import Canon.QuantumGroup.DualConvolution
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Tests for the convolution product

The product is that of Mathlib's convolution ring. The tests prove the laws of an algebra and
compute the values on group-like elements, on matrix coefficients and on tensors: the convolution
product of the characters of two matrices is the character of the product of the matrices.
-/

namespace FurtherTheorems.ConvolutionSanity

open TensorProduct

section General

variable {k C A : Type*} [CommRing k] [AddCommGroup C] [Module k C] [Coalgebra k C] [Ring A]
  [Algebra k A] (f g h : C →ₗ[k] A)

/-- The convolution product is the product of Mathlib's convolution ring of linear maps. -/
theorem convolution_eq : convolution f g = (WithConv.toConv f * WithConv.toConv g).ofConv := rfl

/-- The value at an element with comultiplication `∑ aᵢ ⊗ bᵢ` is `∑ f aᵢ * g bᵢ`. -/
theorem convolution_apply {ι : Type*} {s : Finset ι} {x : C} {a b : ι → C}
    (h : Coalgebra.comul (R := k) x = ∑ i ∈ s, a i ⊗ₜ b i) :
    convolution f g x = ∑ i ∈ s, f (a i) * g (b i) := by
  simp [convolution, h]

/-- The product is associative. -/
theorem convolution_assoc : convolution (convolution f g) h = convolution f (convolution g h) :=
  congrArg WithConv.ofConv (mul_assoc (WithConv.toConv f) (.toConv g) (.toConv h))

/-- The counit, followed by the unit of the algebra, is a unit for the product. -/
theorem convolution_unit : convolution f (Algebra.linearMap k A ∘ₗ Coalgebra.counit) = f ∧
    convolution (Algebra.linearMap k A ∘ₗ Coalgebra.counit) f = f :=
  ⟨congrArg WithConv.ofConv (mul_one (WithConv.toConv f)),
    congrArg WithConv.ofConv (one_mul (WithConv.toConv f))⟩

end General

section Values

variable {k : Type*} [CommRing k]

/-- On a group-like element the values are multiplied, in the order of the two maps. -/
theorem convolution_single {G A : Type*} [Ring A] [Algebra k A] (f g : MonoidAlgebra k G →ₗ[k] A)
    (x : G) : convolution f g (.single x 1) = f (.single x 1) * g (.single x 1) := by
  simp [convolution]

/-- The bilinear forms on a coalgebra are linear forms on its tensor square. Their convolution
product has the value `∑ r(x₁, y₁) s(x₂, y₂)` at `(x, y)`. -/
theorem convolution_lift_tmul {H ι κ : Type*} [AddCommGroup H] [Module k H] [Coalgebra k H]
    (r s : H →ₗ[k] H →ₗ[k] k) {I : Finset ι} {J : Finset κ} {x y : H} {a b : ι → H} {c d : κ → H}
    (hx : Coalgebra.comul (R := k) x = ∑ i ∈ I, a i ⊗ₜ b i)
    (hy : Coalgebra.comul (R := k) y = ∑ j ∈ J, c j ⊗ₜ d j) :
    convolution (lift r) (lift s) (x ⊗ₜ y) =
      ∑ i ∈ I, ∑ j ∈ J, r (a i) (c j) * s (b i) (d j) := by
  rw [convolution, LinearMap.comp_apply, LinearMap.comp_apply, comul_tmul, hx, hy,
    Finset.sum_comm]
  simp [sum_tmul, tmul_sum]

/-- The antipode of a Hopf algebra is the inverse of the identity for the convolution product. -/
theorem convolution_antipode (H : Type*) [Ring H] [HopfAlgebra k H] :
    convolution LinearMap.id (HopfAlgebra.antipode k) =
        Algebra.linearMap k H ∘ₗ Coalgebra.counit ∧
      convolution (HopfAlgebra.antipode k) LinearMap.id =
        Algebra.linearMap k H ∘ₗ Coalgebra.counit :=
  ⟨HopfAlgebra.mul_antipode_lTensor_comul, HopfAlgebra.mul_antipode_rTensor_comul⟩

/-- The product on the dual of a quantized enveloping algebra is the convolution product for the
comultiplication of Berenstein and Zelevinsky. -/
theorem dualConvolution_eq {I Λ : Type*} [AddCommGroup Λ] (k : Type*) [Field k] (q : kˣ)
    {C : QuantumGroup.CartanDatum I} (R : QuantumGroup.LatticeDatum C Λ)
    (f g : Module.Dual k (QuantumGroup.Uq k q R)) :
    QuantumGroup.Uq.dualConvolution k q R f g =
      letI := QuantumGroup.Uq.bialgebraCop k q R
      convolution f g := rfl

end Values

section Matrices

open FRTBialgebra

variable {k : Type*} [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι]
  {R : Matrix (ι × ι) (ι × ι) k}

/-- On the generators of the bialgebra of a matrix `R` the matrices of values are multiplied. -/
theorem convolution_gen (f g : FRTBialgebra R →ₗ[k] k) (i j : ι) :
    convolution f g (gen R i j) = ∑ l, f (gen R i l) * g (gen R l j) := by
  simp [convolution, comul_gen]

/-- The convolution product of the characters given by two matrices is the character given by the
product of the matrices. -/
theorem convolution_lift {X Y : Matrix ι ι k} (hX : Bialgebra.FRT.IsRTT R X)
    (hY : Bialgebra.FRT.IsRTT R Y) (hXY : Bialgebra.FRT.IsRTT R (X * Y)) :
    convolution (lift X hX).toLinearMap (lift Y hY).toLinearMap = (lift (X * Y) hXY).toLinearMap :=
  congrArg AlgHom.toLinearMap (hom_ext (f := ((Algebra.TensorProduct.lmul' k).comp
    (Algebra.TensorProduct.map (lift X hX) (lift Y hY))).comp (Bialgebra.comulAlgHom k _))
      fun i j => by simp [comul_gen, lift_gen, Matrix.mul_apply])

/-- The convolution product is not commutative. -/
theorem exists_convolution_ne :
    ∃ f g : FRTBialgebra (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) →ₗ[ℚ] ℚ,
      convolution f g ≠ convolution g f := by
  have hX (X : Matrix (Fin 2) (Fin 2) ℚ) :
      Bialgebra.FRT.IsRTT (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) X := fun i j m l => by simp
  refine ⟨(lift !![0, 1; 0, 0] (hX _)).toLinearMap, (lift !![0, 0; 1, 0] (hX _)).toLinearMap,
    fun h => ?_⟩
  have := congrArg (fun f => f (gen _ 0 0)) h
  simp [convolution_gen, lift_gen] at this

end Matrices

/-- The convolution product of two endomorphisms is not their composite: in a group algebra the
product of the identity with itself squares the elements of the group. -/
theorem exists_convolution_ne_comp :
    ∃ f g : Module.End ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))), convolution f g ≠ f ∘ₗ g := by
  refine ⟨LinearMap.id, LinearMap.id, fun h => ?_⟩
  have := congrArg (fun f => f (.single (Multiplicative.ofAdd 1) 1)) h
  simp only [convolution_single, LinearMap.comp_apply, LinearMap.id_apply,
    MonoidAlgebra.single_mul_single, one_mul] at this
  exact absurd ((MonoidAlgebra.single_left_inj one_ne_zero).1 this) (by decide)

end FurtherTheorems.ConvolutionSanity
