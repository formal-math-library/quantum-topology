import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Abel

/-!
# The equivariant elements of the regular comodule tensored with a comodule

For a commutative Hopf algebra `H` and a comodule `V`, the map `h ⊗ v ↦ h v₁ ⊗ v₀` identifies
the diagonal coaction on `H ⊗ V` with the coaction on the first factor, so the invariant
elements of `H ⊗ V` are a copy of `V`, read off by the counit. This is the case of the trivial
torsor in the computation of associated bundles.
-/

noncomputable section

open TensorProduct Coalgebra HopfAlgebra

namespace RightComodule

/-- The codomain of the diagonal coaction on `H ⊗ V` is a group. -/
local instance (priority := high) {k H V : Type*} [CommRing k] [CommRing H] [Algebra k H]
    [AddCommGroup V] [Module k V] : AddCommGroup ((H ⊗[k] V) ⊗[k] H) :=
  TensorProduct.addCommGroup

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {V : Type*} [AddCommGroup V] [Module k V] (δ : RightComodule k H V)

/-- The twist `h ⊗ v ↦ h f(v₁) ⊗ v₀` of `H ⊗ V` by a linear map `f`. -/
def twist (f : H →ₗ[k] H) : H ⊗[k] V →ₗ[k] H ⊗[k] V :=
  (LinearMap.mul' k H).rTensor V ∘ₗ (TensorProduct.assoc k H H V).symm.toLinearMap ∘ₗ
    (TensorProduct.map f LinearMap.id ∘ₗ (TensorProduct.comm k V H).toLinearMap ∘ₗ
      δ.coact).lTensor H

/-- The twist on a pure tensor. -/
theorem twist_tmul (f : H →ₗ[k] H) (h : H) (v : V) :
    δ.twist f (h ⊗ₜ v) = ((LinearMap.mulLeft k h) ∘ₗ f).rTensor V
      (TensorProduct.comm k V H (δ.coact v)) := by
  simp only [twist, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
  induction δ.coact v using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, tmul_add, ha, hb]

/-- Twists compose by the convolution product. -/
theorem twist_comp (f g : H →ₗ[k] H) :
    δ.twist f ∘ₗ δ.twist g =
      δ.twist (LinearMap.mul' k H ∘ₗ TensorProduct.map f g ∘ₗ comul) := by
  refine TensorProduct.ext' fun h v ↦ ?_
  have hco := LinearMap.congr_fun δ.coassoc v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco
  simp only [LinearMap.comp_apply, twist_tmul]
  let Ψ : V ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] V :=
    (LinearMap.mulLeft k h ∘ₗ LinearMap.mul' k H ∘ₗ TensorProduct.map f g).rTensor V ∘ₗ
      (TensorProduct.comm k V (H ⊗[k] H)).toLinearMap
  have h₁ : δ.twist f (((LinearMap.mulLeft k h) ∘ₗ g).rTensor V
        (TensorProduct.comm k V H (δ.coact v))) =
      Ψ (TensorProduct.assoc k V H H (δ.coact.rTensor H (δ.coact v))) := by
    induction δ.coact v using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      simp only [TensorProduct.comm_tmul, LinearMap.rTensor_tmul, twist_tmul]
      induction δ.coact a using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
      | tmul x y => simp [Ψ, mul_comm (g b)]
  rw [h₁, hco]
  induction δ.coact v using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp [Ψ]

/-- The twist by the unit of convolution is the identity. -/
theorem twist_one :
    δ.twist (Algebra.linearMap k H ∘ₗ counit) = LinearMap.id := by
  refine TensorProduct.ext' fun h v ↦ ?_
  have hc := LinearMap.congr_fun δ.coact_counit v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at hc
  rw [twist_tmul, LinearMap.id_apply]
  conv_rhs => rw [← hc]
  induction δ.coact v using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, tmul_add, ha, hb]
  | tmul a b =>
    simp [TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]

/-- Twisting by the antipode undoes twisting by the identity. -/
theorem twist_antipode_comp_twist_id :
    δ.twist (antipode k) ∘ₗ δ.twist LinearMap.id = LinearMap.id := by
  rw [twist_comp, ← δ.twist_one]
  congr 1
  refine LinearMap.ext fun x ↦ ?_
  simpa [LinearMap.rTensor_def] using mul_antipode_rTensor_comul_apply (R := k) x

/-- Twisting by the identity undoes twisting by the antipode. -/
theorem twist_id_comp_twist_antipode :
    δ.twist LinearMap.id ∘ₗ δ.twist (antipode k) = LinearMap.id := by
  rw [twist_comp, ← δ.twist_one]
  congr 1
  refine LinearMap.ext fun x ↦ ?_
  simpa [LinearMap.lTensor_def] using mul_antipode_lTensor_comul_apply (R := k) x

/-- The diagonal coaction on `H ⊗ V`, less the trivial one. -/
def diagonalDefect : H ⊗[k] V →ₗ[k] (H ⊗[k] V) ⊗[k] H :=
  TensorProduct.map LinearMap.id (LinearMap.mul' k H) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k H H V H).toLinearMap ∘ₗ
      TensorProduct.map comul δ.coact -
    (TensorProduct.mk k (H ⊗[k] V) H).flip 1

/-- The inclusion of `V` as the invariant elements of `H ⊗ V`: `v ↦ S(v₁) ⊗ v₀`. -/
def invariantSection : V →ₗ[k] H ⊗[k] V :=
  δ.twist (antipode k) ∘ₗ TensorProduct.mk k H V 1

/-- The counit reads a vector off its invariant element. -/
theorem counit_invariantSection (v : V) :
    TensorProduct.lid k V ((counit (R := k) (A := H)).rTensor V (δ.invariantSection v)) = v := by
  have hc := LinearMap.congr_fun δ.coact_counit v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at hc
  conv_rhs => rw [← hc]
  simp only [invariantSection, LinearMap.comp_apply, TensorProduct.mk_apply, twist_tmul]
  induction δ.coact v using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp [counit_antipode]

/-- The twist turns the diagonal coaction into the coaction on the first factor. -/
theorem twist_rTensor_diagonalDefect (x : H ⊗[k] V) :
    (δ.twist LinearMap.id).rTensor H (δ.diagonalDefect x) =
      TensorProduct.map LinearMap.id (LinearMap.mul' k H)
          (TensorProduct.tensorTensorTensorComm k H H V H
            (TensorProduct.map comul ((TensorProduct.mk k V H).flip 1)
              (δ.twist LinearMap.id x))) -
        δ.twist LinearMap.id x ⊗ₜ 1 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_tmul]; abel
  | tmul h v =>
    simp only [diagonalDefect, LinearMap.sub_apply, map_sub, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TensorProduct.map_tmul, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.rTensor_tmul]
    congr 1
    have hco := LinearMap.congr_fun δ.coassoc v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco
    let Ψ : V ⊗[k] (H ⊗[k] H) →ₗ[k] (H ⊗[k] V) ⊗[k] H :=
      TensorProduct.map LinearMap.id (LinearMap.mul' k H) ∘ₗ
        (TensorProduct.tensorTensorTensorComm k H H V H).toLinearMap ∘ₗ
          TensorProduct.map (LinearMap.mulLeft k (comul (R := k) h))
            ((TensorProduct.mk k V H).flip 1) ∘ₗ
              (TensorProduct.comm k V (H ⊗[k] H)).toLinearMap
    have h₁ : (δ.twist LinearMap.id).rTensor H
        (TensorProduct.map LinearMap.id (LinearMap.mul' k H)
          (TensorProduct.tensorTensorTensorComm k H H V H (comul (R := k) h ⊗ₜ δ.coact v))) =
        Ψ (TensorProduct.assoc k V H H (δ.coact.rTensor H (δ.coact v))) := by
      simp only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe]
      induction δ.coact v using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, tmul_add, ha, hb]
      | tmul a b =>
        induction comul (R := k) h using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq =>
          simp only [map_add, add_tmul, hp, hq]
          simp only [LinearMap.rTensor_tmul]
          generalize δ.coact a = z
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [map_add, add_tmul]; rw [← hx, ← hy]; abel
          | tmul x y => simp [add_mul, add_tmul]
        | tmul p q =>
          simp only [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
            LinearMap.id_apply, LinearMap.mul'_apply, LinearMap.rTensor_tmul, twist_tmul]
          induction δ.coact a using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
          | tmul x y => simp
    rw [h₁, hco, twist_tmul]
    induction δ.coact v using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp [Ψ, Bialgebra.comul_mul]

/-- The invariant elements of `H ⊗ V` are exactly the image of `invariantSection`. -/
theorem exact_invariantSection_diagonalDefect :
    Function.Exact δ.invariantSection δ.diagonalDefect := by
  intro x
  have hinv (y : H ⊗[k] V) : δ.twist (antipode k) (δ.twist LinearMap.id y) = y :=
    LinearMap.congr_fun δ.twist_antipode_comp_twist_id y
  have hinj : Function.Injective ((δ.twist LinearMap.id).rTensor H) :=
    Function.LeftInverse.injective (g := (δ.twist (antipode k)).rTensor H) fun y ↦ by
      rw [← LinearMap.rTensor_comp_apply, δ.twist_antipode_comp_twist_id, LinearMap.rTensor_id,
        LinearMap.id_apply]
  rw [← hinj.eq_iff, map_zero, twist_rTensor_diagonalDefect]
  set y := δ.twist LinearMap.id x
  constructor
  · intro h
    let R : (H ⊗[k] V) ⊗[k] H →ₗ[k] H ⊗[k] V :=
      (TensorProduct.comm k V H).toLinearMap ∘ₗ
        ((TensorProduct.lid k V).toLinearMap ∘ₗ (counit (R := k) (A := H)).rTensor V).rTensor H
    have hy := congrArg R h
    rw [map_sub, map_zero, sub_eq_zero] at hy
    refine ⟨TensorProduct.lid k V ((counit (R := k) (A := H)).rTensor V y), ?_⟩
    rw [← hinv x]
    refine congrArg (δ.twist (antipode k)) ?_
    have hl (z : H ⊗[k] V) : R (TensorProduct.map LinearMap.id (LinearMap.mul' k H)
        (TensorProduct.tensorTensorTensorComm k H H V H
          (TensorProduct.map comul ((TensorProduct.mk k V H).flip 1) z))) = z := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b =>
        conv_rhs => rw [show a = TensorProduct.lid k H
          ((counit (R := k) (A := H)).rTensor H (comul (R := k) a)) by simp]
        simp only [TensorProduct.map_tmul, LinearMap.flip_apply, TensorProduct.mk_apply]
        induction comul (R := k) a using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [map_add, add_tmul, hp, hq]
        | tmul p q => simp [R, TensorProduct.smul_tmul']
    have hr : R (y ⊗ₜ 1) = (1 : H) ⊗ₜ TensorProduct.lid k V
        ((counit (R := k) (A := H)).rTensor V y) := by simp [R]
    rw [hl, hr] at hy
    simpa using hy.symm
  · rintro ⟨v, rfl⟩
    have hy : y = (1 : H) ⊗ₜ v := LinearMap.congr_fun δ.twist_id_comp_twist_antipode _
    rw [hy]
    simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]

/-- The invariant section is injective. -/
theorem injective_invariantSection : Function.Injective δ.invariantSection :=
  Function.LeftInverse.injective
    (g := fun x ↦ TensorProduct.lid k V ((counit (R := k) (A := H)).rTensor V x))
    δ.counit_invariantSection

end RightComodule
