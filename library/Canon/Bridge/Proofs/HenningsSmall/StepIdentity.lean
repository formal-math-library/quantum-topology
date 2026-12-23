/-
The value of a left integral on closed braids as the determinant times its step in the framings.
-/
import Canon.Bridge.Proofs.HenningsSmall.Assembly
import Canon.Bridge.Proofs.HenningsSmall.Factorizable
import Canon.Bridge.Proofs.HenningsSmall.SmallValues
import Canon.Bridge.Proofs.HenningsSmall.StateKey
import Canon.Bridge.Proofs.HenningsSmall.StateSlide
import Canon.Bridge.Proofs.HenningsSmall.StateTwist
import Canon.Bridge.Proofs.HenningsSmall.TwistPower
import Canon.Bridge.Proofs.HenningsSmall.WordState
import Canon.Lemmas.HenningsSmall.Induction
import Canon.Other.Proofs.Lemmas.HopfAlgebra.SlideIdentity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Trace

/-!
# The determinant and the step in the framings

On a closed braid with linking matrix `B` on `n` components the value of a left integral `λ` on
`u_ζ(sl₂)` is `ℓ ^ (-n) det B` times that of the form `x ↦ λ(x (r ^ (-ℓ) - 1))`: the values at
all changes of the framings form a system to which the determinant identity applies.

## Main results

* `HenningsSmall.Closed.sum_stepVec_value`: the iterated step of the values.
* `HenningsSmall.Closed.value_eq_det_mul`: the identity for closed intertwiners.
* `QuantumGroup.SmallSlTwo.isDetMultiple_step`: the identity for `u_ζ(sl₂)`.
-/

noncomputable section

open scoped TensorProduct
open Matrix Function Canon.BraidBeads

namespace HenningsSmall

variable {k A H : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring H] [HopfAlgebra k H] {q : kˣ}
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {D : CartanGrading q 𝒜} {ℓ : ℕ} [NeZero ℓ] {n m : ℕ}
  {r : CrossingReduction D H ℓ} {R : H ⊗[k] H} {v : H} {hv : Canon.IsRibbonElement R v}

namespace Closed

variable (S : Closed D n m)

/-- The iterated step of the values is the value of the stepped functional. -/
theorem sum_stepVec_value {μ : H →ₗ[k] k} (hμ : ∀ x y, μ (x * y) = μ (y * x)) (L : ℤ) :
    ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset, (-1 : k) ^ (n - T.card) *
        S.value r hv μ (stepVec L T) =
      S.value r hv (μ ∘ₗ LinearMap.mulRight k (frameBead hv L - 1)) 0 := by
  classical
  set N := frameBead hv L - 1
  set ν := μ ∘ₗ LinearMap.mulRight k N
  have hN : ∀ x, Commute N x := fun x => (commute_frameBead hv L x).sub_left (Commute.one_left x)
  have hν : ∀ x y, ν (x * y) = ν (y * x) := fun x y => by
    simp only [ν, LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc]
    rw [hμ, mul_assoc, (hN x).eq]
  let rep := surjInv S.surjective
  have hrep : ∀ c, S.cmp (rep c) = c := surjInv_eq S.surjective
  let Y := closingBeads hv (Fin m) * S.W.ev r.toCartanReduction
  have hval : ∀ {φ : H →ₗ[k] k} (g : Fin n → ℤ), (∀ x y, φ (x * y) = φ (y * x)) →
      S.value r hv φ g = prodForm (fun _ : Fin n => φ)
        (PiTensorProduct.tprod k (fun c => frameBead hv (g c)) *
          PiTensorProduct.lift ((S.paths rep hrep).mergeMul k H) Y) := by
    intro φ g hφ
    rw [value, valueAt, ← (commute_frameBeads hv _ _).eq, mul_assoc,
      S.cycleTrace_eq_prodForm hφ rep hrep]
    refine congrArg _ ?_
    suffices key : ∀ y, PiTensorProduct.lift ((S.paths rep hrep).mergeMul k H)
        (frameBeads hv (S.weights g) * y) = PiTensorProduct.tprod k (fun c => frameBead hv (g c)) *
          PiTensorProduct.lift ((S.paths rep hrep).mergeMul k H) y from key Y
    intro y
    induction y using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | smul_tprod e f =>
      rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, frameBeads,
        PiTensorProduct.tprod_mul_tprod, PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod,
        Paths.mergeMul_apply, Paths.mergeMul_apply, PiTensorProduct.tprod_mul_tprod]
      refine congrArg _ (congrArg _ (funext fun c => ?_))
      have hprod : ∀ (e : Fin m → ℤ) (l : List (Fin m)),
          (l.map ((fun p => frameBead hv (e p)) * f)).prod =
            frameBead hv (l.map e).sum * (l.map f).prod := by
        intro e l
        induction l with
        | nil => simp [frameBead_zero]
        | cons p l ih =>
          simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, Pi.mul_apply,
            frameBead_add]
          rw [mul_assoc (frameBead hv (e p)), mul_assoc (frameBead hv (e p)),
            ← mul_assoc (f p), ← (commute_frameBead hv (l.map e).sum (f p)).eq, mul_assoc]
      rw [hprod, (S.paths rep hrep).sum_map_path, Pi.mul_apply]
      exact congrArg (fun z => frameBead hv z * _) (S.fibreInd_weights g c)
  simp only [hval _ hμ, hval _ hν, Pi.zero_apply, frameBead_zero]
  generalize PiTensorProduct.lift ((S.paths rep hrep).mergeMul k H) Y = y
  induction y using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [mul_add, map_add, Finset.sum_add_distrib, hx, hy]
  | smul_tprod e b =>
    simp only [mul_smul_comm, map_smul, PiTensorProduct.tprod_mul_tprod, prodForm_tprod,
      Pi.mul_apply, smul_eq_mul, one_mul, mul_left_comm _ e, ← Finset.mul_sum]
    congr 1
    have hb : ∀ c, ν (b c) = μ (frameBead hv L * b c) + (-1 : k) * μ (b c) := fun c => by
      simp only [ν, N, LinearMap.comp_apply, LinearMap.mulRight_apply, mul_sub, mul_one, map_sub,
        (commute_frameBead hv L (b c)).eq]
      ring
    simp only [hb, Finset.prod_add]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [← Finset.prod_sdiff (Finset.subset_univ T), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ_sdiff, Fintype.card_fin]
    rw [Finset.prod_congr rfl fun c hc => show μ (frameBead hv (stepVec L T c) * b c) = μ (b c) by
        simp [stepVec, (Finset.mem_sdiff.1 hc).2, frameBead_zero],
      Finset.prod_congr (s₁ := T) rfl fun c hc => show μ (frameBead hv (stepVec L T c) * b c) =
        μ (frameBead hv L * b c) by simp [stepVec, hc]]
    ring

/-- **The value is the determinant times its iterated step.** -/
theorem value_eq_det_mul [CharZero k] (hr : IsBraidReduction r hv) {μ : H →ₗ[k] k}
    (hμ : ∀ x y, μ (x * y) = μ (y * x))
    (hl : ∀ z, Canon.leftHit μ z = μ z • HopfAlgebra.antipode k (Canon.balancedElement hv))
    (hp : (frameBead hv (ℓ : ℤ) - 1) ^ 2 = 0) (hm : (frameBead hv (-(ℓ : ℤ)) - 1) ^ 2 = 0)
    (hkey : ∀ x : A, (∀ y, Commute x y) → ∀ f : ℤ,
      (ℓ : k) * μ (r.red (D.Kz (-1)) * (r.red x * frameBead hv f)) =
        (f : k) * (μ (r.red (D.Kz (-1)) * (r.red x * frameBead hv (f + ℓ))) -
          μ (r.red (D.Kz (-1)) * (r.red x * frameBead hv f)))) :
    (ℓ : k) ^ n * S.value r hv μ 0 =
      (S.B.det : k) * S.value r hv (μ ∘ₗ LinearMap.mulRight k (frameBead hv ℓ - 1)) 0 := by
  let Sys : DetSystem k (Fin n) ℓ (Σ m, Closed D n m) :=
    { B := fun T => T.2.B
      val := fun T => T.2.value r hv μ
      isSymm := fun T => T.2.isSymm
      affine := fun T => T.2.isAffineStep_value μ (by rw [← sq]; exact hp)
      key := fun T c g h => T.2.key_value hr hμ hkey c g h
      slide := fun T i j hij σ => by
        obtain ⟨U, hB, hV⟩ := T.2.exists_shift hr (Pi.single j σ)
        obtain ⟨m', U', hB', hV'⟩ := U.exists_slide hr hμ hl hij
        refine ⟨⟨m', U'⟩, ?_, fun h hj => (hV' h hj).trans (hV μ h)⟩
        show U'.B = _
        rw [hB', hB, Matrix.diagonal_single]
      twist := fun T i j hij => by
        obtain ⟨U, hB, hV⟩ := T.2.exists_twist hr hμ hp hm hij
        exact ⟨fun s => ⟨T.1, U s⟩, hB, hV⟩ }
  have h := Sys.det_identity r.odd ⟨m, S⟩ 0
  simp only [Sys, Fintype.card_fin, zero_add] at h
  rw [sum_stepVec_value S hμ] at h
  rw [h]
  simp

end Closed

end HenningsSmall

namespace QuantumGroup.SmallSlTwo

open HenningsSmall

attribute [local instance] isSmallRoot

variable (ℓ : ℕ) [Fact (Odd ℓ)] (ζ : ℂˣ) [Fact (IsPrimitiveRoot (ζ : ℂ) ℓ)] [NeZero ℓ]

/-- **The identity on closed braids for `u_ζ(sl₂)`:** the value of a left integral `λ` is
`ℓ ^ (-n) det B` times that of `x ↦ λ(x (r ^ (-ℓ) - 1))`. -/
theorem isDetMultiple_step (hℓ : 3 ≤ ℓ) {lam : SmallSlTwo ζ ℓ →ₗ[ℂ] ℂ}
    (hint : Hopf.IsLeftIntegralOn ℂ lam) :
    Hennings.IsDetMultiple (isRibbonElement ζ ℓ) lam
      (lam ∘ₗ LinearMap.mulRight ℂ (Ring.inverse (ribbonElement ζ ℓ) ^ ℓ - 1)) ((ℓ : ℂ)⁻¹) := by
  intro n m b l B hl hcyc hB hsum
  set hv := (isRibbonElement ζ ℓ).toOther
  have hr := isBraidReduction ζ ℓ (show 2 ≤ ℓ by omega)
  set r := crossingReduction ζ ℓ (show 2 ≤ ℓ by omega)
  set μ : SmallSlTwo ζ ℓ →ₗ[ℂ] ℂ :=
    lam ∘ₗ LinearMap.mulLeft ℂ (HopfAlgebra.antipode ℂ (Canon.balancedElement hv))
  have := module_finite ζ ℓ
  have had := (isAdInvariant_of_isLeftIntegralOn ζ ℓ hint).toOther
  have hμ : ∀ x y, μ (x * y) = μ (y * x) := Canon.BeadCalculus.circleFunctional_cyclic hv had
  obtain ⟨hp, hm⟩ := frameBead_order_sub_one_sq (ζ := ζ) (ℓ := ℓ) hℓ
  obtain ⟨S, hSB, hval⟩ :=
    exists_closed_value_eq_closedWordValue hr b l hl hcyc hB hsum
  have hG : HopfAlgebra.antipode ℂ (Canon.balancedElement hv) =
      r.red ((UqSl2.TruncU.cartanGrading ζ ℓ (show 2 ≤ ℓ by omega)).Kz (-1)) := by
    refine left_inv_eq_right_inv
      (Canon.isPivotalElement_balancedElement hv).isGroupLikeElem.antipode_mul_cancel ?_
    rw [hr.balanced_eq, ← map_mul, ← CartanGrading.Kz_add]
    simp [CartanGrading.Kz_zero]
  have hK : HopfAlgebra.antipode ℂ (Canon.balancedElement hv) = K ζ ℓ ^ (ℓ - 1) := by
    rw [← Hopf.balancingElement_eq_balancedElement (isRibbonElement ζ ℓ), balancingElement_eq,
      antipode_K]
  have hkey : ∀ x : UqSl2.TruncU ζ ℓ, (∀ y, Commute x y) → ∀ f : ℤ,
      (ℓ : ℂ) * μ (r.red ((UqSl2.TruncU.cartanGrading ζ ℓ (show 2 ≤ ℓ by omega)).Kz (-1)) *
        (r.red x * frameBead hv f)) = (f : ℂ) * (μ (r.red ((UqSl2.TruncU.cartanGrading ζ ℓ
          (show 2 ≤ ℓ by omega)).Kz (-1)) * (r.red x * frameBead hv (f + ℓ))) -
        μ (r.red ((UqSl2.TruncU.cartanGrading ζ ℓ (show 2 ≤ ℓ by omega)).Kz (-1)) *
          (r.red x * frameBead hv f))) := by
    intro x hx f
    have hred : ∀ y, Commute (r.red x) y := fun y => by
      obtain ⟨a, rfl⟩ := ofQuotient_surjective ζ ℓ y
      obtain ⟨a, rfl⟩ := UqSl2.TruncU.truncToSmall_surjective a
      exact (hx a).map r.red
    have e : ∀ g : ℤ, μ (r.red ((UqSl2.TruncU.cartanGrading ζ ℓ (show 2 ≤ ℓ by omega)).Kz (-1)) *
        (r.red x * frameBead hv g)) = lam (ofQuotient ζ ℓ (UqSl2.truncToSmall ζ ℓ x) *
          ((isUnit_ribbonElement ζ ℓ).unit ^ (-g) : (SmallSlTwo ζ ℓ)ˣ).val) := fun g => by
      rw [← hG, LinearMap.comp_apply, LinearMap.mulLeft_apply, hK,
        integral_K_sq_mul hℓ hint (fun y => ((hred y).mul_left (commute_frameBead hv g y)).eq)]
      rfl
    simp only [e, neg_add, ← sub_eq_add_neg]
    exact integral_zpow_step hℓ hint hx f
  have key := S.value_eq_det_mul hr hμ
    (hv.leftHit_circleFunctional hint had) hp hm hkey
  rw [hval, hval, hSB] at key
  have hN : frameBead hv (ℓ : ℤ) = Ring.inverse (ribbonElement ζ ℓ) ^ ℓ := by
    rw [frameBead, _root_.zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
      ← Ring.inverse_of_isUnit hv.isUnit]
  have hcomp : μ ∘ₗ LinearMap.mulRight ℂ (frameBead hv (ℓ : ℤ) - 1) =
      (lam ∘ₗ LinearMap.mulRight ℂ (Ring.inverse (ribbonElement ζ ℓ) ^ ℓ - 1)) ∘ₗ
        LinearMap.mulLeft ℂ (HopfAlgebra.antipode ℂ (Canon.balancedElement hv)) := by
    refine LinearMap.ext fun x => ?_
    simp [μ, hN, mul_assoc]
  rw [hcomp] at key
  rw [inv_pow, mul_assoc, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne ℓ)))]
  exact key

end QuantumGroup.SmallSlTwo

end
