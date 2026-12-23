/-
From the functional `lam (· N)` to a form with the same values on the centre, on presentations.
-/
import Canon.Bridge.Proofs.HenningsSmall.Assembly
import Canon.Bridge.Proofs.HenningsSmall.SlotForms

/-!
# Changing the second form of a determinant identity

If on closed braids `λ` is `d ^ n det B` times an ad-invariant form `χ`, and `χ` is `e` times the
ad-invariant form `ω` on the centre, then on the presentations of every manifold `λ` is
`(d e) ^ n det B` times `ω`: the universal invariant of a bottom tangle is fixed by the adjoint
action, so the values of `χ` on it depend only on `χ` on the centre.

## Main results

* `Hopf.IsRibbonElement.adjointPowerAct_universalInvariant`
* `Hennings.IsDetMultiple.isPresentedDetMultiple_of_central`
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open Diagram.Sliced Coalgebra

namespace Hopf

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- The universal invariant of a bottom tangle word is fixed by the adjoint action on all its
factors. -/
theorem IsRibbonElement.adjointPowerAct_universalInvariant (hv : IsRibbonElement k R v)
    {w : List (List Diagram.Elementary)} {n : ℕ} (hw : IsBottomTangle w n) (y : A) :
    Canon.LegActions.adjointPowerAct n y (universalInvariant k R v w n) =
      counit (R := k) y • universalInvariant k R v w n := by
  rw [← hv.universalInvariant_toDiagram hw]
  exact Canon.adjointPowerAct_universalInvariant hv.toOther hw.toDiagram y

end Hopf

namespace Hennings

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- Forms proportional on the centre have proportional values on the tangle of a closure link. -/
theorem piTensorForm_tprod_mul_universalInvariant_eq (hv : Hopf.IsRibbonElement k R v)
    {χ ψ : A →ₗ[k] k} {e : k} (hχ : Hopf.IsAdInvariant k χ) (hψ : Hopf.IsAdInvariant k ψ)
    (h : ∀ z, (∀ x, z * x = x * z) → χ z = e * ψ z) {w : List (List Diagram.Elementary)} {n : ℕ}
    (hw : IsBottomTangle w n) (f : Fin n → ℤ) :
    Hopf.piTensorForm k (fun _ : Fin n => χ)
        (PiTensorProduct.tprod k (fun i => zpowInverse v (-f i)) *
          Hopf.universalInvariant k R v w n) =
      e ^ n * Hopf.piTensorForm k (fun _ : Fin n => ψ)
        (PiTensorProduct.tprod k (fun i => zpowInverse v (-f i)) *
          Hopf.universalInvariant k R v w n) := by
  set u : Fin n → A := fun i => zpowInverse v (-f i) with hu
  have hc : ∀ i x, u i * x = x * u i := fun i x => by
    rw [hu]
    simp only [hv.zpowInverse_eq_ribbonPower, Canon.ribbonPower]
    exact (Commute.units_zpow_left (m := -f i) (u := hv.toOther.isUnit.unit)
      (show Commute ((hv.toOther.isUnit.unit : Aˣ) : A) x by
        rw [IsUnit.unit_spec]; exact hv.central x)).eq
  have key : ∀ g : A →ₗ[k] k, ∀ J : ⨂[k] _ : Fin n, A,
      Hopf.piTensorForm k (fun _ : Fin n => g) (PiTensorProduct.tprod k u * J) =
        Hopf.piTensorForm k (fun i => g ∘ₗ LinearMap.mulLeft k (u i)) J := fun g J => by
    induction J using PiTensorProduct.induction_on with
    | smul_tprod r x => simp [PiTensorProduct.tprod_mul_tprod, Hopf.piTensorForm_tprod]
    | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb]
  rw [key, key]
  exact Hopf.piTensorForm_eq_pow_mul_of_fixed (fun i => hχ.comp_mulLeft (hc i))
    (fun i => hψ.comp_mulLeft (hc i))
    (fun i z hz => h _ fun x => by
      rw [LinearMap.mulLeft_apply, mul_assoc, hz, ← mul_assoc, hc, mul_assoc])
    fun y => hv.adjointPowerAct_universalInvariant hw y

/-- A determinant identity on closed braids against a form that is `e` times `ψ` on the centre
gives one against `ψ` on the presentations of every manifold. -/
theorem IsDetMultiple.isPresentedDetMultiple_of_central {hv : Hopf.IsRibbonElement k R v}
    {lam χ ψ : A →ₗ[k] k} {d e : k} (hid : IsDetMultiple hv lam χ d)
    (hlam : Hopf.IsAdInvariant k lam) (hχ : Hopf.IsAdInvariant k χ)
    (hψ : Hopf.IsAdInvariant k ψ) (h : ∀ z, (∀ x, z * x = x * z) → χ z = e * ψ z)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (o : Manifold.Orientation (𝓡∂ 3) M) :
    IsPresentedDetMultiple R v lam ψ (d * e) M o := fun n w f hp => by
  have hw : IsBottomTangle w n := hp.2.choose_spec.1.1
  rw [hid.piTensorForm_eq hlam hχ hp,
    piTensorForm_tprod_mul_universalInvariant_eq hv hχ hψ h hw f, mul_pow]
  ring

end Hennings

end
