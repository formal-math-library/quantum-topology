/-
Smooth kernels of homotopies between the identity and a projection.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.Homotopy
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.BoundaryKernel
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossPeriods
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.SmoothKernel
import Canon.Lemmas.Manifold.BoundaryKernel.DiagonalSubstitution
import Canon.Lemmas.Manifold.LocalCohomology.PairingDetection

/-!
# Stokes' theorem for the kernel of a homotopy

Let `η` be the kernel of a homotopy between the identity and an operator with smooth kernel, and
`η'` a form that is smooth on all pairs of points and agrees with `η` where two given forms `b` and
`a` are not zero.  By Stokes' theorem `dη'` minus the kernel of this operator pairs with `b` and `a`
to the sum of `∫ b ∧ a` and an integral over the boundary.

## Main definitions

* `BVBFV.kernelBoundaryPairing κ b a`: the integral over the boundary.

## Main results

* `BVBFV.pairing_extDeriv_eq`: Stokes' theorem for a smooth kernel.
* `BVBFV.pairing_extDeriv_sub`: the differential of the kernel of a homotopy.
-/

open Function Module Set
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {p q : ℕ} {b : P.PointForm q} {a : P.PointForm p}

/-- The integral of `κ ∧ π₁*b ∧ π₂*a` over the boundary of the product of the manifold with
itself. -/
def kernelBoundaryPairing (κ : P.PairForm n) (b : P.PointForm q) (a : P.PointForm p) : ℝ :=
  pairing (P.boundaryOrientation.prod P.orientation)
      (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map P.incl id) κ)
      (externalWedge (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl b) a) +
    (-1) ^ (n + 1) * pairing (P.orientation.prod P.boundaryOrientation)
      (pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id P.incl) κ)
      (externalWedge b (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl a))

/-- **Stokes' theorem for a smooth kernel.** -/
theorem pairing_extDeriv_eq {κ : P.PairForm n}
    (hκ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) κ) (hb : IsSmoothForm (𝓡∂ (n + 1)) b)
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) (hpq : p + q = n + 1) :
    pairing (P.orientation.prod P.orientation)
        (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) κ) (externalWedge b a) =
      kernelBoundaryPairing κ b a - (-1) ^ n * (pairing (P.orientation.prod P.orientation) κ
          (externalWedge (extDeriv (𝓡∂ (n + 1)) b) a) +
        (-1) ^ q * pairing (P.orientation.prod P.orientation) κ
          (externalWedge b (extDeriv (𝓡∂ (n + 1)) a))) := by
  have hext := isSmoothForm_externalWedge (I := 𝓡∂ (n + 1)) (J := 𝓡∂ (n + 1)) hb ha
  have hst (η : P.PointForm n) (hη : IsSmoothForm (𝓡∂ (n + 1)) η) :
      integral (𝓡∂ (n + 1)) P.orientation (extDeriv (𝓡∂ (n + 1)) η) =
        integral (𝓡 n) P.boundaryOrientation (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl η) :=
    P.isBoundary.integral_extDeriv_eq P.smooth_incl hη
  have hj := P.smooth_incl.mdifferentiable (by simp)
  have h := integral_extDeriv_prod_eq (oP := P.boundaryOrientation) (oQ := P.boundaryOrientation)
    P.smooth_incl P.smooth_incl hst hst finrank_euclideanSpace_fin.symm
    finrank_euclideanSpace_fin.symm finrank_euclideanSpace_fin.symm finrank_euclideanSpace_fin.symm
    (m := n + (q + p)) (by simp; omega) (WedgeAlgebra.isSmoothForm_wedgeForms hκ hext)
  rw [integral_extDeriv_wedgeForms _ (by simp; omega) hκ hext, extDeriv_externalWedge hb ha,
    WedgeAlgebra.pullback_wedgeForms, WedgeAlgebra.pullback_wedgeForms,
    pullback_prodMap_externalWedge hj mdifferentiable_id,
    pullback_prodMap_externalWedge mdifferentiable_id hj, pullback_id, pullback_id] at h
  have h1 : integral ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.orientation.prod P.orientation)
      (wedgeForms κ (castForm (Nat.add_right_comm q 1 p)
        (externalWedge (extDeriv (𝓡∂ (n + 1)) b) a) +
          (-1 : ℝ) ^ q • externalWedge b (extDeriv (𝓡∂ (n + 1)) a))) =
      pairing (P.orientation.prod P.orientation) κ
        (externalWedge (extDeriv (𝓡∂ (n + 1)) b) a) +
      (-1) ^ q * pairing (P.orientation.prod P.orientation) κ
        (externalWedge b (extDeriv (𝓡∂ (n + 1)) a)) := by
    have hdb := isSmoothForm_externalWedge (I := 𝓡∂ (n + 1)) (J := 𝓡∂ (n + 1)) hb.extDeriv ha
    have hda := isSmoothForm_externalWedge (I := 𝓡∂ (n + 1)) (J := 𝓡∂ (n + 1)) hb ha.extDeriv
    rw [pairing, pairing, ← integral_castForm _ (show n + (q + 1 + p) = n + (q + p + 1) by omega),
      ← wedgeForms_castForm_right (Nat.add_right_comm q 1 p),
      ← integral_smul_form _ _ _ (by simp; omega), ← wedgeForms_smul_right,
      ← integral_add_of_continuousInCharts _ _ ?_ ?_ (by simp; omega)]
    · exact congrArg _ (funext fun z => WedgeAlgebra.wedgeAt_add_right _ _ _)
    · exact (WedgeAlgebra.isSmoothForm_wedgeForms hκ
        (isSmoothForm_castForm _ hdb)).continuousInCharts _
    · exact (WedgeAlgebra.isSmoothForm_wedgeForms hκ (hda.const_smul _)).continuousInCharts _
  rw [h1] at h
  exact eq_sub_of_add_eq h

/-- The boundary integral of forms which vanish on the boundary. -/
theorem kernelBoundaryPairing_eq_zero {κ : P.PairForm n}
    (hb : ∀ z, pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl b z = 0)
    (ha : ∀ z, pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl a z = 0) : kernelBoundaryPairing κ b a = 0 := by
  rw [kernelBoundaryPairing, pairing_externalWedge_eq_zero_of_forall fun z _ => .inr (.inl (hb z)),
    pairing_externalWedge_eq_zero_of_forall fun _ z => .inr (.inr (ha z)), mul_zero, add_zero]

/-- A form with support in the interior vanishes on each part of the boundary. -/
theorem mem_relativeForms_of_interior (hb : IsSmoothForm (𝓡∂ (n + 1)) b)
    (hb0 : ∀ x ∉ (𝓡∂ (n + 1)).interior P.M, b x = 0) (S : Set P.N) :
    b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl S q :=
  ⟨hb, fun z _ => BoundaryKernel.pullback_eq_zero_apply (hb0 _ fun h => disjoint_left.1
    (𝓡∂ (n + 1)).disjoint_interior_boundary h (P.isBoundary.2.2.1.le (mem_range_self z)))⟩

/-- The differential of the kernel of a homotopy, minus the kernel of the projection, pairs with two
forms as the kernel of the identity does. -/
theorem pairing_extDeriv_sub {η η' : P.PairForm n} {X : P.PairForm (n + 1)}
    (hη' : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η')
    (hX : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) X) (hb : IsSmoothForm (𝓡∂ (n + 1)) b)
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) (hpq : p + q = n + 1)
    (heq : ∀ x y, x ≠ y → extDeriv (𝓡∂ (n + 1)) b x ≠ 0 ∧ a y ≠ 0 ∨
      b x ≠ 0 ∧ extDeriv (𝓡∂ (n + 1)) a y ≠ 0 → η (x, y) = η' (x, y))
    (H : kernelPairing P η (extDeriv (𝓡∂ (n + 1)) b) a +
        (-1) ^ (q + n) * kernelPairing P η b (extDeriv (𝓡∂ (n + 1)) a) =
      -(-1) ^ (n * p) * ((P.wedgeIntegral b a +
        pairing (P.orientation.prod P.orientation) X (externalWedge b a) : ℝ) : ℂ)) :
    pairing (P.orientation.prod P.orientation)
        (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η' - X) (externalWedge b a) =
      P.wedgeIntegral b a + kernelBoundaryPairing η' b a := by
  rw [pairing_sub_left (P₁ := unrestricted) (P₂ := unrestricted) _ (by simp; omega) isOpen_univ
    (IsSmoothForm.mem_smoothFormsOn_unrestricted hη'.extDeriv _)
    (IsSmoothForm.mem_smoothFormsOn_unrestricted hX _)
    ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted (isSmoothForm_externalWedge hb ha) _, univ,
      isCompact_univ, subset_rfl, fun z hz => absurd (mem_univ z) hz⟩,
    pairing_extDeriv_eq hη' hb ha hpq]
  rw [kernelPairing_congr_kernel (η' := η') fun x y _ _ h hb ha => heq x y h (.inl ⟨hb, ha⟩),
    kernelPairing_congr_kernel (η' := η') fun x y _ _ h hb ha => heq x y h (.inr ⟨hb, ha⟩),
    kernelPairing_eq_pairing hη' hb.extDeriv ha, kernelPairing_eq_pairing hη' hb ha.extDeriv] at H
  have H' : ∀ {A B C S R : ℝ},
      (-1 : ℂ) ^ ((q + 1) * n) * A + (-1) ^ (q + n) * ((-1) ^ (q * n) * B) =
        -(-1) ^ (n * p) * ((C + S : ℝ) : ℂ) → R - (-1) ^ n * (A + (-1) ^ q * B) - S = C + R :=
    fun {A B C S R} h => by
      have h' : (-1 : ℝ) ^ ((q + 1) * n) * A + (-1) ^ (q + n) * ((-1) ^ (q * n) * B) =
        -(-1) ^ (n * p) * (C + S) := by exact_mod_cast h
      have h1 : (-1 : ℝ) ^ (q * n) * (-1) ^ (n * p) = 1 := by
        rw [← pow_add, show q * n + n * p = n * (n + 1) by rw [← hpq]; ring]
        exact (Nat.even_mul_succ_self n).neg_one_pow
      have h2 : (-1 : ℝ) ^ (q * n) * (-1) ^ (q * n) = 1 := by
        rw [← mul_pow]
        norm_num
      rw [Nat.succ_mul, pow_add, pow_add] at h'
      linear_combination (-(-1) ^ (q * n)) * h' + (C + S) * h1 +
        ((-1) ^ n * A + (-1) ^ q * (-1) ^ n * B) * h2
  exact H' H

end BVBFV
