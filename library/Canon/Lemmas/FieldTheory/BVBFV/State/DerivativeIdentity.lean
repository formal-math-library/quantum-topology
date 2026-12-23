/-
The boundary derivative of the effective action.
-/
import Canon.Lemmas.FieldTheory.BVBFV.BoundaryDerivative
import Canon.Lemmas.FieldTheory.BVBFV.State.Contraction
import Canon.Lemmas.Manifold.Integral.InteriorStokes

/-!
# The boundary derivative of the effective action

The derivative of the effective action along `t β ↦ (-1) ^ |t| t dβ` is, up to `(-1) ^ n`, the
contraction of two effective actions: the terms with one residual field drop out by Stokes'
theorem on the closed manifold `∂M`, and for two boundary fields the derivative of the kernel is
the kernel of the representatives.

## Main results

* `BVBFV.derivation_effectiveAction_pair`
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P)

/-- A closed form pairs to zero with a derivative over the boundary. -/
theorem boundaryWedgeIntegral_extDeriv_right {p q : ℕ}
    {a : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ}
    {φ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ}
    (ha : Manifold.IsSmoothForm (𝓡 n) a) (hda : Manifold.extDeriv (𝓡 n) a = 0)
    (hφ : Manifold.IsSmoothForm (𝓡 n) φ) :
    boundaryWedgeIntegral a (Manifold.extDeriv (𝓡 n) φ) = 0 := by
  by_cases h : p + (q + 1) = n
  · have hdim : p + q + 1 = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp; omega
    have h0 := Manifold.integral_extDeriv_eq_zero P.boundaryOrientation hdim
      (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms ha hφ)
    have hz : Manifold.LocalCohomology.castForm (Nat.add_right_comm p 1 q)
        (0 : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (p + 1 + q)]→L[ℝ] ℝ) = 0 := by
      funext x
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [Manifold.LocalCohomology.castForm_apply]
      rfl
    rw [extDeriv_wedgeForms_eq ha hφ, hda, Manifold.LocalCohomology.wedgeForms_zero_left, hz,
      zero_add, Manifold.LocalCohomology.integral_smul_form _ _ _ hdim] at h0
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (by norm_num))
  · exact boundaryWedgeIntegral_eq_zero_of_degree _ _ h

/-- The representative of a class of `H(M, ∂₁M)` is closed on the boundary. -/
theorem extDeriv_pullback_repA (k : ℕ) (x : P.cohomologyA k) :
    Manifold.extDeriv (𝓡 n)
      (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k x).1.1) = 0 := by
  rw [Manifold.extDeriv_pullback (G.repA k x).1.2.1 P.smooth_incl,
    show Manifold.extDeriv (𝓡∂ (n + 1)) (G.repA k x).1.1 = 0 from
      LinearMap.mem_ker.1 (G.repA k x).2, Manifold.pullback_zero]

/-- The representative of a class of `H(M, ∂₂M)` is closed on the boundary. -/
theorem extDeriv_pullback_repB (k : ℕ) (x : P.cohomologyB k) :
    Manifold.extDeriv (𝓡 n)
      (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k x).1.1) = 0 := by
  rw [Manifold.extDeriv_pullback (G.repB k x).1.2.1 P.smooth_incl,
    show Manifold.extDeriv (𝓡∂ (n + 1)) (G.repB k x).1.1 = 0 from
      LinearMap.mem_ker.1 (G.repB k x).2, Manifold.pullback_zero]

/-- No term of the effective action sees the derivative of a field on `∂₁M` and a residual
field. -/
theorem effectiveAction_residual_deriv_inl {g : ℤ} (v : ResidualFields P g) {q : ℕ}
    (α : formsOn P P.aPart q) :
    effectiveAction G [leftPoint (boundaryFields P) v,
      ⟨Sum.inr (Sum.inl (q + 1)), formsOnDeriv P P.aPart P.isClopen_aPart q α⟩] = 0 := by
  simp only [effectiveAction, orderedAction, leftPoint, mul_zero, add_zero]
  refine finsum_eq_zero_of_forall_eq_zero fun k => mul_eq_zero_of_right _ ?_
  exact boundaryWedgeIntegral_extDeriv_right (isSmoothForm_pullback_repB G _ _)
    (extDeriv_pullback_repB G _ _) α.2.1

/-- No term of the effective action sees the derivative of a field on `∂₂M` and a residual
field. -/
theorem effectiveAction_residual_deriv_inr {g : ℤ} (v : ResidualFields P g) {q : ℕ}
    (β : formsOn P P.bPart q) :
    effectiveAction G [leftPoint (boundaryFields P) v,
      ⟨Sum.inr (Sum.inr (q + 1)), formsOnDeriv P P.bPart P.isClopen_aPart.compl q β⟩] = 0 := by
  simp only [effectiveAction, orderedAction, leftPoint, zero_add]
  refine mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun k =>
    mul_eq_zero_of_right _ ?_)
  rw [boundaryWedgeIntegral_comm]
  exact mul_eq_zero_of_right _ (boundaryWedgeIntegral_extDeriv_right
    (isSmoothForm_pullback_repA G _ _) (extDeriv_pullback_repA G _ _) β.2.1)

/-- A derivation of a functional at two entries. -/
theorem derivation_pair {W : GradedSpace} {R : Type*} [CommRing R] {s : ℤ}
    (L : GradedMap W W s) (f : List W.Point → R) (x y : W.Point) :
    derivation L f [x, y] = ((L.apply x).map fun z => f [z, y]).sum +
      koszulSign R s (W.degree x.1) * ((L.apply y).map fun z => f [x, z]).sum := by
  simp [derivation_cons, insertion]

/-- The sign of the degree as a Koszul sign. -/
theorem intCast_negOnePow_eq_koszulSign (a : ℤ) :
    (((a.negOnePow : ℤˣ) : ℤ) : ℝ) = koszulSign ℝ (-1) a := by
  simp [koszulSign, Int.negOnePow_neg]

/-- The effective action on the images of a field on `∂₁M` under the boundary derivative. -/
theorem sum_apply_inl {q : ℕ} (α : formsOn P P.aPart q) (pre post : List (stateFields P).Point) :
    (((boundaryDerivative P).apply (⟨Sum.inr (Sum.inl q), α⟩ : (stateFields P).Point)).map
        fun z => effectiveAction G (pre ++ z :: post)).sum =
      koszulSign ℝ (-1) (1 - q) * effectiveAction G (pre ++
        ⟨Sum.inr (Sum.inl (q + 1)), formsOnDeriv P P.aPart P.isClopen_aPart q α⟩ :: post) := by
  rw [← intCast_negOnePow_eq_koszulSign]
  refine Eq.trans ?_ ((effectiveAction_mem G).2.1 pre post (Sum.inr (Sum.inl (q + 1)))
    ((((((1 : ℤ) - q).negOnePow : ℤˣ) : ℤ)) : ℝ) (formsOnDeriv P P.aPart P.isClopen_aPart q α))
  simp only [GradedMap.apply, boundaryDerivative, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  refine congrArg (fun z => effectiveAction G (pre ++ ⟨_, z⟩ :: post)) ?_
  exact (Int.cast_smul_eq_zsmul ℝ _ (formsOnDeriv P P.aPart P.isClopen_aPart q α)).symm

/-- The effective action on the images of a field on `∂₂M` under the boundary derivative. -/
theorem sum_apply_inr {p : ℕ} (β : formsOn P P.bPart p) (pre post : List (stateFields P).Point) :
    (((boundaryDerivative P).apply (⟨Sum.inr (Sum.inr p), β⟩ : (stateFields P).Point)).map
        fun z => effectiveAction G (pre ++ z :: post)).sum =
      koszulSign ℝ (-1) ((n : ℤ) - 1 - p) * effectiveAction G (pre ++
        ⟨Sum.inr (Sum.inr (p + 1)), formsOnDeriv P P.bPart P.isClopen_aPart.compl p β⟩ :: post) := by
  rw [← intCast_negOnePow_eq_koszulSign]
  refine Eq.trans ?_ ((effectiveAction_mem G).2.1 pre post (Sum.inr (Sum.inr (p + 1)))
    ((((((n : ℤ) - 1 - p).negOnePow : ℤˣ) : ℤ)) : ℝ) (formsOnDeriv P P.bPart P.isClopen_aPart.compl p β))
  simp only [GradedMap.apply, boundaryDerivative, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  refine congrArg (fun z => effectiveAction G (pre ++ ⟨_, z⟩ :: post)) ?_
  exact (Int.cast_smul_eq_zsmul ℝ _
    (formsOnDeriv P P.bPart P.isClopen_aPart.compl p β)).symm

/-- The derivative of the effective action through the second entry alone. -/
theorem derivation_effectiveAction_eq (x y : (stateFields P).Point)
    (h : (stateFields P).degree x.1 + (stateFields P).degree y.1 = 1) :
    derivation (boundaryDerivative P) (effectiveAction G) [x, y] =
      koszulSign ℝ (-1) ((stateFields P).degree y.1) *
          (((boundaryDerivative P).apply x).map fun z => effectiveAction G [y, z]).sum +
        koszulSign ℝ (-1) ((stateFields P).degree x.1) *
          (((boundaryDerivative P).apply y).map fun z => effectiveAction G [x, z]).sum := by
  rw [derivation_pair]
  refine congrArg₂ (· + ·) ?_ rfl
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
  rw [effectiveAction_swap, (boundaryDerivative P).degree_of_mem_apply hz,
    show (stateFields P).degree x.1 + -1 = -(stateFields P).degree y.1 by omega]
  refine congrArg (· * _) ?_
  rw [koszulSign, koszulSign]
  refine congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) ((Int.negOnePow_eq_iff _ _).2 ?_)
  rw [show -(stateFields P).degree y.1 * (stateFields P).degree y.1 -
    -1 * (stateFields P).degree y.1 =
      -((stateFields P).degree y.1 * ((stateFields P).degree y.1 + 1)) +
        2 * (stateFields P).degree y.1 by ring]
  exact (Int.even_mul_succ_self _).neg.add (even_two_mul _)

/-- The derivative of the effective action does not depend on the order of its entries. -/
theorem derivation_effectiveAction_comm (x y : (stateFields P).Point)
    (h : (stateFields P).degree x.1 + (stateFields P).degree y.1 = 1) :
    derivation (boundaryDerivative P) (effectiveAction G) [x, y] =
      derivation (boundaryDerivative P) (effectiveAction G) [y, x] := by
  rw [derivation_effectiveAction_eq G x y h, derivation_effectiveAction_eq G y x (by omega),
    add_comm]

/-- Residual fields are constants for the boundary derivative. -/
theorem apply_leftPoint {g : ℤ} (v : ResidualFields P g) :
    (boundaryDerivative P).apply (leftPoint (boundaryFields P) v) = [] :=
  rfl

/-- A residual field annihilates the derivative of the effective action. -/
theorem derivation_effectiveAction_residual {g : ℤ} (v : ResidualFields P g)
    (y : (stateFields P).Point) :
    derivation (boundaryDerivative P) (effectiveAction G)
      [leftPoint (boundaryFields P) v, y] = 0 := by
  rw [derivation_pair, apply_leftPoint, List.map_nil, List.sum_nil, zero_add]
  refine mul_eq_zero_of_right _ ?_
  obtain ⟨j, w⟩ := y
  rcases j with ⟨⟨h⟩⟩ | q | q
  · rw [show (boundaryDerivative P).apply (⟨Sum.inl ⟨h⟩, w⟩ : (stateFields P).Point) = [] from rfl,
      List.map_nil, List.sum_nil]
  · exact (sum_apply_inl G w [leftPoint (boundaryFields P) v] []).trans
      (mul_eq_zero_of_right _ (effectiveAction_residual_deriv_inl G v w))
  · exact (sum_apply_inr G w [leftPoint (boundaryFields P) v] []).trans
      (mul_eq_zero_of_right _ (effectiveAction_residual_deriv_inr G v w))

/-- The signs in the derivative of the kernel term. -/
theorem derivative_signs {m p q : ℕ} (hm : p + q + 1 = m) :
    (-1 : ℝ) ^ q * ((-1) ^ (m + 1) * (-1) ^ ((p + 1 + m) * (1 + q))) * (-1) ^ (m + 1 + m * p) =
        (-1) ^ m * (-1) ^ (1 + p * (m + 1)) ∧
      (-1 : ℝ) ^ q * ((-1) ^ (m + 1) * (-1) ^ ((p + 1 + m) * (1 + q))) * (-1) ^ (p + m) =
        (-1) ^ q * (-1) ^ (q + 1) * ((-1) ^ (m + 1) * (-1) ^ ((p + m) * (1 + (q + 1)))) := by
  subst hm
  constructor <;> simp only [← pow_add] <;> refine neg_one_pow_congr ?_ <;>
    by_cases hp : Even p <;> by_cases hq : Even q <;>
    simp [Nat.even_add, Nat.even_mul, hp, hq]

variable {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}

/-- The derivative of the effective action on a field on `∂₂M` and one on `∂₁M`. -/
theorem derivation_effectiveAction_inr_inl (hb : IsResidualPairing P b) {p q : ℕ}
    (hpq : p + q + 1 = n) (β : formsOn P P.bPart p) (α : formsOn P P.aPart q) :
    derivation (boundaryDerivative P) (effectiveAction G)
        [⟨Sum.inr (Sum.inr p), β⟩, ⟨Sum.inr (Sum.inl q), α⟩] =
      (-1) ^ n * residualContraction G b ((q : ℤ) - 1) ⟨Sum.inr (Sum.inr p), β⟩
        ⟨Sum.inr (Sum.inl q), α⟩ := by
  obtain ⟨r, eA, eB, hdual, hdη⟩ := G.isPropagator.exists_bases
  rw [residualContraction_inr_inl G hb hpq β α eA eB hdual, derivation_pair]
  have e₁ := sum_apply_inr G β [] [⟨Sum.inr (Sum.inl q), α⟩]
  have e₂ := sum_apply_inl G α [⟨Sum.inr (Sum.inr p), β⟩] []
  simp only [List.cons_append, List.nil_append] at e₁ e₂
  have hβ : koszulSign ℝ (-1) ((n : ℤ) - 1 - p) = (-1) ^ q :=
    koszulSign_eq_pow ⟨-(q : ℤ), by rw [← hpq]; push_cast; ring⟩
  have hα : koszulSign ℝ (-1) (1 - (q : ℤ)) = (-1) ^ (q + 1) :=
    koszulSign_eq_pow ⟨-1, by push_cast; ring⟩
  have hβ' : koszulSign ℝ (-1) ((stateFields P).degree
      (⟨Sum.inr (Sum.inr p), β⟩ : (stateFields P).Point).1) = (-1) ^ q := hβ
  rw [e₁, e₂, hβ', hβ, hα, effectiveAction_inr_inl, effectiveAction_inr_inl]
  have hK := G.isPropagator.boundaryKernelIntegral_extDeriv (α := fun k i => G.repA _ (eA k i))
    (β := fun k i => G.repB _ (eB k i)) hdη hpq β.2.1 (formsOn_bPart_apply β) α.2.1 α.2.2
  obtain ⟨h₁, h₂⟩ := derivative_signs hpq
  show _ * (_ * boundaryKernelIntegral G.propagator (Manifold.extDeriv (𝓡 n) β.1) α.1) +
    _ * (_ * (_ * boundaryKernelIntegral G.propagator β.1 (Manifold.extDeriv (𝓡 n) α.1))) = _
  linear_combination
    ((-1 : ℝ) ^ q * ((-1) ^ (n + 1) * (-1) ^ ((p + 1 + n) * (1 + q)))) * hK +
    (∑ k : Fin (n + 2), ∑ i,
        boundaryWedgeIntegral β.1
            (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k (eA k i)).1.1) *
          boundaryWedgeIntegral
            (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB _ (eB k i)).1.1) α.1) * h₁ -
    boundaryKernelIntegral G.propagator β.1 (Manifold.extDeriv (𝓡 n) α.1) * h₂

/-- **The boundary derivative of the effective action is its self-contraction.** -/
theorem derivation_effectiveAction_pair (hb : IsResidualPairing P b)
    (x y : (stateFields P).Point)
    (h : (stateFields P).degree x.1 + (stateFields P).degree y.1 = 1) :
    derivation (boundaryDerivative P) (effectiveAction G) [x, y] =
      (-1) ^ n * residualContraction G b (-(stateFields P).degree y.1) x y := by
  have ho := hb.isOddSymplectic P
  obtain ⟨i, v⟩ := x
  obtain ⟨j, w⟩ := y
  rcases i with ⟨⟨g⟩⟩ | q | q
  · rw [show residualContraction G b _ (⟨Sum.inl ⟨g⟩, v⟩ : (stateFields P).Point) _ = 0 from
      residualContraction_residual_left G _ v _, mul_zero]
    exact derivation_effectiveAction_residual G v _
  · rcases j with ⟨⟨g'⟩⟩ | q' | q'
    · rw [show residualContraction G b _ _ (⟨Sum.inl ⟨g'⟩, w⟩ : (stateFields P).Point) = 0 from
        residualContraction_residual_right G ho _ _ w, mul_zero, derivation_effectiveAction_comm G _ _ h]
      exact derivation_effectiveAction_residual G w _
    · refine Eq.trans ?_ (mul_eq_zero_of_right _ (residualContraction_inl_inl G hb _ v w)).symm
      rw [derivation_pair]
      simp [GradedMap.apply, boundaryDerivative, effectiveAction, orderedAction]
    · have hpq : q' + q + 1 = n := by
        change (1 - (q : ℤ)) + ((n : ℤ) - 1 - q') = 1 at h
        omega
      rw [derivation_effectiveAction_comm G _ _ h,
        derivation_effectiveAction_inr_inl G hb hpq w v,
        residualContraction_symm G ho (show (q : ℤ) - 1 + -((n : ℤ) - 1 - q') = -1 by omega)]
      rfl
  · rcases j with ⟨⟨g'⟩⟩ | q' | q'
    · rw [show residualContraction G b _ _ (⟨Sum.inl ⟨g'⟩, w⟩ : (stateFields P).Point) = 0 from
        residualContraction_residual_right G ho _ _ w, mul_zero, derivation_effectiveAction_comm G _ _ h]
      exact derivation_effectiveAction_residual G w _
    · have hpq : q + q' + 1 = n := by
        change ((n : ℤ) - 1 - q) + (1 - (q' : ℤ)) = 1 at h
        omega
      rw [derivation_effectiveAction_inr_inl G hb hpq v w]
      refine congrArg (fun g => _ * residualContraction G b g _ _) ?_
      show (q' : ℤ) - 1 = -(1 - (q' : ℤ))
      ring
    · refine Eq.trans ?_ (mul_eq_zero_of_right _ (residualContraction_inr_inr G hb _ v w)).symm
      rw [derivation_pair]
      simp [GradedMap.apply, boundaryDerivative, effectiveAction, orderedAction]

end BVBFV
