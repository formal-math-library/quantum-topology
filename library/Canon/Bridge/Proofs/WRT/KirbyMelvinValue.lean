/-
The invariant in the normalisation of Kirby and Melvin in the two parts of the library.
-/
import Canon.Bridge.Proofs.WRT.Manifold
import Canon.Lemmas.Diagram.PlanarCrossings
import Canon.WRT.KirbyMelvin
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyMelvinNormalisation

/-!
# The normalisation of Kirby and Melvin

A surgery diagram gives, in the normalisation `WRT.IsKirbyMelvinValue`, the number `b ^ ν` times
the quotient of the sum of the colours by those of the unknots with framing `±1`, `ν` the nullity
of the linking matrix, while `Canon.LinkDiagram.kirbyMelvinValue` is `b ^ n c ^ σ` times the sum.
They agree whenever the sums of the unknots are `1 / (b c ^ (±1))`.

## Main results

* `WRT.IsKirbyMelvinValue.isKirbyMelvinInvariant`: a value is one of the other part of the library's.
* `WRT.exists_isKirbyMelvinValue`: every closed connected oriented 3-manifold has a value.
* `WRT.stabilizers_wittenRoot_three`: the condition on the unknots holds at level three.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Complex

namespace WRT

open Canon Canon.LinkDiagram Diagram

/-- The linking matrix of a framed diagram is symmetric. -/
theorem isSymm_framedLinkingMatrix (P : PD) (o : P.Orientation) (f : P.Component → ℤ) :
    (framedLinkingMatrix P o f).IsSymm := by
  refine Matrix.IsSymm.ext fun a b => ?_
  simp only [framedLinkingMatrix, Matrix.of_apply]
  rcases eq_or_ne a b with rfl | h
  · rfl
  · rw [if_neg h, if_neg h.symm]
    unfold PD.linking PD.overComponent PD.underComponent
    exact P.isPlanar.sum_sign_comm o (fun d => P.componentOf d = b) (fun d => P.componentOf d = a)
      (fun d => by rw [P.componentOf_edge]) (fun d => by rw [P.componentOf_opp])
      (fun d => by rw [P.componentOf_edge]) (fun d => by rw [P.componentOf_opp])

/-- The rank of a real symmetric matrix is the sum of its indices of inertia. -/
theorem rank_eq_posInertia_add_negInertia {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) : B.rank = B.posInertia + B.negInertia := by
  classical
  rw [hB.rank_eq_card_non_zero_eigs, Matrix.posInertia_eq_card_of_isHermitian hB,
    Matrix.negInertia_eq_card_of_isHermitian hB, ← Fintype.card_subtype_or_disjoint _ _ ?_]
  · exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
      rw [ne_iff_lt_or_gt, or_comm])
  · exact Pi.disjoint_iff.2 fun i => Prop.disjoint_iff.2 (by
      rintro ⟨h₁, h₂⟩
      exact lt_asymm (h₁ : 0 < hB.eigenvalues i) h₂)

variable {r : ℕ} {M : BordismB.ClosedOrientedManifold 3} {t : ℂ}

/-- If the sums of the unknots with framings `±1` are `1 / (b c ^ (±1))`, a value of a closed
oriented 3-manifold in the normalisation of Kirby and Melvin is one of the other part of the library. -/
theorem IsKirbyMelvinValue.isKirbyMelvinInvariant
    (hpos : ((Real.sqrt (2 / r) * Real.sin (Real.pi / r) : ℝ) : ℂ) *
      cexp (-(3 * Real.pi * I * ((r : ℂ) - 2) / (4 * r))) *
        colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) 1 = 1)
    (hneg : ((Real.sqrt (2 / r) * Real.sin (Real.pi / r) : ℝ) : ℂ) *
      (cexp (-(3 * Real.pi * I * ((r : ℂ) - 2) / (4 * r))))⁻¹ *
        colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) (-1) = 1)
    (h : IsKirbyMelvinValue r M.carrier M.orientation t) :
    M.toOther.IsKirbyMelvinInvariant r t := by
  obtain ⟨hr, P, o, f, ⟨n, L, hP, hS⟩, rfl⟩ := h
  obtain ⟨F, e, D, hL, hf, hD, hsum, hp, hq⟩ := exists_colouredSum_and_inertia_eq hP
  obtain ⟨-, -, -, -, e', -⟩ := hP
  have hLB : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere :=
    Knot.IntFramedLink.isotopicB_of_toLink hL hf
  obtain ⟨N, hN⟩ := F.exists_isSurgeryPresentation
  refine ⟨F, ⟨N, hN, (hS.areOrientedHomeomorphic_of_isSurgeryPresentation hN hLB).symm⟩,
    Nat.le_of_succ_le hr, D,
    hD, ?_⟩
  have hcard : Fintype.card P.Component = D.numComponents := by
    rw [hD.represents.numComponents_eq, Fintype.card_congr e', ← Fintype.card_congr e.symm,
      Fintype.card_fin]
  obtain ⟨G, hG, -⟩ := hD
  let a : ℂˣ := Units.mk0 (cexp (Real.pi * I / (2 * r))) (Complex.exp_ne_zero _)
  have ha : wittenRoot r = -a := Units.ext rfl
  rw [IsKirbyMelvinValue.diagramValue, LinkDiagram.kirbyMelvinValue,
    diagramInvariant_of_ne_one _ (by omega) P o f, hcard,
    rank_eq_posInertia_add_negInertia
      (Matrix.IsHermitian.ext fun i j => by
        simpa using congrArg (Int.cast : ℤ → ℝ) ((isSymm_framedLinkingMatrix P o f).apply i j)),
    hp, hq, hsum, show bracketEval (wittenRoot r) (D.kirbyBracket (r - 1)) =
      bracketEval a (D.kirbyJones r) by rw [ha, hG.bracketEval_kirbyJones]]
  have hle : D.positiveIndex + D.negativeIndex ≤ D.numComponents := by
    rw [← hp, ← hq, ← hcard]
    exact Matrix.posInertia_add_negInertia_le _
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, Nat.add_sub_cancel_left]
  generalize colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) 1 = U at hpos
  generalize colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) (-1) = V at hneg
  generalize ((Real.sqrt (2 / r) * Real.sin (Real.pi / r) : ℝ) : ℂ) = b at hpos hneg
  have hc0 : cexp (-(3 * Real.pi * I * ((r : ℂ) - 2) / (4 * r))) ≠ 0 := Complex.exp_ne_zero _
  generalize cexp (-(3 * Real.pi * I * ((r : ℂ) - 2) / (4 * r))) = c at hpos hneg hc0
  rw [eq_inv_of_mul_eq_one_right hpos, eq_inv_of_mul_eq_one_right hneg, zpow_sub₀ hc0,
    zpow_natCast, zpow_natCast]
  simp only [mul_inv, inv_inv, mul_pow, inv_pow, pow_add]
  field_simp
  ring

/-- At level three the sums of the unknots with framings `±1` are `1 / (b c ^ (±1))`. -/
theorem stabilizers_wittenRoot_three :
    ((Real.sqrt (2 / (3 : ℕ)) * Real.sin (Real.pi / (3 : ℕ)) : ℝ) : ℂ) *
        cexp (-(3 * Real.pi * I * (((3 : ℕ) : ℂ) - 2) / (4 * (3 : ℕ)))) *
          colouredStabilizer (wittenRoot 3) (Finset.range (3 - 1)) 1 = 1 ∧
      ((Real.sqrt (2 / (3 : ℕ)) * Real.sin (Real.pi / (3 : ℕ)) : ℝ) : ℂ) *
        (cexp (-(3 * Real.pi * I * (((3 : ℕ) : ℂ) - 2) / (4 * (3 : ℕ)))))⁻¹ *
          colouredStabilizer (wittenRoot 3) (Finset.range (3 - 1)) (-1) = 1 := by
  have hA : IsPrimitiveRoot ((wittenRoot 3 : ℂˣ) : ℂ) 12 :=
    isPrimitiveRoot_neg_exp (r := 3) (by norm_num)
  have h3 : -((wittenRoot 3 : ℂˣ) : ℂ) ^ 3 = I := by
    rw [wittenRoot, Units.val_mk0, neg_exp_pi_div_six_pow_three, neg_neg]
  rw [sqrt_mul_sin_three, colouredStabilizer_three _ hA, colouredStabilizer_three _ hA, h3,
    zpow_one, zpow_neg_one, inv_I]
  have he : cexp (-(3 * Real.pi * I * (((3 : ℕ) : ℂ) - 2) / (4 * (3 : ℕ)))) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - I) := by
    rw [show -(3 * (Real.pi : ℂ) * I * (((3 : ℕ) : ℂ) - 2) / (4 * (3 : ℕ))) =
      ((-(Real.pi / 4) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    push_cast
    ring
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt zero_le_two
  have hI : (1 : ℂ) - I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  rw [he, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_ofNat]
  constructor
  · field_simp
    linear_combination -Complex.I_sq
  · field_simp
    linear_combination (I - 1) * h2

/-- Every closed connected oriented 3-manifold has a value at every level `r ≥ 3`. -/
theorem exists_isKirbyMelvinValue (hr : 3 ≤ r) (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] : ∃ t, IsKirbyMelvinValue r M.carrier M.orientation t := by
  obtain ⟨-, ⟨n, L, hL, -⟩, -⟩ := existsUnique_isValue (r := 1) (a := 1) (Or.inl rfl) M
  obtain ⟨P, o, f, hP⟩ := exists_isFramedDiagramOfSphere L
  exact ⟨_, hr, P, o, f, ⟨n, L, hP, hL⟩, rfl⟩

end WRT

end
