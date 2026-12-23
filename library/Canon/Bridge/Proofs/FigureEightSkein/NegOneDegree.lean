/-
The coordinates of the peripheral skeins of the figure-eight complement at `A = -1`.
-/
import Canon.Bridge.Proofs.TwoBridgeSkein.SlopeAction
import Canon.Lemmas.Skein.DehnFillingCount.FigureEight.CharacterTriple
import Canon.Lemmas.Skein.DehnFillingCount.FigureEightCharacters
import Canon.Lemmas.Skein.KnotPairing.Pairing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree

/-!
# The peripheral skeins of the figure-eight complement at `A = -1`

When three classes span the skein module of the figure-eight complement over the meridian, the
determinant of the coordinates of the empty skein and of the two skeins which the longitude and the
diagonal give from it has degree at least `5` at `A = -1`: at every trace `x` of the meridian the
three characters over it show that its square is `(x ^ 3 (x ^ 2 - 4)) ^ 2` times a square.

## Main results

* `Knot.IsPeripheralPair.exists_mulEquiv_figureEight`
* `Skein.five_le_natDegree_det_neg_one`
-/

open scoped Manifold ContDiff
open Metric Polynomial CharacterVariety

noncomputable section

namespace Knot

/-- The group of a figure-eight knot is the two-generator group, a peripheral pair going to `a` and
to the longitude up to signs. -/
theorem IsPeripheralPair.exists_mulEquiv_figureEight
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB figureEight.toSphere) {x : K.complement}
    {μ ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K μ ℓ) :
    ∃ E : FundamentalGroup K.complement x ≃* FigureEightPresentation.Grp,
      ∃ σ τ : ℤ, |σ| = 1 ∧ |τ| = 1 ∧ E μ = FigureEightPresentation.a ^ σ ∧
        E ℓ = FigureEightPresentation.longitude ^ τ := by
  obtain ⟨T, hT, ho, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere
    figureEight.toSphere isOpen_univ (Set.subset_univ _)
  obtain ⟨e, he1, he2⟩ := hK.exists_mulEquiv_of_isPeripheralPair hp
    (x' := T.basePoint 0) (μ' := T.meridianClass 0) (ℓ' := T.parallelClass 0)
    ⟨T, hT, ho, Path.refl _, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩
  obtain ⟨E, σ, τ, hσ, hτ, hμ, hℓ⟩ := Skein.FigureEightFilling.exists_mulEquiv_twoGenerator hT ho
  exact ⟨e.trans E, σ, τ, hσ, hτ, by rw [MulEquiv.trans_apply, he1, hμ],
    by rw [MulEquiv.trans_apply, he2, hℓ]⟩

end Knot

namespace Skein

open FigureEightPresentation QuantumTorus

/-- A matrix of determinant one and its inverse have one trace. -/
theorem trace_inv_fin_two {R : Type*} [CommRing R] (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace =
      (g : Matrix (Fin 2) (Fin 2) R).trace := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two, add_comm]

/-- Traces do not see the signs of the images of a peripheral pair of the figure-eight group. -/
theorem exists_trace_peripheral {σ τ : ℤ} (hσ : |σ| = 1) (hτ : |τ| = 1) {ν : ℤ}
    (hν : |ν| = 1) :
    ∃ c : Grp, (c = longitude ∨ c = longitude⁻¹) ∧
      ∀ r : Grp →* Matrix.SpecialLinearGroup (Fin 2) ℂ,
        (r ((a ^ σ) ^ ν) : Matrix (Fin 2) (Fin 2) ℂ).trace =
          (r a : Matrix (Fin 2) (Fin 2) ℂ).trace ∧
        (r (longitude ^ τ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
          (r longitude : Matrix (Fin 2) (Fin 2) ℂ).trace ∧
        (r ((a ^ σ) ^ ν * longitude ^ τ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
          (r (a * c) : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  rw [← zpow_mul]
  have hσν : |σ * ν| = 1 := by rw [abs_mul, hσ, hν, mul_one]
  have hflip : ∀ (r : Grp →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (c : Grp), Commute a c →
      (r (a⁻¹ * c⁻¹) : Matrix (Fin 2) (Fin 2) ℂ).trace =
        (r (a * c) : Matrix (Fin 2) (Fin 2) ℂ).trace := fun r c hc => by
    rw [← mul_inv_rev, ← hc.eq, map_inv, trace_inv_fin_two]
  have hinv : ∀ (r : Grp →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (g : Grp),
      (r g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ).trace = (r g : Matrix (Fin 2) (Fin 2) ℂ).trace :=
    fun r g => by rw [map_inv, trace_inv_fin_two]
  rcases abs_eq_abs.1 (hσν.trans abs_one.symm) with hs | hs <;>
    rcases abs_eq_abs.1 (hτ.trans abs_one.symm) with ht | ht <;>
    rw [hs, ht] <;> simp only [zpow_one, zpow_neg_one, hinv, true_and]
  · exact ⟨_, .inl rfl, fun r => rfl⟩
  · exact ⟨_, .inr rfl, fun r => rfl⟩
  · exact ⟨_, .inr rfl, fun r => by simpa using hflip r _ commute_longitude.symm.inv_right⟩
  · exact ⟨_, .inl rfl, fun r => hflip r _ commute_longitude.symm⟩

/-- Cancelling the matrix of the values at the generators from the determinants. -/
theorem det_sq_of_mul_eq {C D W L V : Matrix (Fin 3) (Fin 3) ℂ} {P : ℂ} (ε₁ ε₂ : ℤˣ)
    (hDW : V = D * W) (hCW : C * W = Matrix.diagonal ![1, ((ε₁ : ℤ) : ℂ), ((ε₂ : ℤ) : ℂ)] * L)
    (hV : V.det ≠ 0) (hL : L.det ^ 2 = P * V.det ^ 2) :
    D.det ≠ 0 ∧ C.det ^ 2 = P * D.det ^ 2 := by
  subst hDW
  rw [Matrix.det_mul] at hV hL
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M.det ^ 2) hCW
  simp only [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, one_mul, mul_pow] at h
  have hε : ∀ e : ℤˣ, ((e : ℤ) : ℂ) ^ 2 = 1 := fun e => by
    rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
  rw [hε, hε, one_mul, one_mul, hL, mul_pow, ← mul_assoc] at h
  exact ⟨left_ne_zero_of_mul hV,
    mul_right_cancel₀ (pow_ne_zero 2 (right_ne_zero_of_mul hV)) h⟩

/-- Two polynomials whose squares are in the ratio `(x ^ 3 (x ^ 2 - 4)) ^ 2` at the traces
`x = m + m⁻¹` up to a common sign, the second nonzero there: the first has degree at least `5`. -/
theorem five_le_natDegree_of_forall_eval_sq (p q : ℂ[X]) (ε : ℤˣ)
    (h : ∀ m : ℂ, m ≠ 0 → m ^ 2 + m⁻¹ ^ 2 ≠ 3 → m ^ 2 + m⁻¹ ^ 2 ≠ -1 →
      q.eval ((ε : ℤ) * (m + m⁻¹)) ≠ 0 ∧ p.eval ((ε : ℤ) * (m + m⁻¹)) ^ 2 =
        ((m + m⁻¹) ^ 3 * ((m + m⁻¹) ^ 2 - 4)) ^ 2 * q.eval ((ε : ℤ) * (m + m⁻¹)) ^ 2) :
    5 ≤ p.natDegree := by
  have hne : ∀ n : ℕ, ((n : ℂ) + 2) ≠ 0 ∧ ((n : ℂ) + 2) ^ 2 + ((n : ℂ) + 2)⁻¹ ^ 2 ≠ 3 ∧
      ((n : ℂ) + 2) ^ 2 + ((n : ℂ) + 2)⁻¹ ^ 2 ≠ -1 := fun n => by
    have h4 : (4 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 + (((n : ℝ) + 2)⁻¹) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (((n : ℝ) + 2)⁻¹)]
    refine ⟨by exact_mod_cast (show n + 2 ≠ 0 by omega), fun e => ?_, fun e => ?_⟩
    · have e' : ((n : ℝ) + 2) ^ 2 + (((n : ℝ) + 2)⁻¹) ^ 2 = 3 :=
        Complex.ofReal_injective (by push_cast; exact e)
      linarith
    · have e' : ((n : ℝ) + 2) ^ 2 + (((n : ℝ) + 2)⁻¹) ^ 2 = -1 :=
        Complex.ofReal_injective (by push_cast; exact e)
      linarith
  have hinj : Function.Injective fun n : ℕ =>
      ((ε : ℤ) : ℂ) * (((n : ℂ) + 2) + ((n : ℂ) + 2)⁻¹) := by
    intro n k e
    have e1 := mul_left_cancel₀ (Int.cast_ne_zero.2 ε.ne_zero) e
    have hn := (hne n).1
    have hk := (hne k).1
    have e2 : ((n : ℂ) - k) * (((n : ℂ) + 2) * ((k : ℂ) + 2) - 1) = 0 := by
      field_simp at e1
      linear_combination e1
    rcases mul_eq_zero.1 e2 with e3 | e3
    · exact Nat.cast_injective (sub_eq_zero.1 e3)
    · exfalso
      have : ((n + 2) * (k + 2) : ℕ) = 1 := by exact_mod_cast sub_eq_zero.1 e3
      nlinarith
  have hid : p ^ 2 = (X ^ 3 * (X ^ 2 - 4)) ^ 2 * q ^ 2 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective hinj).mono ?_)
    rintro _ ⟨n, rfl⟩
    have hsq : (((ε : ℤ) : ℂ) * (((n : ℂ) + 2) + ((n : ℂ) + 2)⁻¹)) ^ 2 =
        (((n : ℂ) + 2) + ((n : ℂ) + 2)⁻¹) ^ 2 := by
      rw [mul_pow, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one,
        Int.cast_one, one_mul]
    simp only [Set.mem_ofPred_eq, eval_pow, eval_mul, eval_sub, eval_X, eval_ofNat,
      (h _ (hne n).1 (hne n).2.1 (hne n).2.2).2]
    congr 1
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (3 * 2 : ℕ) = 2 * 3 from rfl, pow_mul,
      pow_mul (M := ℂ), hsq]
  have hq : q ≠ 0 := fun e =>
    (h _ (hne 0).1 (hne 0).2.1 (hne 0).2.2).1 (by rw [e, eval_zero])
  have hP : (X ^ 3 * (X ^ 2 - 4) : ℂ[X]).natDegree = 5 := by
    compute_degree!
  have hP0 : (X ^ 3 * (X ^ 2 - 4) : ℂ[X]) ≠ 0 := fun e => by simp [e] at hP
  have hdeg := congrArg natDegree hid
  rw [natDegree_pow, natDegree_mul (pow_ne_zero 2 hP0) (pow_ne_zero 2 hq), natDegree_pow,
    natDegree_pow, hP] at hdeg
  omega

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The degree at `A = -1`.** -/
theorem five_le_natDegree_det_neg_one (hK : K.IsotopicB Knot.figureEight.toSphere) {A : ℂˣ}
    (hA : (A : ℂ) = -1)
    {ρ : symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ (KnotSkeinModule K ℂ A)}
    (hρ : IsKnotPeripheralAction K A ρ) (S : Fin 3 → KnotSkeinModule K ℂ A)
    (hspan : ∀ v, ∃ d : Fin 3 → ℂ[X],
      v = ∑ j, aeval (ρ (threaded A detForm (1, 0))) (d j) (S j))
    (c : Matrix (Fin 3) (Fin 3) ℂ[X])
    (hc : ∀ i, ρ (![1, threaded A detForm (0, 1), threaded A detForm (1, 1)] i)
        (KnotSkeinModule.empty K ℂ A) =
      ∑ j, aeval (ρ (threaded A detForm (1, 0))) (c i j) (S j)) :
    5 ≤ c.det.natDegree := by
  obtain rfl : A = -1 := Units.ext (by simpa using hA)
  obtain ⟨T, hz, h, rfl⟩ := hρ
  have : ConnectedSpace K.complement :=
    have := K.pathConnectedSpace_complement_knot
    inferInstance
  obtain ⟨F, x₀, hx, μ, ℓ, hF, hp, hμ, hℓ⟩ := T.exists_isPeripheralPair_collar hz
  obtain ⟨E, σ, τ, hσ, hτ, hEμ, hEℓ⟩ := hp.exists_mulEquiv_figureEight hK
  obtain ⟨ψ, Θ, hψ, hact, hΘ⟩ :=
    h.exists_traceHom_neg_one finrank_euclideanSpace_fin F hF hx
  obtain ⟨ν, hν, hB⟩ : ∃ ν : ℤ, |ν| = 1 ∧
      FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass 1 0) = μ ^ ν := by
    rcases hμ with e | e
    · exact ⟨1, abs_one, by rw [e, zpow_one]⟩
    · exact ⟨-1, by norm_num, by rw [e, zpow_neg_one]⟩
  obtain ⟨g₂, hg₂, htr⟩ := exists_trace_peripheral hσ hτ hν
  obtain ⟨-, hB11, -⟩ := Knot.Tube.mapOfEq_torusBaseClass_eq F hx
  obtain ⟨ε, hε⟩ := hΘ 1 0 isCoprime_one_left
  obtain ⟨ε₁, hε₁⟩ := hΘ 0 1 isCoprime_one_right
  obtain ⟨ε₂, hε₂⟩ := hΘ 1 1 isCoprime_one_left
  rw [hB] at hε hB11
  rw [hℓ] at hε₁ hB11
  rw [← hB11] at hε₂
  -- the skeins of the powers of `a b⁻¹`, in the generators
  obtain ⟨D, hd⟩ : ∃ D : Matrix (Fin 3) (Fin 3) ℂ[X], ∀ i : Fin 3,
      ψ.symm (GroupSkeinAlgebra.of ℂ (E.symm (a * b⁻¹)) ^ (i : ℕ)) =
        ∑ j, aeval (peripheralAction h ℂ (-1) (threaded (-1) detForm (1, 0))) (D i j) (S j) :=
    ⟨fun i => (hspan _).choose, fun i => (hspan _).choose_spec⟩
  -- the identity at every trace of the meridian
  refine five_le_natDegree_of_forall_eval_sq c.det D.det ε fun m hm h₁ h₂ => ?_
  obtain ⟨r, hra, hV, hdet⟩ :=
    FigureEightFilling.exists_character_triple hg₂ (mul_inv_cancel₀ hm) h₁ h₂
  set y : ℂ := (ε : ℤ) * (m + m⁻¹)
  let φ : Fin 3 → KnotSkeinModule K ℂ (-1) →ₗ[ℂ] ℂ := fun k =>
    (GroupSkeinAlgebra.traceHom (R := ℂ) ((r k).comp E.toMonoidHom)).toLinearMap ∘ₗ ψ.toLinearMap
  have hval : ∀ k g, GroupSkeinAlgebra.traceHom (R := ℂ) ((r k).comp E.toMonoidHom)
      (GroupSkeinAlgebra.of ℂ g) = (r k (E g) : Matrix (Fin 2) (Fin 2) ℂ).trace := fun k g =>
    GroupSkeinAlgebra.traceHom_of _ _
  have hmul : ∀ k v z, φ k (peripheralAction h ℂ (-1) (threaded (-1) detForm v) z) =
      GroupSkeinAlgebra.traceHom (R := ℂ) ((r k).comp E.toMonoidHom)
        (Θ (torusThreaded ℂ (-1) v)) * φ k z := fun k v z => by
    rw [peripheralAction_threaded h ℂ (-1)]
    exact (congrArg (GroupSkeinAlgebra.traceHom ((r k).comp E.toMonoidHom)) (hact _ z)).trans
      (map_mul _ _ _)
  have hX : ∀ k z, φ k (peripheralAction h ℂ (-1) (threaded (-1) detForm (1, 0)) z) =
      y * φ k z := fun k z => by
    rw [hmul, hε, Units.smul_def, map_zsmul, hval, map_zpow, hEμ, (htr (r k)).1, hra,
      zsmul_eq_mul]
  have hpoly : ∀ k (p : ℂ[X]) z,
      φ k (aeval (peripheralAction h ℂ (-1) (threaded (-1) detForm (1, 0))) p z) =
        p.eval y * φ k z := fun k p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => intro z; simp [hp, hq, add_mul]
    | monomial n s =>
      intro z
      induction n generalizing z with
      | zero => simp
      | succ n ih =>
        rw [← monomial_mul_X, map_mul, aeval_X, Module.End.mul_apply, ih, hX, eval_mul, eval_X]
        ring
  let W : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun j k => φ k (S j)
  have hV' : (Matrix.of fun (i k : Fin 3) =>
      (r k (a * b⁻¹) : Matrix (Fin 2) (Fin 2) ℂ).trace ^ (i : ℕ)) =
        (evalRingHom y).mapMatrix D * W := by
    ext i k
    have e : φ k (ψ.symm (GroupSkeinAlgebra.of ℂ (E.symm (a * b⁻¹)) ^ (i : ℕ))) =
        ∑ j, (D i j).eval y * φ k (S j) := by
      rw [hd i, map_sum]
      simp only [hpoly]
    refine Eq.trans ?_ e
    show _ = GroupSkeinAlgebra.traceHom _ (ψ (ψ.symm _))
    rw [LinearEquiv.apply_symm_apply, map_pow, hval, E.apply_symm_apply]
    rfl
  have hL : (evalRingHom y).mapMatrix c * W =
      Matrix.diagonal ![1, ((ε₁ : ℤ) : ℂ), ((ε₂ : ℤ) : ℂ)] * (Matrix.of fun (i k : Fin 3) =>
        ![1, (r k longitude : Matrix (Fin 2) (Fin 2) ℂ).trace,
          (r k (a * g₂) : Matrix (Fin 2) (Fin 2) ℂ).trace] i) := by
    ext i k
    have e := congrArg (φ k) (hc i)
    simp only [map_sum, hpoly] at e
    rw [Matrix.diagonal_mul]
    refine e.symm.trans ?_
    have h0 : φ k (KnotSkeinModule.empty K ℂ (-1)) = 1 := by
      show GroupSkeinAlgebra.traceHom _ (ψ (SkeinModule.mk _ ℂ (-1) ∅)) = 1
      rw [hψ, map_one]
    fin_cases i
    · simpa using h0
    · show φ k (peripheralAction h ℂ (-1) (threaded (-1) detForm (0, 1)) _) = _
      rw [hmul, h0, mul_one, hε₁, Units.smul_def, map_zsmul, hval, hEℓ, (htr (r k)).2.1,
        zsmul_eq_mul]
      simp
    · show φ k (peripheralAction h ℂ (-1) (threaded (-1) detForm (1, 1)) _) = _
      rw [hmul, h0, mul_one, hε₂, Units.smul_def, map_zsmul, hval, map_mul, map_zpow, hEμ, hEℓ,
        (htr (r k)).2.2, zsmul_eq_mul]
      simp
  have key := det_sq_of_mul_eq ε₁ ε₂ hV' hL hV hdet
  rw [← RingHom.map_det, ← RingHom.map_det] at key
  exact key

end Skein

end
