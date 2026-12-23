/-
The normalisation of Kirby and Melvin at a level of quantum `sl₂`.
-/
import Canon.Bridge.Proofs.SpinModular.SU2.LevelScalars
import Canon.Bridge.Proofs.SpinModular.SU2.ParityBracket
import Canon.Bridge.Proofs.SpinModular.SU2.ParityValue
import Canon.Bridge.Proofs.WRT.KirbyMelvinValue

/-!
# The spin values and the invariant of Kirby and Melvin

With `D = levelNorm r` and `ζ = levelPhase r` the invariant of a framed diagram in the
normalisation of Kirby and Melvin is `D ^ (-n) ζ ^ (-σ)` times the coloured sum, which is the sum
of the parity coloured brackets over all choices of parities.  Each of these, so normalised, is
`D` times a graded value of the category of the level.

## Main results

* `WRT.normalised_parityColouredValue_eq_gradedValue`
* `WRT.exists_diagramValue_eq_sum_parityColouredValue`
-/

noncomputable section

open scoped Manifold ContDiff
open Canon

namespace WRT

/-- The scale `√(2/r) sin (π/r)` is the inverse of `D`. -/
theorem scale_mul_levelNorm (r : ℕ) (hr : 2 ≤ r) :
    (√(2 / r) * Real.sin (Real.pi / r)) * levelNorm r = 1 := by
  have hpos : 0 < Real.sin (Real.pi / r) := Real.sin_pos_of_pos_of_lt_pi
    (by positivity) (div_lt_self Real.pi_pos (by exact_mod_cast hr))
  have hsum : (∑ n ∈ Finset.Icc 1 (r - 1), levelInteger r n ^ 2) =
      (r / 2 : ℝ) / Real.sin (Real.pi / r) ^ 2 := by
    rw [← Verlinde.sum_sin_sq_pi_div r hr, Finset.sum_div]
    refine Finset.sum_subset_zero_on_sdiff (fun n hn => ?_) (fun n hn => ?_) fun n _ => ?_
    · simp only [Finset.mem_Icc] at hn
      exact Finset.mem_range.2 (by omega)
    · simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hn
      obtain rfl : n = 0 := by omega
      simp
    · rw [levelInteger, div_pow]
  rw [levelNorm, hsum, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hpos.le, mul_comm,
    div_mul_eq_mul_div, mul_comm (√(2 / r)), mul_comm (√((r : ℝ) / 2)),
    mul_assoc, ← Real.sqrt_mul (by positivity), div_mul_div_comm, mul_comm (2 : ℝ),
    div_self (by positivity), Real.sqrt_one, mul_one, div_self hpos.ne']

variable {k : ℕ}

/-- The coloured brackets of the unknots with framing `±1` are `D ζ^(±1)`. -/
theorem colouredStabilizer_wittenRoot (k : ℕ) :
    colouredStabilizer (wittenRoot (k + 2)) (Finset.range (k + 2 - 1)) 1 =
        (levelNorm (k + 2) : ℂ) * levelPhase (k + 2) ∧
      colouredStabilizer (wittenRoot (k + 2)) (Finset.range (k + 2 - 1)) (-1) =
        (levelNorm (k + 2) : ℂ) * (levelPhase (k + 2))⁻¹ := by
  have := Sl2Level.hasScalarEnd_rep (k := k)
  let _ : CategoryTheory.Category (Sl2Level k) := inferInstance
  let _ := Fintype.ofFinite (SimpleClass (Sl2Level k))
  set a := (Canon.CartanDatum.typeA 1).levelRoot (k + 2) with ha
  have hμ : ∀ i : ℕ, ((twistFactor (-a) i : ℂˣ) : ℂ) = Sl2Level.twistValue k i := fun i => by
    rw [twistFactor, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_neg, Units.val_one, neg_pow, neg_pow (a : ℂ), one_pow, mul_one,
      ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨i * (i + 1) / 2 + i, by
        have h := Nat.div_mul_cancel (Nat.even_mul_succ_self i).two_dvd
        ring_nf at h ⊢
        omega⟩, one_mul, ha, CartanDatum.levelRoot, Units.val_mk0,
      NaturalModule.weightDenominator_A1, ← Complex.exp_nat_mul, Sl2Level.twistValue]
    congr 1
    push_cast
    field_simp
  have key : ∀ ε : ℤ, colouredStabilizer (wittenRoot (k + 2)) (Finset.range (k + 2 - 1)) ε =
      ∑ i : Fin (k + 1), Sl2Level.twistValue k i ^ ε *
        qNat (Sl2Level.param k) ((i : ℕ) + 1) ^ 2 := fun ε => by
    rw [wittenRoot_eq_neg_levelRoot, colouredStabilizer, twistedColor, Polynomial.eval_finsetSum,
      show k + 2 - 1 = k + 1 from rfl, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : ((-1 : ℂ) ^ (i : ℕ)) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
    rw [Polynomial.eval_mul, Polynomial.eval_C,
      eval_chebyshev_neg_levelRoot a (Sl2Level.levelRoot_sq k), Units.val_zpow_eq_zpow_val, hμ]
    linear_combination (Sl2Level.twistValue k i ^ ε *
      qNat (Sl2Level.param k) ((i : ℕ) + 1) ^ 2) * hsq
  constructor
  · rw [key, ← Sl2Level.gaussSum_eq, Canon.gaussSum]
    refine Fintype.sum_equiv (Sl2Level.classEquiv k) _ _ fun i => ?_
    rw [zpow_one, Sl2Level.twistScalar_rep_classEquiv, Sl2Level.qdim_rep_eq_levelInteger,
      Sl2Level.qNat_param_eq_levelInteger]
  · rw [key, ← Sl2Level.gaussSumInv_div_levelNorm,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (Sl2Level.levelNorm_pos k).ne'), gaussSumInv]
    refine Fintype.sum_equiv (Sl2Level.classEquiv k) _ _ fun i => ?_
    rw [zpow_neg_one, Sl2Level.twistScalar_rep_classEquiv, Sl2Level.qdim_rep_eq_levelInteger,
      Sl2Level.qNat_param_eq_levelInteger]

variable {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **A normalised parity coloured value is `D` times a graded value at the level.** -/
theorem normalised_parityColouredValue_eq_gradedValue
    [Fintype (SimpleClass (Sl2Level k))] [∀ s : SimpleClass (Sl2Level k), HasScalarEnd_o ℂ s.rep]
    {d : Fin m → ℤˣ} {F : ℂ} (h : IsParityColouredValue (k + 2) (wittenRoot (k + 2)) L d F) :
    ∃ (L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (v : Fin m → ℝ → EuclideanSpace ℝ (Fin 3))
      (hv : ∀ c, IsFraming (L₀.toPeriodOne.curve c) (v c)),
      L.toLink.IsotopicB L₀.toSphere ∧
        (∀ c, (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber c = L.framing c) ∧
        L.toLink.linkingMatrix L.framing =
          (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).linkingMatrix ∧
        ((levelNorm (k + 2) : ℝ) : ℂ) ^ (-(m : ℤ)) *
            levelPhase (k + 2) ^
              (-((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature) * F =
          ((levelNorm (k + 2) : ℝ) : ℂ) *
            SpinModular.gradedValue ℂ ((levelNorm (k + 2) : ℝ) : ℂ) (Sl2Level.parity k)
              (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink) fun i => Additive.ofMul (d i) := by
  classical
  obtain ⟨L₀, v, hv, hiso, hfr, hmat, rfl⟩ := exists_weightedValue_of_isParityColouredValue h
  refine ⟨L₀, v, hv, hiso, hfr, hmat, ?_⟩
  set F₀ : SpatialFramedLink := ⟨L₀.toPeriodOne, v, hv⟩
  have hsig : ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature =
      (F₀.sigmaPos : ℤ) - F₀.sigmaNeg := by
    obtain ⟨hp, hn⟩ := Matrix.posInertia_eq_sigPos_toQuadraticForm
      (F₀.linkingMatrix.map (Int.cast : ℤ → ℝ)) (F₀.isSymm_linkingMatrix.map _)
    rw [Matrix.signature, hmat]
    exact congrArg₂ (fun a b : ℕ => (a : ℤ) - b) hp hn
  have hD : ((levelNorm (k + 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Sl2Level.levelNorm_pos k).ne'
  rw [SpinModular.gradedValue, Sl2Level.gaussSumInv_div_levelNorm, inv_zpow', hsig]
  change _ = _ * (((((levelNorm (k + 2) : ℝ) : ℂ)) ^ (m + 1))⁻¹ * _ * _)
  rw [zpow_neg, zpow_natCast, pow_succ, mul_inv]
  field_simp
  exact mul_comm _ _

/-- The coloured sum is the sum of the parity coloured brackets over all choices of parities. -/
theorem colouredSum_eq_sum_parityColouredSum (r : ℕ) (A : ℂˣ) (P : Diagram.PD) (o : P.Orientation)
    (f : P.Component → ℤ) :
    colouredSum A (Finset.range (r - 1)) P o f =
      ∑ p : P.Component → ℤˣ, parityColouredSum r A P o f p := by
  classical
  have hcol : ∀ c, twistedColor A (Finset.range (r - 1)) (f c - P.linking o c c) =
      ∑ p : ℤˣ, Polynomial.C (1 : ℂ) * twistedColor A
        ((Finset.range (r - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = p)
          (f c - P.linking o c c) := fun c => by
    simp only [twistedColor, map_one, one_mul]
    exact (Finset.sum_fiberwise (Finset.range (r - 1)) (fun i : ℕ => (-1 : ℤˣ) ^ i) _).symm
  rw [colouredSum, funext hcol, LinkPoly.multiBracketAt_sum, Fintype.piFinset_univ]
  simp only [Finset.prod_const_one, one_mul]
  rfl

/-- The two forms of the normalisation. -/
private theorem normalisation_eq (D z S : ℂ) {p q m : ℕ} (hD : D ≠ 0) (hz : z ≠ 0) (h : p + q ≤ m) :
    D⁻¹ ^ (m - (p + q)) * (S / ((D * z) ^ p * (D * z⁻¹) ^ q)) =
      D ^ (-(m : ℤ)) * z ^ (-((p : ℤ) - q)) * S := by
  obtain ⟨ν, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, zpow_neg, zpow_natCast, neg_sub, zpow_sub₀ hz, zpow_natCast,
    zpow_natCast]
  simp only [pow_add, mul_pow, inv_pow]
  field_simp

/-- **The invariant of a framed diagram in the normalisation of Kirby and Melvin is the sum of
the normalised parity coloured values.** -/
theorem exists_diagramValue_eq_sum_parityColouredValue {P : Diagram.PD} {o : P.Orientation}
    {f : P.Component → ℤ} (hP : P.IsFramedDiagramOfSphere o f L) :
    ∃ F : (Fin m → ℤˣ) → ℂ, (∀ d, IsParityColouredValue (k + 2) (wittenRoot (k + 2)) L d (F d)) ∧
      IsKirbyMelvinValue.diagramValue (k + 2) P o f =
        ((levelNorm (k + 2) : ℝ) : ℂ) ^ (-(m : ℤ)) *
          levelPhase (k + 2) ^
            (-((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature) *
          ∑ d, F d := by
  classical
  obtain ⟨K, D, comp, par, e, hiso, hD, hm, he, hfe⟩ := hP
  refine ⟨fun d => parityColouredSum (k + 2) (wittenRoot (k + 2)) P o f fun c => d (e c),
    fun d => ⟨P, o, f, e, ⟨e.bijective, K, D, comp, par, hiso, hD, hm, he, hfe⟩, rfl⟩, ?_⟩
  obtain ⟨g, hg, hf⟩ :=
    Canon.SpatialFramedLink.exists_framingNumber_eq_apply K.toPeriodOne L.framing
  have hmat : framedLinkingMatrix P o f = (L.toLink.linkingMatrix L.framing).submatrix e e := by
    rw [linkingMatrix_eq_periodOne hiso hg hf]
    ext a b
    show (if a = b then f a else P.linking o a b) =
      (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).linkingMatrix (e a) (e b)
    rcases eq_or_ne a b with rfl | h
    · rw [if_pos rfl, hfe]
      exact ((dif_pos rfl).trans (hf (e a))).symm
    · rw [if_neg h, hm.linking_eq_linkingNumber hD e he h]
      exact (dif_neg (e.injective.ne h)).symm
  set B := (L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)
  have hsym : ((framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).IsHermitian :=
    Matrix.IsHermitian.ext fun i j => by
      simpa using congrArg (Int.cast : ℤ → ℝ) ((isSymm_framedLinkingMatrix P o f).apply i j)
  have hp : ((framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).posInertia = B.posInertia := by
    rw [hmat, ← Matrix.submatrix_map, Matrix.posInertia_submatrix_equiv]
  have hn : ((framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).negInertia = B.negInertia := by
    rw [hmat, ← Matrix.submatrix_map, Matrix.negInertia_submatrix_equiv]
  have hle := Matrix.posInertia_add_negInertia_le B
  rw [Fintype.card_fin] at hle
  have hcard : Fintype.card P.Component = m := by rw [Fintype.card_congr e, Fintype.card_fin]
  have hsum : colouredSum (wittenRoot (k + 2)) (Finset.range (k + 2 - 1)) P o f =
      ∑ d : Fin m → ℤˣ,
        parityColouredSum (k + 2) (wittenRoot (k + 2)) P o f fun c => d (e c) := by
    rw [colouredSum_eq_sum_parityColouredSum]
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun p => ?_
    simp
  rw [IsKirbyMelvinValue.diagramValue, diagramInvariant_of_ne_one _ (by omega),
    (colouredStabilizer_wittenRoot k).1, (colouredStabilizer_wittenRoot k).2,
    rank_eq_posInertia_add_negInertia hsym, hp, hn, hcard, hsum,
    show ((√(2 / ((k + 2 : ℕ) : ℝ)) * Real.sin (Real.pi / ((k + 2 : ℕ) : ℝ)) : ℝ) : ℂ) =
        ((levelNorm (k + 2) : ℝ) : ℂ)⁻¹ by
      rw [← Complex.ofReal_inv, ← eq_inv_of_mul_eq_one_left (scale_mul_levelNorm _ (by omega))],
    Matrix.signature]
  exact normalisation_eq _ _ _ (Complex.ofReal_ne_zero.2 (Sl2Level.levelNorm_pos k).ne')
    (norm_ne_zero_iff.1 (by rw [norm_levelPhase_add_two]; norm_num)) hle

end WRT

end
