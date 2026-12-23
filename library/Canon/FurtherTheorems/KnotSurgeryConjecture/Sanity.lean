/-
Tests for the properties of the two-variable series of a knot and of the q-series of a 3-manifold.
-/
import Canon.EulerStructure.ChargeChernClass.Sanity
import Canon.EulerStructure.Smooth.Sanity
import Canon.Lemmas.ColoredJones.BraidPresentation
import Canon.Lemmas.GukovManolescu.SeriesUniqueness
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.KnotResurgence.LogLaplace
import Canon.Lemmas.FurtherTheorems.FigureEightComplement.Complement
import Canon.Lemmas.FurtherTheorems.KnotSurgeryConjecture.Determination
import Canon.Lemmas.FurtherTheorems.KnotSurgeryConjecture.FlatMultiple
import Canon.Lemmas.FurtherTheorems.KnotSurgeryConjecture.TrefoilSum
import Canon.Lemmas.FurtherNotions.GukovManolescu.HalfPowers
import Canon.Lemmas.FurtherNotions.GukovManolescu.ThetaSeries
import Canon.Lemmas.QHolonomic.SquaredVariable
import Canon.Lemmas.WRT.LinkValue
import Canon.Manifold.LinkingForm.Sanity
import Canon.FurtherTheorems.KnotSurgeryConjecture

/-!
# Tests for the two-variable series of a knot and the q-series of a 3-manifold

* **Resummations** of a series with finitely many terms are that series alone, and a series
  determines the expansion of which it is a resummation.
* **Torus knots** have one two-variable series, the printed one; in particular its coefficients are
  monomials, and the series `0` is none.
* **Homogeneous braid knots** have a two-variable series, that of Park.
* **The figure-eight knot**, which is hyperbolic, has one, too.
* **The sum of two trefoils** has more than one: the properties do not determine the series.
* **The 3-sphere** has the q-series `2 q^{1/2} - 2 q^{-1/2}`; coefficients with a denominator `3`
  are excluded.
-/

namespace FurtherTheorems.KnotSurgeryConjecture.Tests

open Filter GukovManolescu
open scoped Manifold Topology

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {f g : HahnSeries ℚ ℚ} {a a' : ℕ → ℝ} {F : ℤ → HahnSeries ℚ ℚ}

/-! ### Resummations -/

/-- A series with finitely many terms converges. -/
theorem convergesInUnitDisc_of_finite (hf : f.support.Finite) : ConvergesInUnitDisc f :=
  fun r _ => summable_of_ne_finset_zero (s := hf.toFinset) fun e he => by
    rw [show f.coeff e = 0 by simpa using he, Rat.cast_zero, zero_mul]

/-- **Finite series**: a series with finitely many terms is the resummation of its expansion, and
the only one. -/
theorem isResummation_iff_of_finite (hf : f.support.Finite) (h : HasExpExpansion f a) :
    IsResummation g a ↔ g = f := by
  have key (x : ℝ) :=
    FurtherNotions.BorelRay.hasBorelSumAlong_of_finite_support hf h x (θ := 0) (by simp)
  refine ⟨fun hg => hg.2 f (convergesInUnitDisc_of_finite hf) (.of_forall key), ?_⟩
  rintro rfl
  refine ⟨h, fun g' hg' hB => eq_of_evalExp_eq (convergesInUnitDisc_of_finite hf) hg' ?_⟩
  filter_upwards [hB] with x hx
  exact_mod_cast PowerSeries.LogLaplace.sum_unique (key x) hx

/-- A series is the resummation of one expansion at most. -/
theorem isResummation_unique (h : IsResummation f a) (h' : IsResummation f a') : a = a' :=
  FurtherNotions.BorelRay.eq_of_hasExpExpansion h.1 h'.1

/-- An expansion in powers of `h` is one up to half-odd powers. -/
theorem hasHalfPowerExpansion (h : HasExpExpansion f a) : HasHalfPowerExpansion f a :=
  ⟨h.1, 0, 0, (FurtherNotions.GukovManolescu.hasExpExpansion_iff_isBigO 0 h.1).1 h⟩

/-- The half-odd powers do not change the coefficients of the powers of `h`. -/
theorem hasHalfPowerExpansion_unique (h : HasHalfPowerExpansion f a)
    (h' : HasHalfPowerExpansion f a') : a = a' := by
  obtain ⟨-, l, b, hb⟩ := h
  obtain ⟨-, l', b', hb'⟩ := h'
  exact FurtherNotions.GukovManolescu.evenPart_unique hb hb'

/-- **The series `q`** is the exponential series in `h`. -/
theorem hasHalfPowerExpansion_q :
    HasHalfPowerExpansion (HahnSeries.single 1 1) fun j => 1 / j.factorial := by
  simpa using hasHalfPowerExpansion (hasExpExpansion_monomial 1 1)

/-- **Half-odd powers**: the theta series `∑ q^{n²}` has an expansion with half-odd powers only, and
none in powers of `h`. -/
theorem hasHalfPowerExpansion_thetaSeries :
    HasHalfPowerExpansion (FurtherNotions.GukovManolescu.thetaSeries one_pos 0 0) 0 ∧
      ∀ a, ¬ HasExpExpansion (FurtherNotions.GukovManolescu.thetaSeries one_pos 0 0) a := by
  refine ⟨⟨?_, 1, _, FurtherNotions.GukovManolescu.evalExp_thetaSeries_isBigO one_pos 0 0⟩, fun a => ?_⟩
  · simpa using FurtherNotions.GukovManolescu.eventually_summable_thetaSeries one_pos 0 0 1
  · simpa using FurtherNotions.GukovManolescu.not_hasExpExpansion_thetaSeries one_pos 0 0 one_ne_zero a

/-! ### Knots -/

/-- Half an integral series is integral up to one more power of `2`. -/
theorem isTwoPowerIntegral_half {c : ℕ} {δ : ℚ} (hf : IsTwoPowerIntegral c δ f) :
    IsTwoPowerIntegral (c + 1) δ ((1 / 2 : ℚ) • f) := by
  obtain ⟨g, h1, h2⟩ := hf
  refine ⟨g, fun a => ?_, fun e he => h2 e fun h0 => he ?_⟩
  · rw [HahnSeries.coeff_smul, h1, smul_eq_mul, pow_succ]
    ring
  · rw [HahnSeries.coeff_smul, h0, smul_zero]

/-- **The coefficients are integral** up to one power of `2` and one power of `q`. -/
theorem exists_isTwoPowerIntegral (h : IsTwoVariableSeries K F) :
    ∃ c δ, ∀ k, IsTwoPowerIntegral c δ (F k) := by
  obtain ⟨c, δ, f, rfl, hf⟩ := h.integral
  refine ⟨c + 1, δ, fun k => ?_⟩
  rw [antisymmetrization_eq_ite]
  split_ifs with h1 h2
  · exact isTwoPowerIntegral_half (hf k h1 h2)
  · have h3 : 0 < -k := by
      obtain ⟨i, hi⟩ := h1
      omega
    obtain ⟨g, h4, h5⟩ := isTwoPowerIntegral_half (hf (-k) h1.neg h3)
    refine ⟨-g, fun a => ?_, fun e he => h5 e fun h0 => he ?_⟩
    · rw [HahnSeries.coeff_neg, h4, HahnSeries.coeff_neg]
      push_cast
      ring
    · rw [HahnSeries.coeff_neg, h0, neg_zero]
  · exact ⟨0, fun a => by simp, fun e he => absurd rfl he⟩

/-- **Finitely many coefficients determine a two-variable series**, since the recurrence polynomial
of the coloured Jones polynomials kills it. -/
theorem exists_forall_eq (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ N : ℕ, ∀ F F' : ℤ → HahnSeries ℚ ℚ, IsTwoVariableSeries K F → IsTwoVariableSeries K F' →
      (∀ m : ℕ, m < N → F m = F' m) → F = F' := by
  have ht := IsUnit.unit_spec (LaurentPolynomial.isUnit_T (R := ℚ) 1)
  obtain ⟨K₀, hiso⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨m, w, hK₀⟩ := ColoredJones.exists_isClosure_mk K₀
  choose J hJ using HomogeneousBraid.exists_eval₂_sq_eq_wordFunction _ ht m w
  obtain ⟨α, hα⟩ := QHolonomic.exists_isRecurrencePolynomial_of_eval₂_sq _ ht w J (funext hJ)
  obtain ⟨N, hN⟩ := exists_forall_eq_zero hα.2.1.ne_zero
  have hJ' := ColoredJones.isJonesFunction_wordFunction (R := ℚ) hiso hK₀
  rw [← funext hJ] at hJ'
  have hodd {F : ℤ → HahnSeries ℚ ℚ} (hF : IsTwoVariableSeries K F) (k : ℤ) : F (-k) = -F k := by
    obtain ⟨c, δ, f, rfl, -⟩ := hF.integral
    simp [antisymmetrization, ← smul_neg]
  refine ⟨N, fun F F' hF hF' h => sub_eq_zero.1 (hN (F - F') (fun k => ?_) (fun k => ?_)
    fun m hm => by rw [Pi.sub_apply, h m hm, sub_self])⟩
  · rw [Pi.sub_apply, Pi.sub_apply, hodd hF, hodd hF', neg_sub_neg, neg_sub]
  · have h1 := hF.killed _ J α ht hJ' hα k
    have h2 := hF'.killed _ J α ht hJ' hα k
    rw [← sub_self (0 : HahnSeries ℚ ℚ)]
    nth_rw 1 [← h1]
    rw [← h2]
    simp only [operatorAction, Polynomial.sum_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- **Torus knots** have one two-variable series, the printed one. -/
theorem isTwoVariableSeries_torusKnot_iff {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : Int.gcd (a : ℤ) (b : ℤ) = 1) {F : ℤ → HahnSeries ℚ ℚ} :
    IsTwoVariableSeries (Knot.torusKnot a b hab) F ↔ F = antisymmetrization (torusCoeff b a) := by
  obtain ⟨hint, hkill, hexp⟩ := torusCoeff_series ha hb hab
  have hfin (k : ℤ) : (antisymmetrization (torusCoeff b a) k).support.Finite :=
    finite_support_antisymmetrization fun m => by
      rw [torusCoeff]
      exact (Set.finite_singleton _).subset HahnSeries.support_single_subset
  constructor
  · intro hF
    obtain ⟨w, K₀, hw, hwb, hK₀, hiso⟩ := exists_isClosure_torusKnot ha hb hab
    obtain ⟨⟨P, hP⟩, -⟩ := exists_series_of_isHomogeneous hw (hwb ▸ hK₀) hiso
    exact funext fun k => (isResummation_iff_of_finite (hfin k) (hexp _ P hP k)).1
      (hF.resummation (.inl ⟨_, _, _, Knot.Link.IsotopicB.refl _⟩) _ P hP k)
  · rintro rfl
    exact ⟨⟨0, 0, _, rfl, hint⟩, hkill, fun _ Δ P hP k =>
      (isResummation_iff_of_finite (hfin k) (hexp Δ P hP k)).2 rfl,
        fun Δ P hP k => hasHalfPowerExpansion (hexp Δ P hP k)⟩

/-- **The trefoil**: the coefficient at `x^{1/2}` is `-q / 2`. -/
theorem isTwoVariableSeries_trefoil_one (hF : IsTwoVariableSeries
    (Knot.torusKnot (2 : ℕ) (3 : ℕ) (by decide)) F) :
    F 1 = HahnSeries.single (1 : ℚ) (-1 / 2 : ℚ) := by
  rw [(isTwoVariableSeries_torusKnot_iff le_rfl (by norm_num) _).1 hF, trefoil_coeff_one]

/-- **Homogeneous braid knots** have a two-variable series, and its coefficients have finitely many
terms. -/
theorem exists_isTwoVariableSeries_of_isHomogeneous {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hw : Braid.IsHomogeneous w)
    (hK₀ : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀)
    (hK : K₀.toSphere.IsotopicB K) :
    ∃ F, IsTwoVariableSeries K F ∧ ∀ k, (F k).support.Finite := by
  obtain ⟨-, f, hf, hkill, hexp⟩ := exists_series_of_isHomogeneous hw hK₀ hK
  have hfin (k : ℤ) := finite_support_antisymmetrization (fun m => (hf m).2) (k := k)
  exact ⟨_, ⟨⟨0, 0, f, rfl, fun m _ _ => (hf m).1⟩, hkill, fun _ Δ P hP k =>
    (isResummation_iff_of_finite (hfin k) (hexp Δ P hP k)).2 rfl,
      fun Δ P hP k => hasHalfPowerExpansion (hexp Δ P hP k)⟩, hfin⟩

/-- **The figure-eight knot**, which is hyperbolic, has one two-variable series. -/
theorem existsUnique_isTwoVariableSeries_figureEight :
    ∃! F, IsTwoVariableSeries Knot.figureEight.toSphere F := by
  have hK₀ : Braid.IsClosure (.mk 3 (FreeGroup.mk [(0, true), (1, false), (0, true), (1, false)]))
      Knot.figureEight := by
    have h := Braid.ClosedBraid.isClosure_figureEight
    rwa [← Braid.ClosedBraid.mk_figureEightWord] at h
  have hw : Braid.IsHomogeneous (m := 3) [(0, true), (1, false), (0, true), (1, false)] := by
    unfold Braid.IsHomogeneous
    decide
  obtain ⟨⟨P, hP⟩, -⟩ := exists_series_of_isHomogeneous hw hK₀ (.refl Knot.figureEight.toSphere)
  obtain ⟨F, hF, hfin⟩ := exists_isTwoVariableSeries_of_isHomogeneous hw hK₀
    (.refl Knot.figureEight.toSphere)
  have hyp : Knot.figureEight.toSphere.IsHyperbolic := FigureEight.isHyperbolicKnot (.refl _)
  exact ⟨F, hF, fun F' hF' => funext fun k =>
    (isResummation_iff_of_finite (hfin k) (hF.resummation (.inr hyp) _ P hP k).1).1
      (hF'.resummation (.inr hyp) _ P hP k)⟩

/-- **What fails.**  The series `0` is no two-variable series of a knot with an expansion of Melvin,
Morton and Rozansky. -/
theorem not_isTwoVariableSeries_zero {Δ : LaurentPolynomial ℤ} {P : ℕ → LaurentPolynomial ℚ}
    (hP : MelvinMorton.IsRozanskyExpansion K Δ P) : ¬ IsTwoVariableSeries K 0 := fun h => by
  obtain ⟨k, hk⟩ := exists_boundaryCoeff_ne_zero hP
  have h0 := hasHalfPowerExpansion (hasExpExpansion_monomial 0 0)
  rw [HahnSeries.single_eq_zero] at h0
  have h1 := congrFun (hasHalfPowerExpansion_unique (h.expansion Δ P hP k) h0) 0
  exact hk (by simpa using h1)

/-- **Satellites**: the sum of two positive trefoils has more than one series with these properties,
since its series need not be a resummation. -/
theorem exists_isTwoVariableSeries_ne :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid (n := 3)
        [(0, true), (0, true), (0, true), (1, true), (1, true), (1, true)] L ∧
      ∃ F F', IsTwoVariableSeries L.toSphere F ∧ IsTwoVariableSeries L.toSphere F' ∧ F ≠ F' := by
  obtain ⟨L, hL⟩ := exists_isClosedBraid_trefoilSumWord
  obtain ⟨hK, f, hf, hkill, hexp, k, hk⟩ := trefoilSum_series hL
  refine ⟨L, hL, antisymmetrization f, fun k => (1 + flatSeries) * antisymmetrization f k,
    ⟨⟨0, 0, f, rfl, fun m _ _ => (hf m).1⟩, hkill, fun h => absurd h hK,
      fun Δ P hP k => hasHalfPowerExpansion (hexp Δ P hP k)⟩,
    ⟨⟨0, 0, _, (funext (antisymmetrization_mul (1 + flatSeries) f)).symm, fun m _ _ =>
      isTwoPowerIntegral_one_add_flatSeries_mul (hf m).1⟩,
      fun t J α ht hJ hα k => by rw [operatorAction_mul_left, hkill t J α ht hJ hα, mul_zero],
      fun h => absurd h hK, fun Δ P hP k => hasHalfPowerExpansion
        (hasExpExpansion_one_add_flatSeries_mul
          (finite_support_antisymmetrization fun m => (hf m).2) (hexp Δ P hP k))⟩,
    fun h => one_add_flatSeries_mul_ne hk (congrFun h k).symm⟩

/-! ### Homological blocks -/

/-- The value of a monomial. -/
theorem evalExp_single (e a : ℚ) (x : ℂ) :
    evalExp (HahnSeries.single e a) x = a * Complex.exp (e * x) := by
  rw [evalExp_eq_tsum_cexp, tsum_eq_single e fun i hi => by
    rw [HahnSeries.coeff_single_of_ne hi, Rat.cast_zero, zero_mul], HahnSeries.coeff_single_same]

/-- **Monomials** have radial limits, their values. -/
theorem hasRadialLimit_single (e a : ℚ) (k : ℕ) : HasRadialLimit (HahnSeries.single e a) k
    (a * Complex.exp (2 * Real.pi * Complex.I * e / k)) := by
  refine ⟨convergesInUnitDisc_of_finite
    ((Set.finite_singleton _).subset HahnSeries.support_single_subset), ?_⟩
  simp only [evalExp_single]
  refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ ?_)
  rw [Complex.ofReal_zero, sub_zero, mul_comm (e : ℂ), div_mul_eq_mul_div]

/-- A series has at most one radial limit at a root of unity. -/
theorem hasRadialLimit_unique {k : ℕ} {y z : ℂ} (hy : HasRadialLimit f k y)
    (hz : HasRadialLimit f k z) : y = z :=
  tendsto_nhds_unique hy.2 hz.2

/-- The series `2 q^{1/2} - 2 q^{-1/2}`. -/
noncomputable def sphereSeries : HahnSeries ℚ ℚ :=
  HahnSeries.single (1 / 2) 2 + HahnSeries.single (-1 / 2) (-2)

/-- The radial limits of the series of the 3-sphere. -/
theorem hasRadialLimit_sphereSeries (k : ℕ) : HasRadialLimit sphereSeries k
    (2 * (Complex.exp (Real.pi * Complex.I / k) - Complex.exp (-(Real.pi * Complex.I / k)))) := by
  have hne : (-1 / 2 : ℚ) ≠ 1 / 2 := by norm_num
  have hval (x : ℂ) :
      evalExp sphereSeries x = 2 * (Complex.exp (x / 2) - Complex.exp (-(x / 2))) := by
    rw [evalExp_eq_tsum_cexp, tsum_eq_sum (s := {1 / 2, -1 / 2}) fun e he => ?_,
      Finset.sum_pair hne.symm]
    · rw [sphereSeries, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_single_same,
        HahnSeries.coeff_single_same, HahnSeries.coeff_single_of_ne hne,
        HahnSeries.coeff_single_of_ne hne.symm]
      push_cast
      rw [show (1 / 2 : ℂ) * x = x / 2 by ring, show (-1 / 2 : ℂ) * x = -(x / 2) by ring]
      ring
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      rw [sphereSeries, HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne he.1,
        HahnSeries.coeff_single_of_ne he.2, add_zero, Rat.cast_zero, zero_mul]
  refine ⟨convergesInUnitDisc_of_finite (((Set.finite_singleton _).union
    (Set.finite_singleton _)).subset ((HahnSeries.support_add_subset _ _).trans
      (Set.union_subset_union HahnSeries.support_single_subset
        HahnSeries.support_single_subset))), ?_⟩
  simp only [hval]
  refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ ?_)
  rw [Complex.ofReal_zero, sub_zero,
    show 2 * (Real.pi : ℂ) * Complex.I / k / 2 = Real.pi * Complex.I / k by ring]

/-- **The 3-sphere** has the q-series `2 q^{1/2} - 2 q^{-1/2}`, which recovers `τ_k(S³) = 1` for all
`k ≥ 2`. -/
theorem isHomologicalBlocks_sphere :
    IsHomologicalBlocks (Manifold.sphereOrientation 3) fun _ => sphereSeries := by
  obtain ⟨_⟩ := SmoothEulerStructure.nonempty_unique_sphereThree
  let _ : Unique (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
    ⟨⟨0⟩, Manifold3.ChargeChernClassSanity.eq_zero_sphere⟩
  refine ⟨⟨0, fun _ => ⟨1 / 2, isTwoPowerIntegral_of_forall fun e he => ?_⟩⟩, fun _ _ => 0,
    fun _ => 0, fun x y => (Manifold.LinkingFormSanity.isLinkingValue_sphere_iff x y _).2 (by simp),
    fun σ => (Manifold3.ChargeChernClassSanity.isEulerChernClass_sphere_iff σ 0).2 rfl,
    (Set.Ici_infinite 2).mono fun k (hk : 2 ≤ k) => ⟨Units.mk0
      (-Complex.exp (Real.pi * Complex.I / (2 * k))) (neg_ne_zero.2 (Complex.exp_ne_zero _)),
    fun _ => _, rfl, fun _ => hasRadialLimit_sphereSeries k, ?_⟩⟩
  · by_cases h1 : e = 1 / 2
    · subst h1
      refine ⟨⟨0, by simp⟩, 2, ?_⟩
      rw [sphereSeries, HahnSeries.coeff_add, HahnSeries.coeff_single_same,
        HahnSeries.coeff_single_of_ne (by norm_num)]
      norm_num
    · by_cases h2 : e = -1 / 2
      · subst h2
        refine ⟨⟨-1, by norm_num⟩, -2, ?_⟩
        rw [sphereSeries, HahnSeries.coeff_add, HahnSeries.coeff_single_same,
          HahnSeries.coeff_single_of_ne (by norm_num)]
        norm_num
      · refine absurd ?_ he
        rw [sphereSeries, HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne h1,
          HahnSeries.coeff_single_of_ne h2, add_zero]
  · have hne : Complex.exp (Real.pi * Complex.I / k) -
        Complex.exp (-(Real.pi * Complex.I / k)) ≠ 0 := fun h => by
      refine (Complex.isPrimitiveRoot_exp k (by omega)).ne_one (by omega) ?_
      rw [show 2 * (Real.pi : ℂ) * Complex.I / k =
        Real.pi * Complex.I / k + Real.pi * Complex.I / k by ring, Complex.exp_add]
      nth_rw 1 [sub_eq_zero.1 h]
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [radialSum, finsum_unique, finsum_unique, Nat.card_unique]
    simp only [mul_zero, add_zero, Rat.cast_zero, Complex.exp_zero, one_mul, Nat.cast_one,
      Real.sqrt_one, Complex.ofReal_one, mul_one]
    rw [div_self (mul_ne_zero two_ne_zero hne)]
    exact WRT.isValue_sphere_one k _ (by omega)

/-- **What fails.**  A series with the coefficient `1 / 3` is no q-series, of any manifold. -/
theorem not_isHomologicalBlocks_third (o : Manifold.Orientation (𝓡 3)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsHomologicalBlocks o fun _ => HahnSeries.single 0 (1 / 3) := fun h => by
  obtain ⟨_⟩ := SmoothEulerStructure.nonempty_unique_sphereThree
  obtain ⟨c, hc⟩ := h.integral
  obtain ⟨Δ, g, h1, h2⟩ := hc (Quot.mk _ default)
  obtain ⟨a, ha⟩ := h2 0 (by rw [HahnSeries.coeff_single_same]; norm_num)
  have h3 := h1 a
  rw [← ha, HahnSeries.coeff_single_same, eq_div_iff (by positivity)] at h3
  have h4 : (2 : ℤ) ^ c = 3 * g.coeff a := by
    have : (2 : ℚ) ^ c = 3 * (g.coeff a : ℚ) := by linarith
    exact_mod_cast this
  have h5 : (3 : ℤ) ∣ 2 := Int.prime_three.dvd_of_dvd_pow ⟨_, h4⟩
  norm_num at h5

end FurtherTheorems.KnotSurgeryConjecture.Tests
