/-
The BV pushforward of a series as an integral over the Lagrangian subspace.
-/
import Canon.Lemmas.FieldTheory.BVBFV.MixedIntegral.FibreIntegral
import Canon.Lemmas.FieldTheory.BVBFV.SeriesSeamPairing.Unique
import Canon.Lemmas.Supplements.BVBFV.SeriesPushforward.EvenPart
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.OtherFrame

/-!
# The pushforward of a series is an integral

The BV pushforward of a series with a quadratic exponent is, for every positive number `ħ` and every
order in the vertex variable, the integral of the series times the root of the Berezinian over the
Lagrangian subspace: an oscillatory integral over its lines of even degree of a Berezin integral
over those of odd degree.  The integral determines the pushforward up to its sign.

## Main definitions

* `FieldTheoryResults.BVBFV.valueAt`: a coefficient of a series for a number `ħ`.
* `FieldTheoryResults.BVBFV.IsLineIntegral`: the integral of a functional over lines.

## Main results

* `FieldTheoryResults.BVBFV.IsSeriesPushforward.exists_isLineIntegral`: the pushforward is the integral.
* `FieldTheoryResults.BVBFV.isSeriesPushforward_iff_isLineIntegral`: the converse.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Matrix Nat
open BVBFV QuantisationTheory.BVBFV Supplements.MixedIntegral Supplements.FibreIntegral
open MeasureTheory Filter Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

/-- The coefficient of order `K` in the vertex variable of a series, for a number `ħ`. -/
def valueAt (ħ : ℝˣ) (K : ℕ) : StateRing →ₗ[ℂ] ℂ where
  toFun s := LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.map Complex.ofRealHom.toMonoidHom ħ)
    (PowerSeries.coeff K s)
  map_add' s t := by rw [map_add, map_add]
  map_smul' c s := by
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul, map_mul]
    exact congrArg (· * _) (LaurentPolynomial.eval₂_C _ _ c)

variable {ħ : ℝˣ} {K : ℕ} {V : GradedSpace.{0}}

theorem valueAt_apply (s : StateRing) : valueAt ħ K s = LaurentPolynomial.eval₂ (RingHom.id ℂ)
    (Units.map Complex.ofRealHom.toMonoidHom ħ) (PowerSeries.coeff K s) := rfl

/-- A monomial in `ħ` as a factor. -/
theorem eval₂_hbarMonomial_mul (c : ℂ) (e : ℤ) (x : LaurentPolynomial ℂ) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.map Complex.ofRealHom.toMonoidHom ħ)
      (hbarMonomial c e * x) = c * ((ħ : ℝ) : ℂ) ^ e *
        LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.map Complex.ofRealHom.toMonoidHom ħ) x := by
  rw [map_mul, hbarMonomial, LaurentPolynomial.eval₂_C_mul_T, Units.val_zpow_eq_zpow_val]
  rfl

/-- The values at positive numbers determine a series. -/
theorem eq_of_forall_valueAt {s t : StateRing}
    (h : ∀ ħ : ℝˣ, 0 < (ħ : ℝ) → ∀ K, valueAt ħ K s = valueAt ħ K t) : s = t := by
  refine PowerSeries.ext fun K => sub_eq_zero.1 ?_
  obtain ⟨n, P, hP⟩ := (PowerSeries.coeff K s - PowerSeries.coeff K t).exists_T_pow
  have h0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P (Set.Infinite.mono ?_
      ((Set.Ioi_infinite (0 : ℝ)).image Complex.ofReal_injective.injOn))
    rintro _ ⟨x, hx, rfl⟩
    lift x to ℝˣ using (ne_of_gt hx).isUnit
    have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ)
      (Units.map Complex.ofRealHom.toMonoidHom x)) hP
    rw [LaurentPolynomial.eval₂_toLaurent, map_mul, map_sub] at h1
    exact h1.trans (mul_eq_zero_of_left (sub_eq_zero.2 (h x hx K)) _)
  rw [h0, map_zero] at hP
  exact ((LaurentPolynomial.isUnit_T n).mul_left_eq_zero).1 hP.symm

/-- Factors that are free of the vertex variable. -/
theorem valueAt_mul {a : StateRing} (ha : a ∈ (PowerSeries.C (R := LaurentPolynomial ℂ)).range)
    (s : StateRing) : valueAt ħ K (a * s) = valueAt ħ 0 a * valueAt ħ K s := by
  obtain ⟨a, rfl⟩ := ha
  rw [valueAt_apply, valueAt_apply, valueAt_apply, PowerSeries.coeff_C_mul, map_mul,
    PowerSeries.coeff_zero_C]

/-- A monomial in `ħ`. -/
theorem valueAt_constantCoefficient (c : ℂ) (e : ℤ) :
    valueAt ħ 0 (constantCoefficient c e) = c * ((ħ : ℝ) : ℂ) ^ e := by
  rw [valueAt_apply, constantCoefficient, PowerSeries.coeff_zero_C, ← mul_one (hbarMonomial c e),
    eval₂_hbarMonomial_mul, map_one, mul_one]

/-- A product with a functional that is free of the vertex variable. -/
theorem valueAt_functional_mul {A : List V.Point → StateRing}
    (hA : ∀ k, A k ∈ (PowerSeries.C (R := LaurentPolynomial ℂ)).range)
    (g : List V.Point → StateRing) (l : List V.Point) :
    valueAt ħ K (mul A g l) = mul (valueAt ħ 0 ∘ A) (valueAt ħ K ∘ g) l := by
  induction l generalizing A g with
  | nil => simp [mul, splits, valueAt_mul (hA [])]
  | cons x l ih =>
    have h : ∀ k, twist (V.degree x.1) A k ∈ (PowerSeries.C (R := LaurentPolynomial ℂ)).range :=
      fun k => Subring.mul_mem _ (by rw [koszulSign]; exact intCast_mem _ _) (hA k)
    rw [mul_cons, mul_cons, map_add, ih (A := insertion x A) fun k => hA (x :: k), ih h]
    exact congrArg (_ + ·) (congrArg (fun F => mul F _ l) (funext fun k =>
      map_koszulSign_mul (valueAt ħ 0) _ _ _))

/-- An exponential that is free of the vertex variable. -/
theorem valueAt_exp {A : List V.Point → StateRing}
    (hA : ∀ k, A k ∈ (PowerSeries.C (R := LaurentPolynomial ℂ)).range) (l : List V.Point) :
    valueAt ħ 0 (exp A l) = exp (valueAt ħ 0 ∘ A) l := by
  have hB : ∀ k : List V.Point, (if k.length = 0 then 0 else A k) ∈
      (PowerSeries.C (R := LaurentPolynomial ℂ)).range := fun k => by
    split
    exacts [Subring.zero_mem _, hA k]
  have h (m : ℕ) (l : List V.Point) :
      valueAt ħ 0 (pow (fun k => if k.length = 0 then 0 else A k) m l) =
        pow (fun k => if k.length = 0 then 0 else valueAt ħ 0 (A k)) m l := by
    induction m generalizing l with
    | zero =>
      show valueAt ħ 0 (if l.length = 0 then 1 else 0) = if l.length = 0 then 1 else 0
      split
      · rw [valueAt_apply, PowerSeries.coeff_zero_one, map_one]
      · exact map_zero _
    | succ m ih =>
      refine (valueAt_functional_mul hB _ l).trans ?_
      refine congrArg₂ (fun F G => mul F G l) (funext fun k => ?_) (funext ih)
      rw [Function.comp_apply]
      split
      exacts [map_zero _, rfl]
  rw [exp, exp, map_sum]
  exact Finset.sum_congr rfl fun m _ =>
    (Supplements.FibreIntegral.map_real_smul _ _ _).trans (congrArg _ (h m l))

section Lines

variable {m : ℕ} {de : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}

/-- The quadratic weight is free of the vertex variable. -/
theorem seriesQuadratic_mem_range (l : List (V.prod (lineSpace de)).Point) :
    seriesQuadratic de q V l ∈ (PowerSeries.C (R := LaurentPolynomial ℂ)).range := by
  unfold seriesQuadratic
  split
  exacts [⟨_, rfl⟩, Subring.zero_mem _]

/-- The quadratic weight for a number `ħ`. -/
theorem valueAt_seriesQuadratic (l : List (V.prod (lineSpace de)).Point) :
    valueAt ħ 0 (seriesQuadratic de q V l) = lineQuadratic de q (Complex.I / (ħ : ℝ)) V l := by
  match l with
  | [] | [⟨Sum.inl _, _⟩] | [⟨Sum.inr _, _⟩] => exact map_zero _
  | [⟨Sum.inl _, _⟩, _] | [⟨Sum.inr _, _⟩, ⟨Sum.inl _, _⟩] => exact map_zero _
  | x :: y :: z :: k =>
    rw [seriesQuadratic_eq_zero de _ _ (x :: y :: z :: k) (by simp), map_zero,
      lineQuadratic_of_length_ne _ _ (by simp)]
  | [⟨Sum.inr r, x⟩, ⟨Sum.inr s, y⟩] =>
    refine (valueAt_constantCoefficient _ _).trans ?_
    rw [lineQuadratic, zpow_neg_one, div_eq_mul_inv]
    exact mul_right_comm _ _ _

/-- **The weighted functional for a number `ħ`.** -/
theorem valueAt_exp_mul (g : List (V.prod (lineSpace de)).Point → StateRing)
    (l : List (V.prod (lineSpace de)).Point) :
    valueAt ħ K (mul (exp (seriesQuadratic de q V)) g l) =
      mul (exp (lineQuadratic de q (Complex.I / (ħ : ℝ)) V)) (valueAt ħ K ∘ g) l := by
  rw [valueAt_functional_mul (exp_mem_range seriesQuadratic_mem_range)]
  refine congrArg (fun F => mul F _ l) (funext fun k => ?_)
  rw [Function.comp_apply, valueAt_exp seriesQuadratic_mem_range]
  exact congrArg (fun F => exp F k) (funext valueAt_seriesQuadratic)

/-- Contractions for a number `ħ`. -/
theorem comp_iterate_seriesContraction (g : List (V.prod (lineSpace de)).Point → StateRing)
    (j : ℕ) : valueAt ħ K ∘ (seriesContraction de q V)^[j] g =
      (contraction de q V)^[j] (valueAt ħ K ∘ g) := by
  rw [← wickContraction_eq]
  exact comp_iterate_wickContraction _ q g j

/-- **The average for a number `ħ`** is a finite sum if only few lines count. -/
theorem valueAt_expectation {g : List (V.prod (lineSpace de)).Point → StateRing}
    {Ψ : List V.Point → StateRing} (h : IsSeriesExpectation de q V g Ψ) {l : List V.Point} {N : ℕ}
    (hN : ∀ j, N ≤ j → PowerSeries.coeff K
      ((seriesContraction de q V)^[j] g (l.map (parameterPoint de V))) = 0) :
    valueAt ħ K (Ψ l) = ∑ j ∈ Finset.range N, (Complex.I * (ħ : ℝ) / 2) ^ j / j ! *
      (contraction de q V)^[j] (valueAt ħ K ∘ g) (l.map (parameterPoint de V)) := by
  rw [valueAt_apply, (h l K).2, finsum_eq_sum_of_support_subset (s := Finset.range N), map_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← comp_iterate_seriesContraction, eval₂_hbarMonomial_mul]
    refine congrArg (· * _) ?_
    simp [div_pow, mul_pow]
    ring
  · intro j hj
    by_contra hj'
    exact hj (mul_eq_zero_of_right _ (hN j (by simpa using hj')))

variable (de) in
/-- The number `z` is the **integral** of the functional `F` over the lines, for the parameters `l`:
the oscillatory integral over the lines of even degree of the Berezin integral over those of odd
degree. -/
def IsLineIntegral (F : List (V.prod (lineSpace de)).Point → ℂ) (l : List V.Point) (z : ℂ) : Prop :=
  ∃ H : ({r // Even (de r)} → ℝ) → ℂ, (∀ x, HasSum (berezinTerm F l x) (H x)) ∧
    Tendsto (fun δ : ℝ => ∫ x : {r // Even (de r)} → ℝ, Complex.exp (-(δ * (x ⬝ᵥ x : ℝ))) * H x)
      (𝓝[>] 0) (𝓝 z)

/-- There is at most one integral. -/
theorem IsLineIntegral.unique {F : List (V.prod (lineSpace de)).Point → ℂ} {l : List V.Point}
    {z z' : ℂ} (h : IsLineIntegral de F l z) (h' : IsLineIntegral de F l z') : z = z' := by
  obtain ⟨H, hH, hz⟩ := h
  obtain ⟨H', hH', hz'⟩ := h'
  obtain rfl : H = H' := funext fun x => (hH x).unique (hH' x)
  exact tendsto_nhds_unique hz hz'

/-- A constant factor. -/
theorem IsLineIntegral.const_mul {F : List (V.prod (lineSpace de)).Point → ℂ} {l : List V.Point}
    {z : ℂ} (h : IsLineIntegral de F l z) (c : ℂ) :
    IsLineIntegral de (fun k => c * F k) l (c * z) := by
  obtain ⟨H, hH, hz⟩ := h
  refine ⟨fun x => c * H x, fun x => ?_, ?_⟩
  · refine ((hH x).mul_left c).congr_fun fun j => ?_
    rw [berezinTerm, berezinTerm, mul_smul_comm, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => (mul_smul_comm _ _ _).symm)
  · simp only [mul_left_comm _ c, integral_const_mul]
    exact hz.const_mul c

end Lines

section Pushforward

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ']
  {deg : ρ → ℕ} {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
  {L : Submodule ℝ (Bool × ι × ρ → ℝ)} {m : ℕ} {de : Fin m → ℤ} {e f : Fin m → Bool × ι × ρ → ℝ}
  {σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ} {q : Matrix (Fin m) (Fin m) ℝ}
  {A F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
  {Φ Ψ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing} {p : ℕ}

omit [Fintype ρ'] in
/-- **Averages along a frame are integrals**, up to a sign and the Gaussian integral. -/
theorem IsFrameAverage.exists_isLineIntegral (h : IsFrameAverage M L F Ψ de e f q)
    (hF : F ∈ formalFunctions _ StateRing) (hA : HasExponent IsResidual A F)
    (h0 : PowerSeries.coeff 0 (F []) ≠ 0) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ ħ : ℝˣ, 0 < (ħ : ℝ) → ∀ K l, IsLineIntegral de
      (fun k => valueAt ħ K (comap (fibreMap n aPart deg deg' de e M) F k)) l
      (ε * gaussianIntegral de q ħ * valueAt ħ K (Ψ l)) := by
  have hdeg (r s : Fin m) (hrs : q r s ≠ 0) : Even (de r + de s) := by
    rw [by_contra fun h' => hrs ((h.symm r s).2 h')]
    exact Even.zero
  have hq := (mul_exp_frameFactor (deg' := deg') (F := F) (M := M) (e := e)
    fun r s => (h.symm r s).2).symm
  have hg := frameFactor_mem (deg' := deg') (M := M) (e := e) hF fun r s => (h.symm r s).1
  obtain ⟨ε, hε, hint⟩ := exists_sign_berezinTerm hdeg h.det_ne_zero fun r s => (h.symm r s).1
  refine ⟨ε, hε, fun ħ hħ K l => ?_⟩
  obtain ⟨B, hB⟩ := hA.restrict.hasShortLists_lines (fun _ => isMarked_of_isLine)
    (by rwa [comap_nil]) h.symm h.coeff_zero hq K (l.map (parameterPoint de _))
  have hpoly (k : List (noParameters.prod (lineSpace de)).Point) (hk : B < k.length) :
      atParameters de _ l (valueAt ħ K ∘ frameFactor deg' de F M e q) k = 0 := by
    refine eq_zero_of_perm (comp_mem (valueAt ħ K) hg) List.perm_append_comm [] ?_
    rw [List.nil_append, Function.comp_apply, valueAt_apply, hB _ (fun x hx => ?_) (by simpa),
      map_zero]
    obtain ⟨⟨i | r, t⟩, -, rfl⟩ := List.mem_map.1 hx
    exacts [i.elim, rfl]
  obtain ⟨H, hH, hlim⟩ := hint _ _ (comp_mem (valueAt ħ K) hg) l B hpoly ħ hħ
  rw [← valueAt_expectation h.average fun j hj =>
    coeff_iterate_seriesContraction_eq_zero _ _ _ _ _ _ fun rs hrs => hB _ (fun x hx => ?_) ?_]
    at hlim
  · rw [hq, funext fun k => valueAt_exp_mul (ħ := ħ) (K := K) _ k]
    exact ⟨H, hH, hlim⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    rfl
  · rw [List.length_map, hrs]
    omega

/-- **A pushforward is an average along every frame**, times the Gaussian integral. -/
theorem IsSeriesPushforward.exists_isFrameAverage
    (h : IsSeriesPushforward n aPart deg deg' M L F Φ p) (hL : IsLagrangianFrame n deg M L de e f)
    (hσ : ∀ x, Even (coordinateDegree deg (σ x)) ↔ Even (frameDegree deg' de x)) :
    ∃ Ψ q z d, IsFrameAverage M L F Ψ de e f q ∧ Φ = PowerSeries.C (hbarMonomial z d) • Ψ ∧
      ∀ ħ : ℝ, 0 < ħ → gaussianIntegral de q ħ * Real.sqrt (frameBerezinian deg' de σ M e f) =
        z * (ħ : ℂ) ^ d * (Real.sqrt ħ : ℂ) ^ p := by
  have hp := Supplements.SeriesPushforward.even_finrank_iff h
  rw [← hL.1, Supplements.SeriesPushforward.finrank_evenPart_span (fun r y => (hL.2.1 r y).1)
    fun r s => (hL.2.2.2.1 r s).2] at hp
  obtain ⟨hF, hM, m', de', e', f', σ', q', g, z, d, Ψ, hL', hσ', hq', hg, hg2, hgeq, hc, hΨ, rfl⟩ :=
    h
  rw [exponential_quadraticExponent, comap_frameMap M _ _ hF] at hgeq
  have hfac : frameFactor deg' de' F M e' q' = g := by
    rw [frameFactor, hgeq, mul_exp_neg_mul_exp fun r s => (hq' r s).2]
  obtain ⟨q, hq, hκ⟩ := IsFrameAverage.exists_of_frame hF
    ⟨hL', hq', q'.det_ne_zero, hfac ▸ hg2, hfac ▸ isSeriesExpectation_iff.1 hΨ⟩ hL
  refine ⟨Ψ, q, z, d, hq, rfl, ?_⟩
  have h1 := (gaussianIntegral_mul_eq_iff hq' q'.det_ne_zero
    (frameBerezinian_pos hM.1 hL'.2.1 hL'.2.2.2.2 hσ')).1 hc
  refine (gaussianIntegral_mul_eq_iff hq.symm hq.det_ne_zero
    (frameBerezinian_pos hM.1 hL.2.1 hL.2.2.2.2 hσ)).2 ⟨hp, h1.2.trans (hκ σ' σ hσ' hσ).symm⟩

/-- **The pushforward of a series is its integral over the Lagrangian subspace**, in the coordinates
of any frame and up to a sign. -/
theorem IsSeriesPushforward.exists_isLineIntegral
    (h : IsSeriesPushforward n aPart deg deg' M L F Φ p) (hA : HasExponent IsResidual A F)
    (h0 : PowerSeries.coeff 0 (F []) ≠ 0) (hL : IsLagrangianFrame n deg M L de e f)
    (hσ : ∀ x, Even (coordinateDegree deg (σ x)) ↔ Even (frameDegree deg' de x)) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ ħ : ℝˣ, 0 < (ħ : ℝ) → ∀ K l, IsLineIntegral de
      (fun k => (Real.sqrt (frameBerezinian deg' de σ M e f) : ℂ) *
        valueAt ħ K ((frameMap n aPart deg deg' M de e).comap F k)) l
      (ε * (Real.sqrt ħ : ℂ) ^ p * valueAt ħ K (Φ l)) := by
  obtain ⟨Ψ, q, z, d, hq, rfl, hc⟩ := h.exists_isFrameAverage hL hσ
  obtain ⟨ε, hε, hint⟩ := hq.exists_isLineIntegral h.1 hA h0
  refine ⟨ε, hε, fun ħ hħ K l => ?_⟩
  have h1 := (hint ħ hħ K l).const_mul (Real.sqrt (frameBerezinian deg' de σ M e f))
  have h2 : valueAt ħ K ((PowerSeries.C (hbarMonomial z d) • Ψ) l) =
      z * ((ħ : ℝ) : ℂ) ^ d * valueAt ħ K (Ψ l) :=
    (valueAt_mul ⟨_, rfl⟩ _).trans (congrArg (· * _) (valueAt_constantCoefficient z d))
  rw [comap_frameMap M _ _ h.1, h2, show ε * (Real.sqrt ħ : ℂ) ^ p *
    (z * ((ħ : ℝ) : ℂ) ^ d * valueAt ħ K (Ψ l)) = Real.sqrt (frameBerezinian deg' de σ M e f) *
      (ε * gaussianIntegral de q ħ * valueAt ħ K (Ψ l)) by
    linear_combination (-ε * valueAt ħ K (Ψ l)) * hc ħ hħ]
  exact h1

/-- An even power of the root of `ħ` may be moved into the series. -/
theorem IsSeriesPushforward.hbarMonomial_smul {k : ℤ} {p' : ℕ} (hp : (p : ℤ) = 2 * k + p')
    (h : IsSeriesPushforward n aPart deg deg' M L F Φ p) :
    IsSeriesPushforward n aPart deg deg' M L F (PowerSeries.C (hbarMonomial 1 k) • Φ) p' := by
  obtain ⟨hF, hM, m, de, e, f, σ, q, g, z, d, Ψ, hL, hσ, hq, hg, hg2, hgeq, hc, hΨ, rfl⟩ := h
  refine ⟨hF, hM, m, de, e, f, σ, q, g, z, k + d, Ψ, hL, hσ, hq, hg, hg2, hgeq, fun ħ hħ => ?_, hΨ,
    ?_⟩
  · have h0 : (Real.sqrt ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hħ).ne'
    have h1 : (ħ : ℂ) = (Real.sqrt ħ : ℂ) ^ (2 : ℤ) := by
      exact_mod_cast (Real.sq_sqrt hħ.le).symm
    rw [hc ħ hħ, mul_assoc, mul_assoc, ← zpow_natCast, ← zpow_natCast, hp, zpow_add₀ h0,
      zpow_mul, ← h1, zpow_add₀ (Complex.ofReal_ne_zero.2 hħ.ne')]
    ring
  · rw [smul_smul, ← map_mul, hbarMonomial_mul, one_mul]

/-- **The integral over the Lagrangian subspace determines the pushforward** up to its sign, if
there is a pushforward at all. -/
theorem isSeriesPushforward_iff_isLineIntegral
    {Φ' : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing} {p' : ℕ}
    (h' : IsSeriesPushforward n aPart deg deg' M L F Φ' p') (hp : Even p ↔ Even p')
    (hA : HasExponent IsResidual A F) (h0 : PowerSeries.coeff 0 (F []) ≠ 0)
    (hL : IsLagrangianFrame n deg M L de e f)
    (hσ : ∀ x, Even (coordinateDegree deg (σ x)) ↔ Even (frameDegree deg' de x)) :
    IsSeriesPushforward n aPart deg deg' M L F Φ p ∨
        IsSeriesPushforward n aPart deg deg' M L F (-Φ) p ↔
      ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ ħ : ℝˣ, 0 < (ħ : ℝ) → ∀ K l, IsLineIntegral de
        (fun k => (Real.sqrt (frameBerezinian deg' de σ M e f) : ℂ) *
          valueAt ħ K ((frameMap n aPart deg deg' M de e).comap F k)) l
        (ε * (Real.sqrt ħ : ℂ) ^ p * valueAt ħ K (Φ l)) := by
  constructor
  · rintro (h | h)
    · exact h.exists_isLineIntegral hA h0 hL hσ
    · obtain ⟨ε, hε, h⟩ := h.exists_isLineIntegral hA h0 hL hσ
      refine ⟨-ε, by simpa [neg_eq_iff_eq_neg, or_comm] using hε, fun ħ hħ K l => ?_⟩
      simpa using h ħ hħ K l
  · rintro ⟨ε, hε, h⟩
    obtain ⟨k, hk⟩ := (Int.even_sub (m := p') (n := p)).2 (by simpa using hp.symm)
    replace h' := h'.hbarMonomial_smul (k := k) (p' := p) (by omega)
    obtain ⟨ε', hε', h''⟩ := h'.exists_isLineIntegral hA h0 hL hσ
    have h1 (c : ℂ) (hc : ε' = ε * c) (l : List (compositeSpace n N ι ρ' aPart deg').Point) :
        Φ l = c • (PowerSeries.C (hbarMonomial 1 k) • Φ') l := by
      refine eq_of_forall_valueAt fun ħ hħ K => ?_
      have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
      refine mul_left_cancel₀ (mul_ne_zero hε0 (pow_ne_zero p
        (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hħ).ne'))) ?_
      rw [(h ħ hħ K l).unique (h'' ħ hħ K l), map_smul, hc, smul_eq_mul]
      ring
    obtain hc | hc : ε' = ε * 1 ∨ ε' = ε * -1 := by
      rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp
    · exact Or.inl (by rwa [funext (h1 1 hc), funext fun l => one_smul ℂ _])
    · refine Or.inr ?_
      convert h'
      exact funext fun l => by rw [Pi.neg_apply, h1 _ hc, neg_one_smul, neg_neg]

end Pushforward

end FieldTheoryResults.BVBFV
