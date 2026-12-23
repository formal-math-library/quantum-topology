/-
The fibre integral of a quadratic theory is the asymptotic expansion of an integral.
-/
import Canon.FieldTheory.BVBFV.BVPushforward.Witnesses.GaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.FormalIntegral.Asymptotics
import Canon.Lemmas.Supplements.BVBFV.ProductIntegral

/-!
# The fibre integral as an asymptotic expansion

With values in the Laurent series in the root of `ħ` the constant term of the fibre integral is the
asymptotic expansion of the integral over the lines of a frame.  Of the integrand only the values
without parameters count for it.

## Main results

* `isBigO_integral`: the expansion for a quadratic action and a function with the Taylor series
  of a Schwartz function.
-/

open Module MeasureTheory Filter Topology Asymptotics
open BVBFV Supplements.FibreIntegral
open scoped Matrix SchwartzMap

noncomputable section

namespace Supplements.BVPushforwardSanity

section CompMap

variable {W W' : GradedSpace.{0}} {K : Type*} [CommRing K] {φ : W'.Point → W.Point}

/-- **Restriction respects powers.** -/
theorem pow_comp_map (hφ : ∀ x, W.degree (φ x).1 = W'.degree x.1) (f : List W.Point → K) (k : ℕ)
    (l : List W'.Point) : BVBFV.pow f k (l.map φ) = BVBFV.pow (fun l => f (l.map φ)) k l := by
  induction k generalizing l with
  | zero => cases l <;> rfl
  | succ k ih => exact (mul_comp_map φ hφ _ _ l).trans (by simp only [ih]; rfl)

/-- **Restriction respects exponentials.** -/
theorem exponential_comp_map [Algebra ℝ K] (hφ : ∀ x, W.degree (φ x).1 = W'.degree x.1)
    {f : List W.Point → K} (hf : f [] = 0) (l : List W'.Point) :
    exponential f hf (l.map φ) = exponential (fun l => f (l.map φ)) hf l := by
  simp only [exponential, List.length_map, pow_comp_map hφ]

end CompMap

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
  {m : ℕ} {e : Fin m → Σ g, V g} {Q : ∀ g h, V g → V h → ℝ}

/-- A point on the lines beside parameters. -/
abbrev inLines {deg : Fin m → ℤ} (W : GradedSpace.{0}) (x : (lineSpace deg).Point) :
    (W.prod (lineSpace deg)).Point :=
  ⟨Sum.inr x.1, x.2⟩

/-- The contractions of a function without parameters. -/
theorem iterate_wickContraction_inLines {deg : Fin m → ℤ} {W : GradedSpace.{0}} {S R : Type*}
    [CommRing S] [CommRing R] [Algebra S R] (q : Matrix (Fin m) (Fin m) S)
    {g g' : List (W.prod (lineSpace deg)).Point → R}
    (h : ∀ l : List (lineSpace deg).Point, g (l.map (inLines W)) = g' (l.map (inLines W))) (k : ℕ)
    (l : List (lineSpace deg).Point) :
    (wickContraction deg q W)^[k] g (l.map (inLines W)) =
      (wickContraction deg q W)^[k] g' (l.map (inLines W)) := by
  induction k generalizing l with
  | zero => exact h l
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ =>
      congrArg _ (ih (⟨r, (1 : ℝ)⟩ :: ⟨t, (1 : ℝ)⟩ :: l))

/-- **The constant term in one frame is the sum of the series of the cofactor**, of which only the
values without parameters count. -/
theorem IsFrameValue.hasSum_nil {K : Type*} [Field K] [Algebra ℂ K] [TopologicalSpace K] {s : K}
    (hQ : IsEvenForm Q)
    {F : List (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1)).Point → K}
    {F₀ : List ((GradedSpace.ofDegrees V₀).prod B).Point → K} (h : IsFrameValue Q s e F F₀)
    {q : GL (Fin m) ℝ} (hq : ∀ r t, q r t = Q (e r).1 (e t).1 (e r).2 (e t).2)
    {g : List (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1)).Point → K}
    (hF : ∀ l : List (lineSpace fun r => (e r).1).Point, F (l.map (inLines _)) =
      mul (exponential (fun l => lineQuadratic (fun r => (e r).1) q Complex.I _ l • (s ^ 2)⁻¹)
        (zero_smul ℂ _)) g (l.map (inLines _))) :
    HasSum (phaseTerm _ q s g []) (F₀ []) := by
  obtain ⟨q', hq', g', -, rfl, hsum⟩ := h
  obtain rfl : q = q' := Units.ext (Matrix.ext fun r t => (hq r t).trans (hq' r t).symm)
  obtain ⟨Q', hQ', hQ⟩ := hQ
  have hpar (r t : Fin m) (h : q r t ≠ 0) : Even ((e r).1 + (e t).1) :=
    (hQ _ _ _ _).2 (by rwa [← hQ', ← hq])
  have h1 : (fun l : List (lineSpace fun r => (e r).1).Point => g' (l.map (inLines _))) =
      fun l => g (l.map (inLines ((GradedSpace.ofDegrees V₀).prod B))) := by
    refine eq_of_exp_mul_eq (h := fun l => lineQuadratic (fun r => (e r).1) q Complex.I _
      (l.map (inLines ((GradedSpace.ofDegrees V₀).prod B))) • (s ^ 2)⁻¹) (fun c => ?_)
        (funext fun l => ?_)
    · rw [← twist_comp_map (inLines ((GradedSpace.ofDegrees V₀).prod B)) (fun _ => rfl) c
        (fun l => lineQuadratic (fun r => (e r).1) q Complex.I _ l • (s ^ 2)⁻¹),
        twist_lineQuadratic_smul hpar]
    · have h2 : (fun l : List (lineSpace fun r => (e r).1).Point => exponential (fun l =>
          lineQuadratic (fun r => (e r).1) q Complex.I _ l • (s ^ 2)⁻¹) (zero_smul ℂ _)
            (l.map (inLines ((GradedSpace.ofDegrees V₀).prod B)))) = exp fun l =>
          lineQuadratic (fun r => (e r).1) q Complex.I _
            (l.map (inLines ((GradedSpace.ofDegrees V₀).prod B))) • (s ^ 2)⁻¹ :=
        (funext fun l => exponential_comp_map (φ := inLines _) (fun _ => rfl) _ l).trans
          (exponential_eq_exp _)
      rw [← h2]
      exact (mul_comp_map (inLines _) (fun _ => rfl) _ _ l).symm.trans
        ((hF l).trans (mul_comp_map (inLines _) (fun _ => rfl) _ _ l))
  refine (hsum []).congr_fun fun k => ?_
  rw [phaseTerm, phaseTerm, expectationValue, expectationValue, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  exact congrArg (fun x => _ • (_ * _ • x))
    (iterate_wickContraction_inLines _ (congrFun h1) k []).symm

/-- **The stationary phase series is an asymptotic expansion**: over lines of even degree, that of
the integral of `exp (i xᵀqx / 2ħ) g` in powers of the root of `ħ`. -/
theorem isBigO_integral_of_hasSum {deg : Fin m → ℤ} {W : GradedSpace.{0}} (hdeg : ∀ r, Even (deg r))
    {q : GL (Fin m) ℝ} (hq : (q : Matrix (Fin m) (Fin m) ℝ).IsSymm)
    (g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) {a : LaurentSeries ℂ}
    (h : HasSum (phaseTerm deg q (HahnSeries.single 1 1)
      (fun l => algebraMap ℂ (LaurentSeries ℂ) (taylor g l)) ([] : List W.Point)) a) (N : ℕ) :
    (fun ħ : ℝ => (∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (Complex.I / (2 * ħ) *
        (x ⬝ᵥ (q : Matrix (Fin m) (Fin m) ℝ) *ᵥ x : ℝ)) * g x) -
          ∑ n ∈ Finset.range N, a.coeff n * (√ħ : ℂ) ^ n) =O[𝓝[>] 0] fun ħ : ℝ => √ħ ^ N := by
  have hpar (r t : Fin m) (_ : q r t ≠ 0) : Even (deg r + deg t) := (hdeg r).add (hdeg t)
  have hsymm (r t : Fin m) : q r t = koszulSign ℝ (deg r) (deg t) * q t r := by
    rw [koszulSign, Int.negOnePow_even _ ((hdeg r).mul_right _), hq.apply]
    simp
  have hm : ∑ r, ((deg r).negOnePow : ℤ) = m := by
    simp [Int.negOnePow_even _ (hdeg _)]
  have hsum : HasSum (fun k : ℕ => (HahnSeries.single (2 * k + m : ℤ)
      (gaussianIntegral deg q 1 * (expectationValue deg q W (taylor g) []).coeff k) :
        LaurentSeries ℂ)) a :=
    h.congr_fun fun k => hm ▸ (phaseTerm_algebraMap q (taylor g) [] k).symm
  refine isBigO_sub_sum_of_le (N' := m + 2 * N) (by omega) ?_
  simp only [sum_coeff_of_hasSum_single hsum]
  have hG {ħ : ℝ} (hħ : 0 < ħ) :
      gaussianIntegral deg q ħ = gaussianIntegral deg q 1 * (√ħ : ℂ) ^ m := by
    rw [gaussianIntegral_eq_of_det_ne_zero hħ hpar hsymm q.det_ne_zero,
      gaussianIntegral_eq_of_det_ne_zero one_pos hpar hsymm q.det_ne_zero,
      gaussianNormalisation_eq_mul_zpow hħ
        (even_card_odd_of_det_ne_zero hpar hsymm q.det_ne_zero), hm, zpow_natCast]
  have hsq {ħ : ℝ} (hħ : 0 < ħ) : (√ħ : ℂ) ^ 2 = ħ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hħ.le]
  refine (EventuallyEq.trans_isBigO ?_ (isBigO_expectationValue (W := W) hdeg q hq g N)).trans
      (IsBigO.of_bound ‖gaussianIntegral deg q 1‖ ?_) <;>
    filter_upwards [self_mem_nhdsWithin] with ħ hħ
  · rw [hG hħ, hsq hħ, Finset.mul_sum, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  · rw [hG hħ, ← hsq hħ, ← pow_mul, mul_assoc, ← pow_add, norm_mul, norm_pow, norm_pow,
      Complex.norm_real]

/-- Derivatives along two lists of vectors of the same length. -/
theorem iteratedFDeriv_eq_of_length {n k : ℕ} (h : n = k) (g : EuclideanSpace ℝ (Fin m) → ℂ)
    {v : Fin n → EuclideanSpace ℝ (Fin m)} {w : Fin k → EuclideanSpace ℝ (Fin m)}
    (hv : ∀ i, v i = w (Fin.cast h i)) :
    iteratedFDeriv ℝ n g 0 v = iteratedFDeriv ℝ k g 0 w := by
  subst h
  exact congrArg _ (funext hv)

/-- The number of the line of a point. -/
abbrev lineIndex {deg : Fin m → ℤ} (x : (lineSpace deg).Point) : Fin m := x.1

/-- The coordinate of a point on its line. -/
abbrev lineValue {deg : Fin m → ℤ} (x : (lineSpace deg).Point) : ℝ := x.2

/-- The Taylor coefficients at points on the lines are the partial derivatives times the
coordinates. -/
theorem taylor_inLines {deg : Fin m → ℤ} {W : GradedSpace.{0}} (g : EuclideanSpace ℝ (Fin m) → ℂ)
    (l : List (lineSpace deg).Point) : taylor g (l.map (inLines W)) =
      (l.map lineValue).prod • iteratedFDeriv ℝ (l.map lineIndex).length g 0
        fun i => EuclideanSpace.single ((l.map lineIndex).get i) 1 := by
  have h : (l.map lineValue).prod = ∏ i : Fin l.length, lineValue (l.get i) := by
    rw [← List.prod_ofFn]
    congr 1
    exact (List.ofFn_getElem_eq_map l _).symm
  rw [h, iteratedFDeriv_eq_of_length (k := l.length) (n := (l.map lineIndex).length) (by simp) g
    (w := fun i => EuclideanSpace.single (lineIndex (l.get i)) (1 : ℝ)) (by simp),
    ← ContinuousMultilinearMap.map_smul_univ]
  have hs (r : Fin m) (t : ℝ) :
      EuclideanSpace.single r t = t • EuclideanSpace.single r (1 : ℝ) := by
    ext j
    simp [PiLp.single_apply]
  refine iteratedFDeriv_eq_of_length (by simp) g fun i => ?_
  rw [List.get_eq_getElem, List.getElem_map]
  exact hs _ _

/-- A formal function at multiples of vectors. -/
theorem apply_map_smul {W : GradedSpace.{0}} {K : Type*} [CommRing K] [Algebra ℝ K]
    {F : List W.Point → K} (hF : F ∈ formalFunctions W K) {α : Type*} (c : α → ℝ) (p : α → W.Point)
    (l : List α) (pre : List W.Point := []) :
    F (pre ++ l.map fun a => ⟨(p a).1, c a • (p a).2⟩) = (l.map c).prod • F (pre ++ l.map p) := by
  induction l generalizing pre with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, hF.2.1, List.map_cons, List.map_cons, List.prod_cons, mul_smul]
    have := ih (pre ++ [p a])
    simp only [List.append_assoc, List.singleton_append] at this
    rw [← this]

/-- The vector of a point on the lines. -/
abbrev frameVector (B : GradedSpace.{0}) (e : Fin m → Σ g, V g)
    (x : (lineSpace fun r => (e r).1).Point) : ((GradedSpace.ofDegrees V).prod B).Point :=
  leftPoint B (lineValue x • (e (lineIndex x)).2)

/-- A product with an exponential, on the lines. -/
theorem mul_exp_frameVector {W : GradedSpace.{0}} {K : Type*} [Field K] [Algebra ℂ K] {z : K}
    {S P : List ((GradedSpace.ofDegrees V).prod B).Point → K} (h0 : S [] = 0)
    {q : Matrix (Fin m) (Fin m) ℝ} {G : List (W.prod (lineSpace fun r => (e r).1)).Point → K}
    (hS : ∀ l : List (lineSpace fun r => (e r).1).Point, S (l.map (frameVector B e)) =
      algebraMap ℂ K (lineQuadratic (fun r => (e r).1) q Complex.I W (l.map (inLines W))) * z)
    (hP : ∀ l : List (lineSpace fun r => (e r).1).Point,
      P (l.map (frameVector B e)) = G (l.map (inLines W)))
    (l : List (lineSpace fun r => (e r).1).Point) :
    mul (exp S) P (l.map (frameVector B e)) =
      mul (exponential (fun l => lineQuadratic (fun r => (e r).1) q Complex.I W l • z)
        (zero_smul ℂ _)) G (l.map (inLines W)) := by
  rw [← exponential_eq_exp h0, mul_comp_map (frameVector B e) fun _ => rfl,
    mul_comp_map (inLines W) fun _ => rfl]
  have h (l) := exponential_comp_map (φ := frameVector B e) (fun _ => rfl) h0 l
  have h' (l) := exponential_comp_map (φ := inLines W) (fun _ => rfl) (f := fun l =>
      lineQuadratic (fun r => (e r).1) q Complex.I W l • z) (zero_smul ℂ _) l
  simp only [h, h', hS, hP]
  simp only [Algebra.smul_def]

/-- **The formal fibre integral is an asymptotic expansion.**  Let the action `A` be quadratic, with
the form `Q` on `L`, and let the function `P` be in the coordinates of a frame of even degree the
Taylor series of a Schwartz function `g`.  Then the constant term of the fibre integral of
`T exp (i A / ħ) P` is the asymptotic expansion of `T` times the integral of `exp (i Q / ħ) g` in
powers of the root of `ħ`. -/
theorem isBigO_integral {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}
    {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)}
    {A P : List ((GradedSpace.ofDegrees V).prod B).Point → LaurentSeries ℂ}
    (hA : ∀ l, l.length ≠ 2 → A l = 0) (hAQ : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h,
      A [leftPoint B x, leftPoint B y] = HahnSeries.C (Q g h x y : ℂ)) {T : GradedBasis V → ℂ}
    {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → LaurentSeries ℂ}
    (h : IsBVPushforward b Φ L Q (HahnSeries.single 1 1)
      (actionDensity T (hA [] two_ne_zero.symm) P) Ψ₀)
    {u : GradedBasis V₀} {f : Fin m → Σ g, V g} {v : GradedBasis V}
    (hf : IsFibreFrame b Φ L u e f v) (hdeg : ∀ r, Even (e r).1)
    {g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)} (hP : IsTaylorSeries e g P) (N : ℕ) :
    (fun ħ : ℝ => T v * oscillatoryIntegral (.of fun r t => Q (e r).1 (e t).1 (e r).2 (e t).2) g ħ -
        ∑ n ∈ Finset.range N, (Ψ₀ u []).coeff n * (√ħ : ℂ) ^ n)
      =O[𝓝[>] 0] fun ħ : ℝ => √ħ ^ N := by
  obtain ⟨hP, hg⟩ := hP
  unfold actionDensity at h
  unfold oscillatoryIntegral
  have h0 : A [] = 0 := hA _ (by simp)
  simp only [smul_mul_exponential_eq h0] at h
  obtain ⟨-, -, -, -, hQ, -, hmem, -, h⟩ := h
  have hv := h u m e f v hf
  obtain ⟨q, hq, -⟩ := id hv
  obtain ⟨Q', hQ', hQ''⟩ := id hQ
  have hsym : (q : Matrix (Fin m) (Fin m) ℝ).IsSymm := Matrix.IsSymm.ext fun r t => by
    rw [hq, hq, hQ', hQ', (hQ'' _ _ _ _).1, koszulSign, Int.negOnePow_even _ ((hdeg t).mul_right _)]
    simp
  have hq' : Matrix.of (fun r t => Q (e r).1 (e t).1 (e r).2 (e t).2) = q :=
    Matrix.ext fun r t => (hq r t).symm
  have h1 := IsFrameValue.hasSum_nil (g := fun l => algebraMap ℂ (LaurentSeries ℂ)
    (taylor (T v • g) l)) hQ hv hq fun l => ?_
  · refine (isBigO_integral_of_hasSum hdeg hsym (T v • g) h1 N).congr_left fun ħ => ?_
    rw [hq', ← integral_const_mul]
    refine congrArg (· - _) (integral_congr_ae (Eventually.of_forall fun x => ?_))
    simp only [_root_.smul_apply, smul_eq_mul]
    ring
  · rw [FibreIntegral.comap_fibreMap e (hmem v), comap_eq_map (apply_fibreInclusion Φ e),
      List.map_map]
    refine mul_exp_frameVector (P := algebraMap ℂ (LaurentSeries ℂ) (T v) • P) (B := B) (e := e)
      (S := (algebraMap ℂ (LaurentSeries ℂ) Complex.I * (HahnSeries.single 1 1 ^ 2)⁻¹) • A)
      (by simp [h0]) (fun l => ?_) (fun l => ?_) l
    · by_cases hl : l.length = 2
      · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl
        have h2 := hAQ _ _ _ ((L _).smul_mem (lineValue x) (hf.1 (lineIndex x))) _
          ((L _).smul_mem (lineValue y) (hf.1 (lineIndex y)))
        rw [hQ', map_smul, map_smul, LinearMap.smul_apply, ← hQ', ← hq, smul_eq_mul, smul_eq_mul,
          mul_left_comm, ← mul_assoc] at h2
        refine (congrArg (_ * ·) h2).trans ?_
        rw [show lineQuadratic (fun r => (e r).1) q Complex.I ((GradedSpace.ofDegrees V₀).prod B)
          ([x, y].map (inLines _)) = Complex.I * (lineValue x * lineValue y *
            q (lineIndex x) (lineIndex y) : ℝ) from rfl, map_mul,
          LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply]
        exact mul_right_comm _ _ _
      · rw [lineQuadratic_of_length_ne _ _ (by rwa [List.length_map]), map_zero, zero_mul,
          Pi.smul_apply, hA _ (by rwa [List.length_map])]
        exact mul_zero _
    · have h2 := @apply_map_smul _ _ _ Algebra.complexToReal _ (mem_formalFunctions_of_coeff hP) _
        lineValue (fun x => leftPoint B (e (lineIndex x)).2) l []
      have h3 := hg (l.map lineIndex)
      rw [List.map_map] at h3
      have h4 : iteratedFDeriv ℝ (l.map lineIndex).length (T v • ⇑g) 0 =
          T v • iteratedFDeriv ℝ (l.map lineIndex).length g 0 :=
        iteratedFDeriv_const_smul_apply (g.smooth _).contDiffAt
      refine (congrArg (_ * ·) (h2.trans (congrArg _ h3))).trans ?_
      change algebraMap ℂ (LaurentSeries ℂ) (T v) * (algebraMap ℂ (LaurentSeries ℂ)
        ((l.map lineValue).prod : ℝ) * HahnSeries.C _) =
          algebraMap ℂ (LaurentSeries ℂ) (taylor (T v • ⇑g) (l.map (inLines _)))
      rw [taylor_inLines, h4, LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply,
        LaurentSeries.algebraMap_apply, ← map_mul, ← map_mul, Complex.real_smul,
        _root_.smul_apply, smul_eq_mul, mul_left_comm]

end Supplements.BVPushforwardSanity
