/-
Tests for the series corrected by the anomaly.
-/
import Canon.Jacobi.KnotCorrectedSeries
import Canon.Lemmas.Jacobi.KnotSeriesLowDegree
import Canon.Lemmas.Jacobi.SupportDiagrams
import Canon.Lemmas.Jacobi.SupportReindex
import Canon.Lemmas.Jacobi.SupportSpace
import Canon.Lemmas.Jacobi.Universality.ChordResolution
import Canon.Lemmas.Vassiliev.CurveVal
import Canon.Lemmas.Vassiliev.Bridge
import Canon.Lemmas.Vassiliev.Split
import Canon.Lemmas.Vassiliev.SymbolUnique
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Knot.Standard

/-!
# Tests for `Canon.Jacobi.KnotCorrectedSeries`

* the Gauss integral is the integral over the ordered pairs of parameters of the knot; it vanishes
  on knots in a plane and jumps by two where a crossing is changed;
* it is no invariant of isotopy: on a kink the two resolutions are isotopic, and the jump is two;
* the series of the integrals begins with `1 + (I/2) θ`, where `θ ≠ 0`, and has a non-zero part of
  degree one for some knot, which the correction removes;
* the corrected series begins with `1 + 0`, and is the series itself when the Gauss integral
  vanishes.
-/


noncomputable section

namespace Jacobi.KnotCorrectedSeriesSanity

open MeasureTheory
open scoped Manifold

/-- One chord. -/
def chord : Diagram (Fin 0) (Fin 2) where
  pair := Equiv.swap (Sum.inr 0) (Sum.inr 1)
  pair_pair := Equiv.swap_apply_self _ _
  pair_ne := by
    rintro (⟨v, _⟩ | l)
    · exact v.elim0
    · fin_cases l <;> simp

/-- Value: the Gauss integral is the integral of the chord on the knot. -/
theorem gaussSelfLinking_eq
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    gaussSelfLinking K = chord.knotConfigurationIntegral (K 0) :=
  rfl

/-- Property: a knot in a plane has vanishing Gauss integral. -/
theorem gaussSelfLinking_plane
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : Differentiable ℝ (K 0)) (h : ∀ t, K 0 t 2 = 0) : gaussSelfLinking K = 0 := by
  have hd : ∀ t, deriv (K 0) t 2 = 0 := by
    intro t
    have h2 : HasDerivAt (fun s => K 0 s 2) (deriv (K 0) t 2) t :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).hasFDerivAt.comp_hasDerivAt t
        (hK t).hasDerivAt
    have h0 : (fun s => K 0 s 2) = fun _ => (0 : ℝ) := funext h
    exact h2.unique (h0 ▸ hasDerivAt_const t 0)
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun c => ?_)
  show Diagram.singleChord.knotConfigurationDensity Diagram.singleChord.edgeTails (K 0) c = 0
  have hT : Diagram.singleChord.edgeTails = {Sum.inr 0} := by
    unfold Diagram.singleChord; decide
  have hu : (Finset.univ : Finset (Equiv.Perm (HalfEdge (Fin 0) (Fin 2)))) =
      {1, Equiv.swap (Sum.inr 0) (Sum.inr 1)} := by decide
  have hne : (1 : Equiv.Perm (HalfEdge (Fin 0) (Fin 2))) ≠ Equiv.swap (Sum.inr 0) (Sum.inr 1) := by
    decide
  rw [Diagram.knotConfigurationDensity, Diagram.directionFormValue, hT, hu, Finset.sum_pair hne]
  simp [Diagram.singleChord, Diagram.knotPosition, Diagram.knotCoordinateVector, Diagram.vertexOf,
    Diagram.solidAngleForm_det, h, hd]

open Universality Filter in
open scoped Classical in
/-- Value: at a change of a crossing the Gauss integral jumps by two, the jump of the writhe: a
knot with one double point has a positive and a negative resolution, isotopic to knots whose
Gauss integrals differ by nearly `2`. -/
theorem exists_crossing_change_gap (δ : ℝ) (hδ : 0 < δ) :
    ∃ (S : Knot.MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 1)
      (T : (Fin 1 → Bool) →
        Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (K : Bool → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      S.IsPositiveResolution T ∧ (∀ b, (T fun _ => b).IsotopicB (K b)) ∧
        |gaussSelfLinking (K true) - gaussSelfLinking (K false) - 2| < δ := by
  obtain ⟨S, -⟩ := Vassiliev.exists_singularLink_branch_eq (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 2)
    (fun _ => ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩)
    (fun _ => ⟨zero_le_two, by linarith [Real.pi_gt_three]⟩)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ _ => by norm_num)
  obtain ⟨g, -, -, r₀, -, -, -, hr₀, -, hres, hlim⟩ := exists_chordResolution S
  have hall : ∀ φ : Fin (2 * 1) ≃ Fin 1 × Bool, ∀ l, Diagram.singleChord.pair (Sum.inr l) =
      Sum.inr (φ.symm ((φ l).1, !(φ l).2)) := by decide
  have hcount : namingCount (branchParam S) Diagram.singleChord = 2 := by
    refine (congrArg Finset.card (Finset.filter_congr fun φ _ => ?_)).trans
      ((card_increasing _ (branchParam_injective S)).trans rfl)
    exact and_iff_right (hall φ)
  have hgap := hlim Diagram.singleChord Diagram.isLoopFree_singleChord
  rw [hcount] at hgap
  obtain ⟨r, hr, hnear⟩ := ((Eventually.and (Ioo_mem_nhdsGT hr₀)
    (hgap.eventually (Metric.ball_mem_nhds _ hδ)))).exists
  obtain ⟨T, hT, hiso⟩ := hres r hr
  choose K hK hKg using fun b : Bool => hiso fun _ => b
  refine ⟨S, T, K, hT, hK, ?_⟩
  have halt : ∀ F : (Fin 1 → Bool) → ℝ,
      altSum F = F (fun _ => true) - F (fun _ => false) := fun F => by
    rw [altSum, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    simp [Equiv.funUnique, sub_eq_add_neg]
    rfl
  rw [Real.dist_eq, halt] at hnear
  simpa [gaussSelfLinking, hKg] using hnear

/-- Value: the round circle has vanishing Gauss integral. -/
theorem gaussSelfLinking_unknot : gaussSelfLinking Knot.unknot = 0 :=
  gaussSelfLinking_plane _ (Knot.contDiff_unknotCurve.differentiable (by simp)) fun t => by
    show Knot.unknotCurve t 2 = 0
    simp [Knot.unknotCurve]

/-- The planar figure eight, with its double point at the parameters `0` and `π`. -/
def eightCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin t, Real.sin t * Real.cos t, 0]

/-- The velocity of the figure eight. -/
theorem hasDerivAt_eightCurve (t : ℝ) :
    HasDerivAt eightCurve
      (!₂[Real.cos t, Real.cos t * Real.cos t - Real.sin t * Real.sin t, 0] :
        EuclideanSpace ℝ (Fin 3)) t := by
  refine Knot.hasDerivAt_euclidean_iff.2 fun i => ?_
  fin_cases i
  · simpa [eightCurve] using Real.hasDerivAt_sin t
  · have h : HasDerivAt (fun s => Real.sin s * Real.cos s)
        (Real.cos t * Real.cos t + Real.sin t * -Real.sin t) t :=
      (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)
    simpa [eightCurve, sub_eq_add_neg] using h
  · simpa [eightCurve] using hasDerivAt_const t (0 : ℝ)

/-- The figure eight is a curve with one transversal double point. -/
theorem isSingCurve_eightCurve :
    Vassiliev.IsSingCurve eightCurve (fun _ : Fin 1 => 0) fun _ => Real.pi := by
  refine ⟨?_, fun t h => ?_, fun s t => ⟨fun h => ?_, ?_⟩, fun j => ?_⟩
  · refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [eightCurve] <;>
      first
        | exact Real.contDiff_sin
        | exact Real.contDiff_sin.mul Real.contDiff_cos
        | exact contDiff_const
  · rw [(hasDerivAt_eightCurve t).deriv] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp at h0 h1
    nlinarith [Real.sin_sq_add_cos_sq t, h0]
  · have h0 : Real.sin s = Real.sin t := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 : Real.sin s * Real.cos s = Real.sin t * Real.cos t :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    rcases eq_or_ne (Real.sin t) 0 with hs | hs
    · have hsam : ∀ u, Real.sin u = 0 → Vassiliev.SamePt u 0 ∨ Vassiliev.SamePt u Real.pi := by
        intro u hu
        obtain ⟨m, rfl⟩ := Real.sin_eq_zero_iff.1 hu
        rcases Int.even_or_odd' m with ⟨l, rfl | rfl⟩
        · exact Or.inl ⟨l, by push_cast; ring⟩
        · exact Or.inr ⟨l, by push_cast; ring⟩
      rcases hsam s (h0.trans hs) with a | a <;> rcases hsam t hs with b | b
      · exact Or.inl (a.trans b.symm)
      · exact Or.inr ⟨0, Or.inl ⟨a, b⟩⟩
      · exact Or.inr ⟨0, Or.inr ⟨a, b⟩⟩
      · exact Or.inl (a.trans b.symm)
    · rw [h0] at h1
      have hc : Real.cos s = Real.cos t := mul_left_cancel₀ hs h1
      have hd : Real.cos (s - t) = 1 := by
        rw [Real.cos_sub, hc, h0]
        linear_combination Real.sin_sq_add_cos_sq t
      obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 hd
      exact Or.inl ⟨m, hm.symm⟩
  · have hper : ∀ u v, Vassiliev.SamePt u v → eightCurve u = eightCurve v := by
      rintro u v ⟨m, hm⟩
      obtain rfl : u = v + m * (2 * Real.pi) := by linarith
      simp [eightCurve]
    rintro (h | ⟨j, ⟨a, b⟩ | ⟨a, b⟩⟩)
    · exact hper _ _ h
    · rw [hper _ _ a, hper _ _ b]; simp [eightCurve]
    · rw [hper _ _ a, hper _ _ b]; simp [eightCurve]
  · rw [(hasDerivAt_eightCurve 0).deriv, (hasDerivAt_eightCurve Real.pi).deriv,
      LinearIndependent.pair_iff]
    intro x y h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp at h0 h1
    constructor <;> linarith

/-- The chord parameters of the figure eight are two points of the circle. -/
theorem isChordParams_eightCurve :
    Vassiliev.IsChordParams (fun _ : Fin 1 => (0 : ℝ)) fun _ => Real.pi :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _, fun _ _ ⟨m, hm⟩ => by
    have : ((1 + 2 * m : ℤ) : ℝ) * Real.pi = 0 := by push_cast; linarith
    rcases mul_eq_zero.1 this with h | h
    · have h' : (1 + 2 * m : ℤ) = 0 := by exact_mod_cast h
      omega
    · exact Real.pi_ne_zero h⟩

open Universality Filter in
open scoped Classical in
/-- Property: **the Gauss integral is no invariant of isotopy.**  Otherwise it would take equal
values on the two resolutions of the planar figure eight, whose lobes are on the two sides of a
plane, and its values near them differ by nearly two. -/
theorem exists_isotopicB_gaussSelfLinking_ne :
    ∃ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ gaussSelfLinking K ≠ gaussSelfLinking K' := by
  by_contra hne
  push Not at hne
  set S := isSingCurve_eightCurve.singularLink isChordParams_eightCurve
  obtain ⟨g, -, -, r₀, -, -, -, hr₀, -, hres, hlim⟩ := exists_chordResolution S
  have hall : ∀ φ : Fin (2 * 1) ≃ Fin 1 × Bool, ∀ l, Diagram.singleChord.pair (Sum.inr l) =
      Sum.inr (φ.symm ((φ l).1, !(φ l).2)) := by decide
  have hcount : namingCount (branchParam S) Diagram.singleChord = 2 := by
    refine (congrArg Finset.card (Finset.filter_congr fun φ _ => ?_)).trans
      ((card_increasing _ (branchParam_injective S)).trans rfl)
    exact and_iff_right (hall φ)
  have hgap := hlim Diagram.singleChord Diagram.isLoopFree_singleChord
  rw [hcount] at hgap
  obtain ⟨r, hr, hnear⟩ := ((Eventually.and (Ioo_mem_nhdsGT hr₀)
    (hgap.eventually (Metric.ball_mem_nhds _ one_pos)))).exists
  obtain ⟨T, hT, hiso⟩ := hres r hr
  choose K hK hKg using fun b : Bool => hiso fun _ => b
  have hw := Vassiliev.isIsotopyInvariant_curveVal (v := gaussSelfLinking) hne
  obtain ⟨X, hX, hX0, hXT⟩ := Vassiliev.exists_isPosUnfOn_of_isPositiveResolution S T hT 2
  have hsing := Vassiliev.cornerSum_eq_singVal hw hX one_pos one_lt_two
  have hz : Vassiliev.singVal (Vassiliev.curveVal gaussSelfLinking) eightCurve
      (fun _ : Fin 1 => (0 : ℝ)) (fun _ => Real.pi) = 0 := by
    refine Vassiliev.singVal_eq_zero_of_split hw isChordParams_eightCurve isSingCurve_eightCurve 0
      (e := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp) (fun t => ?_) ?_ ?_
    · have he : inner ℝ (eightCurve t - eightCurve 0)
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = Real.sin t := by
        simp [eightCurve, EuclideanSpace.inner_single_right]
      rw [he]
      constructor
      · intro hu
        obtain ⟨m, rfl⟩ := Real.sin_eq_zero_iff.1 hu
        rcases Int.even_or_odd' m with ⟨l, rfl | rfl⟩
        · exact Or.inl ⟨l, by push_cast; ring⟩
        · exact Or.inr ⟨l, by push_cast; ring⟩
      · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
        · obtain rfl : t = 0 + m * (2 * Real.pi) := by linarith
          simp only [zero_add]
          exact Real.sin_eq_zero_iff.2 ⟨2 * m, by push_cast; ring⟩
        · obtain rfl : t = Real.pi + m * (2 * Real.pi) := by linarith
          simp
    · rw [(hasDerivAt_eightCurve 0).deriv]
      simp [EuclideanSpace.inner_single_right]
    · rw [(hasDerivAt_eightCurve Real.pi).deriv]
      simp [EuclideanSpace.inner_single_right]
  have hkey : Vassiliev.cornerSum (Vassiliev.curveVal gaussSelfLinking) X 1 = 0 := by
    rw [hsing, hX0]
    exact hz
  have hb : ∀ b, Vassiliev.curveVal gaussSelfLinking (X (Vassiliev.cubeCorner 1 fun _ => b)) =
      gaussSelfLinking (K b) := fun b => by
    rw [hXT, Vassiliev.curveVal_link]
    exact hne _ _ (hK b)
  rw [Vassiliev.cornerSum, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp] at hkey
  have hcorner : ∀ b, (Equiv.funUnique (Fin 1) Bool).symm b = fun _ => b := fun _ => rfl
  simp [hcorner, hb] at hkey
  have halt : ∀ F : (Fin 1 → Bool) → ℝ,
      altSum F = F (fun _ => true) - F (fun _ => false) := fun F => by
    rw [altSum, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    simp [Equiv.funUnique, sub_eq_add_neg]
    rfl
  rw [Real.dist_eq, halt] at hnear
  have heq : gaussSelfLinking (K true) - gaussSelfLinking (K false) = 0 := by linarith
  simp only [gaussSelfLinking, hKg] at heq
  rw [heq] at hnear
  norm_num at hnear

variable (k : Type*) [Field k] [CharZero k] [Algebra ℝ k]

/-- Value: the part of degree zero is one. -/
theorem component_zero
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion.component (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) 0
      (anomalyCorrectedSeries k K) = 1 := by
  show PowerSeries.coeff 0 (PowerSeries.mk (knotConfigurationTerm k (K 0)) * _) = 1
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp [GradedCompletion.exp, knotConfigurationTerm_zero]

/-- Value: the correction cancels the part of degree one, which is no invariant. -/
theorem component_one
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion.component (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) 1
      (anomalyCorrectedSeries k K) = 0 := by
  show PowerSeries.coeff 1 (PowerSeries.mk (knotConfigurationTerm k (K 0)) * _) = 0
  rw [PowerSeries.coeff_mul, show Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} from rfl,
    Finset.sum_pair (by decide)]
  simp [GradedCompletion.exp, Finset.sum_range_succ, knotConfigurationTerm_zero,
    knotConfigurationTerm_one, bottTaubesAnomaly, bottTaubesAnomalyTerm_one, gaussSelfLinking,
    PowerSeries.coeff_one]
  module

/-- Value: correcting the unit for the Gauss integral `w` gives `-(w/2) θ` in degree one. -/
theorem component_one_correctByAnomaly (w : ℝ) :
    GradedCompletion.component (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) 1
      (correctByAnomaly k w 1) =
        algebraMap ℝ k (-w / 2) • Diagram.singleChord.closedClass k := by
  rw [correctByAnomaly, one_mul]
  simp [GradedCompletion.component, GradedCompletion.exp, Finset.sum_range_succ, bottTaubesAnomaly, bottTaubesAnomalyTerm_one,
    PowerSeries.coeff_one]

/-- Property: the corrections for `w` and for `w'`, one after the other, are the correction for
`w + w'`. -/
theorem correctByAnomaly_add (w w' : ℝ)
    (Z : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle)) :
    correctByAnomaly k (w + w') Z = correctByAnomaly k w' (correctByAnomaly k w Z) := by
  have h0 : GradedCompletion.component (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) 0
      (bottTaubesAnomaly k) = 0 := by
    show PowerSeries.coeff 0 (PowerSeries.mk (bottTaubesAnomalyTerm k)) = 0
    simp [bottTaubesAnomalyTerm]
  rw [correctByAnomaly, correctByAnomaly, correctByAnomaly, mul_assoc, ← GradedCompletion.exp_add
    (by simp [h0]) (by simp [h0]) (((Commute.refl _).smul_left _).smul_right _), ← add_smul,
    ← map_add]
  congr 4
  ring

/-- Property: without Gauss integral nothing is corrected. -/
theorem eq_of_gaussSelfLinking_eq_zero
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : gaussSelfLinking K = 0) :
    anomalyCorrectedSeries k K = knotConfigurationSeries k K := by
  have he : GradedCompletion.exp
      (0 : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle)) = 1 := by
    refine Subtype.ext (PowerSeries.ext fun d => ?_)
    simp [GradedCompletion.exp, PowerSeries.coeff_one, Finset.sum_range_succ',
      zero_pow (Nat.succ_ne_zero _)]
  simp [anomalyCorrectedSeries, correctByAnomaly, h, he]

omit [Algebra ℝ k] in
/-- The class of one chord on the circle is not zero. -/
theorem closedClass_singleChord_ne_zero : Diagram.singleChord.closedClass k ≠ 0 := by
  intro hc
  have hl : Diagram.singleChord.IsLegLinked := fun v => v.elim0
  rw [Diagram.closedClass, dif_pos hl] at hc
  refine SupportSpace.of_ne_zero_of_isEmpty (k := k) (closed := fun _ : Unit => true)
    (Diagram.singleChord.toTangleDiagram hl).toSupport (inferInstanceAs (IsEmpty (Fin 0))) ?_
  rw [← SupportSpace.ofClosedSpace_of]
  exact (congrArg (SupportSpace.ofClosedSpace k) hc).trans (map_zero _)

/-- Value: the series of the integrals of a knot begins with half the Gauss integral times the
chord in degree one. -/
theorem component_one_knotConfigurationSeries
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion.component (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) 1
      (knotConfigurationSeries k K) =
        algebraMap ℝ k (gaussSelfLinking K / 2) • Diagram.singleChord.closedClass k := by
  show PowerSeries.coeff 1 (PowerSeries.mk (knotConfigurationTerm k (K 0))) = _
  rw [PowerSeries.coeff_mk, knotConfigurationTerm_one]
  rfl

/-- Value: for some knot the part of degree one of the uncorrected series is not zero, and that of
the corrected series is. -/
theorem exists_component_one_cancels :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      GradedCompletion.component (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) 1
          (knotConfigurationSeries k K) ≠ 0 ∧
        GradedCompletion.component (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) 1
          (anomalyCorrectedSeries k K) = 0 := by
  obtain ⟨K₁, K₂, -, hne⟩ := exists_isotopicB_gaussSelfLinking_ne
  obtain ⟨K, hK⟩ : ∃ K, gaussSelfLinking K ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne ((hc K₁).trans (hc K₂).symm)
  refine ⟨K, ?_, component_one k K⟩
  rw [component_one_knotConfigurationSeries]
  exact smul_ne_zero (by simpa using hK) (closedClass_singleChord_ne_zero k)

end Jacobi.KnotCorrectedSeriesSanity

end
