/-
A short step keeps the hat complex when the band quadruples have the model properties.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice
import Canon.Lemmas.FloerAnalysis.ISO.BandModelExists
import Canon.Lemmas.FloerAnalysis.ISO.BandQuadrupleDomains
import Canon.Lemmas.FloerAnalysis.ISO.VanishingIsotopy
import Canon.Lemmas.FloerAnalysis.TRI.Levels
import Canon.Lemmas.FloerAnalysis.ISO.Step.Basic

/-!
# A short step

The quadruple of a short step has the lower circles, the old circles as cores, the new ones as
graphs of the sine and a small wave.  It is admissible by the witness, so the theorem on
triangles compares the ranks of the hat complexes of the two ends.  The old circles are a short
step from the new ones in sheared bands, and two opposite comparisons give the equivalence.

## Main results

* `FloerAnalysis.Isotopy.isBandFamilies_bandQuadruple`: the domains of the quadruple.
* `FloerAnalysis.Isotopy.StepInputs`: what the step takes from other theorems.
* `FloerAnalysis.Isotopy.stepInvariance_of_inputs`: a short step keeps the hat complex.
-/

open Set Function Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Isotopy

variable {D : PointedDiagram} {z : Finset D.Surface} {Q : Set D.Surface}
  {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- A band model gives families in bands. -/
theorem isBandFamilies_bandQuadruple {u u' : ℝ × ℝ}
    (h : IsBandModel D (z : Set D.Surface) Q G ![0, u, u']) :
    IsBandFamilies (bandQuadruple h) G fun _ j => wave (![u, u'] j) where
  bands := h.bands.isBandSystem
  continuous _ j := (contDiff_wave _).continuous
  periodic _ j := periodic_wave _
  bound _ j θ := by
    have hs := h.small j.succ
    fin_cases j <;> exact abs_lt.1 ((abs_wave_le _ θ).trans_lt (by simpa using hs))
  mean _ j := integral_wave _
  core := by
    refine iUnion_congr fun i => ?_
    show range (bandCurve G (![0, u, u'] 0) i) = _
    rw [Matrix.cons_val_zero, h.bands.range_bandCurve_zero]
  graph j := by
    refine iUnion_congr fun i => ?_
    fin_cases j
    · exact h.bands.range_bandCurve u i
    · exact h.bands.range_bandCurve u' i
  w_outside m i p hp e :=
    h.bands.notMem i p (abs_lt.2 hp.2) (Or.inl (Or.inl ⟨m, e.symm⟩))

/-- A band model is admissible. -/
theorem isAdmissible_bandQuadruple {u u' : ℝ × ℝ}
    (h : IsBandModel D (z : Set D.Surface) Q G ![0, u, u']) : (bandQuadruple h).IsAdmissible :=
  (isBandFamilies_bandQuadruple h).isAdmissible (Q := Q)
    (fun _ hq i p hp e => h.bands.notMem i p (abs_lt.2 hp.2) (Or.inr (e ▸ hq))) (by
      show IsCircleWitness (range D.w) Q D.lower (bandCurve G (![0, u, u'] 0))
      rw [Matrix.cons_val_zero]
      exact h.witness)

/-- Points off the bands that filter the first pair of a band model filter the quadruple. -/
theorem sum_eq_zero_bandQuadruple {u u' : ℝ × ℝ}
    (h : IsBandModel D (z : Set D.Surface) Q G ![0, u, u'])
    (hz : ∀ p ∈ z, p ∉ circleSet D.lower)
    (hv : ((bandQuadruple h).pair 0 1 (by decide)).VanishesOnPeriodic z)
    {φ : D.Surface → ℤ} (hφ : (bandQuadruple h).IsMultiPeriodicDomain φ) :
    ∑ p ∈ z, φ p = 0 :=
  (isBandFamilies_bandQuadruple h).sum_eq_zero hz
    (fun _ hx i p hp e => h.bands.notMem i p (abs_lt.2 hp.2) (Or.inl (Or.inr (e ▸ hx)))) hv hφ

/-- The band models with a small third wave have the properties of a slide model, for some such
wave and all data. -/
def HasBandModels : Prop :=
  ∀ (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
    (G : Fin D.d → ℝ × ℝ → D.Surface) (r φ η₀ : ℝ), 0 < r → r < 1 → 0 < η₀ → Real.sin φ ≠ 0 →
    (∀ p ∈ z, p ∉ circleSet D.lower) →
    ∀ h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
        ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))],
      ∃ (η : ℝ) (hη : η ∈ Ioo 0 η₀), ∀ Δ : MultiAnalyticData (bandQuadruple (h η hη)),
        ∃ O θ θ' θ'', HS.QuadrupleModel Δ z O θ θ' θ''

/-- What a short step takes from other theorems. -/
structure StepInputs : Prop where
  /-- Independence of data and generic paths. -/
  iso : IsoInputs
  /-- Quadruples have data. -/
  nonempty_data : ∀ M : MultiDiagram 4, Nonempty (MultiAnalyticData M)
  /-- The hat differential squares to zero. -/
  square : ∀ (D : PointedDiagram), D.IsAdmissible → ∀ A : AnalyticData D,
    A.HoldsForGenericPath fun J => D.hatDifferential J ∘ₗ D.hatDifferential J = 0
  /-- The theorem on triangles and associativity. -/
  triangles : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
    M.IsAdmissible → (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
    (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) →
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M z J K
  /-- The band models. -/
  models : HasBandModels

variable {c c' : Fin D.d → Circle → D.Surface}

/-- Along a short step the further points filter both diagrams or neither. -/
theorem vanishesOnPeriodic_iff_of_step (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses D.lower c) (hx' : CurveFamily.Crosses D.lower c')
    (hG : IsBandFamily (range D.w ∪ ↑z ∪ Q) G)
    (h0 : ∀ i, range (c i) = range fun t => G i (t, 0)) {r : ℝ} (hr : |r| < 1)
    (h1 : ∀ i, range (c' i) = range fun t => G i (t, r * Real.sin t))
    (hz : ∀ p ∈ z, p ∉ circleSet D.lower) :
    (withCircles (isDiagramFamily_lower D) hc hx).VanishesOnPeriodic z ↔
      (withCircles (isDiagramFamily_lower D) hc' hx').VanishesOnPeriodic z := by
  refine vanishesOnPeriodic_iff_of_isotopy _ hc hx hc' hx' hz ?_
  obtain ⟨F, hF, hF0, hF1, ht⟩ := hG.isSmoothCircleIsotopy_bandCurve (v := 0) (v' := (r, 0))
    (by simp) (by simpa using hr)
  refine ⟨F, hF, hF0.trans ?_, hF1.trans ?_, fun t hI => ⟨fun i => ⟨((ht t hI).1 i).1,
    ((ht t hI).1 i).2.mono_right subset_union_left⟩, (ht t hI).2⟩⟩
  · exact congrArg range (funext fun i => by
      show range (bandCurve G 0 i) = range (c i)
      rw [hG.range_bandCurve_zero, h0])
  · exact congrArg range (funext fun i => by
      show range (bandCurve G (r, 0) i) = range (c' i)
      rw [hG.range_bandCurve, h1]
      simp [wave])

/-- **One direction of a short step**: ranks do not drop, and if they do not grow either the hat
complexes are equivalent. -/
theorem exists_rankLE_of_step (I : StepInputs) (hc : IsDiagramFamily D c)
    (hc' : IsDiagramFamily D c') (hx : CurveFamily.Crosses D.lower c)
    (hx' : CurveFamily.Crosses D.lower c') (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower c)
    (hG : IsBandFamily (range D.w ∪ ↑z ∪ Q) G)
    (h0 : ∀ i, range (c i) = range fun t => G i (t, 0)) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h1 : ∀ i, range (c' i) = range fun t => G i (t, r * Real.sin t))
    (hoff : ∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet D.lower)
    (hz : ∀ p ∈ z, p ∉ circleSet D.lower)
    (data : AnalyticData (withCircles (isDiagramFamily_lower D) hc hx))
    (data' : AnalyticData (withCircles (isDiagramFamily_lower D) hc' hx')) :
    ∃ P P', data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
      ∀ J J', P J → P' J' →
        HS.RankLE (withCircles (isDiagramFamily_lower D) hc hx) J z
            (withCircles (isDiagramFamily_lower D) hc' hx') J' z ∧
          (HS.RankLE (withCircles (isDiagramFamily_lower D) hc' hx') J' z
              (withCircles (isDiagramFamily_lower D) hc hx) J z →
            AreHatEquivalent (withCircles (isDiagramFamily_lower D) hc hx) J z
              (withCircles (isDiagramFamily_lower D) hc' hx') J' z) := by
  obtain ⟨φ, η₀, hη₀, hφ, hb⟩ := exists_isBandModel hc hc' hx hx' hQ hwit hG h0 hr hr1 h1 hoff
  obtain ⟨η, hη, hmodel⟩ := I.models D z Q G r φ η₀ hr hr1 hη₀ hφ hz hb
  set h := hb η hη
  set M : MultiDiagram 4 := bandQuadruple h with hM
  obtain ⟨Δ⟩ := I.nonempty_data M
  obtain ⟨O, θ, θ', θ'', hq⟩ := hmodel Δ
  have hadm : M.IsAdmissible := isAdmissible_bandQuadruple h
  have hr' : |r| < 1 := by rwa [abs_of_pos hr]
  have hout : ∀ p ∈ z, p ∉ circleSet c ∧ p ∉ circleSet c' := fun p hp => by
    refine ⟨fun hm => ?_, fun hm => ?_⟩ <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    · rw [h0] at hi
      obtain ⟨t, ht⟩ := hi
      exact hG.notMem i (t, 0) (by simp) (Or.inl (Or.inr (by rw [← ht] at hp; exact hp)))
    · rw [h1] at hi
      obtain ⟨t, ht⟩ := hi
      exact hG.notMem i (t, r * Real.sin t) (by
        rw [abs_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg r) (Real.abs_sin_le_one t)) hr')
        (Or.inl (Or.inr (by rw [← ht] at hp; exact hp)))
  have e0 : ∀ i, range (bandCurve G (![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))] 0) i) =
      range (c i) := fun i => by rw [Matrix.cons_val_zero, hG.range_bandCurve_zero, h0]
  have e1 : ∀ i, range (bandCurve G (![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))] 1) i) =
      range (c' i) := fun i => by
    rw [Matrix.cons_val_one, Matrix.cons_val_zero, hG.range_bandCurve, h1]
    simp [wave]
  have hadm' : (withCircles (isDiagramFamily_lower D) hc' hx').IsAdmissible :=
    isAdmissible_withCircles _ hc' hx' ((h.isCircleWitness 1).of_range_eq fun i => (e1 i).symm)
  have s0 : SameHat ⟨withCircles (isDiagramFamily_lower D) hc hx, z⟩
      ⟨withCircles (isDiagramFamily_lower D) (h.isDiagramFamily 0) (h.crosses 0), z⟩ :=
    sameHat_of_range_eq I.iso rfl (congrArg range (funext e0))
      (isAdmissible_withCircles _ hc hx hwit) fun p hp i =>
        ⟨fun hm => hz p hp (mem_iUnion.2 ⟨i, hm⟩),
          fun hm => (hout p hp).1 (mem_iUnion.2 ⟨i, hm⟩)⟩
  have s1 : SameHat ⟨withCircles (isDiagramFamily_lower D) hc' hx', z⟩
      ⟨withCircles (isDiagramFamily_lower D) (h.isDiagramFamily 1) (h.crosses 1), z⟩ :=
    sameHat_of_range_eq I.iso rfl (congrArg range (funext e1)) hadm' fun p hp i =>
        ⟨fun hm => hz p hp (mem_iUnion.2 ⟨i, hm⟩),
          fun hm => (hout p hp).2 (mem_iUnion.2 ⟨i, hm⟩)⟩
  have hvan : (M.pair 0 1 (by decide)).VanishesOnPeriodic z ↔
      (M.pair 0 2 (by decide)).VanishesOnPeriodic z :=
    s0.vanishes_iff.symm.trans ((vanishesOnPeriodic_iff_of_step hc hc' hx hx' hG h0 hr' h1 hz).trans
      s1.vanishes_iff)
  exact HS.exists_rankLE_of_quadruple Δ (s0.equiv data (Δ.pairData 0 1 (by decide)))
    (s1.equiv data' (Δ.pairData 0 2 (by decide))) hvan
    (HS.exists_quadrupleFacts hq
      (fun i j hij => I.square _ (hadm.pair hij.ne) (Δ.pairData i j hij.ne))
      (fun u hu hv => I.triangles M Δ u hadm hu hv)
      fun hv => M.exists_isLevelSystem hq.notMem hv)

/-- **A short step keeps the hat complex.** -/
theorem stepInvariance_of_inputs (I : StepInputs) : StepInvariance := by
  intro D z Q c c' hc hc' hx hx' G hQ hwit hG h0 h1 hoff hz
  have hw := (hG.isSmoothCircleIsotopy_bandCurve (v := 0) (v' := (1 / 4, 0))
    (by simp) (by norm_num))
  refine ⟨fun data data' => ?_,
    vanishesOnPeriodic_iff_of_step hc hc' hx hx' hG h0 (by norm_num) h1 hz⟩
  -- the new circles as cores of sheared bands
  have htwo : ∃ a b, IsTwoCrossing (fun θ => 0 - 1 / 4 * Real.sin θ) a b := by
    obtain ⟨a, b, hab⟩ := exists_isTwoCrossing_sin_sub (f := fun _ => (0 : ℝ)) (K := 1 / 4)
      contDiff_const (fun _ => rfl) (fun θ => by norm_num) fun θ => by simp
    exact ⟨b, a + 2 * π, by simpa using hab.neg_fun⟩
  obtain ⟨G', hG', h0', h1', hoff'⟩ := hG.exists_normalForm
    (f := fun _ θ => 1 / 4 * Real.sin θ) (g := fun _ _ => 0)
    (fun _ => contDiff_const.mul Real.contDiff_sin) (fun _ => contDiff_const)
    (fun _ θ => by simp) (fun _ θ => rfl)
    (fun _ θ => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith [Real.abs_sin_le_one θ])
    (fun _ θ => by simp) (fun _ => htwo) (show (0 : ℝ) < 1 / 4 by norm_num)
  have hwit' : IsCircleWitness (range D.w) Q D.lower c' := by
    refine ((hwit.of_range_eq (c' := bandCurve G 0) fun i => by
      rw [hG.range_bandCurve_zero, h0]).move ((finite_range D.w).union hQ).isClosed subset_rfl
      (isSmoothCircleIsotopy_mono hw (union_subset (subset_union_left.trans subset_union_left)
        subset_union_right))).of_range_eq fun i => ?_
    rw [hG.range_bandCurve, h1]
    simp [wave]
  obtain ⟨P', P, hP', hP, he⟩ := exists_rankLE_of_step I hc' hc hx' hx hQ hwit' hG'
    (fun i => (h1 i).trans (h0' i).symm) (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num)
    (fun i => (h0 i).trans (h1' i).symm) (fun i t ht => by
      obtain ⟨u, hu, e⟩ := hoff' i t ht
      rw [e, hu]
      exact hoff i u (by linarith)) hz data' data
  exact HS.areEquivalentForGenericPaths_of_rankLE
    (exists_rankLE_of_step I hc hc' hx hx' hQ hwit hG h0 (by norm_num) (by norm_num) h1 hoff hz
      data data')
    ⟨P', P, hP', hP, fun J' J h' h => (he J' J h' h).1⟩

end FloerAnalysis.Isotopy
