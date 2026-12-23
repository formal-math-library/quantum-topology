/-
Half turns of regular discs in symmetric products.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.RegularDisc
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TurnedChart

/-!
# Half turns of regular discs

The half turn of the strip turns a disc from `x` to `y` into one from `y` to `x`, with the two
families of circles exchanged. The coordinates along the disc turn with it, and the linearised
equation changes by isomorphisms of the sections. So a half turn of a regular disc is regular.

## Main results

* `FloerAnalysis.GenericCurves.RegularDisc.nonempty_halfTurn`: half turns of regular discs are
  regular discs.
-/

open FloerAnalysis.Duality FloerAnalysis.StripTurn FloerAnalysis.TR HeegaardFloer Metric Set
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Manifold Pointwise

noncomputable section

namespace FloerAnalysis.GenericCurves

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The map of the plane that changes the sign of the first coordinate. -/
private def negFst : (ℝ × ℝ) ≃ₗᵢ[ℝ] ℝ × ℝ where
  toLinearEquiv := (LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ ℝ)
  norm_map' q := by simp [Prod.norm_def]

/-- Exponential convergence is kept when the edges of the strip are exchanged. -/
private theorem convergesExponentially_exchange {f h : ℝ × ℝ → X} {x : X}
    (hf : ConvergesExponentially 𝓘(ℝ, E) f x)
    (hh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, h (s, t) = f (1 - s, t)) :
    ConvergesExponentially 𝓘(ℝ, E) h x := by
  obtain ⟨δ, hδ, R, hm, hs, hd⟩ := hf
  have hval : ∀ q : ℝ × ℝ, (1, 0) + negFst q = (1 - q.1, q.2) := fun q =>
    Prod.ext (sub_eq_add_neg _ _).symm (zero_add _)
  have hmem : ∀ q ∈ halfStrip R, (1, 0) + negFst q ∈ halfStrip R := fun q hq => by
    rw [hval]
    exact ⟨⟨sub_nonneg.2 hq.1.2, sub_le_self _ hq.1.1⟩, hq.2⟩
  have heq : ∀ q ∈ halfStrip R, h q = f ((1, 0) + negFst q) := fun q hq => by
    rw [hval]
    exact hh q.1 hq.1 q.2
  have hset : ((1, 0) : ℝ × ℝ) +ᵥ negFst '' halfStrip R = halfStrip R := by
    ext q
    constructor
    · rintro ⟨_, ⟨q', hq', rfl⟩, rfl⟩
      exact hmem q' hq'
    · refine fun hq => ⟨_, ⟨_, hmem q hq, rfl⟩, ?_⟩
      show (1, 0) + negFst _ = q
      rw [hval, hval, sub_sub_cancel]
  refine ⟨δ, hδ, R, fun q hq => ?_, ?_, fun n => (hd n).imp fun C hC q hq => ?_⟩
  · rw [heq q hq]
    exact hm (hmem q hq)
  · refine ContDiffOn.congr (f := fun q => extChartAt 𝓘(ℝ, E) x (f ((1, 0) + negFst q)))
      (hs.comp (contDiff_const.add negFst.contDiff).contDiffOn hmem) fun q hq => ?_
    rw [heq q hq]
  · set F : ℝ × ℝ → E := fun q => extChartAt 𝓘(ℝ, E) x (f q) - extChartAt 𝓘(ℝ, E) x x
    have h₁ := negFst.norm_iteratedFDerivWithin_comp_right (fun q => F ((1, 0) + q))
      (s := negFst '' halfStrip R) (x := q)
      (negFst.toContinuousLinearEquiv.uniqueDiffOn_image (uniqueDiffOn_halfStrip R)) ⟨q, hq, rfl⟩ n
    rw [negFst.injective.preimage_image, iteratedFDerivWithin_comp_add_left, hset] at h₁
    rw [iteratedFDerivWithin_congr (f := (fun q => F ((1, 0) + q)) ∘ negFst)
      (fun q hq => by simp only [heq q hq, Function.comp_apply, F]) hq, h₁]
    refine (hC _ (hmem q hq)).trans_eq ?_
    rw [hval]

end Ends

section Equation

variable {d : ℕ}

/-- Turned coefficients are coefficients of the strip equation. -/
private theorem isStripCoeff_turn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
    {ρ R : ℝ} {A A' : LeadCoeff d P} {B B' : ZeroCoeff d P} (h : IsStripCoeff U ρ R A B)
    (hA : ∀ x z, A' x z = A (turn x) z) (hB : ∀ x z, B' x z = -B (turn x) z) :
    IsStripCoeff U ρ R A' B' := by
  have hc : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => (turn q.1, q.2) :=
    (contDiff_turn.comp contDiff_fst).prodMk contDiff_snd
  have hm : MapsTo (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => (turn q.1, q.2))
      (strip ×ˢ U ×ˢ ball 0 ρ) (strip ×ˢ U ×ˢ ball 0 ρ) :=
    fun q hq => ⟨turn_mem_strip_iff.2 hq.1, hq.2⟩
  refine ⟨⟨h.isOpen, h.radius_pos, ?_, ?_, fun s hs t ht z hz => ?_, fun s hs t ht z hz => ?_,
    fun q hq ht c hc => ?_⟩, fun q hq z hz w => ?_, fun q hq he z hz hz' w hw hw' => ?_⟩
  · exact (h.contDiffOn_lead.comp hc.contDiffOn hm).congr fun q _ => hA q.1 q.2
  · exact (h.contDiffOn_zero.comp hc.contDiffOn hm).neg.congr fun q _ => hB q.1 q.2
  · have := h.static_neg (1 - s) ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩ (-t) (neg_le_neg ht) z hz
    rw [hA, hA, hB, hB, turn_apply, turn_apply]
    exact ⟨this.1, congrArg Neg.neg this.2⟩
  · have := h.static_pos (1 - s) ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩ (-t) (le_neg.2 ht) z hz
    rw [hA, hA, hB, hB, turn_apply, turn_apply, neg_neg]
    exact ⟨this.1, congrArg Neg.neg this.2⟩
  · rw [hB, h.end_zero _ (turn_mem_strip_iff.2 hq) (by rwa [turn_apply, abs_neg]) c hc, neg_zero]
  · rw [hA, h.sq_lead _ (turn_mem_strip_iff.2 hq) z hz]
  · rw [hA] at hw'
    refine h.totallyReal _ (turn_mem_strip_iff.2 hq) ?_ z hz hz' w hw hw'
    rw [turn_apply]
    exact he.symm.imp (fun h => by simp [h]) fun h => by simp [h]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The coefficient of first order of the turned family, for the complex structure. -/
private theorem chartLead_turnFamily {P : Type*} (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (q : ℝ × ℝ)
    (v : P × (Fin d → ℂ)) :
    chartLead (turnFamily Φ) (fun _ : P => complexStructurePath X) q v =
      chartLead Φ (fun _ : P => complexStructurePath X) (turn q) v :=
  chartA_turnFamily Φ (complexStructurePath X) (q, v.2)

/-- The term of order zero of the turned family, for the complex structure. -/
private theorem chartZero_turnFamily {P : Type*} (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (q : ℝ × ℝ)
    (v : P × (Fin d → ℂ)) :
    chartZero (turnFamily Φ) (fun _ : P => complexStructurePath X) q v =
      -chartZero Φ (fun _ : P => complexStructurePath X) (turn q) v :=
  chartB_turnFamily Φ (complexStructurePath X) (q, v.2)

/-- The linearised equation at a turned section, for the complex structure. -/
private theorem linearisation_turn {p : ℝ≥0∞} [Fact (1 ≤ p)] (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (ξ η : StripSections d p) :
    linearisation (turnFamily Φ) (complexStructurePath X) (turnSection d p ξ) (turnSection d p η) =
      negTurnValue d p (linearisation Φ (complexStructurePath X) ξ η) := by
  set e := (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0))).prodCongr (turnEquiv d p)
  set n : MeasureTheory.Lp (Fin d → ℂ) p (MeasureTheory.volume.restrict strip) ≃L[ℝ]
      MeasureTheory.Lp (Fin d → ℂ) p (MeasureTheory.volume.restrict strip) :=
    .equivOfInverse (negTurnValue d p) (negTurnValue d p) negTurnValue_negTurnValue
      negTurnValue_negTurnValue
  set F := fun Φ : (ℝ × ℝ) × (Fin d → ℂ) → X => stripMap (p := p)
    (chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => complexStructurePath X)
    (chartZero Φ fun _ => complexStructurePath X)
  have hmap : F (turnFamily Φ) = n ∘ (F Φ ∘ e) := funext fun z => by
    refine Eq.trans ?_ (stripMap_turn (chartLead_turnFamily Φ) (chartZero_turnFamily Φ) z.1
      (turnSection d p z.2))
    rw [turnSection_turnSection]
  have hz : e (0, turnSection d p ξ) = (0, ξ) := Prod.ext rfl (turnSection_turnSection ξ)
  have hη : e (0, turnSection d p η) = (0, η) := Prod.ext rfl (turnSection_turnSection η)
  show fderiv ℝ (F (turnFamily Φ)) (0, turnSection d p ξ) (0, turnSection d p η) =
    n (fderiv ℝ (F Φ) (0, ξ) (0, η))
  rw [hmap, n.comp_fderiv, e.comp_right_fderiv, hz, ← hη]
  rfl

end Equation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : Fin g → Circle → S} {z : S}
  {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {n : ℕ}

/-- Half turns of maps smooth up to the boundary are smooth up to the boundary. -/
private theorem isSmoothUpToBoundary_halfTurn (h : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u) :
    IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) (halfTurn u) := by
  rw [IsSmoothUpToBoundary, show diskExtension (halfTurn u) = diskExtension u ∘ Neg.neg from
    funext (diskExtension_halfTurn u)]
  refine h.comp contDiff_neg.contMDiff.contMDiffOn fun z hz => ⟨by simpa using hz.1, fun h => ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff, neg_inj] at h
  exact hz.2 (h.symm.imp id fun h => by simp [← h])

/-- Half turns exchange the ends of the strip. -/
private theorem hasExponentialEnds_halfTurn (h : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) u x y) :
    HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) (halfTurn u) y x := by
  refine ⟨convergesExponentially_exchange h.2 fun s hs t => ?_,
    convergesExponentially_exchange h.1 fun s hs t => ?_⟩
  · rw [stripForm_halfTurn u ⟨hs, mem_univ _⟩, turn_apply, neg_neg]
  · rw [stripForm_halfTurn u ⟨hs, mem_univ _⟩, turn_apply]

omit [RiemannSurface S] [Nonempty S] in
/-- Half turns of curves are smooth where the curves are. -/
private theorem isCleanAt_halfTurn {ζ : ℂ} (hζ : ζ ∈ verticalStrip 0 1)
    (h : IsCleanAt z (fun ζ => stripForm u (ζ.re, ζ.im)) (1 - ζ)) :
    IsCleanAt z (fun ζ => stripForm (halfTurn u) (ζ.re, ζ.im)) ζ := by
  have hst : ∀ ζ ∈ verticalStrip 0 1, stripForm (halfTurn u) (ζ.re, ζ.im) =
      stripForm u ((1 - ζ).re, (1 - ζ).im) := fun ζ hζ => by
    rw [stripForm_halfTurn u ⟨⟨hζ.1.le, hζ.2.le⟩, mem_univ _⟩, turn_apply]
    simp
  intro q hq
  simp only [hst ζ hζ] at hq
  obtain ⟨φ, hφ, c, r, hc, hqs, hqr, hr, F, hF, hF0, hz⟩ := h q hq
  refine ⟨φ, hφ, c, r, hc, hqs, hqr, fun q hq => ?_,
    F.comp ((-ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)), ?_, ?_, ?_⟩
  · simp only [hst ζ hζ] at hq
    exact hr q hq
  · have hd : HasFDerivAt (fun a : ℂ × ℂ => (1 - a.1, a.2))
        ((-ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)) (ζ, φ q) :=
      (hasFDerivAt_fst.const_sub (1 : ℂ)).prodMk hasFDerivAt_snd
    refine (HasFDerivAt.comp (ζ, φ q) hF hd).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_fst)).mem_nhds
      (show (ζ, φ q).1.re ∈ Ioo (0 : ℝ) 1 from hζ)] with a ha
    simp only [hst a.1 ha, Function.comp_apply]
  · refine fun h => hF0 (ContinuousLinearMap.ext fun a => ?_)
    simpa using! congr($h (-a.1, a.2))
  · refine fun h => ⟨?_, ?_⟩
    · have := (hz h).1
      rw [← neg_ne_zero, ← map_neg] at this
      simpa using! this
    · simpa using! (hz h).2

/-- **Half turns of regular discs** are regular discs. -/
theorem RegularDisc.nonempty_halfTurn (D : RegularDisc p a b z x y u n) :
    Nonempty (RegularDisc p b a z y x (halfTurn u) n) := by
  have hker : (linearisation (turnFamily D.chart) (complexStructurePath _)
      (turnSection g p D.curve)).ker =
      (linearisation D.chart (complexStructurePath _) D.curve).ker.map
        (turnEquiv g p).toLinearEquiv.toLinearMap := by
    ext η
    refine ⟨fun h => ⟨turnSection g p η, ?_, turnSection_turnSection η⟩, ?_⟩
    · have := linearisation_turn D.chart D.curve (turnSection g p η)
      rw [turnSection_turnSection] at this
      have h0 : negTurnValue g p (linearisation D.chart (complexStructurePath _) D.curve
        (turnSection g p η)) = 0 := this.symm.trans h
      show linearisation D.chart (complexStructurePath _) D.curve (turnSection g p η) = 0
      rw [← negTurnValue_negTurnValue (linearisation _ _ _ _), h0, map_zero]
    · rintro ⟨η, hη, rfl⟩
      exact (linearisation_turn D.chart D.curve η).trans ((congrArg _ hη).trans (map_zero _))
  obtain ⟨⟨r, hr, hle⟩, hξ⟩ := D.isSectionOf
  have := D.finiteDimensional
  exact ⟨{
    chart := turnFamily D.chart
    inverse := turnFamily D.inverse
    source := (fun q => (turn q.1, q.2)) ⁻¹' D.source
    target := (fun q => (turn q.1, q.2)) ⁻¹' D.target
    radius := D.radius
    time := D.time
    curve := turnSection g p D.curve
    two_lt := D.two_lt
    ne_top := D.ne_top
    isWhitneyDisk := isWhitneyDisk_halfTurn D.isWhitneyDisk
    isDiscChart := isDiscChart_turn D.isDiscChart
    isStripCoeff := isStripCoeff_turn D.isStripCoeff (chartLead_turnFamily _)
      (chartZero_turnFamily _)
    isHolomorphicDisk := isHolomorphicDisk_halfTurn (fun _ _ => rfl) D.isHolomorphicDisk
    isSmoothUpToBoundary := isSmoothUpToBoundary_halfTurn D.isSmoothUpToBoundary
    hasExponentialEnds := hasExponentialEnds_halfTurn D.hasExponentialEnds
    isSectionOf := ⟨⟨r, hr, fun q => by
      rw [rep_turnSection]
      exact hle _⟩, fun q hq => by
      rw [stripForm_halfTurn u hq, hξ _ (turn_mem_strip_iff.2 hq), rep_turnSection]
      rfl⟩
    isCleanAt := fun ζ hζ => isCleanAt_halfTurn hζ (D.isCleanAt _
      ⟨by simpa using! hζ.2, by simpa using! hζ.1⟩)
    surjective := fun f => by
      obtain ⟨η, hη⟩ := D.surjective (negTurnValue g p f)
      exact ⟨turnSection g p η, by rw [linearisation_turn, hη, negTurnValue_negTurnValue]⟩
    finiteDimensional := by
      rw [hker]
      infer_instance
    finrank_eq := by
      rw [hker]
      exact (LinearEquiv.finrank_map_eq _ _).trans D.finrank_eq }⟩

end FloerAnalysis.GenericCurves
