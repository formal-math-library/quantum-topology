/-
Orientations for tamed paths keep their values under sums with spheres.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.SphereFamily
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.SphereStart

/-!
# The law of sums with spheres

Along the scaling of a tamed path a sum with spheres stays one, so its law follows from the one
at the complex structure, where a sum is an insertion of zeros in gauges.

## Main results

* `FloerAnalysis.Orientation.orientationSign_complexPath`: the sign at the complex structure.
* `FloerAnalysis.Orientation.orientationSign_sphereSum`: the law of sums with spheres.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {x y : X} {φ φ' : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ}
  {r r' : StripRep d X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {χ : ℝ × ℝ → ℝ}
  {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
  {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- **At the complex structure** the sign is the one read in a gauge. -/
theorem orientationSign_complexPath (hI : IsTamedPath Tα Tβ (complexPath d X))
    (hF : F.ExtendsLocally) (hr : r.IsOver φ) (hsgn : IsModelSigns sgn) {k : ℤ}
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hG : IsGauge F r x y k G) {f : StripBorder d}
    (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    orientationSign sgn F x y (complexPath d X) r f = gaugeSign sgn F r x y k G f := by
  have hs : scalingOperator r (complexPath d X) = fun _ => r.operator (complexPath d X) :=
    funext fun t => congrArg (fun J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X => r.operator J)
      (funext fun _ => funext fun _ => Scaling.scaleToI_mulI t)
  refine (orientationSign_eq hI hF hr hsgn hG hf (σ := 1) ?_).trans (one_mul _)
  rw [hs]
  exact transportSign_of_framing (realisation d)
    (fun _ _ => hI.realises two_lt_four four_ne_top hF hr)
    (fun _ _ => hI.isFredholm two_lt_four four_ne_top hF hr) continuousOn_const fun _ _ => hf

variable (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) (hr' : r'.IsOver φ')
  (hS : r.IsSphereSum J r' M p v)
include hJ hr hr' hS

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- At the level zero the tilted sum is one at the complex structure. -/
theorem IsSpliceCutoff.isGaugeSum (hχ : IsSpliceCutoff χ r r' M p) :
    IsGaugeSum (tiltedRep χ r J 0) (sumTiltedRep χ M r' J 0) M p v := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hchange : ∀ q ∈ HeegaardFloer.strip, χ q = 0 →
      (sumTiltedRep χ M r' J 0).map q = (tiltedRep χ r J 0).map q ∧
        M q = frameChange (tiltedRep χ r J 0) (sumTiltedRep χ M r' J 0) 0 q := by
    intro q hq hq0
    obtain ⟨e1, e2⟩ := hχ.outside q hq (by rw [hq0]; exact zero_ne_one)
    refine ⟨e1, e2.trans ?_⟩
    have hq0' : χ (q.1, q.2 - 0) = 0 := by simpa using hq0
    show (r'.coframe q).comp (r.frame (q.1, q.2 - 0)) =
      (Ring.inverse (frameTilt χ r' J 0 q) * r'.coframe q).comp
        (r.frame (q.1, q.2 - 0) * frameTilt χ r J 0 (q.1, q.2 - 0))
    rw [frameTilt_of_eq_zero hq0, frameTilt_of_eq_zero hq0', Ring.inverse_one, one_mul, mul_one]
  have hzero := scaledPath_zero J
  have hlead : ∀ r₀ : StripRep d X,
      lead r₀ (Scaling.scaledPath (fun _ _ => (0 : ℝ)) J) = frameStructure r₀ := fun r₀ => by
    rw [hzero, lead_complexPath]
  refine ⟨?_, fun q hq => ?_, fun q hq he => hchange q hq (hχ.cutoff.edge q he), ?_, hS.simpleZero,
    fun k w => ?_⟩
  · rw [← hzero]
    exact hχ.isZeroMap hJ hS hr hr' h0
  · have h := hχ.lead_mul hJ hS hr hr' h0 hq
    rw [hlead, hlead] at h
    exact h
  · obtain ⟨R, hR⟩ := hχ.cutoff.late
    exact ⟨R, fun q hq hqR => hchange q hq (hR q hqR)⟩
  · have hq : p k ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self (hχ.interior k).1, mem_univ _⟩
    have h := hχ.lead_eq_of_one hJ hr' h0 hq (hχ.eventually_one k).self_of_nhds
    rw [hlead, lead_scaledPath_one hJ r' hq] at h
    show v k (frameStructure (tiltedRep χ r' J 0) (p k) w) = _
    rw [h]
    exact hS.apply_complexStructure k w

/-- **Sums with spheres keep the orientation**, if insertions keep the signs of the normal
forms. -/
theorem orientationSign_sphereSum (hF : F.ExtendsLocally) (hsgn : IsModelSigns sgn)
    (hins : ∀ a b, IsGeneric a → IsGeneric b → ∀ S S' N q u,
      IsInsertion (n := n) a b S S' N q u →
        IsInsertionSign (sgn a b) (sgn a (shiftEnd n b)) S S' N q u 1)
    {b : StripBorder d} {Q : (ℝ × ℝ → Fin d → ℂ) → Fin b.n → ℝ}
    (hQ : ∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = b.Q ξ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : (StripRep.sphereSumBorder b M Q p v).IsFraming (r'.operator J) (stripSections d)
      (stripTargets d) (stripForms d)) :
    orientationSign sgn F x y J r' (StripRep.sphereSumBorder b M Q p v) =
      orientationSign sgn F x y J r b := by
  obtain ⟨χ, hχ⟩ := exists_spliceCutoff hS
  set θ : ℝ → ℝ := Real.smoothTransition
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff
  have hθm : ∀ τ, θ τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  have hθ0 : θ 0 = 0 := Real.smoothTransition.zero
  have hθ1 : θ 1 = 1 := Real.smoothTransition.one
  set P : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X :=
    fun τ => Scaling.scaledPath (fun _ _ => θ τ) J with hP
  set R : ℝ → StripRep d X := fun τ => tiltedRep χ r J (θ τ) with hRdef
  set R' : ℝ → StripRep d X := fun τ => sumTiltedRep χ M r' J (θ τ) with hR'def
  have hRo : ∀ τ ∈ Icc (0 : ℝ) 1, (R τ).IsOver φ := fun τ _ =>
    isOver_tiltedRep hJ hr hχ.cutoff (hθm τ)
  have hR'o : ∀ τ ∈ Icc (0 : ℝ) 1, (R' τ).IsOver φ' := fun τ _ =>
    hχ.isOver_sumTiltedRep hJ hS hr hr' (hθm τ)
  have hRc : StripRep.IsContinuousFamily R x y :=
    isContinuousFamily_tiltedRep hJ hr hχ.cutoff hθ.continuous hθm
  have hR'c : StripRep.IsContinuousFamily R' x y :=
    hχ.isContinuousFamily_sumTiltedRep hJ hS hr hr' hθ.continuous hθm
  have hPc : ContinuousOn P (Icc 0 1) := (continuous_scaledPath hJ hθ hθm).continuousOn
  have hPt : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα Tβ (P τ) := fun τ _ => hJ.scaled (hθm τ)
  have hid : ContinuousOn (fun τ : ℝ => τ) (Icc (0 : ℝ) 1) := continuousOn_id
  have hidm : MapsTo (fun τ : ℝ => τ) (Icc (0 : ℝ) 1) (Icc 0 1) := mapsTo_id _
  obtain ⟨hD, hDc⟩ := realises_scaled_family (r := R) (J := fun _ : ℝ => J) (c := θ) hF
    isCompact_Icc continuousOn_const (fun _ _ => hJ) hθ.continuous.continuousOn
    (fun τ _ => hθm τ) hid hidm hRo hRc
  obtain ⟨hD', hDc'⟩ := realises_scaled_family (r := R') (J := fun _ : ℝ => J) (c := θ) hF
    isCompact_Icc continuousOn_const (fun _ _ => hJ) hθ.continuous.continuousOn
    (fun τ _ => hθm τ) hid hidm hR'o hR'c
  have hb₁ : b.IsFraming ((R 1).operator (P 1)) (stripSections d) (stripTargets d)
      (stripForms d) := by
    simp only [hP, hRdef, hθ1, tiltedRep_one]
    exact Eq.mpr (congrArg (fun D => b.IsFraming D _ _ _) (hJ.scalingOperator_one r)) hb
  have hb₁' : (StripRep.sphereSumBorder b M Q p v).IsFraming ((R' 1).operator (P 1))
      (stripSections d) (stripTargets d) (stripForms d) := by
    simp only [hP, hR'def, hθ1, sumTiltedRep_one]
    exact Eq.mpr (congrArg (fun D => (StripRep.sphereSumBorder b M Q p v).IsFraming D _ _ _)
      (hJ.scalingOperator_one r')) hb'
  have hz : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsZeroMap ((R τ).operator (P τ)) ((R' τ).operator (P τ)) M p v := fun τ _ =>
    hχ.isZeroMap hJ hS hr hr' (hθm τ)
  obtain ⟨f, Qf, σ, hf, hlift, hf', ht, ht'⟩ := IsZeroMap.exists_transportSign
    (D := fun τ => (R τ).operator (P τ)) (D' := fun τ => (R' τ).operator (P τ)) hz
    (fun τ hτ => (hD τ hτ).1) (fun τ hτ => (hD τ hτ).2) hDc
    (fun τ hτ => (hD' τ hτ).1) (fun τ hτ => (hD' τ hτ).2) hDc' hQ hb₁ hb₁'
  have hI := hJ.complex
  have e := orientationSign_transport hF hsgn (J := P) (r := R)
    (fun τ hτ => ⟨hPt τ hτ, hRo τ hτ⟩) hPc hRc
    (fun _ _ _ _ _ _ _ h₀ h₁ hf₀ hg₁ hs =>
      gaugeSign_transport hI hF hsgn hRo hRc h₀ h₁ hf₀ hg₁ hs) hf hb₁ ht
  have e' := orientationSign_transport hF hsgn (J := P) (r := R')
    (fun τ hτ => ⟨hPt τ hτ, hR'o τ hτ⟩) hPc hR'c
    (fun _ _ _ _ _ _ _ h₀ h₁ hf₀ hg₁ hs =>
      gaugeSign_transport hI hF hsgn hR'o hR'c h₀ h₁ hf₀ hg₁ hs) hf' hb₁' ht'
  have hP0 : P 0 = complexPath d X := by
    simp only [hP, hθ0, scaledPath_zero]
  simp only [hRdef, hR'def, hθ0, hθ1, tiltedRep_one, sumTiltedRep_one, hP0] at e e' hf hf'
  have hP1 : P 1 = Scaling.scaledPath (fun _ _ => (1 : ℝ)) J :=
    congrArg (fun t => Scaling.scaledPath (fun _ _ => t) J) hθ1
  rw [hP1, orientationSign_scaledPath_one hJ] at e e'
  rw [e, e']
  congr 1
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hr₀ := isOver_tiltedRep hJ hr hχ.cutoff h0
  have hr₀' := hχ.isOver_sumTiltedRep hJ hS hr hr' h0
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr₀
  obtain ⟨k', G', hG', -⟩ := exists_gauge hF hr₀'
  have hGn := hG.isGauge_shift_of_sum hr₀ hr₀' hG' hI hF hf hf'
  rw [orientationSign_complexPath hI hF hr₀ hsgn hG hf,
    orientationSign_complexPath hI hF hr₀' hsgn hGn hf']
  exact (hχ.isGaugeSum hJ hr hr' hS).gaugeSign_eq hr₀ hr₀' hG hGn hI hF rfl hins hf hlift

end FloerAnalysis.Orientation
