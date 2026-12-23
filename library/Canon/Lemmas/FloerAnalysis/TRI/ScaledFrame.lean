/-
Nearly symmetric structures scaled towards `i` in a frame of a chart family.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.TR.DiscTaming
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficientMaps

/-!
# Scaled structures in a frame

A nearly symmetric structure of a multi-diagram, scaled by `τ` towards the complex structure and
read in a frame `Q` that carries `i` to the complex structure of a chart family, is a complex
structure of `ℂ^d`.  Off `V` the form induced by `η` tames it, with the tori isotropic, and in `V`
it is `i`; along a curve to a point of a torus on which the frame has logarithmic derivative `i φ`
the turned structures are tamed by the form at the point.

## Main definitions and results

* `FloerAnalysis.scaledFrame`: the scaled structure in the frame.
* `FloerAnalysis.MultiAnalyticData.exists_scaledFrame_form`: the taming form at a point.
* `FloerAnalysis.MultiAnalyticData.isTurnedTame_scaledFrame`: taming after turning.
* `FloerAnalysis.MultiAnalyticData.contDiffOn_scaledFrame`: smoothness in parameters.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
  HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis

open TR Gauge GLUB IndexBridge

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The structure `j` scaled by `τ` towards `i` at the point `z` of the chart family, in the frame
`Q`. -/
def scaledFrame (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (Q : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (τ : ℝ)
    (j : ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (z : (ℝ × ℝ) × (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (Q z) * chartA Φ (Scaling.scaledPath (fun _ _ => τ) fun _ => j) z * Q z

variable {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Q : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {j : ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {z : (ℝ × ℝ) × (Fin d → ℂ)}

/-- The frame followed by the fibre derivative is complex linear and carries the framed structure
to the scaled structure of the point. -/
theorem fibreFrame_scaledFrame (hinv : (fibreDeriv Φ z).IsInvertible) (hu : IsUnit (Q z))
    (hi : Q z * mulI d = chartI Φ z * Q z) :
    Function.Injective (fibreDeriv Φ z * Q z) ∧
      (∀ v, (fibreDeriv Φ z * Q z) (Complex.I • v) = Complex.I • (fibreDeriv Φ z * Q z) v) ∧
      ∀ τ v, (fibreDeriv Φ z * Q z) (scaledFrame Φ Q τ j z v) =
        Scaling.scaleToI τ (Scaling.modelMap (j (Φ z))) ((fibreDeriv Φ z * Q z) v) := by
  refine ⟨(ContinuousLinearMap.isUnit_iff_bijective.1 ((isUnit_of_isInvertible hinv).mul hu)).1,
    fun v => ?_, fun τ v => ?_⟩
  · have e : fibreDeriv Φ z * Q z * mulI d = mulI d * (fibreDeriv Φ z * Q z) := by
      rw [mul_assoc, hi, ← mul_assoc, (fibreDeriv_mul_chartI hinv).1, mul_assoc]
    exact DFunLike.congr_fun e v
  · have e : fibreDeriv Φ z * Q z * scaledFrame Φ Q τ j z =
        Scaling.scaleToI τ (Scaling.modelMap (j (Φ z))) * (fibreDeriv Φ z * Q z) := by
      have hc : fibreDeriv Φ z * chartA Φ (Scaling.scaledPath (fun _ _ => τ) fun _ => j) z =
          Scaling.scaleToI τ (Scaling.modelMap (j (Φ z))) * fibreDeriv Φ z :=
        ContinuousLinearMap.ext fun w => hinv.self_apply_inverse _
      rw [scaledFrame, mul_assoc (Ring.inverse (Q z)), mul_assoc (fibreDeriv Φ z),
        ← mul_assoc (Q z), Ring.mul_inverse_cancel _ hu, one_mul, ← mul_assoc, hc, mul_assoc]
    exact DFunLike.congr_fun e v

/-- Scaling by zero gives `i`. -/
theorem scaledFrame_zero (hinv : (fibreDeriv Φ z).IsInvertible) (hu : IsUnit (Q z))
    (hi : Q z * mulI d = chartI Φ z * Q z) : scaledFrame Φ Q 0 j z = mulI d := by
  obtain ⟨hinj, hI, hJ⟩ := fibreFrame_scaledFrame (j := j) hinv hu hi
  refine ContinuousLinearMap.ext fun v => hinj ?_
  rw [hJ, Scaling.scaleToI_zero]
  exact (hI v).symm

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- A multi-diagram has a pair of families. -/
theorem exists_families_ne (D : MultiDiagram N) : ∃ k k' : Fin N, k ≠ k' := by
  have h2 := D.two_le
  exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by simpa using congrArg Fin.val h⟩

variable {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Q : (ℝ × ℝ) × (Fin D.d → ℂ) → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)}
  {j : ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {z : (ℝ × ℝ) × (Fin D.d → ℂ)}
  (hj : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => j)

include Δ hj in
/-- The scaled structure squares to `-1`. -/
theorem scaledFrame_sq (hinv : (fibreDeriv Φ z).IsInvertible) (hu : IsUnit (Q z))
    (hi : Q z * mulI D.d = chartI Φ z * Q z) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (v : Fin D.d → ℂ) : scaledFrame Φ Q τ j z (scaledFrame Φ Q τ j z v) = -v := by
  obtain ⟨k, k', hkk⟩ := exists_families_ne D
  obtain ⟨hinj, -, hJ⟩ := fibreFrame_scaledFrame (j := j) hinv hu hi
  refine hinj ?_
  rw [hJ, hJ, map_neg]
  exact DFunLike.congr_fun (Scaling.scaleToI_mul_self
    ((Δ.pairData k k' hkk).toNearlySymmetricData.isUnit_scaling hj (left_mem_Icc.2 zero_le_one)
      (Φ z) hτ).2) _

include Δ hj in
/-- Scaling by one gives the structure in the frame. -/
theorem scaledFrame_one :
    scaledFrame Φ Q 1 j z = Ring.inverse (Q z) * chartA Φ (fun _ => j) z * Q z := by
  obtain ⟨k, k', hkk⟩ := exists_families_ne D
  have h : Scaling.scaleToI 1 (Scaling.modelMap (j (Φ z))) = Scaling.modelMap (j (Φ z)) :=
    Scaling.scaleToI_one (ContinuousLinearMap.ext fun v =>
      hj.1.1 0 (left_mem_Icc.2 zero_le_one) (Φ z) v)
      ((Δ.pairData k k' hkk).toNearlySymmetricData.isUnit_scaling hj (left_mem_Icc.2 zero_le_one)
        (Φ z) (right_mem_Icc.2 zero_le_one)).1
  have h' : flatPath (Scaling.scaledPath (fun _ _ => (1 : ℝ)) fun _ => j) z.1.1 (Φ z) =
      flatPath (fun _ => j) z.1.1 (Φ z) := h
  rw [scaledFrame]
  show _ * ((fibreDeriv Φ z).inverse.comp ((flatPath _ z.1.1 (Φ z)).comp _)) * _ = _
  rw [h']
  rfl

include Δ in
/-- At an edge point the frame followed by the fibre derivative carries real vectors into the
tangent space of a torus. -/
theorem exists_scaledFrame_torusVector {ρ : ℝ} (hz : z.2 ∈ ball (0 : Fin D.d → ℂ) ρ)
    (hzr : ∀ l, (z.2 l).im = 0)
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) Φ z)
    (hinv : (fibreDeriv Φ z).IsInvertible) {k : Fin N}
    (hT : ∀ u ∈ ball (0 : Fin D.d → ℂ) ρ, u ∈ realVectors D.d →
      Φ (z.1, u) ∈ torus (range ∘ D.curve k))
    (hQe : ∀ u : Fin D.d → ℂ, (∀ l, (u l).im = 0) → ∀ l, (Q z u l).im = 0) :
    Φ z ∉ Δ.nearDiagonal ∧
      ∃ (c : Fin D.d → Circle → D.Surface) (σ : Fin D.d → Circle),
        SymmetricProductSpace.mk (fun l => c l (σ l)) = Φ z ∧
        ∀ u, (∀ l, (u l).im = 0) → ∃ a : Fin D.d → ℝ,
          torusVector SymmetricProductSpace.mk c σ (fun l => (a l : ℂ)) =
            (fibreDeriv Φ z * Q z) u := by
  have : IsManifold 𝓘(ℂ, Fin D.d → ℂ) 1 (SymmetricProductSpace D.Surface D.d) :=
    IsManifold.of_le (n := ω) le_top
  refine ⟨fun h => disjoint_left.1 (Δ.disjoint_closure k) (subset_closure h) (hT z.2 hz hzr), ?_⟩
  obtain ⟨-, σ, hσ, hiff⟩ := edge_facts SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    (D.isCurveFamily_curve k) (p := z.1) (v := z.2) hΦ hinv hz hzr hT
  exact ⟨D.curve k, σ, hσ, fun u hu => (hiff _).1 ⟨Q z u, hQe u hu, rfl⟩⟩

include Δ hj in
/-- **The taming form at a point**: positive on `i` and on the scaled structure, and at an edge
point the real vectors are isotropic. -/
theorem exists_scaledFrame_form (hinv : (fibreDeriv Φ z).IsInvertible) (hu : IsUnit (Q z))
    (hi : Q z * mulI D.d = chartI Φ z * Q z) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {ρ : ℝ} {P : Prop}
    (hedge : P → z.2 ∈ ball (0 : Fin D.d → ℂ) ρ ∧ (∀ l, (z.2 l).im = 0) ∧
      MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) Φ z ∧
      ∃ k : Fin N, ∀ u ∈ ball (0 : Fin D.d → ℂ) ρ, u ∈ realVectors D.d →
        Φ (z.1, u) ∈ torus (range ∘ D.curve k))
    (hQe : P → ∀ u : Fin D.d → ℂ, (∀ l, (u l).im = 0) → ∀ l, (Q z u l).im = 0) :
    ∃ b : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) →L[ℝ] ℝ,
      (∀ v, v ≠ 0 → 0 < b v (Complex.I • v) ∧ 0 < b v (scaledFrame Φ Q τ j z v)) ∧
      (P → ∀ u w : Fin D.d → ℂ, (∀ l, (u l).im = 0) → (∀ l, (w l).im = 0) → b u w = 0) := by
  obtain ⟨k₁, k₂, hkk⟩ := exists_families_ne D
  set A := (Δ.pairData k₁ k₂ hkk).toNearlySymmetricData
  obtain ⟨hinj, hI, hJ⟩ := fibreFrame_scaledFrame (j := j) hinv hu hi
  set M := fibreDeriv Φ z * Q z
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  by_cases hV : Φ z ∈ Δ.nearDiagonal
  · refine ⟨∑ l, (innerSL ℝ (E := ℂ)).bilinearComp
      ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (ContinuousLinearMap.proj l))
      (ContinuousLinearMap.proj l), fun v hv => ?_, fun hP => ?_⟩
    · have hji : scaledFrame Φ Q τ j z v = Complex.I • v := hinj (by
        rw [hJ, hI, show Scaling.modelMap (j (Φ z)) = Scaling.mulI (Fin D.d → ℂ) from
          ContinuousLinearMap.ext (hj.2.1 0 h0 _ hV), Scaling.scaleToI_mulI]
        rfl)
      rw [hji, and_self_iff]
      obtain ⟨l₀, hl₀⟩ : ∃ l, v l ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hv (funext hcon)
      simp only [FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.mul_apply', Pi.smul_apply,
        smul_eq_mul, innerSL_apply_apply]
      exact Finset.sum_pos' (fun l _ => real_inner_self_nonneg)
        ⟨l₀, Finset.mem_univ _, real_inner_self_pos.2 (mul_ne_zero Complex.I_ne_zero hl₀)⟩
    · obtain ⟨hz, hzr, hΦ, k, hT⟩ := hedge hP
      exact absurd hV (Δ.exists_scaledFrame_torusVector hz hzr hΦ hinv hT (hQe hP)).1
  · obtain ⟨β, -, hβi, hβJ, hβf⟩ := A.exists_tamingForm hV
    refine ⟨β.bilinearComp M M, fun v hv => ?_, fun hP u w hur hwr => ?_⟩
    · have hMv : M v ≠ 0 := fun e => hv (hinj (e.trans (map_zero M).symm))
      simp only [ContinuousLinearMap.bilinearComp_apply, hI, hJ]
      exact ⟨hβi _ hMv, hβJ _ (A.isPath_scaledPath (J₀ := fun _ => j) hj hτ) 0 h0 _ hMv⟩
    · obtain ⟨hz, hzr, hΦ, k, hT⟩ := hedge hP
      obtain ⟨-, c, σ, hσ, hvec⟩ :=
        Δ.exists_scaledFrame_torusVector hz hzr hΦ hinv hT (hQe hP)
      obtain ⟨a, ha⟩ := hvec u hur
      obtain ⟨a', ha'⟩ := hvec w hwr
      rw [ContinuousLinearMap.bilinearComp_apply, ← ha, ← ha']
      exact A.tamingForm_torusVector (hβf _ hσ) a a'

include Δ in
/-- **The turned structures along a curve into a point of a torus are tamed** by the form at the
point, when the frame has the logarithmic derivative `i φ`. -/
theorem isTurnedTame_scaledFrame {γ : ℝ → ℝ × ℝ}
    {js : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hjs : ∀ s ∈ Icc (0 : ℝ) 1,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => js s)
    {w : SymmetricProductSpace D.Surface D.d} {k₀ : Fin N} (hwk : w ∈ torus (range ∘ D.curve k₀))
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1, (fibreDeriv Φ (γ s, 0)).IsInvertible ∧ IsUnit (Q (γ s, 0)) ∧
      Q (γ s, 0) * mulI D.d = chartI Φ (γ s, 0) * Q (γ s, 0) ∧ Φ (γ s, 0) = w)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hedge : ∀ s : ℝ, s = 0 ∨ s = 1 →
      MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) Φ (γ s, 0) ∧
      (∃ k : Fin N, ∀ u ∈ ball (0 : Fin D.d → ℂ) ρ, u ∈ realVectors D.d →
        Φ (γ s, u) ∈ torus (range ∘ D.curve k)) ∧
      ∀ u : Fin D.d → ℂ, (∀ l, (u l).im = 0) → ∀ l, (Q (γ s, 0) u l).im = 0)
    {φ : Fin D.d → ℝ}
    (hder : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => fibreDeriv Φ (γ s, 0) * Q (γ s, 0))
        ((fibreDeriv Φ (γ s, 0) * Q (γ s, 0)).comp (CR.diagTerm (fun l _ => φ l) (0, 0)))
        (Icc 0 1) s)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsTurnedTame φ (fun a => scaledFrame Φ Q a.1 (js a.2) (γ a.2, 0)) τ := by
  obtain ⟨k₁, k₂, hkk⟩ := exists_families_ne D
  set A := (Δ.pairData k₁ k₂ hkk).toNearlySymmetricData
  set M : ℝ → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) := fun s =>
    fibreDeriv Φ (γ s, 0) * Q (γ s, 0) with hM
  -- the frame along the curve is a constant map after the rotations
  have hconst : ∀ s ∈ Icc (0 : ℝ) 1, M s = (M 0).comp (endRotation φ s) := by
    set N' : ℝ → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) := fun s => (M s).comp (endRotation φ (-s))
    have hNd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt N' 0 (Icc 0 1) s := fun s hs => by
      have h2 := ((hasDerivAt_endRotation φ (-s)).scomp s (hasDerivAt_neg s)).hasDerivWithinAt
        (s := Icc (0 : ℝ) 1)
      refine ((hder s hs).clm_comp h2).congr_deriv (ContinuousLinearMap.ext fun v => ?_)
      simp only [add_apply, ContinuousLinearMap.comp_apply, neg_smul, one_smul, neg_apply,
        Function.comp_apply, zero_apply, map_neg]
      rw [← sub_eq_add_neg, sub_eq_zero]
      congr 1
      funext l
      simp [mul_left_comm]
    intro s hs
    have hN0 : N' s = N' 0 := constant_of_has_deriv_right_zero
      (fun a ha => (hNd a ha).continuousWithinAt)
      (fun a ha => (hNd a ⟨ha.1, ha.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ha.1, ha.2⟩)) s hs
    simp only [N', neg_zero, endRotation_zero] at hN0
    refine ContinuousLinearMap.ext fun v => ?_
    have h3 := DFunLike.congr_fun hN0 (endRotation φ s v)
    simp only [ContinuousLinearMap.comp_apply, endRotation_neg_apply,
      one_apply_eq_self] at h3
    exact h3
  have hV : w ∉ Δ.nearDiagonal := fun h =>
    disjoint_left.1 (Δ.disjoint_closure k₀) (subset_closure h) hwk
  obtain ⟨β, hβs, -, hβJ, hβf⟩ := A.exists_tamingForm hV
  have hiso : ∀ s : ℝ, s = 0 ∨ s = 1 → ∀ u u' : Fin D.d → ℂ, (∀ l, (u l).im = 0) →
      (∀ l, (u' l).im = 0) → β (M s u) (M s u') = 0 := by
    intro s hs u u' hu hu'
    have hs' : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
    obtain ⟨hinv, -, -, hΦw⟩ := hQ s hs'
    obtain ⟨hΦ, ⟨k, hT⟩, hQe⟩ := hedge s hs
    obtain ⟨-, c, σ, hσ, hvec⟩ := Δ.exists_scaledFrame_torusVector (z := (γ s, 0))
      (mem_ball_self hρ) (fun _ => Complex.zero_im) hΦ hinv hT hQe
    rw [hΦw] at hσ
    obtain ⟨a, ha⟩ := hvec u hu
    obtain ⟨a', ha'⟩ := hvec u' hu'
    simp only [M]
    rw [← ha, ← ha']
    exact A.tamingForm_torusVector (hβf _ hσ) a a'
  refine ⟨β.bilinearComp (M 0) (M 0), fun v w => hβs _ _, fun v w hv hw' => ?_,
    fun s hs v hv => ?_⟩
  · simp only [ContinuousLinearMap.bilinearComp_apply]
    refine ⟨hiso 0 (Or.inl rfl) v w hv hw', ?_⟩
    rw [← ContinuousLinearMap.comp_apply (M 0), ← ContinuousLinearMap.comp_apply (M 0),
      ← hconst 1 (right_mem_Icc.2 zero_le_one)]
    exact hiso 1 (Or.inr rfl) v w hv hw'
  · obtain ⟨hinv, hu, hi, hΦw⟩ := hQ s hs
    obtain ⟨hinj, -, hMJ⟩ := fibreFrame_scaledFrame (j := js s) hinv hu hi
    have hv' : M 0 v = M s (endRotation φ (-s) v) := by
      rw [hconst s hs, ContinuousLinearMap.comp_apply]
      congr 1
      simpa using (endRotation_neg_apply φ (-s) v).symm
    simp only [ContinuousLinearMap.bilinearComp_apply]
    rw [← ContinuousLinearMap.comp_apply (M 0) (endRotation φ s), ← hconst s hs, hv',
      show M s (scaledFrame Φ Q τ (js s) (γ s, 0) (endRotation φ (-s) v)) = _ from hMJ τ _, hΦw]
    refine hβJ _ (A.isPath_scaledPath (J₀ := fun _ => js s) (hjs s hs) hτ) 0
      (left_mem_Icc.2 zero_le_one) _ fun e => hv ?_
    have h2 : endRotation φ (-s) v = 0 := hinj (e.trans (map_zero (M s)).symm)
    rw [← endRotation_neg_apply φ (-s) v, h2, map_zero]

include Δ in
/-- **The scaled structures are smooth in parameters.** -/
theorem contDiffOn_scaledFrame {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) ∞ Φ V)
    (hinv : ∀ q ∈ V, (fibreDeriv Φ q).IsInvertible)
    {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P'] {Ω : Set P'}
    {π : P' → (ℝ × ℝ) × (Fin D.d → ℂ)} (hπ : ContDiffOn ℝ ∞ π Ω) (hπV : MapsTo π Ω V)
    {τ : P' → ℝ} (hτ : ContDiffOn ℝ ∞ τ Ω) (hτ01 : MapsTo τ Ω (Icc 0 1))
    {js : P' → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hjs : ∀ q ∈ Ω,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => js q)
    (hjc : ∀ x₀, ContDiffOn ℝ ∞
      (fun b : P' × (Fin D.d → ℂ) => coefficients (fun _ => js b.1) x₀ (0, b.2))
      (Ω ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))
    (hQs : ContDiffOn ℝ ∞ (fun q => Q (π q)) Ω) (hQu : ∀ q ∈ Ω, IsUnit (Q (π q))) :
    ContDiffOn ℝ ∞ (fun q => scaledFrame Φ Q (τ q) (js q) (π q)) Ω := by
  obtain ⟨k₁, k₂, hkk⟩ := exists_families_ne D
  set A := (Δ.pairData k₁ k₂ hkk).toNearlySymmetricData
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨hA, -⟩ := contDiffOn_chartA_chartB_family hV hΦ hinv hπ hπV
    (fun q => fun x => Scaling.scaledPath (fun _ _ => τ q) (fun _ => js q) 0 x) fun x₀ => by
    intro b hb
    obtain ⟨hu₁, hu₂, -⟩ := A.coefficients_scaledPath (J₀ := fun _ => js b.1) (hjs b.1 hb.1)
      (hτ01 hb.1) x₀ (q := (0, b.2)) ⟨h0, hb.2⟩
    refine (ContDiffAt.comp_contDiffWithinAt
      (g := fun w : ℝ × ((Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) => Scaling.scaleToI w.1 w.2)
      (f := fun b : P' × (Fin D.d → ℂ) =>
        (τ b.1, coefficients (fun _ => js b.1) x₀ (0, b.2))) b
      (Scaling.contDiffAt_scaleToI hu₁ hu₂)
      (((hτ.comp contDiffOn_fst fun b hb => hb.1) b hb).prodMk (hjc x₀ b hb))).congr
      (fun b hb => ?_) ?_
    · exact (A.coefficients_scaledPath (J₀ := fun _ => js b.1) (hjs b.1 hb.1) (hτ01 hb.1) x₀
        (q := (0, b.2)) ⟨h0, hb.2⟩).2.2
    · exact (A.coefficients_scaledPath (J₀ := fun _ => js b.1) (hjs b.1 hb.1) (hτ01 hb.1) x₀
        (q := (0, b.2)) ⟨h0, hb.2⟩).2.2
  exact (((IndexBridge.contDiffOn_ringInverse hQs hQu)).clm_comp hA).clm_comp hQs

end MultiAnalyticData

end FloerAnalysis
