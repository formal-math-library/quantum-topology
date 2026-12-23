/-
The sums with spheres along the scaling of a tamed path.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.SphereFrame
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GluingFraming
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Framing
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SameMap

/-!
# Sums with spheres along the scaling

Let `M` exhibit a representative `r'` as a sum of `r` with spheres for a tamed path.  With both
frames tilted by one cut-off, that is one near the zeros of `M` and vanishes outside the interior,
`M` still intertwines the structures while they are scaled, and a change of the potential of `r'`
makes it intertwine the operators.  So the sum is one for every scaled path.

## Main definitions

* `FloerAnalysis.Orientation.IsSpliceCutoff`: a cut-off adapted to a sum with spheres.
* `FloerAnalysis.Orientation.sumTiltedRep`: the tilted representative of the sum.

## Main results

* `FloerAnalysis.Orientation.IsSpliceCutoff.isOver_sumTiltedRep`: it is over the class.
* `FloerAnalysis.Orientation.IsSpliceCutoff.isContinuousFamily_sumTiltedRep`: the family.
* `FloerAnalysis.Orientation.IsSpliceCutoff.isZeroMap`: the field carries operator to operator.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients

set_option maxSynthPendingDepth 3

noncomputable section

namespace FloerAnalysis.Orientation

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- A cut-off that is one near the points and such that, where it is not one, the maps agree and
the field changes the frame. -/
structure IsSpliceCutoff (χ : ℝ × ℝ → ℝ) (r r' : StripRep d X)
    (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ) : Prop where
  cutoff : IsCutoff χ
  eventually_one : ∀ k, ∀ᶠ q in 𝓝 (p k), χ q = 1
  interior : ∀ k, p k ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  outside : ∀ q ∈ HeegaardFloer.strip, χ q ≠ 1 → r'.map q = r.map q ∧ M q = frameChange r r' 0 q

/-- The potential of the tilted sum. -/
def sumPotential (χ : ℝ × ℝ → ℝ) (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (r' : StripRep d X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (τ : ℝ) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  r'.potential q -
    (lead (tiltedRep χ r' J τ) (Scaling.scaledPath (fun _ _ => τ) J) q -
        lead r' (Scaling.scaledPath (fun _ _ => (1 : ℝ)) J) q) *
      fderivWithin ℝ M HeegaardFloer.strip q (0, 1) * Ring.inverse (M q)

/-- The tilted sum. -/
def sumTiltedRep (χ : ℝ × ℝ → ℝ) (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (r' : StripRep d X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (τ : ℝ) : StripRep d X :=
  (r'.map, (tiltedRep χ r' J τ).frame, (tiltedRep χ r' J τ).coframe, sumPotential χ M r' J τ)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {χ : ℝ × ℝ → ℝ} {r r' : StripRep d X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- At the level one it is the representative. -/
theorem sumTiltedRep_one : sumTiltedRep χ M r' J 1 = r' := by
  have h : sumPotential χ M r' J 1 = r'.potential := funext fun q => by
    rw [sumPotential, tiltedRep_one, sub_self, zero_mul, zero_mul, sub_zero]
  rw [sumTiltedRep, tiltedRep_one, h]
  rfl

/-- A sum with spheres has a cut-off. -/
theorem exists_spliceCutoff (hS : r.IsSphereSum J r' M p v) :
    ∃ χ, IsSpliceCutoff χ r r' M p := by
  obtain ⟨S, c, ρ, ⟨hρ, hdisc, -, -⟩, hp, hout⟩ := hS.exists_sphere
  obtain ⟨χ, hχ, h1⟩ := exists_discCutoff hρ hdisc
  have hcont : Continuous (StripRep.distFrom c) := by
    unfold StripRep.distFrom
    exact ((Complex.equivRealProdCLM.symm.continuous).sub continuous_const).norm
  refine ⟨χ, hχ, fun k => ?_, fun k => hdisc _ (hp k).le, fun q hq hne => ?_⟩
  · filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds (hp k)] with q hq using h1 q hq.le
  · obtain ⟨e1, e2⟩ := hout q hq (le_of_not_ge fun h => hne (h1 q h))
    exact ⟨e1, e2.trans (by simp [frameChange])⟩

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y z : X}
  {φ φ' : WhitneyClass Tα Tβ x y}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- On the strip scaling by one keeps the structure in a frame. -/
theorem lead_scaledPath_one (hJ : IsTamedPath Tα Tβ J) (r : StripRep d X) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) :
    lead r (Scaling.scaledPath (fun _ _ => (1 : ℝ)) J) q = lead r J q := by
  obtain ⟨β, hβ, -⟩ := hJ.exists_form (r.map q)
  have h := hβ q.1 hq.1
  have e : Scaling.scaleToI (1 : ℝ) (GLUB.flatPath J q.1 (r.map q)) =
      GLUB.flatPath J q.1 (r.map q) :=
    Scaling.scaleToI_one h.sq (h.isUnit (right_mem_Icc.2 zero_le_one)).1
  exact congrArg (fun A => (r.coframe q).comp (ContinuousLinearMap.comp A (r.frame q))) e

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Along a sum with spheres the field is invertible where the cut-off is not one. -/
theorem IsSpliceCutoff.isUnit (hS : r.IsSphereSum J r' M p v) (hχ : IsSpliceCutoff χ r r' M p)
    {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) (hne : χ q ≠ 1) : IsUnit (M q) :=
  ContinuousLinearMap.isUnit_iff_bijective.2 <| hS.bijective q hq fun ⟨k, hk⟩ =>
    hne (hk ▸ (hχ.eventually_one k).self_of_nhds)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **At an end** the field has an invertible limit. -/
theorem IsSpliceCutoff.exists_endLimit (hχ : IsSpliceCutoff χ r r' M p) (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') {σ : ℤˣ} (he : r.HasEnd z σ) (he' : r'.HasEnd z σ) :
    ∃ L : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (L s)) ∧ EndLimit M L σ := by
  obtain ⟨R, l, -, hl, -, hf, -⟩ := exists_rep_end hr he
  obtain ⟨R', l', hR', hl', -, hf', -⟩ := exists_rep_end hr' he'
  obtain ⟨R₀, h₀⟩ := hχ.cutoff.late
  refine ⟨fun s => Ring.inverse (l' s) * l s, fun s hs => (hl' s hs).ringInverse.mul (hl s hs),
    ((hf'.inverse hl').mul hf).congr (T₀ := max R' R₀) fun q hq hqR => ?_⟩
  have h0 : χ q = 0 := h₀ q (((le_max_right _ _).trans hqR).trans (by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]))
  obtain ⟨e1, e2⟩ := hχ.outside q hq (by rw [h0]; exact zero_ne_one)
  rw [e2, frameChange_eq_chart (r := r) (c := 0) hr' hq (by simpa using e1)
    (hR' q hq ((le_max_left _ _).trans hqR))]
  simp

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The field has bounded derivatives. -/
theorem IsSpliceCutoff.hasBoundedDeriv (hS : r.IsSphereSum J r' M p v)
    (hχ : IsSpliceCutoff χ r r' M p) (hr : r.IsOver φ) (hr' : r'.IsOver φ') :
    HasBoundedDeriv M HeegaardFloer.strip := by
  obtain ⟨L, -, hL⟩ := hχ.exists_endLimit hr hr' hr.2.2.2.2.2.2 hr'.2.2.2.2.2.2
  obtain ⟨L', -, hL'⟩ := hχ.exists_endLimit hr hr' hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1
  exact hasBoundedDeriv_of_endLimits hS.contDiffOn hL hL'

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- On the edges the field keeps the real vectors. -/
theorem IsSpliceCutoff.map_real (hχ : IsSpliceCutoff χ r r' M p) (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') {c : ℝ} (hc : c = 0 ∨ c = 1) (t : ℝ) {w : Fin d → ℂ}
    (hw : w ∈ realVectors d) : M (c, t) w ∈ realVectors d := by
  have hq : (c, t) ∈ HeegaardFloer.strip := by
    rcases hc with rfl | rfl <;> simp [HeegaardFloer.strip]
  obtain ⟨e1, e2⟩ := hχ.outside (c, t) hq (by rw [hχ.cutoff.edge _ hc]; exact zero_ne_one)
  have h : r'.frame (c, t) '' realVectors d = r.frame (c, t) '' realVectors d := by
    rcases hc with rfl | rfl
    · rw [(hr'.2.2.2.2.1 t).2, (hr.2.2.2.2.1 t).2, e1]
    · rw [(hr'.2.2.2.2.1 t).1, (hr.2.2.2.2.1 t).1, e1]
  obtain ⟨u, hu, hue⟩ : r.frame (c, t) w ∈ r'.frame (c, t) '' realVectors d :=
    h ▸ mem_image_of_mem _ hw
  have hcu : r'.coframe (c, t) (r.frame (c, t) w) = u := by
    rw [← hue]
    exact DFunLike.congr_fun (hr'.2.1 _ hq).2 u
  rw [e2]
  show r'.coframe (c, t) (r.frame (c, t - 0) w) ∈ realVectors d
  rwa [sub_zero, hcu]

variable (hJ : IsTamedPath Tα Tβ J) (hS : r.IsSphereSum J r' M p v)
  (hχ : IsSpliceCutoff χ r r' M p) (hr : r.IsOver φ) (hr' : r'.IsOver φ')
include hJ hS hχ hr hr'

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **The field intertwines the structures** in the tilted frames. -/
theorem IsSpliceCutoff.lead_mul {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) :
    lead (tiltedRep χ r' J τ) (Scaling.scaledPath (fun _ _ => τ) J) q * M q =
      M q * lead (tiltedRep χ r J τ) (Scaling.scaledPath (fun _ _ => τ) J) q := by
  rw [lead_tiltedRep hJ hr' hχ.cutoff hτ hq, lead_tiltedRep hJ hr hχ.cutoff hτ hq]
  by_cases h1 : χ q = 1
  · rw [h1, one_mul, add_sub_cancel, lead_scaledPath_one hJ r' hq, lead_scaledPath_one hJ r hq]
    exact ContinuousLinearMap.ext fun w => (hS.map_complexStructure q hq w).symm
  · obtain ⟨e1, e2⟩ := hχ.outside q hq h1
    set A := GLUB.flatPath (Scaling.scaledPath (fun _ _ => τ + χ q * (1 - τ)) J) q.1 (r.map q)
    have eM : M q = r'.coframe q * r.frame q := by
      rw [e2]
      simp [frameChange, ContinuousLinearMap.mul_def]
    have h' : r'.frame q * r'.coframe q = 1 := (hr'.2.1 q hq).1
    have h : r.frame q * r.coframe q = 1 := (hr.2.1 q hq).1
    rw [eM, show lead r' (Scaling.scaledPath (fun _ _ => τ + χ q * (1 - τ)) J) q =
        r'.coframe q * (A * r'.frame q) from by
          show r'.coframe q * (GLUB.flatPath _ q.1 (r'.map q) * r'.frame q) = _
          rw [e1],
      show lead r (Scaling.scaledPath (fun _ _ => τ + χ q * (1 - τ)) J) q =
        r.coframe q * (A * r.frame q) from rfl]
    simp only [mul_assoc]
    rw [← mul_assoc (r'.frame q), h', one_mul, ← mul_assoc (r.frame q), h, one_mul]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hS hr in
/-- Near the points the tilted structure is the scaled one at one. -/
theorem IsSpliceCutoff.lead_eq_of_one {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) (h1 : χ q = 1) :
    lead (tiltedRep χ r' J τ) (Scaling.scaledPath (fun _ _ => τ) J) q =
      lead r' (Scaling.scaledPath (fun _ _ => (1 : ℝ)) J) q := by
  rw [lead_tiltedRep hJ hr' hχ.cutoff hτ hq, h1, one_mul, add_sub_cancel]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hS hr in
/-- Near the points the potential is unchanged. -/
theorem IsSpliceCutoff.sumPotential_eventually_eq (k : Fin n) :
    ∀ᶠ q in 𝓝[HeegaardFloer.strip] p k, ∀ τ ∈ Icc (0 : ℝ) 1,
      sumPotential χ M r' J τ q = r'.potential q := by
  filter_upwards [self_mem_nhdsWithin, (hχ.eventually_one k).filter_mono nhdsWithin_le_nhds]
    with q hq h1 τ hτ
  rw [sumPotential, hχ.lead_eq_of_one hJ hr' hτ hq h1, sub_self, zero_mul, zero_mul, sub_zero]

omit hr in
/-- The new potential is smooth. -/
theorem IsSpliceCutoff.contDiffOn_sumPotential {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (sumPotential χ M r' J τ) HeegaardFloer.strip := by
  intro q hq
  have hB := hr'.2.2.2.1 q hq
  by_cases hp : q ∈ range p
  · obtain ⟨k, rfl⟩ := hp
    have h := hχ.sumPotential_eventually_eq hJ hr' k
    exact hB.congr_of_eventuallyEq (h.mono fun q hq => hq τ hτ)
      (h.self_of_nhdsWithin hq τ hτ)
  have hA := ((hasUniformDerivBounds_coefficients (isOver_tiltedRep hJ hr' hχ.cutoff hτ)
    (hJ.scaled hτ).1).1.1 ()).of_le (le_refl (∞ : WithTop ℕ∞)) q hq
  have hA₁ := ((hasUniformDerivBounds_coefficients hr'
    (hJ.scaled (right_mem_Icc.2 zero_le_one)).1).1.1 ()).of_le (le_refl (∞ : WithTop ℕ∞)) q hq
  have hM := ((hS.contDiffOn.fderivWithin (m := ∞) uniqueDiffOn_strip (by simp)).clm_apply
    (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))) q hq
  obtain ⟨u, hu⟩ := ContinuousLinearMap.isUnit_iff_bijective.2 (hS.bijective q hq hp)
  have hI := u.contDiffAt_ringInverse (n := ∞)
  rw [hu] at hI
  exact hB.sub (((hA.sub hA₁).clm_comp hM).clm_comp
    (hI.comp_contDiffWithinAt q (hS.contDiffOn q hq)))

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hJ hS in
/-- Late the correction tends to zero. -/
theorem IsSpliceCutoff.exists_endLimit_derivMul {σ : ℤˣ} (he : r.HasEnd z σ)
    (he' : r'.HasEnd z σ) :
    EndLimit (fun q => fderivWithin ℝ M HeegaardFloer.strip q (0, 1) * Ring.inverse (M q))
      (fun _ => 0) σ := by
  obtain ⟨L, hLu, hL⟩ := hχ.exists_endLimit hr hr' he he'
  exact ((hL.fderivWithin_apply (0, 1)).mul (hL.inverse hLu)).congr_limit fun s _ => by simp

/-- **The tilted sum** is over the class. -/
theorem IsSpliceCutoff.isOver_sumTiltedRep {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (sumTiltedRep χ M r' J τ).IsOver φ' := by
  have ht := isOver_tiltedRep hJ hr' hχ.cutoff hτ
  have hend : ∀ {z : X} {σ : ℤˣ}, r.HasEnd z σ → r'.HasEnd z σ →
      (tiltedRep χ r' J τ).HasEnd z σ → (sumTiltedRep χ M r' J τ).HasEnd z σ := by
    intro z σ he he' het
    obtain ⟨R, l, hR, hl, hm, hf, hp⟩ := exists_rep_end ht het
    obtain ⟨a, ha⟩ := exists_endLimit_lead ht het (hJ.scaled hτ).1
    obtain ⟨a', ha'⟩ := exists_endLimit_lead hr' he' (hJ.scaled (right_mem_Icc.2 zero_le_one)).1
    refine hasEnd_of_endLimits hR hl hm hf ?_
    have h := ((hp.prodMk ((ha.prodMk ha').prodMk
      (hχ.exists_endLimit_derivMul hr hr' he he'))).comp_contDiff
      (Φ := fun w : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
          ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) =>
        w.1 - (w.2.1.1 - w.2.1.2) * w.2.2)
      (contDiff_fst.sub (((contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).sub
        (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))).clm_comp
          (contDiff_snd.comp contDiff_snd)))).congr (g := (sumTiltedRep χ M r' J τ).potential)
      (T₀ := 0) fun q _ _ => ?_
    · exact h.congr_limit fun s _ => by simp
    · show sumPotential χ M r' J τ q = r'.potential q - _
      rw [sumPotential, mul_assoc]
  exact ⟨ht.1, ht.2.1, ht.2.2.1, hχ.contDiffOn_sumPotential hJ hS hr' hτ, ht.2.2.2.2.1,
    hend hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1 ht.2.2.2.2.2.1,
    hend hr.2.2.2.2.2.2 hr'.2.2.2.2.2.2 ht.2.2.2.2.2.2⟩

omit hS hr in
/-- Along the scaling the structures in the tilted frames are continuous and bounded. -/
theorem IsSpliceCutoff.lead_family {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hθm : ∀ τ, θ τ ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) =>
        lead (tiltedRep χ r' J (θ a.1)) (Scaling.scaledPath (fun _ _ => θ a.1) J) a.2)
      (Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip) ∧
    ∃ C, 0 ≤ C ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ HeegaardFloer.strip,
      ‖lead (tiltedRep χ r' J (θ τ)) (Scaling.scaledPath (fun _ _ => θ τ) J) q -
        lead r' (Scaling.scaledPath (fun _ _ => (1 : ℝ)) J) q‖ ≤ C := by
  have hc := isContinuousFamily_tiltedRep hJ hr' hχ.cutoff hθ hθm
  have hover : ∀ τ ∈ Icc (0 : ℝ) 1, (tiltedRep χ r' J (θ τ)).IsOver φ' := fun τ _ =>
    isOver_tiltedRep hJ hr' hχ.cutoff (hθm τ)
  have hcoef : ∀ z : X, ContinuousOn (fun a : ℝ × (ℝ × (Fin d → ℂ)) =>
      coefficients (Scaling.scaledPath (fun _ _ => θ a.1) J) z a.2)
        (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)) := fun z =>
    continuousOn_coefficients_scaled (P := ℝ) (K := Icc (0 : ℝ) 1) (J := fun _ => J) (c := θ)
      continuousOn_const (fun _ _ => hJ) hθ.continuousOn (fun τ _ => hθm τ) z
  have hid : ContinuousOn (fun τ : ℝ => τ) (Icc (0 : ℝ) 1) := continuousOn_id
  have hidm : MapsTo (fun τ : ℝ => τ) (Icc (0 : ℝ) 1) (Icc 0 1) := mapsTo_id _
  have hl := continuousOn_lead_family (r := fun τ => tiltedRep χ r' J (θ τ))
    (J := fun τ => Scaling.scaledPath (fun _ _ => θ τ) J) hid hidm hover hc hcoef
  refine ⟨hl, ?_⟩
  obtain ⟨C, hC0, hC⟩ := (isSupContinuous_lead (r := fun τ => tiltedRep χ r' J (θ τ))
    (J := fun τ => Scaling.scaledPath (fun _ _ => θ τ) J) hid hidm
    hover hc hcoef isCompact_Icc).exists_bound isCompact_Icc fun τ hτ => by
      obtain ⟨C, hC⟩ := (hasUniformDerivBounds_coefficients (hover τ hτ)
        (hJ.scaled (hθm τ)).1).1.2 0 le_top
      exact ⟨C, fun q hq => by simpa using hC () q hq⟩
  obtain ⟨C₁, hC₁⟩ := (hasUniformDerivBounds_coefficients hr'
    (hJ.scaled (right_mem_Icc.2 zero_le_one)).1).1.2 0 le_top
  exact ⟨C + |C₁|, by positivity, fun τ hτ q hq => (norm_sub_le _ _).trans
    (add_le_add (hC τ hτ q hq) (((by simpa using hC₁ () q hq : _ ≤ C₁)).trans (le_abs_self _)))⟩

omit hS in
/-- The tilted sums settle uniformly. -/
theorem IsSpliceCutoff.hasUniformEnd_sumTiltedRep {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hθm : ∀ τ, θ τ ∈ Icc (0 : ℝ) 1) {σ : ℤˣ} (he : r.HasEnd z σ) (he' : r'.HasEnd z σ) :
    StripRep.HasUniformEnd (fun τ => sumTiltedRep χ M r' J (θ τ)) z σ := by
  obtain ⟨-, C, hC0, hC⟩ := hχ.lead_family hJ hr' hθ hθm
  obtain ⟨R₀, l, hR, -, hm, hf, hp⟩ := exists_rep_end hr' he'
  obtain ⟨R₁, hR₁⟩ := exists_late_tiltedRep (r := r') (J := J) hχ.cutoff σ
  refine hasUniformEnd_of_near (a := extChartAt 𝓘(ℝ, Fin d → ℂ) z z) (l := l)
    (m := fun s => Ring.inverse (l s) * derivWithin l (Icc 0 1) s) fun ε hε => ?_
  obtain ⟨T, hT⟩ := hm.exists_norm_sub_le hε
  obtain ⟨T', hT'⟩ := hf.exists_norm_sub_le hε
  obtain ⟨T'', hT''⟩ := hp.exists_norm_sub_le (half_pos hε)
  obtain ⟨T₃, hT₃⟩ := (hχ.exists_endLimit_derivMul hr hr' he he').exists_norm_sub_le
    (show 0 < ε / 2 / (C + 1) by positivity)
  refine ⟨max (max R₁ R₀) (max (max T T') (max T'' T₃)), fun τ hτ q hq hqR => ?_⟩
  simp only [max_le_iff] at hqR
  obtain ⟨-, -, e2, -⟩ := hR₁ (θ τ) q hqR.1.1
  refine ⟨hR q hq hqR.1.2, hT q hq hqR.2.1.1, ?_, ?_⟩
  · have e : (sumTiltedRep χ M r' J (θ τ)).frameInChart z q = r'.frameInChart z q := by
      rw [frameInChart_eq, frameInChart_eq]
      exact congrArg (ContinuousLinearMap.comp _) e2
    rw [e]
    exact hT' q hq hqR.2.1.2
  · have h3 := hT₃ q hq hqR.2.2.2
    rw [sub_zero] at h3
    have h2 := hT'' q hq hqR.2.2.1
    show ‖sumPotential χ M r' J (θ τ) q - _‖ ≤ ε
    rw [sumPotential, sub_right_comm, mul_assoc]
    have h4 := (norm_mul_le _ _).trans
      (mul_le_mul ((hC τ hτ q hq).trans (le_add_of_nonneg_right zero_le_one)) h3 (norm_nonneg _)
        (by positivity))
    rw [mul_div_cancel₀ _ (by positivity)] at h4
    exact (norm_sub_le _ _).trans ((add_le_add h2 h4).trans_eq (add_halves ε))

/-- **The family of tilted sums** is continuous. -/
theorem IsSpliceCutoff.isContinuousFamily_sumTiltedRep {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hθm : ∀ τ, θ τ ∈ Icc (0 : ℝ) 1) :
    StripRep.IsContinuousFamily (fun τ => sumTiltedRep χ M r' J (θ τ)) x y := by
  refine ⟨(isContinuousFamily_tiltedRep hJ hr' hχ.cutoff hθ hθm).1, fun a ha => ?_,
    hχ.hasUniformEnd_sumTiltedRep hJ hr hr' hθ hθm hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1,
    hχ.hasUniformEnd_sumTiltedRep hJ hr hr' hθ hθm hr.2.2.2.2.2.2 hr'.2.2.2.2.2.2⟩
  have hsnd : ContinuousWithinAt (fun b : ℝ × ℝ × ℝ => b.2)
      (Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip) a := continuous_snd.continuousWithinAt
  have hmaps : MapsTo (fun b : ℝ × ℝ × ℝ => b.2) (Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip)
      HeegaardFloer.strip := fun b hb => hb.2
  have hB : ContinuousWithinAt (fun b : ℝ × ℝ × ℝ => r'.potential b.2)
      (Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip) a :=
    (hr'.2.2.2.1.continuousOn a.2 ha.2).comp hsnd hmaps
  show ContinuousWithinAt (fun b : ℝ × ℝ × ℝ => sumPotential χ M r' J (θ b.1) b.2) _ a
  by_cases hp : a.2 ∈ range p
  · obtain ⟨k, hk⟩ := hp
    have h := (hχ.sumPotential_eventually_eq hJ hr' k)
    rw [hk] at h
    have h' : ∀ᶠ b : ℝ × ℝ × ℝ in 𝓝[Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip] a,
        ∀ τ ∈ Icc (0 : ℝ) 1, sumPotential χ M r' J τ b.2 = r'.potential b.2 :=
      (hsnd.tendsto_nhdsWithin hmaps).eventually h
    exact hB.congr_of_eventuallyEq (h'.mono fun b hb => hb _ (hθm b.1))
      (h.self_of_nhdsWithin ha.2 _ (hθm a.1))
  obtain ⟨u, hu⟩ := ContinuousLinearMap.isUnit_iff_bijective.2 (hS.bijective a.2 ha.2 hp)
  have hI : ContinuousWithinAt (fun b : ℝ × ℝ × ℝ => Ring.inverse (M b.2))
      (Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip) a := by
    have h := u.continuousAt_ringInverse
    rw [hu] at h
    exact ContinuousAt.comp_continuousWithinAt (f := fun b : ℝ × ℝ × ℝ => M b.2) (x := a) h
      ((hS.contDiffOn.continuousOn a.2 ha.2).comp hsnd hmaps)
  have hA₁ : ContinuousWithinAt (fun b : ℝ × ℝ × ℝ =>
      lead r' (Scaling.scaledPath (fun _ _ => (1 : ℝ)) J) b.2)
      (Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip) a :=
    (((hasUniformDerivBounds_coefficients hr'
      (hJ.scaled (right_mem_Icc.2 zero_le_one)).1).1.1 ()).continuousOn a.2 ha.2).comp hsnd hmaps
  have hMt : ContinuousWithinAt (fun b : ℝ × ℝ × ℝ =>
      fderivWithin ℝ M HeegaardFloer.strip b.2 (0, 1))
      (Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip) a :=
    (((hS.contDiffOn.fderivWithin (m := ∞) uniqueDiffOn_strip (by simp)).clm_apply
      (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).continuousOn a.2 ha.2).comp hsnd hmaps
  exact hB.sub (((((hχ.lead_family hJ hr' hθ hθm).1 a ha).sub hA₁).clm_comp hMt).clm_comp hI)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **Along the scaling the field carries operator to operator.** -/
theorem IsSpliceCutoff.isZeroMap {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsZeroMap ((tiltedRep χ r J τ).operator (Scaling.scaledPath (fun _ _ => τ) J))
      ((sumTiltedRep χ M r' J τ).operator (Scaling.scaledPath (fun _ _ => τ) J)) M p v := by
  have hb := hχ.hasBoundedDeriv hS hr hr'
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨hS.contDiffOn, fun f hf => clm_apply_mem_stripTargets hb hf, fun u hu =>
    ⟨clm_apply_mem_stripTargets hb hu.1, fun t => ⟨hχ.map_real hr hr' (Or.inl rfl) t (hu.2 t).1,
      hχ.map_real hr hr' (Or.inr rfl) t (hu.2 t).2⟩⟩, hS.injective, hχ.interior, hS.bijective,
    hS.surjective, hS.eq_zero_iff, fun ξ hξ => funext fun q => ?_⟩
  refine (congrFun (congrFun (operator_eq_fieldOperator _ _) _) q).trans (Eq.trans ?_
    (congrArg (M q) (congrFun (congrFun (operator_eq_fieldOperator _ _) _) q)).symm)
  show fieldOperator (lead (tiltedRep χ r' J τ) (Scaling.scaledPath (fun _ _ => τ) J))
      (sumPotential χ M r' J τ) (fieldMul M ξ) q =
    M q (fieldOperator (lead (tiltedRep χ r J τ) (Scaling.scaledPath (fun _ _ => τ) J))
      r.potential ξ q)
  by_cases hq : q ∈ HeegaardFloer.strip
  swap
  · rw [fieldOperator_of_notMem _ _ _ hq, fieldOperator_of_notMem _ _ _ hq, map_zero]
  have hD : fieldOperator (lead r' J) r'.potential (fieldMul M ξ) q =
      M q (fieldOperator (lead r J) r.potential ξ q) :=
    (congrFun (congrFun (operator_eq_fieldOperator r' J) _) q).symm.trans
      ((congrFun (hS.operator_comp ξ hξ) q).trans
        (congrArg (M q) (congrFun (congrFun (operator_eq_fieldOperator r J) ξ) q)))
  simp only [fieldOperator_apply _ _ _ hq] at hD ⊢
  set E := lead (tiltedRep χ r' J τ) (Scaling.scaledPath (fun _ _ => τ) J) q -
    lead r' (Scaling.scaledPath (fun _ _ => (1 : ℝ)) J) q with hE
  have hone : ∀ r₀ : StripRep d X,
      lead r₀ (Scaling.scaledPath (fun _ _ => (1 : ℝ)) J) q = lead r₀ J q :=
    fun r₀ => lead_scaledPath_one hJ r₀ hq
  set Mt := fderivWithin ℝ M HeegaardFloer.strip q (0, 1) with hMt
  have hdiff : DifferentiableWithinAt ℝ M HeegaardFloer.strip q :=
    (hS.contDiffOn q hq).differentiableWithinAt (by simp)
  have hξd : DifferentiableWithinAt ℝ ξ HeegaardFloer.strip q :=
    (hξ.1.2.1 q hq).differentiableWithinAt (by simp)
  have hprod : fderivWithin ℝ (fieldMul M ξ) HeegaardFloer.strip q (0, 1) =
      M q (fderivWithin ℝ ξ HeegaardFloer.strip q (0, 1)) + Mt (ξ q) := by
    rw [show fieldMul M ξ = fun w => M w (ξ w) from rfl,
      fderivWithin_clm_apply (uniqueDiffOn_strip q hq) hdiff hξd]
    simp [hMt]
  have hEM : E * Mt * Ring.inverse (M q) * M q = E * Mt := by
    by_cases h1' : χ q = 1
    · rw [hE, hχ.lead_eq_of_one hJ hr' hτ hq h1']
      simp
    · rw [mul_assoc, Ring.inverse_mul_cancel _ (hχ.isUnit hS hq h1'), mul_one]
  have hcomm : E * M q = M q * (lead (tiltedRep χ r J τ) (Scaling.scaledPath (fun _ _ => τ) J) q -
      lead r J q) := by
    have hc₀ : lead r' J q * M q = M q * lead r J q :=
      ContinuousLinearMap.ext fun w => (hS.map_complexStructure q hq w).symm
    rw [hE, sub_mul, mul_sub, hχ.lead_mul hJ hS hr hr' hτ hq, hone r', hc₀]
  have hD' : fderivWithin ℝ (fieldMul M ξ) HeegaardFloer.strip q (1, 0) +
      lead r' J q (fderivWithin ℝ (fieldMul M ξ) HeegaardFloer.strip q (0, 1)) +
      r'.potential q (fieldMul M ξ q) =
      M q (fderivWithin ℝ ξ HeegaardFloer.strip q (1, 0) +
        lead r J q (fderivWithin ℝ ξ HeegaardFloer.strip q (0, 1)) + r.potential q (ξ q)) := hD
  have k1 := DFunLike.congr_fun hEM (ξ q)
  have k2 := DFunLike.congr_fun hcomm (fderivWithin ℝ ξ HeegaardFloer.strip q (0, 1))
  simp only [sumPotential, ← hE, ← hMt, hprod, fieldMul_apply, map_add,
    sub_apply, mul_apply_eq_comp] at hD' k1 k2 ⊢
  rw [hE] at k1 k2 ⊢
  simp only [hone, sub_apply, map_sub] at hD' k1 k2 ⊢
  linear_combination (norm := module) hD' + k2 - k1

end FloerAnalysis.Orientation
