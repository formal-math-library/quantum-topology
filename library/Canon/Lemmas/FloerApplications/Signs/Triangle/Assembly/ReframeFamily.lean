/-
The moved representatives form a continuous family.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Reframe
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ScaledContinuity
import Canon.Lemmas.FloerApplications.Signs.Triangle.Family.Segment
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.ScaledBound

/-!
# The moved representatives as a continuous family

For a tamed family the scalings are continuous in all variables, and the representatives moved
with them by a change of frame vary continuously, uniformly up to the three ends: there the
potential moves by a bounded field times the derivative in time of the change, which dies out.

## Main results

* `FarFloer.Signs.IsTamedTriangleFamily.continuousOn_coefficients_scalingPath`: the scalings in
  charts.
* `FarFloer.Signs.isContinuousTriangleFamily_movedTriangleRep`: the family.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerRep scaleBy IsOverTriangle
  triangleOperator triangleSections IsContinuousTriangleFamily HasUniformStructure cornerDerivative)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}
  {r r' : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- A bounded field times the derivative in time of a field with a limit dies out uniformly. -/
theorem exists_norm_mul_fderivWithin_le {f : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {A C D : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {a c c' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ}
    (hf : ∃ M R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ strip, R ≤ ((σ : ℤ) : ℝ) * q.2 → ‖f τ q‖ ≤ M)
    (hA : EndLimit A a σ) (hC : EndLimit C c σ) (hD : EndLimit D c' σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ strip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      ‖D q * ((f τ q - A q) * fderivWithin ℝ C strip q (0, 1))‖ ≤ ε := by
  obtain ⟨M, R₀, hM⟩ := hf
  obtain ⟨R₁, hR₁⟩ := hA.exists_norm_sub_le one_pos
  obtain ⟨R₂, hR₂⟩ := hD.exists_norm_sub_le one_pos
  obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn hA.contDiffOn_limit.continuousOn
  obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn hD.contDiffOn_limit.continuousOn
  set B := (|Md| + 1) * (|M| + (|Ma| + 1))
  have hB : 0 < B := by positivity
  obtain ⟨R₃, hR₃⟩ := (hC.fderivWithin_apply (0, 1)).exists_norm_sub_le (div_pos hε hB)
  refine ⟨max (max R₀ R₁) (max R₂ R₃), fun τ hτ q hq hqR => ?_⟩
  simp only [max_le_iff] at hqR
  have h₀ : ‖f τ q - A q‖ ≤ |M| + (|Ma| + 1) := by
    have := norm_le_norm_add_norm_sub' (A q) (a q.1)
    linarith [norm_sub_le (f τ q) (A q), hM τ hτ q hq hqR.1.1, le_abs_self M,
      hR₁ q hq hqR.1.2, hMa q.1 hq.1, le_abs_self Ma]
  have h₁ : ‖D q‖ ≤ |Md| + 1 := by
    have := norm_le_norm_add_norm_sub' (D q) (c' q.1)
    linarith [hR₂ q hq hqR.2.1, hMd q.1 hq.1, le_abs_self Md]
  have h₂ : ‖fderivWithin ℝ C strip q (0, 1)‖ ≤ ε / B := by
    have h := hR₃ q hq hqR.2.2
    rwa [show ((0 : ℝ), (1 : ℝ)).1 • derivWithin c (Icc 0 1) q.1 = 0 by
        ext w : 1
        simp,
      sub_zero] at h
  calc ‖D q * ((f τ q - A q) * fderivWithin ℝ C strip q (0, 1))‖
      ≤ ‖D q‖ * (‖f τ q - A q‖ * ‖fderivWithin ℝ C strip q (0, 1)‖) :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (|Md| + 1) * ((|M| + (|Ma| + 1)) * (ε / B)) := by gcongr
    _ = ε := by
      rw [← mul_assoc]
      exact mul_div_cancel₀ ε hB.ne'

namespace IsTamedTriangleFamily

variable (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
include hK

/-- **The scalings in charts** are continuous in all variables. -/
theorem continuousOn_coefficients_scalingPath (x₀ : X) :
    ContinuousOn (fun a : ℝ × ((ℝ × ℝ) × (Fin d → ℂ)) =>
      coefficients (fun _ => Signs.scalingPath K a.1 (stripPoint a.2.1)) x₀ (0, a.2.2))
      (Icc 0 1 ×ˢ (triangleStrip ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := by
  intro a ha
  have hval := fun (b : ℝ × ((ℝ × ℝ) × (Fin d → ℂ))) (hb : b ∈ Icc (0 : ℝ) 1 ×ˢ
      (triangleStrip ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) =>
    have hu := hK.isUnit hb.2.1 ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm b.2.2) hb.1
    Scaling.coefficients_scaledPath (J := fun _ => K (stripPoint b.2.1)) (ρ := fun _ _ => b.1) x₀
      (s := 0) hb.2.2 hu.1 hu.2
  have heq : ∀ b ∈ Icc (0 : ℝ) 1 ×ˢ
      (triangleStrip ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target),
      coefficients (fun _ => Signs.scalingPath K b.1 (stripPoint b.2.1)) x₀ (0, b.2.2) =
        Scaling.scaleToI b.1 (coefficients (fun _ => K (stripPoint b.2.1)) x₀ (0, b.2.2)) := by
    intro b hb
    refine Eq.trans ?_ (hval b hb).2.2
    unfold Signs.scalingPath
    split
    · next h =>
      simp only [h, coefficients]
      congr 2
      exact (hK.scaledFamily_one_apply hb.2.1 _).symm
    · rfl
  refine (ContinuousAt.comp_continuousWithinAt
    (g := fun w : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => Scaling.scaleToI w.1 w.2)
    (f := fun b : ℝ × ((ℝ × ℝ) × (Fin d → ℂ)) =>
      (b.1, coefficients (fun _ => K (stripPoint b.2.1)) x₀ (0, b.2.2)))
    (Scaling.contDiffAt_scaleToI (hval a ha).1 (hval a ha).2.1 (n := 0)).continuousAt
    (continuous_fst.continuousWithinAt.prodMk
      (((hK.contDiffOn x₀).continuousOn.comp continuous_snd.continuousOn
        fun b hb => hb.2) a ha))).congr heq (heq a ha)

end IsTamedTriangleFamily

variable (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ)
  (hr' : IsOverTriangle r' K ψ) (hm : ∀ p ∈ triangleStrip, r'.map p = r.map p)
  (hop : ∀ ξ ∈ triangleSections d, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    triangleOperator r' K (r.reframe r' 0 ξ) p = r.reframe r' 0 (triangleOperator r K ξ) p)
include hK hr hr' hm

/-- The potential of the moved representatives is continuous in all variables. -/
theorem continuousOn_movedTriangleRep_potential :
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) => (movedTriangleRep r r' K a.1).potential a.2)
      (Icc 0 1 ×ˢ triangleStrip) := by
  have hm' : ∀ p ∈ triangleStrip, r.map p = r'.map p := fun p hp => (hm p hp).symm
  have hsnd : MapsTo (fun a : ℝ × (ℝ × ℝ) => a.2) (Icc (0 : ℝ) 1 ×ˢ triangleStrip) triangleStrip :=
    fun a ha => ha.2
  have lift : ∀ {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ContinuousOn f triangleStrip →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => f a.2) (Icc 0 1 ×ˢ triangleStrip) :=
    fun h => h.comp continuous_snd.continuousOn hsnd
  have hA := hK.continuousOn_frameStructure_scaled hr'
  have hC := lift (contDiffOn_frameChange_zero (isFramedOn_triangle hr) (isFramedOn_triangle hr')
    hm).continuousOn
  have hD := lift (contDiffOn_frameChange_zero (isFramedOn_triangle hr') (isFramedOn_triangle hr)
    hm').continuousOn
  have hT : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => movedTerm r r' K a.1 a.2)
      (Icc 0 1 ×ˢ triangleStrip) :=
    (hA.mul (lift (contDiffOn_fderivWithin_frameChange hr hr' hm (0, 1)).continuousOn)).add
      ((continuousOn_scaledTriangleRep_potential (r := fun _ : ℝ => r') (K := fun _ => K)
        (t := fun τ => τ) (lift hr'.2.2.2.1.continuousOn)
        (lift (hK.contDiffOn_frameStructure hr').continuousOn) hA).mul hC)
  exact (lift hr.2.2.2.1.continuousOn).add (hD.mul (hT.sub (hT.comp
    (f := fun a : ℝ × (ℝ × ℝ) => ((1 : ℝ), a.2)) (by fun_prop)
    fun a ha => ⟨right_mem_Icc.2 zero_le_one, ha.2⟩)))

include hop

/-- **The moved representatives** of the scalings form a continuous family. -/
theorem isContinuousTriangleFamily_movedTriangleRep :
    IsContinuousTriangleFamily (movedTriangleRep r r' K) (scalingPath K) x y v := by
  obtain ⟨hS, hSc⟩ := hK.hasUniformStructure_scaledFamily hr
  obtain ⟨M, -, hM⟩ := hK.exists_bound_scaled hr'
  obtain ⟨hA, a, ha⟩ := hK.exists_endLimit_frameStructure hr'
  obtain ⟨hcs, hcm⟩ := hK.hasUniformStructure_scaledFamily hr
  have hm' : ∀ p ∈ triangleStrip, r.map p = r'.map p := fun p hp => (hm p hp).symm
  obtain ⟨hu, hf, hsm, hpot, hedge, hx, hv, hy⟩ := id hr
  -- the structures
  have hstr : ∀ {e : ℝ × ℝ → ℝ × ℝ} {σ : ℤˣ},
      (∀ q ∈ strip, 1 ≤ ((σ : ℤ) : ℝ) * q.2 → e q ∈ triangleStrip) →
      HasUniformStructure (fun _ => r) (fun c => scaledFamily c K) e σ →
      HasUniformStructure (movedTriangleRep r r' K) (scalingPath K) e σ := by
    intro e σ he h ε hε
    obtain ⟨R, hR⟩ := h ε hε
    refine ⟨max R 1, fun τ hτ s hs t t' ht ht' => ?_⟩
    have e₁ : ∀ {u : ℝ}, max R 1 ≤ ((σ : ℤ) : ℝ) * u →
        ContactIndependence.frameStructure (movedTriangleRep r r' K τ) (scalingPath K τ)
            (e (s, u)) = ContactIndependence.frameStructure r (scaledFamily τ K) (e (s, u)) :=
      fun hu => hK.frameStructure_scalingPath (movedTriangleRep r r' K τ)
        (he _ ⟨hs, mem_univ _⟩ ((le_max_right _ _).trans hu)) τ
    rw [e₁ ht, e₁ ht']
    exact hR τ hτ s hs t t' ((le_max_left _ _).trans ht) ((le_max_left _ _).trans ht')
  have hid : ∀ {σ : ℤˣ}, ∀ q ∈ strip, 1 ≤ ((σ : ℤ) : ℝ) * q.2 → q ∈ triangleStrip :=
    fun {σ} q hq h1 => ⟨hq, fun h => by
      rw [mem_singleton_iff.1 h] at h1
      norm_num at h1⟩
  -- an end where the potential moves by a term that dies out
  have hend : ∀ {R : ℝ → StripRep d X} {q₀ : StripRep d X} {z : X} {σ : ℤˣ}
      {E : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {T : ℝ},
      q₀.HasEnd z σ → (∀ τ, (R τ).map = q₀.map) →
      (∀ τ, (R τ).frameInChart z = q₀.frameInChart z) →
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ strip, T ≤ ((σ : ℤ) : ℝ) * q.2 →
        (R τ).potential q = q₀.potential q + E τ q) →
      (∀ ε > 0, ∃ N : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ strip, N ≤ ((σ : ℤ) : ℝ) * q.2 →
        ‖E τ q‖ ≤ ε) →
      StripRep.HasUniformEnd R z σ := by
    intro R q₀ z σ E T he hmap hfr hp hE
    refine hasUniformEnd_of_close (hasUniformEnd_const_of_hasEnd he) fun ε hε => ?_
    obtain ⟨l, l', -, -, ⟨N₀, hN₀⟩, hlm, -, -⟩ := he
    obtain ⟨N₁, hN₁⟩ := exists_norm_sub_le_of_convergesAtEnd hlm hε
    obtain ⟨N₂, hN₂⟩ := hE ε hε
    refine ⟨max (max N₀ N₁) (max N₂ T), fun τ hτ p hp' hpR => ?_⟩
    simp only [max_le_iff] at hpR
    rw [hmap τ, hfr τ, hp τ hτ p hp' hpR.2.2, sub_self, norm_zero, add_sub_cancel_left]
    exact ⟨hN₀ p hp' hpR.1.1, hN₁ p hp' hpR.1.2, hε.le, hN₂ τ hτ p hp' hpR.2.1⟩
  have hout : ∀ {σ : ℤˣ} {z : X}, r.HasEnd z σ → r'.HasEnd z σ →
      StripRep.HasUniformEnd (movedTriangleRep r r' K) z σ := fun {σ z} he he' => by
    obtain ⟨a₁, ha₁⟩ := hA σ
    have hS := endRegion_subset_triangleStrip σ
    obtain ⟨l, hl⟩ := exists_endLimit_frameChange hS (isFramedOn_triangle hr)
      (isFramedOn_triangle hr') hm he he'
    obtain ⟨l', hl'⟩ := exists_endLimit_frameChange hS (isFramedOn_triangle hr')
      (isFramedOn_triangle hr) hm' he' he
    refine hend (T := 1) (E := fun τ q => frameChange r' r 0 q *
      ((ContactIndependence.frameStructure r' (scaledFamily τ K) q -
          ContactIndependence.frameStructure r' K q) *
        fderivWithin ℝ (frameChange r r' 0) strip q (0, 1))) he (fun _ => rfl) (fun _ => rfl)
      (fun τ _ q hq hT => ?_) fun ε hε => exists_norm_mul_fderivWithin_le
        ⟨M, 1, fun τ hτ q hq h1 => hM τ hτ q (hid q hq h1)⟩ ha₁ hl hl' hε
    refine movedTriangleRep_potential_outer hK τ (hid q hq hT) ?_
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hT <;>
      first | exact hT.trans (le_abs_self _) | exact le_abs.2 (Or.inr (by linarith))
  refine ⟨hsm.continuousOn.comp continuous_snd.continuousOn fun a ha => ha.2,
    continuousOn_movedTriangleRep_potential hK hr hr' hm, hout hx hr'.2.2.2.2.2.1,
    hout hv hr'.2.2.2.2.2.2.1, ?_, hstr hid (hcs (-1)), hstr hid (hcs 1),
    hstr (fun q hq h1 => (cornerPoint_mem hq (by simp at h1; linarith)).1) hcm⟩
  have hfr := isFramedOn_cornerRep hr
  have hfr' := isFramedOn_cornerRep hr'
  have hmc : ∀ q ∈ endRegion (-1) 1, (cornerRep r' K).map q = (cornerRep r K).map q :=
    fun q hq => hm _ (cornerPoint_mem_of_endRegion hq).1
  obtain ⟨l, hl⟩ := exists_endLimit_frameChange Subset.rfl hfr hfr' hmc hy hr'.2.2.2.2.2.2.2
  obtain ⟨l', hl'⟩ := exists_endLimit_frameChange Subset.rfl hfr' hfr
    (fun q hq => (hmc q hq).symm) hr'.2.2.2.2.2.2.2 hy
  have e : ∀ r r' : StripRep d X, frameChange (cornerRep r K) (cornerRep r' K) 0 =
      fun q => frameChange r r' 0 (cornerPoint q) := fun r r' => by
    simp only [frameChange_zero_eq]
    rfl
  rw [e] at hl hl'
  have hcr := fun τ => cornerRep_map_frameInChart_congr K (scalingPath K τ) (r := r)
    (q := movedTriangleRep r r' K τ) (by unfold movedTriangleRep StripRep.map; rfl)
    (by unfold movedTriangleRep StripRep.frame; rfl) y
  refine hend (T := 2) (E := fun τ q => frameChange r' r 0 (cornerPoint q) *
    ((ContactIndependence.frameStructure r' (scaledFamily τ K) (cornerPoint q) -
        ContactIndependence.frameStructure r' K (cornerPoint q)) *
      fderivWithin ℝ (fun a => frameChange r r' 0 (cornerPoint a)) strip q (0, 1))) hy
    (fun τ => (hcr τ).1) (fun τ => (hcr τ).2) (fun τ hτ q hq hT => ?_)
    fun ε hε => exists_norm_mul_fderivWithin_le ⟨M, 1, fun τ hτ q hq h1 =>
      hM τ hτ _ (cornerPoint_mem hq (by simp at h1; linarith)).1⟩ ha hl hl' hε
  have h2 : q.2 ≤ -2 := by simp at hT; linarith
  rw [← cornerRep_movedTriangleRep_potential hK hr hr' hm hop hq h2 hτ]
  show scaleBy _ _ * _ = scaleBy _ _ * _
  rw [hK.frameStructure_scalingPath _ (cornerPoint_mem hq (by linarith)).1 τ]

end FarFloer.Signs

end
