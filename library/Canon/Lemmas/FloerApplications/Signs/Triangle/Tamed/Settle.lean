/-
Scaled tamed families read in the frames of a continuous family of representatives.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerApplications.Signs.Triangle.Family.ConstantFamily
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Fields
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Uniform

/-!
# Scaled families in the frames of a continuous family

For a continuous family of representatives of tamed families the structures of the scaled
families, read in the frames, are continuous in the parameter, the scaling and the point together,
and settle at the three ends uniformly in the two parameters: late at an end they are a function,
continuous near the limits, of the frame read in the chart at the point of that end and of the
structure.

## Main results

* `FarFloer.Signs.continuousOn_frameStructure_scaledFamily`: continuity in all variables.
* `FarFloer.Signs.exists_settling_frameStructure_scaledFamily`: the three ends.
* `FarFloer.Signs.IsTamedTriangleFamily.isContinuousTriangleFamily_const`: one tamed pair is a
  continuous family.
* `FarFloer.Signs.IsTamedTriangleFamily.hasUniformStructure_scaledFamily`: scaling one tamed pair.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerRep IsOverTriangle
  IsContinuousTriangleFamily HasUniformStructure)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}

/-- A scaled tamed family read in a frame, in a chart. -/
theorem IsTamedTriangleFamily.frameStructure_scaled_eq_chart
    {K K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X}
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K₀ ψ) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) {z : X} (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    let C := coefficients (fun _ => K (stripPoint p)) z
      (0, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p))
    IsUnit (C + Scaling.mulI (Fin d → ℂ)) ∧ IsUnit (1 + c • Scaling.deviation C) ∧
      ContactIndependence.frameStructure r (scaledFamily c K) p =
        Ring.inverse (r.frameInChart z p) * Scaling.scaleToI c C * r.frameInChart z p := by
  intro C
  have hu := hK.isUnit hp ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm
    (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p))) hc
  obtain ⟨h1, h2, h3⟩ := Scaling.coefficients_scaledPath (J := fun _ => K (stripPoint p))
    (ρ := fun _ _ => c) z (s := 0) ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).map_source hz) hu.1 hu.2
  refine ⟨h1, h2, (frameStructure_eq_chart hr hp hz).trans ?_⟩
  rw [← h3]
  rfl

/-- Scaling a structure read in a frame is continuous in the scaling, the frame and the structure
read in it, where it is defined. -/
private theorem continuousAt_scaledConj {c : ℝ} {l C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hl : IsUnit l) (h₁ : IsUnit (C + Scaling.mulI (Fin d → ℂ)))
    (h₂ : IsUnit (1 + c • Scaling.deviation C)) :
    ContinuousAt (fun b : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
        ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =>
      Ring.inverse b.2.1 * Scaling.scaleToI b.1 (b.2.1 * b.2.2 * Ring.inverse b.2.1) * b.2.1)
      (c, l, Ring.inverse l * C * l) := by
  have e : l * (Ring.inverse l * C * l) * Ring.inverse l = C := by
    simp only [← mul_assoc, Ring.mul_inverse_cancel _ hl, one_mul]
    rw [mul_assoc, Ring.mul_inverse_cancel _ hl, mul_one]
  obtain ⟨u, hu⟩ := hl
  have hi : ContinuousAt Ring.inverse l := hu ▸ (u.contDiffAt_ringInverse (n := 0)).continuousAt
  have hs := (Scaling.contDiffAt_scaleToI h₁ h₂ (n := 0)).continuousAt
  have h1 : Continuous fun b : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
      ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => b.2.1 := continuous_fst.comp continuous_snd
  have h2 : ContinuousAt (fun b : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
      ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => Ring.inverse b.2.1)
      (c, l, Ring.inverse l * C * l) :=
    hi.comp_of_eq h1.continuousAt rfl
  have h3 : ContinuousAt (fun b : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
      ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => (b.1, b.2.1 * b.2.2 * Ring.inverse b.2.1))
      (c, l, Ring.inverse l * C * l) :=
    continuous_fst.continuousAt.prodMk
      ((h1.continuousAt.clm_comp (continuous_snd.comp continuous_snd).continuousAt).clm_comp h2)
  have h4 := ContinuousAt.comp_of_eq
    (g := fun w : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => Scaling.scaleToI w.1 w.2) hs h3
    (by simp only [e])
  exact (h2.clm_comp h4).clm_comp h1.continuousAt

variable {r : ℝ → StripRep d X} {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  (hr : ∀ τ ∈ Icc (0 : ℝ) 1,
    IsTamedTriangleFamily Tα Tβ Tγ (K τ) ∧ IsOverTriangle (r τ) (K τ) ψ)
  (hKc : ∀ x₀ : X, ContinuousOn
    (fun a : ℝ × ((ℝ × ℝ) × (Fin d → ℂ)) =>
      coefficients (fun _ => K a.1 (stripPoint a.2.1)) x₀ (0, a.2.2))
    (Icc 0 1 ×ˢ (triangleStrip ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
  (hc : IsContinuousTriangleFamily r K x y v)
include hr hKc hc

/-- **The scaled families in the frames** are continuous in all variables. -/
theorem continuousOn_frameStructure_scaledFamily :
    ContinuousOn (fun a : (ℝ × ℝ) × (ℝ × ℝ) =>
        ContactIndependence.frameStructure (r a.1.1) (scaledFamily a.1.2 (K a.1.1)) a.2)
      ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ triangleStrip) := by
  intro a₀ ha₀
  set S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ triangleStrip
  have hb : ∀ w, ContinuousOn (fun a : (ℝ × ℝ) × (ℝ × ℝ) =>
      (⟨(r a.1.1).map a.2, (r a.1.1).frame a.2 w⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) S := fun w =>
    hc.1.comp (f := fun a : (ℝ × ℝ) × (ℝ × ℝ) => (a.1.1, a.2, w)) (by fun_prop)
      fun a ha => ⟨ha.1.1, ha.2, mem_univ _⟩
  have hm : ContinuousOn (fun a : (ℝ × ℝ) × (ℝ × ℝ) => (r a.1.1).map a.2) S :=
    (FiberBundle.continuous_proj (Fin d → ℂ)
      (TangentSpace 𝓘(ℝ, Fin d → ℂ) : X → Type _)).comp_continuousOn (hb 0)
  set z := (r a₀.1.1).map a₀.2
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z
  set S' := S ∩ (fun a => (r a.1.1).map a.2) ⁻¹' e.source
  have hS' : S' ∈ 𝓝[S] a₀ := inter_mem self_mem_nhdsWithin
    ((hm a₀ ha₀).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source z).mem_nhds (mem_extChartAt_source z)))
  have hz₀ : a₀ ∈ S' := ⟨ha₀, mem_extChartAt_source z⟩
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hS'
  have hN := continuousOn_frameInChart_comp (r := fun a : (ℝ × ℝ) × (ℝ × ℝ) => r a.1.1)
    (q := fun a => a.2) (z := z) (fun w => (hb w).mono inter_subset_left) fun a ha => ha.2
  have hC : ContinuousOn (fun a : (ℝ × ℝ) × (ℝ × ℝ) =>
      coefficients (fun _ => K a.1.1 (stripPoint a.2)) z (0, e ((r a.1.1).map a.2))) S' :=
    (hKc z).comp (f := fun a : (ℝ × ℝ) × (ℝ × ℝ) => (a.1.1, a.2, e ((r a.1.1).map a.2)))
      ((continuous_fst.comp continuous_fst).continuousOn.prodMk (continuous_snd.continuousOn.prodMk
        ((continuousOn_extChartAt z).comp (hm.mono inter_subset_left) fun a ha => ha.2)))
      fun a ha => ⟨ha.1.1.1, ha.1.2, e.map_source ha.2⟩
  obtain ⟨u₁, u₂, -⟩ := (hr a₀.1.1 ha₀.1.1).1.frameStructure_scaled_eq_chart
    (hr a₀.1.1 ha₀.1.1).2 ha₀.2 hz₀.2 ha₀.1.2
  obtain ⟨u, hu⟩ := frameInChart_inverse ((hr a₀.1.1 ha₀.1.1).2.2.1 a₀.2 ha₀.2) hz₀.2
  have hi : ContinuousWithinAt
      (fun a : (ℝ × ℝ) × (ℝ × ℝ) => Ring.inverse ((r a.1.1).frameInChart z a.2)) S' a₀ :=
    (hu ▸ (u.contDiffAt_ringInverse (n := 0)).continuousAt :
      ContinuousAt Ring.inverse ((r a₀.1.1).frameInChart z a₀.2)).comp_continuousWithinAt
        (f := fun a : (ℝ × ℝ) × (ℝ × ℝ) => (r a.1.1).frameInChart z a.2) (hN a₀ hz₀)
  have hs : ContinuousWithinAt (fun a : (ℝ × ℝ) × (ℝ × ℝ) => Scaling.scaleToI a.1.2
      (coefficients (fun _ => K a.1.1 (stripPoint a.2)) z (0, e ((r a.1.1).map a.2)))) S' a₀ :=
    (Scaling.contDiffAt_scaleToI u₁ u₂ (n := 0)).continuousAt.comp_continuousWithinAt
      (f := fun a : (ℝ × ℝ) × (ℝ × ℝ) => (a.1.2,
        coefficients (fun _ => K a.1.1 (stripPoint a.2)) z (0, e ((r a.1.1).map a.2))))
      ((continuous_snd.comp continuous_fst).continuousWithinAt.prodMk (hC a₀ hz₀))
  have heq : ∀ a ∈ S', ContactIndependence.frameStructure (r a.1.1)
      (scaledFamily a.1.2 (K a.1.1)) a.2 = Ring.inverse ((r a.1.1).frameInChart z a.2) *
        Scaling.scaleToI a.1.2
          (coefficients (fun _ => K a.1.1 (stripPoint a.2)) z (0, e ((r a.1.1).map a.2))) *
        (r a.1.1).frameInChart z a.2 := fun a ha =>
    ((hr a.1.1 ha.1.1.1).1.frameStructure_scaled_eq_chart (hr a.1.1 ha.1.1.1).2 ha.1.2 ha.2
      ha.1.1.2).2.2
  exact ((hi.clm_comp hs).clm_comp (hN a₀ hz₀)).congr heq (heq a₀ hz₀)

/-- At an end where the frames in a chart and the structures settle uniformly and each member
has limits, the scaled families settle uniformly in both parameters. -/
theorem exists_settling_scaled_of_end {e : ℝ × ℝ → ℝ × ℝ} {σ : ℤˣ} {z : X}
    (he : ∀ t : ℝ, 1 ≤ ((σ : ℤ) : ℝ) * t → ContinuousOn (fun s => e (s, t)) (Icc 0 1))
    (hem : ∀ q ∈ strip, 1 ≤ ((σ : ℤ) : ℝ) * q.2 → e q ∈ triangleStrip)
    (hu : ∀ ε > 0, ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' →
        (r τ).map (e (s, t)) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source ∧
          ‖(r τ).frameInChart z (e (s, t)) - (r τ).frameInChart z (e (s, t'))‖ < ε)
    (hA : HasUniformStructure r K e σ)
    (hlim : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s) ∧
        Tendsto (fun T => extChartAt 𝓘(ℝ, Fin d → ℂ) z ((r τ).map (e (s, ((σ : ℤ) : ℝ) * T))))
          atTop (𝓝 (extChartAt 𝓘(ℝ, Fin d → ℂ) z z)) ∧
        Tendsto (fun T => (r τ).frameInChart z (e (s, ((σ : ℤ) : ℝ) * T))) atTop (𝓝 (l s)))
    (hJ : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ (T T' : Set X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (R : ℝ),
      IsTamedPath T T' J ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, R ≤ ((σ : ℤ) : ℝ) * t →
        K τ (stripPoint (e (s, t))) = J s) :
    ∀ ε > 0, ∃ R : ℝ, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' →
        ‖ContactIndependence.frameStructure (r w.1) (scaledFamily w.2 (K w.1)) (e (s, t)) -
          ContactIndependence.frameStructure (r w.1) (scaledFamily w.2 (K w.1)) (e (s, t'))‖ <
            ε := by
  have hσ : ∀ T : ℝ, ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * T) = T := fun T => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  set c := extChartAt 𝓘(ℝ, Fin d → ℂ) z
  obtain ⟨R₁, hR₁⟩ := hu 1 one_pos
  have hsrc : ∀ᶠ T in atTop, 1 ≤ T ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      (r τ).map (e (s, ((σ : ℤ) : ℝ) * T)) ∈ c.source ∧
        e (s, ((σ : ℤ) : ℝ) * T) ∈ triangleStrip := by
    filter_upwards [eventually_ge_atTop R₁, eventually_ge_atTop 1] with T hT hT1
    exact ⟨hT1, fun τ hτ s hs => ⟨(hR₁ τ hτ s hs _ (((σ : ℤ) : ℝ) * T) (by rw [hσ]; exact hT)
      (by rw [hσ]; exact hT)).1, hem _ ⟨hs, mem_univ _⟩ (by rw [hσ]; exact hT1)⟩⟩
  choose! l hl using hlim
  have : Nonempty (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) := ⟨fun _ => K 0 0⟩
  choose! T₁ T₂ J R₀ hJt hJe using hJ
  set L : ℝ × ℝ → ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := fun a =>
    (l a.1 a.2, Ring.inverse (l a.1 a.2) * GLUB.flatPath (J a.1) a.2 z * l a.1 a.2)
  -- the frames and the structures tend to their limits uniformly
  have hpair : TendstoUniformlyOn (fun T (a : ℝ × ℝ) =>
      ((r a.1).frameInChart z (e (a.2, ((σ : ℤ) : ℝ) * T)),
        ContactIndependence.frameStructure (r a.1) (K a.1) (e (a.2, ((σ : ℤ) : ℝ) * T)))) L atTop
      (Icc 0 1 ×ˢ Icc 0 1) := by
    refine tendstoUniformlyOn_of_settling (f := fun τ q =>
      ((r τ).frameInChart z (e q), ContactIndependence.frameStructure (r τ) (K τ) (e q)))
      (fun ε hε => ?_) fun τ hτ s hs => ?_
    · obtain ⟨R, hR⟩ := hu ε hε
      obtain ⟨R', hR'⟩ := hA ε hε
      exact ⟨max R R', fun τ hτ s hs t t' ht ht' => max_lt
        (hR τ hτ s hs t t' ((le_max_left _ _).trans ht) ((le_max_left _ _).trans ht')).2
        (hR' τ hτ s hs t t' ((le_max_right _ _).trans ht) ((le_max_right _ _).trans ht'))⟩
    obtain ⟨hlu, hmap, hN⟩ := hl τ hτ s hs
    refine hN.prodMk_nhds ?_
    have hcoef : Tendsto (fun T => coefficients (J τ) z
        (s, c ((r τ).map (e (s, ((σ : ℤ) : ℝ) * T))))) atTop (𝓝 (GLUB.flatPath (J τ) s z)) := by
      rw [← coefficients_self (J τ) z s]
      refine ((contDiffOn_coefficients (hJt τ hτ).1.2 z).continuousOn (s, c z)
        ⟨hs, mem_extChartAt_target z⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨tendsto_const_nhds.prodMk_nhds hmap, hsrc.mono fun T hT =>
            ⟨hs, c.map_source (hT.2 τ hτ s hs).1⟩⟩)
    obtain ⟨u, hu'⟩ := hlu
    have hinv : Tendsto (fun T => Ring.inverse ((r τ).frameInChart z (e (s, ((σ : ℤ) : ℝ) * T))))
        atTop (𝓝 (Ring.inverse (l τ s))) :=
      ((hu' ▸ (u.contDiffAt_ringInverse (n := 0)).continuousAt :
        ContinuousAt Ring.inverse (l τ s)).tendsto).comp hN
    refine ((hinv.mul hcoef).mul hN).congr' ?_
    filter_upwards [hsrc, eventually_ge_atTop (R₀ τ)] with T hT hTR
    rw [frameStructure_eq_chart (hr τ hτ).2 (hT.2 τ hτ s hs).2 (hT.2 τ hτ s hs).1,
      hJe τ hτ s hs _ (by rw [hσ]; exact hTR)]
    rfl
  set Q : Set ((ℝ × ℝ) × ℝ) := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc 0 1
  have hQ := (hpair.comp (fun a : (ℝ × ℝ) × ℝ => (a.1.1, a.2))).mono
    (s' := Q) fun a ha => ⟨ha.1.1, ha.2⟩
  have hLc : ContinuousOn (fun a : (ℝ × ℝ) × ℝ => L (a.1.1, a.2)) Q := by
    refine hQ.continuousOn (Eventually.frequently ?_)
    filter_upwards [hsrc] with T hT
    have hec : ContinuousOn (fun a : (ℝ × ℝ) × ℝ => e (a.2, ((σ : ℤ) : ℝ) * T)) Q :=
      (he _ (by rw [hσ]; exact hT.1)).comp continuous_snd.continuousOn fun a ha => ha.2
    refine ContinuousOn.prodMk (continuousOn_frameInChart_comp
      (r := fun a : (ℝ × ℝ) × ℝ => r a.1.1) (q := fun a => e (a.2, ((σ : ℤ) : ℝ) * T))
      (fun w => hc.1.comp (f := fun a : (ℝ × ℝ) × ℝ => (a.1.1, e (a.2, ((σ : ℤ) : ℝ) * T), w))
        ((continuous_fst.comp continuous_fst).continuousOn.prodMk
          (hec.prodMk continuousOn_const))
        fun a ha => ⟨ha.1.1, (hT.2 _ ha.1.1 _ ha.2).2, mem_univ _⟩)
      fun a ha => (hT.2 _ ha.1.1 _ ha.2).1) ?_
    refine ((continuousOn_frameStructure_scaledFamily hr hKc hc).comp
      (f := fun a : (ℝ × ℝ) × ℝ => ((a.1.1, 1), e (a.2, ((σ : ℤ) : ℝ) * T)))
      (((continuous_fst.comp continuous_fst).continuousOn.prodMk continuousOn_const).prodMk hec)
      fun a ha => ⟨⟨ha.1.1, right_mem_Icc.2 zero_le_one⟩, (hT.2 _ ha.1.1 _ ha.2).2⟩).congr ?_
    intro a ha
    exact ((hr _ ha.1.1).1.frameStructure_scaled_one _ (hT.2 _ ha.1.1 _ ha.2).2).symm
  -- scaling is continuous at the limits
  set Φ : ((ℝ × ℝ) × ℝ) × (((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) →
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun b =>
    Ring.inverse b.2.1 * Scaling.scaleToI b.1.1.2 (b.2.1 * b.2.2 * Ring.inverse b.2.1) * b.2.1
  have hΦ : ∀ a ∈ Q, ContinuousWithinAt Φ (Q ×ˢ univ) (a, L (a.1.1, a.2)) := fun a ha => by
    obtain ⟨β, hβ, -⟩ := (hJt _ ha.1.1).exists_form z
    refine ContinuousAt.continuousWithinAt ?_
    exact ContinuousAt.comp_of_eq
      (f := fun b : ((ℝ × ℝ) × ℝ) × (((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
        ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) => (b.1.1.2, b.2))
      (continuousAt_scaledConj (hl _ ha.1.1 _ ha.2).1 ((hβ _ ha.2).isUnit ha.1.2).1
        ((hβ _ ha.2).isUnit ha.1.2).2)
      ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
        continuous_snd).continuousAt rfl
  refine fun ε hε => exists_settling_of_tendstoUniformlyOn (f := fun (w : ℝ × ℝ) q =>
    ContactIndependence.frameStructure (r w.1) (scaledFamily w.2 (K w.1)) (e q))
    (l := fun a => Φ (a, L (a.1.1, a.2))) ?_ hε
  refine (tendstoUniformlyOn_comp_graph
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) hLc hQ hΦ).congr ?_
  filter_upwards [hsrc] with T hT a ha
  obtain ⟨hs', ht'⟩ := hT.2 _ ha.1.1 _ ha.2
  obtain ⟨-, -, e₁⟩ :=
    (hr _ ha.1.1).1.frameStructure_scaled_eq_chart (hr _ ha.1.1).2 ht' hs' ha.1.2
  have hNu := frameInChart_inverse ((hr _ ha.1.1).2.2.1 _ ht') hs'
  show Φ (a, (r a.1.1).frameInChart z (e (a.2, ((σ : ℤ) : ℝ) * T)),
    ContactIndependence.frameStructure (r a.1.1) (K a.1.1) (e (a.2, ((σ : ℤ) : ℝ) * T))) =
    ContactIndependence.frameStructure (r a.1.1) (scaledFamily a.1.2 (K a.1.1))
      (e (a.2, ((σ : ℤ) : ℝ) * T))
  rw [e₁, frameStructure_eq_chart (hr _ ha.1.1).2 ht' hs']
  simp only [Φ, ← mul_assoc, Ring.mul_inverse_cancel _ hNu, one_mul]
  rw [mul_assoc (coefficients _ _ _) _ (Ring.inverse _), Ring.mul_inverse_cancel _ hNu, mul_one]

/-- **The three ends.**  The scaled families in the frames settle at the three ends uniformly in
both parameters. -/
theorem exists_settling_frameStructure_scaledFamily :
    (∀ σ : ℤˣ, ∀ ε > 0, ∃ R : ℝ, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t t' : ℝ, R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' →
        ‖ContactIndependence.frameStructure (r w.1) (scaledFamily w.2 (K w.1)) (s, t) -
          ContactIndependence.frameStructure (r w.1) (scaledFamily w.2 (K w.1)) (s, t')‖ < ε) ∧
    ∀ ε > 0, ∃ R : ℝ, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t → R ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t' →
        ‖ContactIndependence.frameStructure (r w.1) (scaledFamily w.2 (K w.1))
            (cornerPoint (s, t)) -
          ContactIndependence.frameStructure (r w.1) (scaledFamily w.2 (K w.1))
            (cornerPoint (s, t'))‖ < ε := by
  have hlim : ∀ {z : X} {σ : ℤˣ} {r' : StripRep d X}, r'.HasEnd z σ →
      ∃ l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s) ∧
        Tendsto (fun T => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r'.map (s, ((σ : ℤ) : ℝ) * T))) atTop
          (𝓝 (extChartAt 𝓘(ℝ, Fin d → ℂ) z z)) ∧
        Tendsto (fun T => r'.frameInChart z (s, ((σ : ℤ) : ℝ) * T)) atTop (𝓝 (l s)) := by
    rintro z σ r' ⟨l, l', hl, -, -, hm, hf, -⟩
    exact ⟨l, fun s hs => ⟨⟨⟨l s, l' s, (hl s hs).1, (hl s hs).2⟩, rfl⟩,
      tendsto_of_norm_sub_le (g := fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r'.map q))
        (l := fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z)
        (fun ε hε => exists_norm_sub_le_of_convergesAtEnd hm hε) hs,
      tendsto_of_norm_sub_le (g := r'.frameInChart z) (l := l)
        (fun ε hε => exists_norm_sub_le_of_convergesAtEnd hf hε) hs⟩⟩
  have hid : ∀ {σ : ℤˣ}, ∀ q ∈ strip, 1 ≤ ((σ : ℤ) : ℝ) * q.2 → q ∈ triangleStrip :=
    fun {σ} q hq h1 => ⟨hq, fun h => by
      rw [mem_singleton_iff.1 h] at h1
      norm_num at h1⟩
  refine ⟨fun σ => ?_, ?_⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · refine exists_settling_scaled_of_end hr hKc hc (e := fun q => q) (σ := 1) (z := v)
        (fun t _ => by fun_prop) hid (fun ε hε => ?_) hc.2.2.2.2.2.2.1
        (fun τ hτ => hlim (hr τ hτ).2.2.2.2.2.2.2.1) fun τ hτ => ?_
      · obtain ⟨R, hR⟩ := hc.2.2.2.1 ε hε
        exact ⟨R, fun τ hτ s hs t t' ht ht' => ⟨(hR τ hτ s hs t t' ht ht').1,
          (hR τ hτ s hs t t' ht ht').2.2.1⟩⟩
      · obtain ⟨Jab, Jbc, Jac, R, -, -, -, hJ, he⟩ := (hr τ hτ).1.exists_endPaths
        exact ⟨_, _, Jac, R, hJ, fun s hs t ht => by
          have := (he s hs (-t) (by simp at ht; linarith)).2.1
          rwa [neg_neg] at this⟩
    · refine exists_settling_scaled_of_end hr hKc hc (e := fun q => q) (σ := -1) (z := x)
        (fun t _ => by fun_prop) hid (fun ε hε => ?_) hc.2.2.2.2.2.1
        (fun τ hτ => hlim (hr τ hτ).2.2.2.2.2.2.1) fun τ hτ => ?_
      · obtain ⟨R, hR⟩ := hc.2.2.1 ε hε
        exact ⟨R, fun τ hτ s hs t t' ht ht' => ⟨(hR τ hτ s hs t t' ht ht').1,
          (hR τ hτ s hs t t' ht ht').2.2.1⟩⟩
      · obtain ⟨Jab, Jbc, Jac, R, -, hJ, -, -, he⟩ := (hr τ hτ).1.exists_endPaths
        exact ⟨_, _, Jab, R, hJ, fun s hs t ht => (he s hs t (by simp at ht; linarith)).1⟩
  · refine exists_settling_scaled_of_end hr hKc hc (e := cornerPoint) (σ := -1) (z := y)
      (fun t ht => ?_) (fun q hq h => (cornerPoint_mem hq ?_).1) (fun ε hε => ?_)
      hc.2.2.2.2.2.2.2 (fun τ hτ => hlim (hr τ hτ).2.2.2.2.2.2.2.2) fun τ hτ => ?_
    · exact contDiffOn_cornerPoint.continuousOn.comp (by fun_prop) fun s _ => by
        show t < 0
        simp at ht; linarith
    · simp at h; linarith
    · obtain ⟨R, hR⟩ := hc.2.2.2.2.1 ε hε
      exact ⟨R, fun τ hτ s hs t t' ht ht' => ⟨(hR τ hτ s hs t t' ht ht').1,
        (hR τ hτ s hs t t' ht ht').2.2.1⟩⟩
    · obtain ⟨Jab, Jbc, Jac, R, -, -, hJ, -, he⟩ := (hr τ hτ).1.exists_endPaths
      exact ⟨_, _, Jbc, R, hJ, fun s hs t ht => (he s hs t (by simp at ht; linarith)).2.2⟩

omit hr hKc hc
variable {K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r' : StripRep d X}

namespace IsTamedTriangleFamily

/-- **One tamed pair** is a continuous family. -/
theorem isContinuousTriangleFamily_const (hK : IsTamedTriangleFamily Tα Tβ Tγ K')
    (hr : IsOverTriangle r' K' ψ) :
    IsContinuousTriangleFamily (fun _ => r') (fun _ => K') x y v := by
  obtain ⟨hs, a, ha⟩ := hK.exists_endLimit_frameStructure hr
  have hsettle : ∀ {e : ℝ × ℝ → ℝ × ℝ} {σ : ℤˣ} {a : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      EndLimit (fun q => ContactIndependence.frameStructure r' K' (e q)) a σ →
      HasUniformStructure (fun _ => r') (fun _ => K') e σ := fun {e σ a} h ε hε => by
    obtain ⟨R, hR⟩ := h.exists_norm_sub_le (by positivity : 0 < ε / 3)
    exact ⟨R, fun τ _ s hs t t' ht ht' => (norm_sub_le_norm_sub_add_norm_sub _ (a s) _).trans_lt
      (by
        rw [norm_sub_rev (a s)]
        linarith [hR (s, t) ⟨hs, mem_univ _⟩ ht, hR (s, t') ⟨hs, mem_univ _⟩ ht'])⟩
  obtain ⟨a₁, h₁⟩ := hs (-1)
  obtain ⟨a₂, h₂⟩ := hs 1
  exact FarFloer.Signs.isContinuousTriangleFamily_const hr (hsettle h₁) (hsettle h₂) (hsettle ha)

/-- **Scaling one tamed pair** settles at the three ends uniformly in the scaling. -/
theorem hasUniformStructure_scaledFamily (hK : IsTamedTriangleFamily Tα Tβ Tγ K')
    (hr : IsOverTriangle r' K' ψ) :
    (∀ σ : ℤˣ, HasUniformStructure (fun _ => r') (fun c => scaledFamily c K') id σ) ∧
      HasUniformStructure (fun _ => r') (fun c => scaledFamily c K') cornerPoint (-1) := by
  obtain ⟨h₁, h₂⟩ := exists_settling_frameStructure_scaledFamily (r := fun _ => r')
    (K := fun _ => K') (fun _ _ => ⟨hK, hr⟩)
    (fun x₀ => (hK.contDiffOn x₀).continuousOn.comp continuous_snd.continuousOn fun a ha => ha.2)
    (hK.isContinuousTriangleFamily_const hr)
  refine ⟨fun σ ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨R, hR⟩ := h₁ σ ε hε
    exact ⟨R, fun c hc => hR (0, c) ⟨left_mem_Icc.2 zero_le_one, hc⟩⟩
  · obtain ⟨R, hR⟩ := h₂ ε hε
    exact ⟨R, fun c hc => hR (0, c) ⟨left_mem_Icc.2 zero_le_one, hc⟩⟩

end IsTamedTriangleFamily

end FarFloer.Signs
