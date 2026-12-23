/-
Lemmas only: small translates of the upper circles with a witness have partners.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.DiffeoPartners
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.TranslatePartners
import Canon.Lemmas.FloerApplications.Based.Isotopy.PhasedModel

/-!
# Small translates of upper circles with a witness

Marked diagrams on one surface with the same circles, as point sets, have partners for each other.
Upper circles with a witness have band models at all small translates by the sine, so the translates
and the circles have partners for each other.

## Main results

* `ComparisonTheorems.HatHomology.hasPartners_of_range_eq`: diagrams with the same circles.
* `ComparisonTheorems.HatHomology.eventually_hasPartners_translate`: the small translates.
-/

open Set Function Filter HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.Based FarFloer.Based.Isotopy
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {D : BasedDiagram} {z : Finset D.Surface}

/-- **Marked diagrams on one surface with the same circles**, as point sets, have partners for each
other. -/
theorem hasPartners_of_range_eq {a c a' c' : Fin D.d → Circle → D.Surface}
    {ha : IsDiagramFamily D a} {hc : IsDiagramFamily D c} {hx : CurveFamily.Crosses a c}
    {ha' : IsDiagramFamily D a'} {hc' : IsDiagramFamily D c'} {hx' : CurveFamily.Crosses a' c'}
    (hA : range (range ∘ a') = range (range ∘ a)) (hC : range (range ∘ c') = range (range ∘ c))
    (h : (withCircles ha hc hx).IsAdmissible) (h' : (withCircles ha' hc' hx').IsAdmissible)
    (hz : ∀ p ∈ z, p ∉ circleSet a ∪ circleSet c) :
    HasPartners ⟨withCircles ha hc hx, z⟩ ⟨withCircles ha' hc' hx', z⟩ ∧
      HasPartners ⟨withCircles ha' hc' hx', z⟩ ⟨withCircles ha hc hx, z⟩ :=
  hasPartners_of_isPointedDiffeomorphism (P := ⟨withCircles ha hc hx, z⟩)
    (Q := ⟨withCircles ha' hc' hx', z⟩) (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) h h'
    ⟨(BasedDiagram.isPointedDiffeomorphism_refl D).1, hA.symm, hC.symm, image_id _⟩
    Finset.map_refl hz

variable {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- **The small translates of upper circles with a witness** and the circles have partners for each
other. -/
theorem eventually_hasPartners_translate (hmaps : HasHatTranslateMaps D)
    (hz : ∀ p ∈ z, p ∉ circleSet D.lower) (hc : IsDiagramFamily D (bandCurve G 0))
    (hx : CurveFamily.Crosses D.lower (bandCurve G 0)) (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0))
    (hG : IsBandFamily (range D.w ∪ (z : Set D.Surface) ∪ Q) G)
    (hoff : ∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet D.lower) :
    ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ (hc' : IsDiagramFamily D (bandCurve G (c, 0)))
      (hx' : CurveFamily.Crosses D.lower (bandCurve G (c, 0))),
      HasPartners ⟨withCircles (isDiagramFamily_lower D) hc hx, z⟩
          ⟨withCircles (isDiagramFamily_lower D) hc' hx', z⟩ ∧
        HasPartners ⟨withCircles (isDiagramFamily_lower D) hc' hx', z⟩
          ⟨withCircles (isDiagramFamily_lower D) hc hx, z⟩ := by
  have hc₀ : ∀ i, range (bandCurve G 0 i) = range fun t => G i (t, 0) := hG.range_bandCurve_zero
  -- the marks are off every curve in the bands
  have hzG : ∀ {Y : Fin D.d → Circle → D.Surface} {f : ℝ → ℝ}, (∀ t, |f t| < 1) →
      (∀ i, range (Y i) = range fun t => G i (t, f t)) →
      ∀ p ∈ z, p ∉ circleSet D.lower ∪ circleSet Y := by
    rintro Y f hf hY p hp (hm | hm)
    · exact hz p hp hm
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      obtain ⟨t, rfl⟩ := (hY i).le hi
      exact hG.notMem i (t, f t) (hf t) (Or.inl (Or.inr hp))
  -- the translates by the sine with a phase
  have hphase : ∀ ψ : ℝ, (∀ t, Real.sin (t - ψ) = 0 → Real.sin t = 0) →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (Y : Fin D.d → Circle → D.Surface) (hY : IsDiagramFamily D Y)
        (hxY : CurveFamily.Crosses D.lower Y),
        (∀ i, range (Y i) = range fun t => G i (t, η * Real.sin (t - ψ))) →
        HasPartners ⟨withCircles (isDiagramFamily_lower D) hc hx, z⟩
            ⟨withCircles (isDiagramFamily_lower D) hY hxY, z⟩ ∧
          HasPartners ⟨withCircles (isDiagramFamily_lower D) hY hxY, z⟩
            ⟨withCircles (isDiagramFamily_lower D) hc hx, z⟩ := by
    intro ψ hψ
    obtain ⟨δ, r, φ, η₀, hη₀, hφ, h⟩ := exists_isBandModel_phase (z := (z : Set D.Surface)) hc hx
      hQ hwit hG hc₀ (ψ := ψ) fun i t ht => hoff i t (hψ t ht)
    set G' : Fin D.d → ℝ × ℝ → D.Surface := fun i p => G i (p.1 + δ, p.2)
    have hshift : Surjective fun t : ℝ => t + δ := fun t => ⟨t - δ, sub_add_cancel t δ⟩
    filter_upwards [eventually_hasPartners_bandModel hmaps hη₀ hz h, Ioo_mem_nhdsGT hη₀,
      Ioo_mem_nhdsGT one_pos] with η hpair hη hη₁ Y hY hxY hYr
    set M := h η hη
    set N := bandQuadruple M
    have hr₀ : range (range ∘ N.curve 1) = range (range ∘ bandCurve G 0) := by
      refine congrArg range (funext fun i => ?_)
      show range (bandCurve G' 0 i) = range (bandCurve G 0 i)
      rw [M.bands.range_bandCurve_zero, hc₀ i]
      exact hshift.range_comp fun t => G i (t, 0)
    have hr₂ : range (range ∘ N.curve 3) = range (range ∘ Y) := by
      refine congrArg range (funext fun i => ?_)
      show range (bandCurve G' (η * Real.cos φ, -(η * Real.sin φ)) i) = range (Y i)
      rw [M.bands.range_bandCurve, hYr i, ← hshift.range_comp fun t =>
        G i (t, η * Real.sin (t - ψ))]
      exact congrArg range (funext fun t => by
        simp only [G', comp_apply, FloerAnalysis.Isotopy.wave_phase]
        rw [show t + δ - ψ = t - φ by linarith])
    have hA₀ : (withCircles (isDiagramFamily_lower D) hc hx).IsAdmissible :=
      isAdmissible_withCircles _ _ hx hwit
    have hwY : IsCircleWitness (range D.w) Q D.lower Y := by
      obtain ⟨hd, F, F', hF, hF', hW⟩ := M.isCircleWitness 2
      have hset : circleSet Y = circleSet (N.curve 3) := by
        have := congrArg Set.sUnion hr₂
        simpa only [Set.sUnion_range, Function.comp_apply, circleSet] using this.symm
      exact ⟨by rw [hset]; exact hd, F, F', hF, hF'.trans hr₂, hW⟩
    have hA : (withCircles (isDiagramFamily_lower D) hY hxY).IsAdmissible :=
      isAdmissible_withCircles _ _ hxY hwY
    have hη' : ∀ t, |η * Real.sin (t - ψ)| < 1 := fun t => by
      rw [abs_mul, abs_of_pos hη₁.1]
      exact (mul_le_of_le_one_right hη₁.1.le (Real.abs_sin_le_one _)).trans_lt hη₁.2
    have h₁ := hasPartners_of_range_eq (ha' := isDiagramFamily_lower D) (hc' := M.isDiagramFamily 0)
      (hx' := M.crosses 0) rfl hr₀ hA₀ (M.isAdmissible_pair 0)
      (hzG (f := fun _ => 0) (by simp) hc₀)
    have h₂ := hasPartners_of_range_eq (ha' := isDiagramFamily_lower D) (hc' := M.isDiagramFamily 2)
      (hx' := M.crosses 2) rfl hr₂ hA (M.isAdmissible_pair 2) (hzG hη' hYr)
    exact ⟨(h₁.1.trans (hpair hη).1).trans h₂.2, (h₂.1.trans (hpair hη).2).trans h₁.2⟩
  have hwave : ∀ c : ℝ, |c| < 1 → ∀ i,
      range (bandCurve G (c, 0) i) = range fun t => G i (t, c * Real.sin t) := fun c hc i => by
    rw [hG.range_bandCurve]
    exact congrArg range (funext fun t => by simp [FloerAnalysis.Isotopy.wave])
  have hsmall : ∀ᶠ c in 𝓝 (0 : ℝ), |c| < 1 :=
    (continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simp)
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  constructor
  · have hneg : Tendsto (fun c : ℝ => -c) (𝓝[<] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).mono_left
        nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun c hc => mem_Ioi.2 (neg_pos.2 (mem_Iio.1 hc))⟩
    filter_upwards [hneg.eventually (hphase π fun t ht => by simpa [Real.sin_sub_pi] using ht),
      nhdsWithin_le_nhds hsmall] with c hc' hc1 hcY hxY
    refine hc' _ hcY hxY fun i => (hwave c hc1 i).trans (congrArg range (funext fun t => ?_))
    simp [Real.sin_sub_pi]
  · filter_upwards [hphase 0 fun t ht => by simpa using ht,
      nhdsWithin_le_nhds hsmall] with c hc' hc1 hcY hxY
    exact hc' _ hcY hxY fun i => (hwave c hc1 i).trans (congrArg range (funext fun t => by simp))

end ComparisonTheorems.HatHomology

end
