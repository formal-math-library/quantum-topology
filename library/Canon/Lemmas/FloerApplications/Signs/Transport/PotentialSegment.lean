/-
Representatives that differ in their potentials alone are joined by a segment of potentials.
-/
import Canon.Lemmas.FloerApplications.Signs.EndLimitUnique
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Ends

/-!
# Segments of potentials

Two representatives over a class with the same map and frames have the same limits at the ends,
so the combinations of their potentials are potentials of representatives over the class, and
these form a continuous family.

## Main definitions and results

* `FarFloer.Signs.potentialSegment`: the family.
* `FarFloer.Signs.isOver_potentialSegment`: its members lie over the class.
* `FarFloer.Signs.isContinuousFamily_potentialSegment`: it is continuous.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

variable {X : Type*}

/-- The representative `r` with the potentials on the segment from `r` to `r'`. -/
def potentialSegment (r r' : StripRep d X) (τ : ℝ) : StripRep d X :=
  (r.map, r.frame, r.coframe, fun p => (1 - τ) • r.potential p + τ • r'.potential p)

/-- The potential of a member. -/
theorem potential_potentialSegment (r r' : StripRep d X) (τ : ℝ) :
    (potentialSegment r r' τ).potential =
      fun p => (1 - τ) • r.potential p + τ • r'.potential p :=
  rfl

/-- The segment begins at the first representative. -/
theorem potentialSegment_zero (r r' : StripRep d X) : potentialSegment r r' 0 = r := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun p => ?_)))
  show (1 - 0 : ℝ) • r.potential p + (0 : ℝ) • r'.potential p = r.potential p
  ext v
  simp

/-- The segment ends at the second representative. -/
theorem potentialSegment_one {r r' : StripRep d X} (hm : r'.map = r.map)
    (hf : r'.frame = r.frame) (hg : r'.coframe = r.coframe) :
    potentialSegment r r' 1 = r' := by
  refine Prod.ext hm.symm (Prod.ext hf.symm (Prod.ext hg.symm (funext fun p => ?_)))
  show (1 - 1 : ℝ) • r.potential p + (1 : ℝ) • r'.potential p = r'.potential p
  ext v
  simp

variable [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y} {r r' : StripRep d X}
  (hr : r.IsOver φ) (hr' : r'.IsOver φ) (hm : r'.map = r.map) (hf : r'.frame = r.frame)
include hr hr' hm hf

/-- Both potentials have the limit of the frame. -/
theorem exists_common_end {z : X} {σ : ℤˣ} (he : r.HasEnd z σ) (he' : r'.HasEnd z σ) :
    ∃ (R : ℝ) (l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      (∀ p ∈ HeegaardFloer.strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
        r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) ∧
      EndLimit (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p))
        (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ ∧
      EndLimit (r.frameInChart z) l σ ∧
      EndLimit r.potential (fun s => Ring.inverse (l s) * derivWithin l (Icc 0 1) s) σ ∧
      EndLimit r'.potential (fun s => Ring.inverse (l s) * derivWithin l (Icc 0 1) s) σ := by
  obtain ⟨R, l, hR, hl, hmap, hfr, hp⟩ := exists_rep_end hr he
  obtain ⟨R', l', -, -, -, hfr', hp'⟩ := exists_rep_end hr' he'
  have e : r'.frameInChart z = r.frameInChart z := by
    funext p
    rw [frameInChart_eq, frameInChart_eq, hm, hf]
  rw [e] at hfr'
  refine ⟨R, l, hR, hl, hmap, hfr, hp, hp'.congr_limit fun s hs => ?_⟩
  have h := eqOn_of_endLimit hfr hfr'
  simp only [h hs, derivWithin_congr h (h hs)]

/-- **The members lie over the class.** -/
theorem isOver_potentialSegment (τ : ℝ) : (potentialSegment r r' τ).IsOver φ := by
  obtain ⟨h1, h2, h3, h4, h5, hx, hy⟩ := id hr
  have hend : ∀ {z : X} {σ : ℤˣ}, r.HasEnd z σ → r'.HasEnd z σ →
      (potentialSegment r r' τ).HasEnd z σ := by
    intro z σ he he'
    obtain ⟨R, l, hR, hl, hmap, hfr, hp, hp'⟩ := exists_common_end hr hr' hm hf he he'
    refine hasEnd_of_endLimits (R := R) hR hl hmap hfr ?_
    refine ((hp.prodMk hp').comp_contDiff (Φ := fun a : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
      ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => (1 - τ) • a.1 + τ • a.2)
      ((contDiff_fst.const_smul (1 - τ)).add (contDiff_snd.const_smul τ))).congr_limit
      fun s _ => ?_
    module
  exact ⟨h1, h2, h3, (h4.const_smul (1 - τ)).add (hr'.2.2.2.1.const_smul τ), h5,
    hend hx hr'.2.2.2.2.2.1, hend hy hr'.2.2.2.2.2.2⟩

/-- The members settle uniformly at an end. -/
theorem hasUniformEnd_of_common {z : X} {σ : ℤˣ} (he : r.HasEnd z σ) (he' : r'.HasEnd z σ) :
    StripRep.HasUniformEnd (potentialSegment r r') z σ := by
  obtain ⟨R, l, hR, -, hmap, hfr, hp, hp'⟩ := exists_common_end hr hr' hm hf he he'
  refine hasUniformEnd_of_near (a := extChartAt 𝓘(ℝ, Fin d → ℂ) z z) (l := l)
    (m := fun s => Ring.inverse (l s) * derivWithin l (Icc 0 1) s) fun ε hε => ?_
  obtain ⟨T, hT⟩ := hmap.exists_norm_sub_le hε
  obtain ⟨T', hT'⟩ := hfr.exists_norm_sub_le hε
  obtain ⟨T₀, hT₀⟩ := hp.exists_norm_sub_le hε
  obtain ⟨T₁, hT₁⟩ := hp'.exists_norm_sub_le hε
  refine ⟨max (max R T) (max T' (max T₀ T₁)), fun τ hτ p hps hpR => ?_⟩
  simp only [max_le_iff] at hpR
  refine ⟨hR p hps hpR.1.1, hT p hps hpR.1.2, hT' p hps hpR.2.1, ?_⟩
  have e : ∀ a b c : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (1 - τ) • a + τ • b - c = (1 - τ) • (a - c) + τ • (b - c) := fun a b c => by module
  rw [potential_potentialSegment, e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hτ.2),
    Real.norm_of_nonneg hτ.1]
  nlinarith [mul_le_mul_of_nonneg_left (hT₀ p hps hpR.2.2.1) (sub_nonneg.2 hτ.2),
    mul_le_mul_of_nonneg_left (hT₁ p hps hpR.2.2.2) hτ.1]

/-- **The segment is a continuous family.** -/
theorem isContinuousFamily_potentialSegment :
    StripRep.IsContinuousFamily (potentialSegment r r') x y := by
  refine ⟨hr.2.2.1.continuousOn.comp continuous_snd.continuousOn fun _ ha => ha.2, ?_, ?_, ?_⟩
  · exact (((continuous_const.sub continuous_fst).continuousOn).smul
      (hr.2.2.2.1.continuousOn.comp continuous_snd.continuousOn fun _ ha => ha.2)).add
      (continuous_fst.continuousOn.smul
        (hr'.2.2.2.1.continuousOn.comp continuous_snd.continuousOn fun _ ha => ha.2))
  · exact hasUniformEnd_of_common hr hr' hm hf hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1
  · exact hasUniformEnd_of_common hr hr' hm hf hr.2.2.2.2.2.2 hr'.2.2.2.2.2.2

end FarFloer.Signs

end
