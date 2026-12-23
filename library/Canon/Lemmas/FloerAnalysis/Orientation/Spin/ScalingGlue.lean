/-
Transported signs of glued borders along the scaling of a tamed path.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Glue
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ScalingFamily
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Juxtaposition

/-!
# Scaling and gluing

Scaling a tamed path joins the glued operator at the complex structure to the one for the path, and
carries glued borders to glued borders.  Up to the signs of gluing the transported signs multiply.

## Main results

* `FloerAnalysis.Orientation.exists_transportSign_scalingGlue`: the transported sign.
-/

open scoped Manifold ContDiff
open Set Filter HeegaardFloer SingularInstanton SeidelSmith

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y z : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {φ' : WhitneyClass Tα Tβ (y : X) z} {r r' : StripRep d X}
  {R : ℝ} {f f' b b' : StripBorder d} {σ σ' : ℤ}

/-- **Scaling carries glued borders to glued borders**, and the signs multiply. -/
theorem exists_transportSign_scalingGlue (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hst : r.IsStaticBeyond R)
    (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|))
    (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hf' : f'.IsFraming (r'.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hσ : TransportSign (scalingOperator r J) (stripSections d) (stripTargets d) (stripForms d)
      f b σ)
    (hσ' : TransportSign (scalingOperator r' J) (stripSections d) (stripTargets d) (stripForms d)
      f' b' σ') :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (gluedBorder f f' T).IsFraming ((r.glue r' T).operator (complexPath d X)) (stripSections d)
          (stripTargets d) (stripForms d) ∧
        (gluedBorder b b' T).IsFraming ((r.glue r' T).operator J) (stripSections d)
          (stripTargets d) (stripForms d) ∧
        TransportSign (scalingOperator (r.glue r' T) J) (stripSections d) (stripTargets d)
          (stripForms d) (gluedBorder f f' T) (gluedBorder b b' T)
          (StripRep.gluingSign f f' (StripRep.gluingSign b b' (σ * σ'))) := by
  have hI := hJ.complex.1
  set S : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun t =>
    Scaling.scaledPath (fun _ _ => t) J with hS
  have hadm : ∀ {u v : X} {χ : WhitneyClass Tα Tβ u v} {q : StripRep d X}, q.IsOver χ →
      ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholmField 4 two_lt_four four_ne_top (lead q (S τ)) q.potential :=
    fun hq τ hτ => hT.isFredholmField hI (hJ.scaled hτ) hq
  have hsup : ∀ {u v : X} {χ : WhitneyClass Tα Tβ u v} {q : StripRep d X}, q.IsOver χ →
      IsSupContinuous (fun τ => lead q (S τ)) (Icc 0 1) ∧
        IsSupContinuous (fun _ : ℝ => q.potential) (Icc 0 1) := fun {_ _ _ q} hq =>
    ⟨isSupContinuous_lead (r := fun _ => q) (g := fun _ : ℝ => (0 : ℝ)) continuousOn_const
      (fun _ _ => left_mem_Icc.2 zero_le_one) (fun _ _ => hq) (isContinuousFamily_const hq)
      (fun w => continuousOn_coefficients_scaled (J := fun _ : ℝ => J) (c := fun t => t)
        continuousOn_const (fun _ _ => hJ) continuousOn_id (mapsTo_id _) w) isCompact_Icc,
      fun τ₀ _ ε hε => Eventually.of_forall fun τ p _ => by simpa using hε.le⟩
  have hover : ∀ T, |R| < T → (r.glue r' T).IsOver (juxtapose φ φ') := fun T hT =>
    isOver_glue_juxtapose x.2 y.2 z.2 hr hr' hst hst' hT fun s hs =>
      ⟨hseam s hs, (eq_at_seam hr hr' hst hst' hseam hs le_rfl le_rfl).2.2.2⟩
  have h0 : ∀ q : StripRep d X, q.operator (S 0) = q.operator (complexPath d X) :=
    fun q => scalingOperator_zero q J
  have h1 : ∀ q : StripRep d X, q.operator (S 1) = q.operator J := hJ.scalingOperator_one
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (exists_transportSign_gluedBorder (R := R)
    (A := fun τ => lead r (S τ)) (B := fun _ => r.potential) (A' := fun τ => lead r' (S τ))
    (B' := fun _ => r'.potential) (hadm hr) (hadm hr') (hsup hr).1 (hsup hr).2 (hsup hr').1
    (hsup hr').2
    (fun τ _ => ⟨fun s hs t t' ht ht' => by
        obtain ⟨e1, e2, e3, -⟩ := eq_at_seam hr hr' hst hst' hseam hs ht ht'
        simp only [lead, e1, e2, e3],
      fun s hs t t' ht ht' => (eq_at_seam hr hr' hst hst' hseam hs ht ht').2.2.2⟩)
    (fun T hT τ hτ => by
      have h := hadm (hover T hT) τ hτ
      rwa [lead_glue] at h)
    (f := f) (b := b) (f' := f') (b' := b')
    (by rw [← operator_eq_fieldOperator, h0]; exact hf)
    (by rw [← operator_eq_fieldOperator, h1]; exact hb)
    (by rw [← operator_eq_fieldOperator, h0]; exact hf')
    (by rw [← operator_eq_fieldOperator, h1]; exact hb')
    (transportSign_congr (fun τ _ u _ => by rw [← operator_eq_fieldOperator]) hσ)
    (transportSign_congr (fun τ _ u _ => by rw [← operator_eq_fieldOperator]) hσ'))
  have hg : StripRep.gluingSign f f' (StripRep.gluingSign b b' (σ * σ')) =
      (-1) ^ (f.m * (f'.m + f'.n) + b.m * (b'.m + b'.n)) * σ * σ' := by
    rw [gluingSign_eq_pow (fun hd => IsFraming.even_of_dim_zero hd
        (hT.realises_operator hI hJ hr').1.isLinearMap hb'),
      gluingSign_eq_pow (fun hd => IsFraming.even_of_dim_zero hd
        (hT.realises_operator hI hJ.complex hr').1.isLinearMap hf'), pow_add]
    ring
  refine ⟨T₀, fun T hT => ?_⟩
  obtain ⟨hσg, hfg, hbg⟩ := hT₀ T hT
  rw [hg, ← h0, ← h1, operator_glue, operator_glue]
  exact ⟨hfg, hbg, transportSign_congr (fun τ _ u _ => by
    show _ = (r.glue r' T).operator (S τ) u
    rw [operator_glue]) hσg⟩

end FloerAnalysis.Orientation
