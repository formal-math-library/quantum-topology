/-
The operators of families of representatives for scaled families of tamed paths.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Transported
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Transports

/-!
# Scalings and deformations

Between two straight subsets a continuous family of representatives and one of tamed paths, scaled
towards the complex structure, give a continuous family of Fredholm operators over a square.  So
signs are transported along the paths in the square, and only the ends of a path matter.

## Main results

* `FloerAnalysis.Orientation.realises_scalingFamily`: the operators.
* `FloerAnalysis.Orientation.exists_transportSign_scalingFamily`: signs are transported.
* `FloerAnalysis.Orientation.transportSign_eq_of_scalingPaths`: only the ends matter.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton SeidelSmith

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {f b : StripBorder d} {σ σ' : ℤ}
  (hT : IsStraightPair (d := d) Tα Tβ)
include hT

section Family

variable {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : ℝ → StripRep d X}
  (hJr : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα Tβ (J τ) ∧ (r τ).IsOver φ)
  (hJ : ContinuousOn J (Icc 0 1)) (hc : StripRep.IsContinuousFamily r x y)
include hJr hJ hc

/-- **A scaled family** is a norm continuous family of realised Fredholm operators. -/
theorem realises_scalingFamily {P : Type*} [TopologicalSpace P] {K : Set P} (hK : IsCompact K)
    {γ : P → ℝ × ℝ} (hγ : ContinuousOn γ K) (hγm : MapsTo γ K (Icc 0 1 ×ˢ Icc 0 1)) :
    (∀ p ∈ K, (realisation d).Realises (scalingOperator (r (γ p).1) (J (γ p).1) (γ p).2)
        (TR.linOperator (lead (r (γ p).1) (Scaling.scaledPath (fun _ _ => (γ p).2) (J (γ p).1)))
          (r (γ p).1).potential) ∧
      (TR.linOperator (lead (r (γ p).1) (Scaling.scaledPath (fun _ _ => (γ p).2) (J (γ p).1)))
        (r (γ p).1).potential : StripW d →L[ℝ] StripE d).IsFredholm) ∧
    ContinuousOn (fun p => (TR.linOperator
      (lead (r (γ p).1) (Scaling.scaledPath (fun _ _ => (γ p).2) (J (γ p).1)))
        (r (γ p).1).potential : StripW d →L[ℝ] StripE d)) K :=
  ⟨fun _ hp => hT.realises_operator (hJr _ (hγm hp).1).1.complex.1
      ((hJr _ (hγm hp).1).1.scaled (hγm hp).2) (hJr _ (hγm hp).1).2,
    continuousOn_linOperator_family (p := 4)
      (J := fun p => Scaling.scaledPath (fun _ _ => (γ p).2) (J (γ p).1))
      (g := fun p => (γ p).1) (continuous_fst.comp_continuousOn hγ) (fun _ hp => (hγm hp).1)
      (fun τ hτ => (hJr τ hτ).2) hc
      (fun z => continuousOn_coefficients_scaled (J := fun p => J (γ p).1) (c := fun p => (γ p).2)
        (hJ.comp (continuous_fst.comp_continuousOn hγ) fun _ hp => (hγm hp).1)
        (fun _ hp => (hJr _ (hγm hp).1).1) (continuous_snd.comp_continuousOn hγ)
        (fun _ hp => (hγm hp).2) z) hK
      fun _ hp => ((hJr _ (hγm hp).1).1.scaled (hγm hp).2).1⟩

/-- **Signs are transported** along every path of scalings and deformations. -/
theorem exists_transportSign_scalingFamily {γ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Icc 0 1))
    (hγm : MapsTo γ (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1)) (f b : StripBorder d) :
    ∃ σ : ℤ, TransportSign (fun t => scalingOperator (r (γ t).1) (J (γ t).1) (γ t).2)
      (stripSections d) (stripTargets d) (stripForms d) f b σ := by
  obtain ⟨h, hL⟩ := realises_scalingFamily hT hJr hJ hc isCompact_Icc hγ hγm
  exact (realisation d).exists_transportSign (fun t ht => (h t ht).1) (fun t ht => (h t ht).2) hL
    f b

/-- **Two paths of scalings and deformations** with the same ends transport signs alike. -/
theorem transportSign_eq_of_scalingPaths {γ δ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Icc 0 1))
    (hδ : ContinuousOn δ (Icc 0 1)) (hγm : MapsTo γ (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1))
    (hδm : MapsTo δ (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1)) (h0 : γ 0 = δ 0) (h1 : γ 1 = δ 1)
    (hf : f.IsFraming (scalingOperator (r (γ 0).1) (J (γ 0).1) (γ 0).2) (stripSections d)
      (stripTargets d) (stripForms d))
    (hb : b.IsFraming (scalingOperator (r (γ 1).1) (J (γ 1).1) (γ 1).2) (stripSections d)
      (stripTargets d) (stripForms d))
    (hσ : TransportSign (fun t => scalingOperator (r (γ t).1) (J (γ t).1) (γ t).2)
      (stripSections d) (stripTargets d) (stripForms d) f b σ)
    (hσ' : TransportSign (fun t => scalingOperator (r (δ t).1) (J (δ t).1) (δ t).2)
      (stripSections d) (stripTargets d) (stripForms d) f b σ') : σ = σ' := by
  obtain ⟨hD, hDc⟩ := realises_scalingFamily hT hJr hJ hc (K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (γ := fun z => z) (isCompact_Icc.prod isCompact_Icc) continuousOn_id (mapsTo_id _)
  refine (realisation d).transportSign_eq_of_convex ((convex_Icc _ _).prod (convex_Icc _ _))
    (D := fun z => scalingOperator (r z.1) (J z.1) z.2) ?_ ?_ hDc hγ hδ hγm hδm h0 h1 (f0 := f)
    (f1 := b) ?_ ?_ ?_ ?_
  exacts [fun z hz => (hD z hz).1, fun z hz => (hD z hz).2, hf, hb, hσ, hσ']

end Family

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X} (hJ : IsTamedPath Tα Tβ J)
  (hr : r.IsOver φ)
include hJ hr

/-- The scaled operators are linear. -/
theorem isLinearMap_scalingOperator {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsLinearMap ℝ fun u : sectionSubmodule d => scalingOperator r J t u :=
  (hT.realises_operator hJ.complex.1 (hJ.scaled ht) hr).1.isLinearMap

/-- Scaling transports every border. -/
theorem exists_transportSign_scaled (f b : StripBorder d) :
    ∃ σ : ℤ, TransportSign (scalingOperator r J) (stripSections d) (stripTargets d) (stripForms d)
      f b σ :=
  exists_transportSign_scalingFamily hT (J := fun _ => J) (r := fun _ => r) (γ := fun t => (0, t))
    (fun _ _ => ⟨hJ, hr⟩) continuousOn_const (isContinuousFamily_const hr)
    (continuous_const.prodMk continuous_id).continuousOn
    (fun _ ht => ⟨left_mem_Icc.2 zero_le_one, ht⟩) f b

end FloerAnalysis.Orientation
