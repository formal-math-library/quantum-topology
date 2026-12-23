/-
The sign of the normal operator of a curve extended by a border.
-/
import Canon.Lemmas.BareCurves.Linear.NormalRealisation
import Canon.Lemmas.BareCurves.Linear.SignUnique
import Canon.Lemmas.FurtherProofs.SingularSigns.Framings
import Canon.Lemmas.FurtherProofs.SkeinCount.SingleBorder

/-!
# Signs with a border

A curve has a sign along a rotation of its normal planes only where its normal operator is
bijective. Extended by a border that frames it the operator has a sign at every curve, and two
borders have the product of their signs as relative sign.

## Main definition

* `BareCurves.HasBorderSign`: the sign with a border.

## Main results

* `BareCurves.hasRotationSign_iff`: the sign of a curve is the one without a border.
* `BareCurves.exists_hasBorderSign`: **the sign exists**.
* `BareCurves.HasBorderSign.relSign_eq`: the relative sign of two borders.
-/

open Manifold Set SkeinCount SingularInstanton FloerAnalysis.Orientation
open ContinuousLinearMap (IsFredholm)
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

section

variable (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (i : M → X)
  (u : S → X) (I : S → E →L[ℝ] E)

/-- The sign of the normal operator, extended by the border `b`, against the complex orientation of
its part that commutes with the rotation `I`. -/
def HasBorderSign (b : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)) (σ : ℤ) : Prop :=
  ∃ c : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
    c.IsComplexFraming (normalOperator J u I 1) (fun w p => I p (w p)) (fun h p => (I p).comp (h p))
      (normalSections u i I) (normalForms J u I) (pointForms S E) ∧
    TransportSign (normalOperator J u I) (normalSections u i I)
      (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E) b c σ

end

variable {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X}
  {u : S → X} {I : S → E →L[ℝ] E}
  {b b' : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)} {σ σ' : ℤˣ}

/-- The right-hand sides of the normal equation are the forms with values in the normal bundle that
vanish near the boundary. -/
theorem mem_normalForms_iff {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} :
    f ∈ normalForms J u I ↔ f ∈ bundleForms J u (fun p => -(I p).comp (I p)) ∧
      ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), f p = 0 := by
  simp [normalForms, bundleForms, neg_eq_iff_eq_neg, and_assoc]

variable [FiniteDimensional ℝ E] [CompactSpace S]

/-- Framings and signs with borders whose vectors vanish near the boundary. -/
theorem transportSign_normalForms_iff (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    (hb : ∀ j, b.ψ j ∈ normalForms J u I) (hb' : ∀ j, b'.ψ j ∈ normalForms J u I) :
    (∀ r ∈ Icc (0 : ℝ) 1,
      (b.IsFraming (normalOperator J u I r) (normalSections u i I) (normalForms J u I)
        (pointForms S E) ↔
      b.IsFraming (normalOperator J u I r) (normalSections u i I)
        (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E))) ∧
    ∀ s : ℤ, TransportSign (normalOperator J u I) (normalSections u i I) (normalForms J u I)
        (pointForms S E) b b' s ↔
      TransportSign (normalOperator J u I) (normalSections u i I)
        (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E) b b' s := by
  obtain ⟨U0, T0, T1, W, V, _, _, _, _, _, _, R, L, hU, hT, hT1, hT₁, hd, hR, hc, -⟩ :=
    exists_normalRealisation hu hI
  rw [← hU, ← hT, ← hT1]
  exact R.transportSign_iff_of_dense (fun f hf => ((hT₁ f).1 hf).1) hd (fun r _ => (hR r).1)
    (fun r _ => (hR r).2.1) hc.continuousOn (fun j => (Set.ext_iff.1 hT1 _).2 (hb j))
    fun j => (Set.ext_iff.1 hT1 _).2 (hb' j)

/-- The sign of a curve is the one without a border. -/
theorem hasRotationSign_iff (hu : IsBorderedCurve J i u) (hI : IsBoundaryRotation J i u I) :
    HasRotationSign J i u I σ ↔ HasBorderSign J i u I noBorder σ := by
  refine exists_congr fun c => and_congr_right fun hc => ?_
  obtain ⟨-, -, -, -, -, -, -, hc⟩ := hc
  exact (transportSign_normalForms_iff hu hI.1 (fun j => j.elim0) hc.1).2 σ

/-- **The sign exists**, for every border that frames the normal operator. -/
theorem exists_hasBorderSign (hu : IsBorderedCurve J i u) (hI : IsBoundaryRotation J i u I)
    (hb : b.IsFraming (normalOperator J u I 0) (normalSections u i I)
      (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E)) :
    ∃ σ : ℤˣ, HasBorderSign J i u I b σ := by
  obtain ⟨U0, T0, T1, W, V, _, _, _, _, _, _, R, L, hU, hT, hT1, -, hd, hR, hc, -⟩ :=
    exists_normalRealisation hu hI.1
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hframe {c : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)} (hc : ∀ j, c.ψ j ∈ T1) :
      c.IsFraming (normalOperator J u I 1) U0 T1 (pointForms S E) ↔
        c.IsFraming (normalOperator J u I 1) U0 T0 (pointForms S E) := by
    rw [hU, hT, hT1]
    have hc' (j) : c.ψ j ∈ normalForms J u I := hT1 ▸ hc j
    exact (transportSign_normalForms_iff hu hI.1 hc' hc').1 1 h1
  -- the complex framing at the end
  obtain ⟨c₀, hc₀, hψ, -⟩ := Realisation.exists_isFraming_of_dense (Ψ := T1) (hR 1).1 (hR 1).2.1
    (fun y => Metric.mem_closure_iff.2 fun η hη => by
      obtain ⟨f, hf, hfy⟩ := hd y η hη
      exact ⟨_, ⟨f, hf, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩) subset_rfl R.forms_separate
  obtain ⟨c, hc1⟩ := hI.exists_isComplexFraming hu.contMDiff hU (hR 1).1.isLinearMap
    (fun w hw => normalOperator_one_rotate hI.1 hw.2.1) (b := c₀) (by
      rw [← hU, ← hT1]
      exact (hframe hψ).2 hc₀)
  obtain ⟨-, -, -, -, -, -, -, hc2⟩ := id hc1
  rw [← hU, ← hT] at hb
  rw [← hU, ← hT1] at hc2
  obtain ⟨s, hs⟩ := R.exists_transportSign (fun r _ => (hR r).1) (fun r _ => (hR r).2.1)
    hc.continuousOn b c
  obtain ⟨σ, rfl⟩ := hs.isUnit (fun r _ => (hR r).1.isLinearMap) hb ((hframe hc2.1).1 hc2)
  exact ⟨σ, c, hc1, hU ▸ hT ▸ hs⟩

/-- **Two borders** have the product of their signs as relative sign. -/
theorem HasBorderSign.relSign_eq (hu : IsBorderedCurve J i u) (hI : IsBoundaryRotation J i u I)
    (h : HasBorderSign J i u I b σ) (h' : HasBorderSign J i u I b' σ') :
    relSign (normalOperator J u I 0) (normalSections u i I)
      (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E) b b' = σ * σ' := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  have e0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have e1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h1 := relSign_rotation hu.isAlmostComplexStructure hI
    ⟨(h.1 1 e1).1, exists_normalForms_eq hu.contMDiff⟩ hc hc'
  obtain ⟨-, -, -, -, -, -, -, hc⟩ := hc
  obtain ⟨-, -, -, -, -, -, -, hc'⟩ := hc'
  rw [relSign, (transportSign_normalForms_iff hu hI.1 hc.1 hc'.1).1 1 e1,
    (transportSign_normalForms_iff hu hI.1 hc'.1 hc.1).1 1 e1, ← relSign] at h1
  have hb := (h.isFraming σ.ne_zero).1
  have hb' := (h'.isFraming σ'.ne_zero).1
  have h2 := (h.isFraming σ.ne_zero).2
  have h3 := (h'.isFraming σ'.ne_zero).2
  obtain ⟨⟨U0, hU, -⟩, T0, hT⟩ := h.1 0 e0
  rw [← hU, ← hT] at h h' h1 h2 h3 hb hb' ⊢
  have h4 := transportSign_change_left (h.1 0 e0).isLinearMap hb' hb
    (transportSign_change_right (h.1 1 e1).isLinearMap h2 h3 h)
  rw [h1, mul_one] at h4
  rw [relSign_comm (h.1 0 e0).isLinearMap, ← h4.eq_sign h', mul_left_comm, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, mul_one]

end BareCurves

end
