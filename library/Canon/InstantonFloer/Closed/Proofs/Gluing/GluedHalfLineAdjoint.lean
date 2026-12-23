/-
The adjoint solutions along glued half-lines.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedHalfLine
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedSolutions
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedTestAdjoint
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CorrectedHalfLine

/-!
# The adjoint solutions along glued half-lines

The points of a glued half-line of regular data between admissible ends are near long spliced
paths, and their velocity on the moving window is near that of the trajectory.  So the adjoint
equation along them has, with the field of the window as test path, solutions with one bound.

* `FarTopology.InstantonClosed.exists_hasTestAdjoint_halfLine_before`,
  `FarTopology.InstantonClosed.exists_hasTestAdjoint_halfLine_after`: the solutions.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}

variable (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
  (hπ' : IsAdmissible P' π') (hreg : H.IsRegular)

include hM hπ hπ' hreg

/-- **The adjoint solutions along the glued half-line before.** -/
theorem exists_hasTestAdjoint_halfLine_before (p : brokenBefore H d d' a c) {A : ℝ → Form M}
    {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a p.1.1) {k₁ : M → ℍ[ℝ]}
    (hk : (p.1.2.2, k₁) ∈ H.indexZeroSolutions d d' p.1.1 c) {δ T₁ : ℝ} {ρ : ℝ → ℝ}
    {v : ℝ → PairPath M} {E : ℝ → moduliSpace H d d' a c} {u : ℝ → ℝ → M → ℍ[ℝ]}
    (hE : IsGluedHalfLine (fun T t => preglue (gaugeTransform e h (d.rep p.1.1)) A
      (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T)) δ T₁ ρ v E u)
    (K₂ : ℝ) (hD : IsSliceData e H.frame H.baseGradient K₂) (χ : ℝ → ℝ) (R : ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχs : ∀ s, R < |s| → χ s = 0)
    (hpos : 0 < ∫ s, χ s * l2Inner e (vectorField P π (A s)) (vectorField P π (A s))) :
    ∃ c₀ ≥ 0, ∀ᶠ T in atTop, HasTestAdjoint hD
      (isConnection_pathForm_of_mem H d d' _ (E T).2)
      (fun t => χ (t - -2 * T) • scaleForms e (density hD t)
        (moverField hD t (isConnection_pathForm_of_mem H d d' _ (E T).2 t))) c₀ := by
  have hb := rep_mem_criticalSet d p.1.1
  have hc := rep_mem_criticalSet d' c
  have hα := rep_mem_criticalSet d a
  have hαi := isIrreducible_rep d a
  have hη := gaugeTransform_mem_criticalSet P π hA.1 hb
  have hηi := isIrreducible_gaugeTransform (isIrreducible_rep d p.1.1) hA.1
  have hγ := gaugeTransform_mem_criticalSet P' π' hA.1
    (gaugeTransform_mem_criticalSet P' π' hk.1 hc)
  have hγi := isIrreducible_gaugeTransform
    (isIrreducible_gaugeTransform (isIrreducible_rep d' c) hk.1) hA.1
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ₀, hδ₀⟩ := exists_isShift P π fun A hA _ => hπ.2.1 A hA
  obtain ⟨δ₁, hδ₁⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 A hA
  have hflow := homotopy_isFlowLine_gaugeTransform H hA.1 hb.1
    (isConnection_gaugeTransform e' hk.1 hc.1) hk.2.1
  obtain ⟨B₀, hB₀, h0⟩ := exists_orderZeroInverse H hM ⟨hη, hηi⟩ ⟨hγ, hγi⟩ hδ₀ hδ₁ hreg hflow
    (kernel_gaugeTransform_eq_zero H hA.1 hk.2.1.1 hk.2.2)
  have hinjα := injective_hessianEnd_of_isNondegenerate hα.1 hαi (hπ.2.1 _ hα)
  obtain ⟨c₀, hc₀, ε, hε, hev⟩ := exists_hasTestAdjoint_before H hD hM hA.2.1 hflow hα.1 hη.1
    (hπ.2.2 _ hα _ hη _ hA.2.1) hA.2.2 hinjα
    (injective_hessianEnd_of_isNondegenerate hη.1 hηi (hπ.2.1 _ hη)) hB₀ h0 hχ hχs hpos.ne'
  have hvc : ∀ T, T₁ ≤ T → ∀ t, IsConnection (v T t).2 := fun T hT t =>
    (isSmoothPair_of_mem_sections (hE.equation T hT).1 t).2.2
  let S : ℝ → ℝ → Form M := fun T t => preglue (gaugeTransform e h (d.rep p.1.1)) A
    (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T)
  have hvel := eventually_norm_vectorField_transform_sub_le (κ := -2) (R := R) (T₀ := T₁) P π
    (B := fun T t => S T t + (v T t).2)
    hE.pos hE.gauge ((eventually_ge_atTop T₁).mono fun T hT t x =>
      ⟨(hE.bound T hT t x).1, fun i => ((hE.bound T hT t x).2 i).1⟩) hE.tendsto
    (fun T hT t => (isConnection_preglue hη.1 hA.2.1.1 hflow.1 T _).add (hvc T hT t))
    hA.2.1.2.1 hA.2.1.1 (fun η hη₀ => eventually_corrected_window_sub_le (A := S) (f := e)
      hE.bound hE.tendsto (L := A) ((eventually_ge_atTop (R + 1)).mono fun T hT s hs => by
        simp only [S]
        rw [preglue_of_le _ _ _ _ (by linarith [hs.2])]
        exact congrArg A (by ring)) hA.2.1.1 hvc hη₀) hε
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [hev, hE.near ε hε, hvel, eventually_ge_atTop T₁, eventually_ge_atTop (R + 1)]
    with T hT hnear hvelT hT₁ hTR
  obtain ⟨B, g, hg, hB, hEB⟩ := (E T).2
  have hflowE : H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep c)) (pathForm (E T).1) :=
    (show pathForm (E T).1 = B from
      funext fun t => funext fun i => funext fun x => hEB t x i) ▸ hB.1
  have hgc := gaugeTransform_mem_criticalSet P' π' hg hc
  refine hT hflowE hα.1 hgc.1 hinjα
    (injective_hessianEnd_of_isNondegenerate hgc.1
      (isIrreducible_gaugeTransform (isIrreducible_rep d' c) hg)
      (hπ'.2.1 _ hgc))
    (fun t i x => hnear t i x) fun s hs i x => ?_
  have hs' := abs_le.1 hs
  have ht : -2 * T + s ≤ 0 := by linarith [abs_nonneg s]
  refine le_of_eq_of_le ?_ (hvelT s hs' i x)
  rw [show pathForm (E T).1 (-2 * T + s) =
      gaugeTransform e (u T (-2 * T + s)) (S T (-2 * T + s) + (v T (-2 * T + s)).2) from
    funext fun j => funext fun z => by
      show (E T).1 (-2 * T + s, z) j = _
      rw [hE.eq T hT₁, H.frame_left _ ht]]

/-- **The adjoint solutions along the glued half-line after.** -/
theorem exists_hasTestAdjoint_halfLine_after {f f' : Form M → ℝ} (hpot : IsFlowPotentialPair H f f')
    (p : brokenAfter H d d' a c) {A : ℝ → Form M} {h : M → ℍ[ℝ]}
    (hA : (A, h) ∈ indexOneTrajectories d' p.1.1 c) {k₀ : M → ℍ[ℝ]}
    (hk : (p.1.2.1, k₀) ∈ H.indexZeroSolutions d d' a p.1.1) {δ T₁ : ℝ} {ρ : ℝ → ℝ}
    {v : ℝ → PairPath M} {E : ℝ → moduliSpace H d d' a c} {u : ℝ → ℝ → M → ℍ[ℝ]}
    (hE : IsGluedHalfLine (fun T t => preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
      (fun s => gaugeTransform e' k₀ (A s)) T (t - T)) δ T₁ ρ v E u)
    (K₂ : ℝ) (hD : IsSliceData e H.frame H.baseGradient K₂) (χ : ℝ → ℝ) (R : ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχs : ∀ s, R < |s| → χ s = 0)
    (hpos : 0 < ∫ s, χ s * l2Inner e' (vectorField P' π' (gaugeTransform e' k₀ (A s)))
      (vectorField P' π' (gaugeTransform e' k₀ (A s)))) :
    ∃ c₀ ≥ 0, ∀ᶠ T in atTop, HasTestAdjoint hD
      (isConnection_pathForm_of_mem H d d' _ (E T).2)
      (fun t => χ (t - 2 * T) • scaleForms e (density hD t)
        (moverField hD t (isConnection_pathForm_of_mem H d d' _ (E T).2 t))) c₀ := by
  have hb := rep_mem_criticalSet d' p.1.1
  have hc := rep_mem_criticalSet d' c
  have hα := rep_mem_criticalSet d a
  have hαi := isIrreducible_rep d a
  have hhc := gaugeTransform_mem_criticalSet P' π' hA.1 hc
  have hη := gaugeTransform_mem_criticalSet P' π' hk.1 hb
  have hγ := gaugeTransform_mem_criticalSet P' π' hk.1 hhc
  have hηi := isIrreducible_gaugeTransform (isIrreducible_rep d' p.1.1) hk.1
  have hγi := isIrreducible_gaugeTransform
    (isIrreducible_gaugeTransform (isIrreducible_rep d' c) hA.1) hk.1
  have hflow := isFlowLine_gaugeTransform hk.1 hb.1 hhc.1 hA.2.1
  have hidx : HasIndexOne P' π' fun s => gaugeTransform e' k₀ (A s) := by
    refine (hpot.hasIndexOne_iff' _ hη hηi _ hγ hγi _ hflow).2 ?_
    rw [hpot.invariant' _ hk.1 _ hb.1, hpot.invariant' _ hk.1 _ hhc.1,
      perturbedChernSimons_gaugeTransform P' π' hb.1 hk.1,
      perturbedChernSimons_gaugeTransform P' π' hhc.1 hk.1]
    have h₁ := hpot.indexOneTrajectories_value' d' hA
    dsimp only at h₁
    linarith
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ₀, hδ₀⟩ := exists_isShift P π fun A hA _ => hπ.2.1 A hA
  obtain ⟨δ₁, hδ₁⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 A hA
  obtain ⟨B₀, hB₀, h0⟩ := exists_orderZeroInverse H hM ⟨hα, hαi⟩ ⟨hη, hηi⟩ hδ₀ hδ₁ hreg hk.2.1
    hk.2.2
  obtain ⟨c₀, hc₀, ε, hε, hev⟩ := exists_hasTestAdjoint_after H hD hM hk.2.1 hflow hη.1 hγ.1
    (hπ'.2.2 _ hη _ hγ _ hflow) hidx
    (injective_hessianEnd_of_isNondegenerate hη.1 hηi (hπ'.2.1 _ hη))
    (injective_hessianEnd_of_isNondegenerate hγ.1 hγi (hπ'.2.1 _ hγ)) hB₀ h0 hχ hχs hpos.ne'
  have hvc : ∀ T, T₁ ≤ T → ∀ t, IsConnection (v T t).2 := fun T hT t =>
    (isSmoothPair_of_mem_sections (hE.equation T hT).1 t).2.2
  let S : ℝ → ℝ → Form M := fun T t => preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
    (fun s => gaugeTransform e' k₀ (A s)) T (t - T)
  have hvel := eventually_norm_vectorField_transform_sub_le (κ := 2) (R := R) (T₀ := T₁) P' π'
    (B := fun T t => S T t + (v T t).2)
    hE.pos hE.gauge ((eventually_ge_atTop T₁).mono fun T hT t x =>
      ⟨(hE.bound T hT t x).1, fun i => ((hE.bound T hT t x).2 i).1⟩) hE.tendsto
    (fun T hT t => (isConnection_preglue hη.1 hk.2.1.1 hflow.1 T _).add (hvc T hT t))
    hflow.2.1 hflow.1 (fun η hη₀ => eventually_corrected_window_sub_le (A := S) (f := e')
      hE.bound hE.tendsto (L := fun s => gaugeTransform e' k₀ (A s))
      ((eventually_ge_atTop (R + 1)).mono fun T hT s hs => by
        simp only [S]
        rw [preglue_of_ge _ _ _ _ (by linarith [hs.1])]
        exact congrArg (fun r => gaugeTransform e' k₀ (A r)) (by ring)) hflow.1 hvc hη₀) hε
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [hev, hE.near ε hε, hvel, eventually_ge_atTop T₁, eventually_ge_atTop (R + 1)]
    with T hT hnear hvelT hT₁ hTR
  obtain ⟨B, g, hg, hB, hEB⟩ := (E T).2
  have hflowE : H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep c)) (pathForm (E T).1) :=
    (show pathForm (E T).1 = B from
      funext fun t => funext fun i => funext fun x => hEB t x i) ▸ hB.1
  have hgc := gaugeTransform_mem_criticalSet P' π' hg hc
  refine hT hflowE hα.1 hgc.1
    (injective_hessianEnd_of_isNondegenerate hα.1 hαi (hπ.2.1 _ hα))
    (injective_hessianEnd_of_isNondegenerate hgc.1
      (isIrreducible_gaugeTransform (isIrreducible_rep d' c) hg)
      (hπ'.2.1 _ hgc))
    (fun t i x => hnear t i x) fun s hs i x => ?_
  have hs' := abs_le.1 hs
  have ht : 1 ≤ 2 * T + s := by linarith [abs_nonneg s]
  refine le_of_eq_of_le ?_ (hvelT s hs' i x)
  rw [show pathForm (E T).1 (2 * T + s) =
      gaugeTransform e' (u T (2 * T + s)) (S T (2 * T + s) + (v T (2 * T + s)).2) from
    funext fun j => funext fun z => by
      show (E T).1 (2 * T + s, z) j = _
      rw [hE.eq T hT₁, H.frame_right _ ht]]

end FarTopology.InstantonClosed

end
