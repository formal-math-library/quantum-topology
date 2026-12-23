/-
The sign of a curve along any path of operators.
-/
import Canon.Lemmas.BareCurves.Linear.FormSigns

/-!
# The sign along other paths of operators

The sign of a curve is the sign along each path of operators that begins without a term of order
zero and ends with an operator that commutes with the rotation.

## Main result

* `BareCurves.HasRotationSign.transportSign_path`.
-/

open Manifold Set SkeinCount SingularInstanton FloerAnalysis.Orientation
open scoped ContDiff Topology

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {I : S → E →L[ℝ] E}

/-- **The sign along other paths.**  The sign of a curve is the sign along any path of operators
that begins without a term of order zero and ends with one that commutes with the rotation. -/
theorem HasRotationSign.transportSign_path {σ : ℤˣ} (h : HasRotationSign J i u I σ)
    (hu : IsBorderedCurve J i u) (hI : IsBoundaryRotation J i u I)
    {A : ℝ → S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : ∀ t, A t ∈ bundlePotentials J u fun p => -(I p).comp (I p))
    (hAc : ∀ w, IsSmoothAlong u w → Continuous fun q : ℝ × TangentBundle (𝓡∂ 2) S =>
      (⟨u q.2.1, A q.1 q.2.1 (w q.2.1) q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (hA0 : A 0 = 0)
    (hcomm : ∀ w ∈ normalSections u i I, ∀ p,
      bundleOperator J u (fun p => -(I p).comp (I p)) (A 1) (fun q => I q (w q)) p =
        (I p).comp (bundleOperator J u (fun p => -(I p).comp (I p)) (A 1) w p))
    {g : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hg : g.IsComplexFraming (bundleOperator J u (fun p => -(I p).comp (I p)) (A 1))
      (fun w p => I p (w p)) (fun h p => (I p).comp (h p)) (normalSections u i I)
      (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E)) :
    TransportSign (fun t => bundleOperator J u (fun p => -(I p).comp (I p)) (A t))
      (normalSections u i I) (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E)
        noBorder g σ := by
  obtain ⟨c, -, h1⟩ := id h
  obtain ⟨h2, -⟩ := h1.isFraming σ.ne_zero
  obtain ⟨B, -, -, hB⟩ := exists_normalPotential hu hI.1
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI.1
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hR, hcont, hd, -⟩ :=
    exists_bundleRealisation hu hπ
  obtain ⟨T1, hT1⟩ := exists_normalForms_eq (J := J) (I := I) hu.contMDiff
  replace hU : (U0 : Set _) = normalSections u i I := hU.trans hsec.symm
  have hT1' (f) : f ∈ T1 ↔ f ∈ T0 ∧ ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), f p = 0 :=
    (Set.ext_iff.1 hT1 f).trans (mem_normalForms_iff.trans (and_congr_left fun _ =>
      (Set.ext_iff.1 hT f).symm))
  have h3 := (isFraming_congr (fun w hw => (hB 0 w hw).trans (congrArg (bundleOperator J u _ · w)
    ((funext fun p => zero_smul ℝ (B p)).trans hA0.symm))) noBorder).1 h2
  rw [← hU, ← hT1] at h3
  replace h3 := ((R.transportSign_iff_of_dense (fun f hf => ((hT1' f).1 hf).1)
    (fun y η hη => let ⟨f, hf, hfy⟩ := hd y η hη; ⟨f, (hT1' f).2 ⟨f.2, hf⟩, hfy⟩)
    (fun _ _ => (hR ⟨A 0, hA 0⟩).1) (fun _ _ => (hR _).2) continuousOn_const (f := noBorder)
      (g := noBorder) (fun j => j.elim0) fun j => j.elim0).1 0 (left_mem_Icc.2 zero_le_one)).1 h3
  obtain ⟨-, -, -, -, -, -, -, h4⟩ := id hg
  obtain ⟨s, hs⟩ := R.exists_transportSign (Dt := fun t => bundleOperator J u _ (A t))
    (fun t _ => (hR ⟨A t, hA t⟩).1) (fun t _ => (hR _).2)
      (hcont (fun t => ⟨A t, hA t⟩) hAc).continuousOn noBorder g
  rw [← hU, ← hT] at h4
  obtain ⟨τ, rfl⟩ := hs.isUnit (fun t _ => (hR ⟨A t, hA t⟩).1.isLinearMap) h3 h4
  rw [hU, hT] at hs
  rwa [h.unique hu.isAlmostComplexStructure hI
    (hasRotationSign_of_transportSign hu hI hA hAc hA0 hcomm hg hs)]

end BareCurves
