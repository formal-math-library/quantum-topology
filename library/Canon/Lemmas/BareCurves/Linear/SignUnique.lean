/-
The sign for one rotation is unique, and rotations adapted to frames exist on all normal planes.
-/
import Canon.Geometry.Manifold.AlmostComplex
import Canon.Lemmas.BareCurves.Linear.Rotation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.TransportChange
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TwoFramings

/-!
# Uniqueness of the sign

## Main results

* `BareCurves.HasRotationSign.unique`: for one rotation the sign is unique.
* `BareCurves.exists_isAdapted_of_planes`: adapted rotations on other normal planes.
-/

open Manifold Set SkeinCount SingularInstanton
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {I I' : S → E →L[ℝ] E}

/-- The deformation of the normal operator ends with one that commutes with the rotation. -/
theorem normalOperator_one_rotate (hI : IsNormalRotation J u I) {w : S → E}
    (hw : ∀ p, I p (I p (w p)) = -w p) (p : S) :
    normalOperator J u I 1 (fun q => I q (w q)) p = (I p).comp (normalOperator J u I 1 w p) := by
  have h1 : alongDeriv u (fun q => -w q) p = -alongDeriv u w p := by
    have h : (fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (-w q)) =
        -fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (w q) :=
      funext fun q => map_neg _ _
    rw [alongDeriv, h]
    exact mfderiv_neg
  have h2 : linearisedEquation J u (fun q => I q (I q (w q))) p = -linearisedEquation J u w p := by
    simp only [hw, linearisedEquation, h1, map_neg, ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.comp_neg]
    abel
  ext v
  simp only [normalOperator, h2]
  simp [(hI.2 p _).2.1]
  module

/-- Complex framings of the operator that commutes with a rotation give one orientation. -/
theorem relSign_rotation [BorderedRiemannSurface S] (hJ : IsAlmostComplexStructure J)
    (hI : IsBoundaryRotation J i u I)
    (hl : IsLinearOn (normalOperator J u I 1) (normalSections u i I) (normalForms J u I))
    {c c' : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hc : c.IsComplexFraming (normalOperator J u I 1) (fun w p => I p (w p))
      (fun h p => (I p).comp (h p)) (normalSections u i I) (normalForms J u I) (pointForms S E))
    (hc' : c'.IsComplexFraming (normalOperator J u I 1) (fun w p => I p (w p))
      (fun h p => (I p).comp (h p)) (normalSections u i I) (normalForms J u I) (pointForms S E)) :
    relSign (normalOperator J u I 1) (normalSections u i I) (normalForms J u I) (pointForms S E)
      c c' = 1 := by
  obtain ⟨hI, hb⟩ := hI
  have hJ (p v) : structureAt J (u p) (structureAt J (u p) v) = -v :=
    congrArg (fun L : E →L[ℝ] E => L v) (hJ.comp_self (u p))
  obtain ⟨⟨U0, hU, hlin⟩, T0, hT⟩ := hl
  let A (p : S) : E →L[ℝ] E := I p + (structureAt J (u p)).comp (.id ℝ E + (I p).comp (I p))
  have hA1 (p v) (hv : I p (I p v) = -v) : A p v = I p v := by
    simp [A, hv]
  have hA2 (p v) : A p v = I p v + structureAt J (u p) (v + I p (I p v)) := rfl
  have hA3 (p v) : A p (A p v) = -v := by
    have h1 : I p (A p v) = I p (I p v) := by
      rw [hA2, map_add, (hI.2 p _).2.2, map_add, (hI.2 p v).2.1, add_neg_cancel, map_zero, add_zero]
    rw [hA2 p (A p v), h1, (hI.2 p v).2.1, hA2, add_neg_cancel_comm, hJ]
    abel
  have hU' (w) : w ∈ U0 ↔ w ∈ normalSections u i I := Set.ext_iff.1 hU w
  rw [← hU, ← hT] at hc hc' ⊢
  have hmem (g) (hg : g ∈ T0) (p v) : I p (I p (g p v)) = -g p v :=
    ((hT ▸ hg : g ∈ normalForms J u I).2.1 p v).1
  let K : (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) →ₗ[ℝ] S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    { toFun := fun g p => (A p).comp (g p)
      map_add' := fun g g' => funext fun p => ContinuousLinearMap.comp_add _ _ _
      map_smul' := fun a g => funext fun p => ContinuousLinearMap.comp_smul _ _ _ }
  obtain ⟨-, -, -, -, -, -, -, h2⟩ := id hc
  obtain ⟨-, -, -, -, -, -, -, h3⟩ := id hc'
  refine FloerAnalysis.Orientation.relSign_complexFramings (K := K) hlin
    (fun w hw => (hU' _).2 (hb w ((hU' w).1 hw)))
    (fun g hg => funext fun p => ContinuousLinearMap.ext fun v => (hA1 p _ (hmem g hg p v)).symm)
    (fun w hw => funext fun p => ?_)
    (fun g => funext fun p => ContinuousLinearMap.ext fun v => hA3 p _) hc hc' (h2.index_eq hlin h3)
  rw [normalOperator_one_rotate hI ((hU' w).1 hw).2.1]
  refine ContinuousLinearMap.ext fun v => (hA1 p (normalOperator J u I 1 w p v) ?_).symm
  obtain ⟨x, hx⟩ : ∃ x, normalOperator J u I 1 w p v = -I p x := ⟨_, rfl⟩
  rw [hx, map_neg, map_neg, (hI.2 p _).2.1]

/-- For one rotation the sign is unique. -/
theorem HasRotationSign.unique [BorderedRiemannSurface S]
    (hJ : IsAlmostComplexStructure J) (hI : IsBoundaryRotation J i u I)
    {σ τ : ℤˣ} (h : HasRotationSign J i u I σ) (h' : HasRotationSign J i u I τ) : σ = τ := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  have h1 := relSign_rotation hJ hI (h.1 1 (right_mem_Icc.2 zero_le_one)) hc hc'
  obtain ⟨⟨U0, hU, hlin⟩, T0, hT⟩ := h.1 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨-, -, -, -, -, -, -, h2⟩ := hc
  obtain ⟨-, -, -, -, -, -, -, h3⟩ := hc'
  rw [← hU, ← hT] at h h' h1 h2 h3
  have h4 := FloerAnalysis.Orientation.transportSign_change_right hlin h2 h3 h
  rw [h1, mul_one] at h4
  exact Units.ext (h4.eq_sign h')

/-- A rotation that is adapted to frames can be moved to the planes of another one. -/
theorem exists_isAdapted_of_planes [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
    (hJ : IsAlmostComplexStructure J) {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)}
    (hI : IsNormalRotation J u I) (hA : IsAdapted J u i I f) (hI' : IsNormalRotation J u I') :
    ∃ K : S → E →L[ℝ] E, IsNormalRotation J u K ∧ IsAdapted J u i K f ∧
      (∀ p e, K p (K p e) = I' p (I' p e)) ∧
        ∀ p e, K p e - I p e ∈ range (curveDeriv (E := E) u p) := by
  have h1 (p e) : I p e = 0 ↔ I' p e = 0 := (hI.2 p e).1.trans (hI'.2 p e).1.symm
  have h2 (p e) : I p (I' p (I' p e)) = -I p e := by
    rw [← add_eq_zero_iff_eq_neg, ← map_add, h1, map_add, (hI'.2 p e).2.1, neg_add_cancel]
  have h3 (p e) : I' p (I p (I p e)) = -I' p e := by
    rw [← add_eq_zero_iff_eq_neg, ← map_add, ← h1, map_add, (hI.2 p e).2.1, neg_add_cancel]
  have h4 (p e) := (hI'.2 p e).2.1
  have h5 (p e) := (hI.2 p e).2.2
  have h6 (p e) := (hI'.2 p e).2.2
  have h7 (p e) : -I' p (I' p (I p (-I' p (I' p (I p e))))) = I' p (I' p e) := by
    rw [map_neg, h2, neg_neg, h3, map_neg, neg_neg]
  refine ⟨fun p => -(I' p).comp ((I' p).comp (I p)), ⟨fun w hw => ?_, fun p e => ⟨?_, ?_, ?_⟩⟩,
    ⟨fun p hp v => ?_, fun p => ?_, ?_⟩, h7, fun p e => ?_⟩
  · simpa [IsSmoothAlong] using contMDiff_field_smul (-1) (hI'.1 _ (hI'.1 _ (hI.1 w hw)))
  · rw [← (hI.2 p e).1]
    refine ⟨fun h => ?_, fun h => by simp [h]⟩
    have h8 := congrArg (fun x => I p (I p x)) h
    simpa [h2, (hI.2 p _).2.1] using h8
  · simp [h2, h3]
  · simp [h5, h6]
  · simp [hA.1 p hp v, h2, h3]
  · simp [hA.2.1 p, h2, h3]
  · obtain ⟨e, he, he', hb⟩ := hA.2.2
    refine ⟨fun p => -I' p (I' p (e p)), ?_, fun p => ⟨fun h => ?_, ?_⟩, fun p => ?_⟩
    · simpa [IsSmoothAlong] using contMDiff_field_smul (-1) (hI'.1 _ (hI'.1 _ he))
    · have h8 := congrArg (fun x => structureAt J (u p) (I p x)) h
      simp only [map_neg, h2, neg_neg, (he' p).2, map_zero] at h8
      have h9 : structureAt J (u p) (structureAt J (u p) (e p)) = -e p :=
        congrArg (fun L : E →L[ℝ] E => L (e p)) (hJ.comp_self (u p))
      exact (he' p).1 (neg_eq_zero.1 (h9.symm.trans h8))
    · simp [h2, (he' p).2, h6]
    · refine Eq.trans ?_ (congrArg Neg.neg (h7 p _)).symm
      beta_reduce
      rw [hb, map_neg, h3, neg_neg]
  · rw [← (hI'.2 p _).1]
    simp [h4]

end BareCurves

end
