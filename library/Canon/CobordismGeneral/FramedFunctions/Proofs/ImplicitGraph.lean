import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Implicit functions with a continuous parameter

Where the derivative of a map of two variables along the first one is invertible, the zeros near a
point form the graph of a function of the second variable and the parameter, smooth along the
fibres.  The sheets and folds of the functions on a framed bordism are such graphs.

## Main results

* `CobordismGeneral.FramedFunctions.exists_implicitGraph`: the zeros near a point.
-/

open Set Filter Metric Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

universe u

variable {Y Z F : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Type*} [TopologicalSpace P] {G : (Y × Z) × P → F} {U : Set ((Y × Z) × P)}

/-- The derivative of a map of two variables along the first one. -/
abbrev firstDeriv (G : (Y × Z) × P → F) (q : (Y × Z) × P) : Y →L[ℝ] F :=
  (fibreDeriv G q).comp (ContinuousLinearMap.inl ℝ Y Z)

/-- The derivative of a map of two variables along the second one. -/
abbrev secondDeriv (G : (Y × Z) × P → F) (q : (Y × Z) × P) : Z →L[ℝ] F :=
  (fibreDeriv G q).comp (ContinuousLinearMap.inr ℝ Y Z)

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] [TopologicalSpace P] in
/-- The derivative is the sum of those along the two variables. -/
theorem firstDeriv_add_secondDeriv (q : (Y × Z) × P) (w : Y × Z) :
    fibreDeriv G q w = firstDeriv G q w.1 + secondDeriv G q w.2 := by
  rw [show w = (w.1, 0) + (0, w.2) from Prod.ext (by simp) (by simp), map_add]
  simp [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]

/-- **Implicit functions.** If the derivative along the first variable at a zero is invertible,
the zeros in a box around it are the graph of a function smooth along the fibres, and the
derivatives along the first variable are invertible in the box. -/
theorem exists_implicitGraph [CompleteSpace F] (hU : IsOpen U) (hG : IsSmoothAlongFibres G U)
    {y₀ : Y} {v₀ : Z × P} (hq : ((y₀, v₀.1), v₀.2) ∈ U) (h₀ : G ((y₀, v₀.1), v₀.2) = 0)
    (A : Y ≃L[ℝ] F) (hA : (A : Y →L[ℝ] F) = firstDeriv G ((y₀, v₀.1), v₀.2)) :
    ∃ (B : Set Y) (V : Set (Z × P)) (η : Z × P → Y), IsOpen B ∧ IsOpen V ∧ y₀ ∈ B ∧ v₀ ∈ V ∧
      η v₀ = y₀ ∧ IsSmoothAlongFibres η V ∧ MapsTo η V B ∧
      (∀ y ∈ B, ∀ v ∈ V, ((y, v.1), v.2) ∈ U ∧
        ∃ A' : Y ≃L[ℝ] F, (A' : Y →L[ℝ] F) = firstDeriv G ((y, v.1), v.2)) ∧
      ∀ y ∈ B, ∀ v ∈ V, G ((y, v.1), v.2) = 0 ↔ y = η v := by
  have : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  let H : (Y × Z) × P → F × Z := fun q ↦ (G q, q.1.2)
  let L : Y × Z →L[ℝ] Z := ContinuousLinearMap.snd ℝ Y Z
  have hH : IsSmoothAlongFibres H U := hG.prodMk
    ((IsSmoothAlongFibres.of_contDiff L.contDiff).mono (subset_univ U))
  set D := fibreDeriv G ((y₀, v₀.1), v₀.2)
  let T : Y × Z →L[ℝ] F × Z := D.prod L
  let T' : F × Z →L[ℝ] Y × Z := ((A.symm : F →L[ℝ] Y).comp
    (ContinuousLinearMap.fst ℝ F Z - (secondDeriv G ((y₀, v₀.1), v₀.2)).comp
      (ContinuousLinearMap.snd ℝ F Z))).prod (ContinuousLinearMap.snd ℝ F Z)
  have hAy : ∀ y, A y = firstDeriv G ((y₀, v₀.1), v₀.2) y := fun y ↦ DFunLike.congr_fun hA y
  let E : (Y × Z) ≃L[ℝ] F × Z := ContinuousLinearEquiv.equivOfInverse T T'
    (fun w ↦ by
      refine Prod.ext ?_ rfl
      change A.symm (D w - secondDeriv G ((y₀, v₀.1), v₀.2) w.2) = w.1
      rw [firstDeriv_add_secondDeriv, add_sub_cancel_right, ← hAy, A.symm_apply_apply])
    fun w ↦ by
      refine Prod.ext ?_ rfl
      change D (A.symm (w.1 - secondDeriv G ((y₀, v₀.1), v₀.2) w.2), w.2) = w.1
      rw [firstDeriv_add_secondDeriv, ← hAy, A.apply_symm_apply, sub_add_cancel]
  have hE : (E : Y × Z →L[ℝ] F × Z) = fibreDeriv H ((y₀, v₀.1), v₀.2) :=
    ((((hG.hasFDerivAt hq)).prodMk L.hasFDerivAt).fderiv).symm
  obtain ⟨K, hKq, hKU, hK, hKs⟩ := hH.exists_openPartialHomeomorph hU hq E hE
  -- the open set on which the derivative along the first variable is invertible
  have hinv : ∀ᶠ q in 𝓝 ((y₀, v₀.1), v₀.2), q ∈ K.source ∧
      ∃ A' : Y ≃L[ℝ] F, (A' : Y →L[ℝ] F) = firstDeriv G q := by
    refine (K.open_source.eventually_mem hKq).and ?_
    have hc : ContinuousOn (firstDeriv G) U :=
      (ContinuousLinearMap.precomp F (ContinuousLinearMap.inl ℝ Y Z)).continuous.comp_continuousOn
        (hG.fibreDeriv hU).continuousOn
    exact ((hc.continuousAt (hU.mem_nhds hq)).eventually
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨A, hA⟩)).mono fun q hq ↦ hq
  have hshift : Tendsto (fun w : Y × (Z × P) ↦ ((w.1, w.2.1), w.2.2)) (𝓝 (y₀, v₀))
      (𝓝 ((y₀, v₀.1), v₀.2)) :=
    (by fun_prop : Continuous fun w : Y × (Z × P) ↦ ((w.1, w.2.1), w.2.2)).tendsto _
  have hev := hshift.eventually hinv
  rw [nhds_prod_eq] at hev
  obtain ⟨pB, hpB, pV, hpV, hbox⟩ := eventually_prod_iff.1 hev
  obtain ⟨B, hBp, hB, hyB⟩ := _root_.eventually_nhds_iff.1 hpB
  obtain ⟨V₁, hV₁p, hV₁, hvV₁⟩ := _root_.eventually_nhds_iff.1 hpV
  let η : Z × P → Y := fun v ↦ (K.symm ((0, v.1), v.2)).1.1
  have hzero : Continuous fun v : Z × P ↦ (((0 : F), v.1), v.2) := by fun_prop
  let V₀ : Set (Z × P) := (fun v ↦ (((0 : F), v.1), v.2)) ⁻¹' K.target
  have hKq' : K ((y₀, v₀.1), v₀.2) = ((0, v₀.1), v₀.2) := by
    rw [hK _ hKq]
    exact Prod.ext (Prod.ext h₀ rfl) rfl
  have hv₀ : v₀ ∈ V₀ := by
    change ((0, v₀.1), v₀.2) ∈ K.target
    exact hKq' ▸ K.map_source hKq
  have hηv : η v₀ = y₀ := by
    change (K.symm _).1.1 = _
    rw [← hKq', K.left_inv hKq]
  have hη₀ : IsSmoothAlongFibres η V₀ :=
    IsSmoothAlongFibres.comp_left ((hKs.comp_right K.open_target
      (ContinuousLinearMap.inr ℝ F Z))) (ContinuousLinearMap.fst ℝ Y Z)
  have hV₀ : IsOpen V₀ := K.open_target.preimage hzero
  have hη' : IsOpen (V₀ ∩ η ⁻¹' B) := hη₀.continuousOn.isOpen_inter_preimage hV₀ hB
  refine ⟨B, V₁ ∩ (V₀ ∩ η ⁻¹' B), η, hB, hV₁.inter hη', hyB,
    ⟨hvV₁, hv₀, show η v₀ ∈ B by rw [hηv]; exact hyB⟩, hηv,
    hη₀.mono fun v hv ↦ hv.2.1, fun v hv ↦ hv.2.2, fun y hy v hv ↦ ?_, fun y hy v hv ↦ ?_⟩
  · exact ⟨hKU (hbox (hBp y hy) (hV₁p v hv.1)).1, (hbox (hBp y hy) (hV₁p v hv.1)).2⟩
  have hmem := (hbox (hBp y hy) (hV₁p v hv.1)).1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have e : K ((y, v.1), v.2) = ((0, v.1), v.2) := by
      rw [hK _ hmem]
      exact Prod.ext (Prod.ext h rfl) rfl
    change y = (K.symm _).1.1
    rw [← e, K.left_inv hmem]
  · have hr := K.right_inv hv.2.1
    have hs := K.map_target hv.2.1
    rw [hK _ hs] at hr
    have h₁ : (K.symm ((0, v.1), v.2)).1.2 = v.1 := congrArg (fun r ↦ r.1.2) hr
    have h₂ : (K.symm ((0, v.1), v.2)).2 = v.2 := congrArg Prod.snd hr
    have e : ((y, v.1), v.2) = K.symm ((0, v.1), v.2) := Prod.ext (Prod.ext h h₁.symm) h₂.symm
    rw [e]
    exact congrArg (fun r ↦ r.1.1) hr

end CobordismGeneral.FramedFunctions
