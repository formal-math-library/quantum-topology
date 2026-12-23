/-
Two metrics, two homologous fields and two suitable perturbations on the three-torus.
-/
import Canon.Lemmas.Checks.Cases.ClosedTorsion
import Canon.Lemmas.Checks.SeibergWittenValues.EveryMetric

/-!
# Suitable perturbations on the three-torus

The invariance of the Seiberg-Witten count compares two positive frames, two homologous fields
without zeros and two suitable perturbations on a closed oriented three-manifold over the half-space
with first Betti number at least two.  The three-torus has all this, with its coordinate frame as
one frame and any frame as the other.

## Main statements

* `Checks.SuitablePerturbation.homologous_of_isLocalFrameOn`: two fields of a frame are homologous.
* `Checks.SuitablePerturbation.exists_threeTorus`: the three-torus.
-/

open AlgebraicTopology Manifold Module Set SeibergWitten
open scoped Manifold ContDiff

namespace Checks.SuitablePerturbation

/-- On a manifold without boundary two fields of a frame are homologous, by the segment between
them. -/
theorem homologous_of_isLocalFrameOn {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [BoundarylessManifold I M] {n : ℕ∞ω} {e : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E n e univ) {i j : ι} (hij : i ≠ j) :
    SmoothEulerStructure.Homologous I (e i) (e j) := fun x => by
  have hc : ∀ k, Continuous fun y => (⟨y, e k y⟩ : TangentBundle I M) := fun k =>
    (contMDiffOn_univ.1 (he.contMDiffOn k)).continuous
  have hc' : ∀ k, ContinuousOn (fun p : ℝ × M => (⟨p.2, e k p.2⟩ : TangentBundle I M))
      (Icc 0 1 ×ˢ (connectedComponent x \ {x})) := fun k =>
    ((hc k).comp continuous_snd).continuousOn
  refine ⟨fun t y => (1 - t) • e i y + t • e j y, ?_, fun t _ y _ => ⟨fun h => ?_, fun hb => ?_⟩,
    fun y _ => ⟨by simp, by simp⟩⟩
  · exact continuousOn_tangent_smul_add_smul (hc' i) (hc' j) (a := fun p : ℝ × M => 1 - p.1)
      (b := fun p : ℝ × M => p.1) (by fun_prop) (by fun_prop)
  · have hp : LinearIndependent ℝ ![e i y, e j y] := by
      rw [show ![e i y, e j y] = (fun k => e k y) ∘ ![i, j] by ext k; fin_cases k <;> rfl]
      exact (he.linearIndependent (mem_univ y)).comp _ fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp_all [hij.symm]
    have h2 := LinearIndependent.pair_iff.1 hp _ _ h
    linarith [h2.1, h2.2]
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact absurd hb (notMem_empty y)

/-- **The three-torus.**  It has first Betti number at least two; its coordinate frame is positive;
the coordinate fields are smooth and without zeros, and the first two are homologous; and for every
other frame there are suitable perturbations, one for the coordinate frame with the first field and
one for the other frame with the second field. -/
theorem exists_threeTorus [MeasurableSpace (OverHalfSpace 3 (FlatTorus 3))]
    [BorelSpace (OverHalfSpace 3 (FlatTorus 3))]
    {e : Fin 3 → (x : OverHalfSpace 3 (FlatTorus 3)) → TangentSpace (𝓡∂ 3) x}
    (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    2 ≤ bettiNumber 1 (OverHalfSpace 3 (FlatTorus 3)) ∧
    (∀ x, (((FlatTorus.isLocalFrameOn_halfSpaceFrame 3).toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        (OverHalfSpace.orientation 3 (FlatTorus.orientation 3)).toFun x) ∧
    (∀ i, ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ fun x =>
      (⟨x, FlatTorus.halfSpaceFrame 3 i x⟩ :
        TangentBundle (𝓡∂ 3) (OverHalfSpace 3 (FlatTorus 3)))) ∧
    (∀ i x, FlatTorus.halfSpaceFrame 3 i x ≠ 0) ∧
    SmoothEulerStructure.Homologous (𝓡∂ 3) (FlatTorus.halfSpaceFrame 3 0)
      (FlatTorus.halfSpaceFrame 3 1) ∧
    ∃ η η' : (x : OverHalfSpace 3 (FlatTorus 3)) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ,
      ∀ k, IsSuitable (FlatTorus.isLocalFrameOn_halfSpaceFrame 3)
          (FlatTorus.halfSpaceFrame 3 0) k η ∧
        IsSuitable he (FlatTorus.halfSpaceFrame 3 1) k η' := by
  have hf := FlatTorus.isLocalFrameOn_halfSpaceFrame 3
  have hb : 2 ≤ bettiNumber 1 (OverHalfSpace 3 (FlatTorus 3)) := by
    rw [ClosedTorsion.bettiNumber_one_threeTorus]
    norm_num
  have hc := fun i => contMDiffOn_univ.1 (hf.contMDiffOn i)
  have h0 : ∀ i x, FlatTorus.halfSpaceFrame 3 i x ≠ 0 := fun i x =>
    (hf.linearIndependent (mem_univ x)).ne_zero i
  have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  obtain ⟨η, -, hη⟩ := SeibergWittenValues.exists_isSuitable hb hf (hc 0) (h0 0)
  obtain ⟨η', -, hη'⟩ := SeibergWittenValues.exists_isSuitable hb he (hc 1) (h0 1)
  exact ⟨hb, FlatTorus.orientation_halfSpaceFrame 3, hc, h0,
    homologous_of_isLocalFrameOn hf (by decide), η, η', fun k => ⟨hη k, hη' k⟩⟩

end Checks.SuitablePerturbation
