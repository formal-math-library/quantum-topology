import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.CobordismSingularities.Structured.Cone.Smoothing
import Canon.Lemmas.Topology.OrthonormalFrameTrivial

/-!
# Smoothings over every family of frames of a framed datum

A family of frames of a framed datum stays over one label, so it is a family of rotations of the
standard frame there, and the moved link at that label is a smoothing along it.  Hence forgetting
the smoothings has a section that commutes with the rotations.

## Main results

* `CobordismSingularities.SingularityDatum.isSmoothing_linkSmoothing_family`: the moved link is a
  smoothing along every family of frames over its label.
* `CobordismSingularities.SingularityDatum.exists_section_forgetSmoothing`: the section.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities.SingularityDatum

variable {n k l : ℕ} (X : SingularityDatum n (k + 1))

/-- A family of frames of a framed datum stays over one label. -/
theorem proj_eq_of_continuous (β : C(ExtSimplex l, X.toStructured.TopFrame))
    (s t : ExtSimplex l) : (β s).proj = (β t).proj := by
  have : PathConnectedSpace (ExtSimplex l) := ExtSimplex.pathConnectedSpace l
  have : DiscreteTopology X.toStructured.topBundle.Base :=
    inferInstanceAs (DiscreteTopology (WithDiscreteTopology (X.Label (Fin.last (k + 1)))))
  exact PreconnectedSpace.constant inferInstance
    (OrthonormalFrameB.continuous_proj.comp β.continuous)

/-- The moved link at the label of a family of frames, constant over the extended simplex, is a
smoothing along the family. -/
theorem isSmoothing_linkSmoothing_family (β : C(ExtSimplex l, X.toStructured.TopFrame)) :
    X.toStructured.IsSmoothing β
      ((X.linkSmoothing (β (ExtSimplex.vertex 0)).proj.ofTopology).spatial fun _ => 0) := by
  set x := (β (ExtSimplex.vertex 0)).proj.ofTopology
  let g : C(ExtSimplex l, Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) :=
    ⟨fun s => (OrthonormalFrameB.trivialHomeomorph _ _ (β s)).2,
      continuous_snd.comp ((OrthonormalFrameB.trivialHomeomorph _ _).continuous.comp β.continuous)⟩
  have h := StructuredSingularityDatum.IsSmoothing.smul X.toStructured
    (StructuredSingularityDatum.IsSmoothing.spatial X.toStructured
      (X.isSmoothing_linkSmoothing x) fun _ : Fin (l + 1) => 0) g
  refine cast (congrArg (fun b => X.toStructured.IsSmoothing b _) ?_) h
  refine ContinuousMap.ext fun s => ?_
  show g s • X.labelFrame x = β s
  generalize hα : β s = α
  have hp : α.proj = (β (ExtSimplex.vertex 0)).proj := hα ▸ X.proj_eq_of_continuous β s _
  have hg : g s = frameMatrix (EuclideanSpace.basisFun _ ℝ) α.basis := hα ▸ rfl
  obtain ⟨y, b⟩ := α
  obtain rfl : y = (β (ExtSimplex.vertex 0)).proj := hp
  rw [hg]
  exact congrArg (OrthonormalFrameB.mk _) (rotateBasis_frameMatrix _ _)

/-- **A section.** Forgetting the smoothings of a framed datum has a section that commutes with
the rotations of the frames: every family of frames has a smoothing, chosen alike in all degrees. -/
theorem exists_section_forgetSmoothing :
    ∃ f : X.toStructured.singularFrames ⟶ X.toStructured.smoothFrames,
      f ≫ X.toStructured.forgetSmoothing = 𝟙 _ ∧
      IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) f := by
  refine ⟨{ app := fun L => ↾fun β => ⟨(β, _), X.isSmoothing_linkSmoothing_family β⟩
            naturality := fun L L' θ => ?_ }, rfl, ⟨?_⟩⟩
  · ext β
    refine Subtype.ext (Prod.ext rfl ?_)
    show (X.linkSmoothing ((show C(ExtSimplex L.unop.len, X.toStructured.TopFrame) from β)
      (ExtSimplex.map θ.unop.toOrderHom (ExtSimplex.vertex 0))).proj.ofTopology).spatial _ = _
    rw [X.proj_eq_of_continuous _ (ExtSimplex.map θ.unop.toOrderHom (ExtSimplex.vertex 0))
      (ExtSimplex.vertex 0)]
    exact (SmoothingGraph.spatial_comp (fun _ : Fin (L.unop.len + 1) => (0 : Fin 1))
      θ.unop.toOrderHom _)
  · ext L p : 4
    exact Subtype.ext (Prod.ext rfl rfl)

end CobordismSingularities.SingularityDatum
