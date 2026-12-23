import Canon.AlgebraicTopology.Spectrum.StableStem

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.StableStem

/-- The mod-2 intersection form of the torus on `H¹(T²; ℤ/2) = ℤ/2 × ℤ/2`: the hyperbolic form
`((x, y), (x', y')) ↦ x y' + y x'`. -/
def torusIntersectionForm : LinearMap.BilinForm (ZMod 2) (ZMod 2 × ZMod 2) :=
  LinearMap.BilinForm.linMulLin (LinearMap.fst _ _ _) (LinearMap.snd _ _ _) +
    LinearMap.BilinForm.linMulLin (LinearMap.snd _ _ _) (LinearMap.fst _ _ _)

/-- The torus intersection form is nondegenerate (it is the hyperbolic plane). -/
theorem torusIntersectionForm_nondegenerate : torusIntersectionForm.Nondegenerate := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have h1 := hv (1, 0)
    have h2 := hv (0, 1)
    revert h1 h2
    revert v
    decide
  · have h1 := hv (1, 0)
    have h2 := hv (0, 1)
    revert h1 h2
    revert v
    decide

/-- The quadratic refinement `(x, y) ↦ x y` of the torus intersection form (Arf invariant `0`,
the framing of `T²` that bounds). -/
def torusSplitRefinement : torusIntersectionForm.QuadraticRefinement where
  toQuadraticForm := QuadraticMap.linMulLin (LinearMap.fst _ _ _) (LinearMap.snd _ _ _)
  polarBilin_eq := LinearMap.ext₂ fun v w => by revert v w; decide

/-- The split refinement is `(x, y) ↦ x y`. -/
theorem torusSplitRefinement_apply (v : ZMod 2 × ZMod 2) :
    torusSplitRefinement.toQuadraticForm v = v.1 * v.2 :=
  rfl

/-- The split refinement has Arf invariant `0`. -/
theorem torusSplitRefinement_arf : torusSplitRefinement.toQuadraticForm.arf = 0 := by
  decide

/-- The quadratic refinement `(x, y) ↦ x² + x y + y²` of the torus intersection form (Arf
invariant `1`, the Lie framing of `T²`, whose class generates `πˢ₂ = ℤ/2`). -/
def torusLieRefinement : torusIntersectionForm.QuadraticRefinement where
  toQuadraticForm :=
    QuadraticMap.linMulLin (LinearMap.fst _ _ _) (LinearMap.fst _ _ _) +
      QuadraticMap.linMulLin (LinearMap.fst _ _ _) (LinearMap.snd _ _ _) +
      QuadraticMap.linMulLin (LinearMap.snd _ _ _) (LinearMap.snd _ _ _)
  polarBilin_eq := LinearMap.ext₂ fun v w => by revert v w; decide

/-- The Lie refinement has Arf invariant `1`. -/
theorem torusLieRefinement_arf : torusLieRefinement.toQuadraticForm.arf = 1 := by
  decide

end HT.Witnesses.AlgebraicTopology.Spectrum.StableStem

end

