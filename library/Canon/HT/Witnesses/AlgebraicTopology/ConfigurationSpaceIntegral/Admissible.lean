import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.Admissible

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.ConfigurationSpaceIntegral.Admissible

/-- `S²`, the unit sphere of `ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- `dim ℝ³ = 2 + 1`, for the manifold structure of `S²`. -/
instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The unit tangent bundle `ST ℝ³ = ℝ³ × S² → ℝ³` with the antipode `(y, v) ↦ (y, -v)`, trivialised
by the identity over all of `ℝ³`. -/
def unitTangentBundleR3 :
    Manifold.AntipodalSphereBundle ((𝓡 3).prod (𝓡 2)) (EuclideanSpace ℝ (Fin 3) × S2)
      (EuclideanSpace ℝ (Fin 3)) 3 where
  proj := Prod.fst
  antipode x := (x.1, -x.2)
  contMDiff_antipode := contMDiff_fst.prodMk (contMDiff_neg_sphere.comp contMDiff_snd)
  proj_antipode _ := rfl
  trivAt _ :=
    { (Homeomorph.refl (EuclideanSpace ℝ (Fin 3) × S2)).toOpenPartialHomeomorph with
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := preimage_univ.symm
      target_eq := univ_prod_univ.symm
      proj_toFun := fun _ _ ↦ rfl }
  mem_baseSet_trivAt _ := mem_univ _
  trivAt_antipode _ _ _ := rfl

end HT.Witnesses.AlgebraicTopology.ConfigurationSpaceIntegral.Admissible

