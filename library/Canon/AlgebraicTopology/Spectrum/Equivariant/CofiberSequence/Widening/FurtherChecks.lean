import Canon.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence


universe w u v

open CategoryTheory OnePoint Topology unitInterval Set

noncomputable section

namespace CoordinateFree.GPrespectrum.FurtherChecks

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} {X Y : GPrespectrum.{w, u, v} 𝒰}

theorem circleQuot_lt {s t : I} (hs : 0 < (s : ℝ)) (ht : (t : ℝ) < 1) (hst : (s : ℝ) < t) :
    ∃ a b : ℝ, circleQuot s = (a : OnePoint ℝ) ∧ circleQuot t = (b : OnePoint ℝ) ∧ a < b := by
  have hs' : 2 * (s : ℝ) - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
  have ht' : 2 * (t : ℝ) - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨(orderIsoIooNegOneOne ℝ).symm ⟨_, hs'⟩, (orderIsoIooNegOneOne ℝ).symm ⟨_, ht'⟩,
    ?_, ?_, ?_⟩
  · simp only [circleQuot, ContinuousMap.coe_mk, collapse, dif_pos hs', iooHomeo_some]
  · simp only [circleQuot, ContinuousMap.coe_mk, collapse, dif_pos ht', iooHomeo_some]
  · exact (orderIsoIooNegOneOne ℝ).symm.strictMono (Subtype.mk_lt_mk.2 (by linarith))

end CoordinateFree.GPrespectrum.FurtherChecks
