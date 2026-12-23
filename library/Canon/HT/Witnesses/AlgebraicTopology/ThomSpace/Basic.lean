import Canon.AlgebraicTopology.ThomSpace.Basic

open Bundle

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.ThomSpace.Basic

/-- The map of vector bundles `ε¹_ℝ → ε¹_ℝ`, `⟨b, v⟩ ↦ ⟨b, b v⟩`, over the identity of `ℝ`: the
fibre map over `b` is multiplication by `b`, a linear isomorphism for `b ≠ 0` and zero over `0`.
See more: May, A Concise Course in Algebraic Topology, §1, unnumbered, prose (p. 187).
Catalogue: ht-def-map-of-vector-bundles. -/
def scaleByBase : VectorBundleMap ℝ ℝ (Trivial ℝ ℝ) ℝ (Trivial ℝ ℝ) where
  baseMap := id
  fiberMap b := LinearMap.lsmul ℝ ℝ b
  continuous_baseMap := continuous_id
  continuous_toFun := by
    have h : Continuous fun x : TotalSpace ℝ (Trivial ℝ ℝ) =>
        (Trivial.homeomorphProd ℝ ℝ).symm
          ((Trivial.homeomorphProd ℝ ℝ x).1,
            (Trivial.homeomorphProd ℝ ℝ x).1 * (Trivial.homeomorphProd ℝ ℝ x).2) := by
      have hp := (Trivial.homeomorphProd ℝ ℝ).continuous
      exact (Trivial.homeomorphProd ℝ ℝ).symm.continuous.comp
        (hp.fst.prodMk (hp.fst.mul hp.snd))
    exact h

/-- The fibre map of `scaleByBase` over `b` is multiplication by `b`. -/
theorem scaleByBase_toFun (b v : ℝ) :
    scaleByBase.toFun ⟨b, v⟩ = ⟨b, b * v⟩ :=
  rfl

/-- `scaleByBase` is not a fibrewise isomorphism: it kills the fibre over `0`. -/
theorem scaleByBase_fiberMap_zero (v : ℝ) : scaleByBase.fiberMap 0 v = 0 := by
  simp [scaleByBase]

end HT.Witnesses.AlgebraicTopology.ThomSpace.Basic

