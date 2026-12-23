/-
The state spaces of Blanchet, Habegger, Masbaum and Vogel at roots of unity are finite
dimensional: proof.
-/
import Canon.Bridge.Proofs.BHMV.SplittingExistence
import Canon.Bridge.Proofs.Export.TQFT.SplittingFiniteness
import Canon.Bridge.Proofs.Export.TQFT.StandardHandlebodySpace
import Canon.Export.TQFT.FiniteBHMVStateSpace.Statements

/-!
# Finite dimensionality of the BHMV state spaces: proof

* `Export.finite_bhmvStateSpace_proved`: the theorem.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

open WRT

/-- The state spaces `V_A(Σ)` have finite dimension.

Route: the argument of `Canon.BHMVPlanar.finite_bhmvStateSpace` — the skein algebra of the planar
region below a handlebody is spanned by the diagrams of a band graph and each curve is a root of
the Chebyshev polynomial modulo the null skeins
(`Canon.ChordCalculus.Rules.moduleFinite_of_isIntegral`,
`Canon.SkeinModule.unionMap_threadEach_eq_zero`) — redone modulo the skeins null under every
embedding, as a departure, so that it applies to every splitting and not only to standard
handlebodies (`Export.finite_piTensorProduct_bhmvSpace`); splittings exist by
`WRT.HeegaardSplitting.exists_components_nonempty`.  The space of the standard handlebodies
together is that of `Canon.BHMVPlanar.finite_bhmvStateSpace`
(`Export.exists_linearEquiv_standardStateSpace`). -/
theorem finite_bhmvStateSpace_proved :
    ∀ {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
      [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F]
      (oF : Manifold.Orientation (𝓡 2) F) {K : Type*} [Field K] (A : Kˣ),
      IsOfFinOrder A → A ^ 4 ≠ 1 →
      (∃ (n : ℕ) (U : Fin n → TopologicalSpace.Opens F)
        (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin n → ℕ),
        (∀ x : F, ∃! i, x ∈ U i) ∧ (∀ i, (oU i).Preserves oF Subtype.val) ∧
        ∀ i, Nonempty (HeegaardSplitting (oU i) (g i))) ∧
      ∀ {n : ℕ} (U : Fin n → TopologicalSpace.Opens F)
        (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin n → ℕ),
        (∀ x : F, ∃! i, x ∈ U i) → (∀ i, (oU i).Preserves oF Subtype.val) →
        ∀ s : ∀ i, HeegaardSplitting (oU i) (g i),
          Module.Finite K (surfaceStateSpace s K A) ∧
            Module.Finite K (StandardStateSpace (List.ofFn g) K A) := by
  intro F _ _ _ _ _ oF K _ A hA hA4
  exact ⟨WRT.HeegaardSplitting.exists_components_nonempty oF,
    fun U oU g hU _ s => ⟨finite_piTensorProduct_bhmvSpace hA hA4 hU s, by
      obtain ⟨Θ, -⟩ := exists_linearEquiv_standardStateSpace (List.ofFn g) K A
      have := Canon.BHMVPlanar.finite_bhmvStateSpace hA hA4 (List.ofFn g)
      exact Module.Finite.equiv Θ⟩⟩

end Export

end
