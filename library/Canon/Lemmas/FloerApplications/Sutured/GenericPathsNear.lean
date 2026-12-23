/-
Generic paths on a balanced diagram come near the complex structure.
-/
import Canon.Lemmas.Sutured.GenericPaths

/-!
# Generic paths near the complex structure

A property of a generic path holds for paths as near as one likes to the constant path at the
complex structure, in the topology of paths, which also controls the derivatives in the parameter.

## Main results

* `Sutured.SurfaceFloerData.HoldsForGenericPath.exists_near`: such a path.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace Sutured.SurfaceFloerData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- **A generic property and one of all paths near the complex structure are shared**, up to the
values outside the unit interval. -/
theorem HoldsForGenericPath.exists_near {P : T.Path → Prop} (hP : T.HoldsForGenericPath P)
    {Q : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct → Prop}
    (hQ : ∀ᶠ K in 𝓝[{K | IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal
      T.metric K}] complexStructurePath (d := D.size) D.SymProduct, Q K) :
    ∃ (J : T.Path) (K : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct),
      EqOn J.1 K (Icc 0 1) ∧ P J ∧ Q K := by
  obtain ⟨U, hU, hj, G, -, hd, hG⟩ := hP
  obtain ⟨F, hF⟩ := id T.exists_isNearlySymmetric
  have hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal T.metric
      (complexStructurePath (d := D.size) D.SymProduct) :=
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I hF.1.2.2.2.1 T.metric
  let p₀ : nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric
      (T.structures ∩ U) :=
    ⟨complexStructurePath (d := D.size) D.SymProduct, hJ₀,
      fun s hs => ⟨((nearlySymmetricPaths_structures (T := T)).symm.subset hJ₀).2 s hs, hj⟩⟩
  have hev : ∀ᶠ K in 𝓝 p₀, Q K.1 :=
    (tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.tendsto p₀,
      Eventually.of_forall fun K => K.2.1⟩).eventually hQ
  obtain ⟨K, hKQ, hKG⟩ := mem_closure_iff_nhds.1 (hd p₀) _ hev
  obtain ⟨J, hJ, hPJ⟩ := hG K hKG
  exact ⟨J, K.1, hJ, hPJ, hKQ⟩

end Sutured.SurfaceFloerData
