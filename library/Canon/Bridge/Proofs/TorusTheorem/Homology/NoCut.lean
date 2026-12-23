/-
An irreducible piece has no large cut in its universal covering.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Setting
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.PiTwo

/-!
# A lifted piece has no large cut

A large cut gives, as in the proof of the sphere theorem, an embedded sphere which is not
null-homotopic, and an irreducible manifold has none.

## Main results

* `TorusTheorem.IsLiftedPiece.not_isLargeCut`
-/

open Set Topology Geometry Canon
open scoped Manifold

noncomputable section

namespace TorusTheorem

open Canon.SphereTheorem (IsLargeCut)

variable {M T E : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsPLManifold (𝓡∂ 3) M] [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

/-- No set of lifted tetrahedra of a lifted piece is a cut with two large sides. -/
theorem IsLiftedPiece.not_isLargeCut (h : IsLiftedPiece p K ρ coord) (A : Set (Finset T)) :
    ¬ IsLargeCut p K ρ A := by
  classical
  intro hA
  have : T2Space M := IsPLManifold.toT2Space (𝓡∂ 3)
  have := h.universal.simplyConnectedSpace
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (H := EuclideanHalfSpace 3) (M := M)
  have : LocallyPathConnectedSpace T :=
    locallyPathConnectedSpace_of_isLocalHomeomorph h.universal.isCoveringMap.isLocalHomeomorph
  obtain ⟨A', hA', hn⟩ := h.covered.exists_nested_isLargeCut ⟨A, hA⟩
  obtain ⟨K', P, S, f, -, hS⟩ := h.covered.exists_isSeparatingSurface hA' hn
  obtain ⟨E', _, _, _, K'', ρ', P', S', f', hS', hπ⟩ :=
    hS.exists_injective h.covered.isCoveringMap
  let ι : C(S', M) :=
    ⟨_, continuousOn_iff_continuous_domRestrict.1 (hS'.isPLMapOn.1.mono hS'.subset_space)⟩
  obtain ⟨j, hj⟩ := hS'.exists_bijOn_plSphere h.covered.isCoveringMap
    h.bounded.isOrientableManifold (ι := ι) (fun _ => rfl) (hπ ι fun _ => rfl)
  obtain ⟨-, g, -, hinj, hrange⟩ := hS'.exists_embedded_sphere hj
  refine hS'.not_nullhomotopic h.covered.isCoveringMap hinj hrange
    (nullhomotopic_of_boundsBall hrange.subset
      (h.bounded.isIrreducible.2 (ρ' '' S') ?_ hS'.isTwoSided_image))
  have : CompactSpace (plSphere 2) := isCompact_iff_compactSpace.1 (isCompact_plSphere 2)
  exact ⟨((Homeomorph.setCongr hrange).symm.trans
    (g.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph.symm).trans
      (plSphereHomeomorph 2)⟩

end TorusTheorem

end
