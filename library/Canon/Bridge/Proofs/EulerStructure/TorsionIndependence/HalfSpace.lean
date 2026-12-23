/-
The maximal abelian torsion of a closed three-manifold charted over the half-space.
-/
import Canon.Bridge.Proofs.EulerStructure.TorsionIndependence.ExistsUnique
import Canon.Lemmas.EulerStructure.CanonicalModelChange
import Canon.Manifold.Orientation.ModelChange

/-!
# The torsion `τ(M, e, ω)` in the half-space model

A compact three-manifold charted over the half-space, with empty boundary, is a manifold over
`ℝ³` with the same smooth structure, and the canonical correspondence of Euler structures is the
same for the two models.  So its maximal abelian torsion exists and is unique.

* `SmoothEulerStructure.existsUnique_isMaximalAbelianTorsion_halfSpace`: the statement.
-/

open AlgebraicTopology Topology Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace SmoothEulerStructure

/-- **The maximal abelian torsion is well defined, in the half-space model.**  For a closed
connected oriented three-manifold `M`, a smooth Euler structure `e` and a homology orientation
`w`, exactly one element of `Q(H₁(M))` is the torsion `τ(M, e, w)`. -/
theorem existsUnique_isMaximalAbelianTorsion_halfSpace {M : Type u} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
    (e : SmoothEulerStructure (𝓡∂ 3) M) (w : AlgebraicTopology.HomologyOrientation M) :
    ∃! q, IsMaximalAbelianTorsion (𝓡∂ 3) e w q := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Quotient.exists_rep e
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Manifold.OverEuclidean 3 M))
  have : IsManifold (𝓡 3) ∞ M :=
    inferInstanceAs (IsManifold (𝓡 3) ∞ (Manifold.OverEuclidean 3 M))
  have h : ContMDiff (𝓡∂ 3) (𝓡 3) 1 (id : M → M) :=
    (Manifold.OverEuclidean.diffeomorph 3 M ∞).contMDiff.of_le (by simp)
  have h' : ContMDiff (𝓡 3) (𝓡∂ 3) 1 (id : M → M) :=
    (Manifold.OverEuclidean.diffeomorph 3 M ∞).symm.contMDiff.of_le (by simp)
  have h1 : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let o' : Manifold.Orientation (𝓡 3) M := Manifold.OverEuclidean.orientation (M := M) 3 o
  let σ : SmoothEulerStructure (𝓡 3) M := mk _ (hv.changeModel h h')
  obtain ⟨q, hq, -⟩ := existsUnique_isMaximalAbelianTorsion o' σ w
  obtain ⟨⟨T, cw, fin, E, hE, -⟩, hall⟩ := hq
  have hback : ∀ x, mfderiv (𝓡 3) (𝓡∂ 3) (id : M → M) x
      (mfderiv (𝓡∂ 3) (𝓡 3) (id : M → M) x (v x)) = v x := fun x =>
    mfderiv_id_mfderiv_id h' h x (v x)
  have hE₀ : IsCanonical (𝓡∂ 3) (cw := cw) (fin := fin) T E (mk v hv) := by
    have h1 := IsCanonical.changeModel (cw := cw) (fin := fin) h' h hE
    have h2 : mk (fun x => mfderiv (𝓡 3) (𝓡∂ 3) (id : M → M) x
        (mfderiv (𝓡∂ 3) (𝓡 3) (id : M → M) x (v x)))
        ((hv.changeModel h h').changeModel h' h) = mk v hv := by
      congr 1
      exact funext hback
    exact h2 ▸ h1
  refine ⟨q, ⟨⟨T, cw, fin, E, hE₀, hall T cw fin E hE⟩, fun T' cw' fin' E' hE' => ?_⟩,
    fun q' hq' => ?_⟩
  · exact hall T' cw' fin' E' (IsCanonical.changeModel (cw := cw') (fin := fin') h h' hE')
  · exact (Topology.CWComplex.IsMaximalAbelianTorsion.existsUnique_of_connectedSpace
      (cw := cw) (fin := fin) E w).unique (hq'.2 T cw fin E hE₀) (hall T cw fin E hE)

end SmoothEulerStructure

end
