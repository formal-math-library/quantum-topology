/-
Stable diffeomorphism of bordisms by projective planes does not depend on collars.
-/
import Canon.Bordism.ProjectivePlaneStable
import Canon.Lemmas.Bordism.GluckCriterion.PlaneModel
import Canon.Lemmas.Bordism.SphereProductSum
import Canon.Lemmas.Bordism.StableInvariance.Sum
import Canon.Lemmas.Manifold.InteriorInfinite

/-!
# `CP²`-stably diffeomorphic bordisms without collars

Bordisms carry collars, and their equivalences respect them near the boundary.  For stable
diffeomorphism by complex projective planes the collars do not matter: it is enough that the sums
are diffeomorphic by a map that keeps the orientation and the identifications of the ends.

## Main results

* `BordismB.exists_isProjectivePlaneSum`: sums with a projective plane exist.
* `BordismB.isProjectivePlaneStablyDiffeomorphic_iff_exists_diffeomorph`.
-/

open Function Kirby
open scoped Manifold ContDiff

namespace BordismB

variable {A B : ClosedOrientedManifold 3}

/-- A bordism with an interior point has a positive ball. -/
theorem exists_isBall_of_isInteriorPoint (W : BordismB A B) {x : W.carrier}
    (hx : (𝓡∂ 4).IsInteriorPoint x) : ∃ i, W.IsBall i := by
  obtain ⟨V, S, ψ, -, hs⟩ := exists_isSphereProductSum W hx
  obtain ⟨i, _, _, _, hd⟩ := hs.exists_euclidean
  exact ⟨i, hd.isBall⟩

/-- A bordism with an interior point has a sum with a projective plane of either orientation,
formed in its interior. -/
theorem exists_isProjectivePlaneSum (o : Manifold.Orientation (𝓡 4) ProjectivePlane)
    (W : BordismB A B) {x : W.carrier} (hx : (𝓡∂ 4).IsInteriorPoint x) :
    ∃ V, IsProjectivePlaneSum o W V := by
  have e := preserves_projectivePlaneModelDiffeo (-o)
  have e' := preserves_projectivePlaneModelDiffeo o
  let c := (projectivePlaneModelDiffeo (-o)).trans (projectivePlaneModelDiffeo o).symm
  have hc (y) : (projectivePlaneModel (-o)).orientation.PreservesAt
      (-(projectivePlaneModel o).orientation) c y :=
    e.diffeomorph_trans (Manifold.Orientation.preserves_neg_neg_iff.2 e'.diffeomorph_symm) y
  obtain ⟨i, hi, hii, hip⟩ := exists_isBall_of_isInteriorPoint W hx
  obtain ⟨k, hk, hki, hkp⟩ := exists_isBall_of_isInteriorPoint (projectivePlaneModel (-o))
    (((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).2 (notMem_boundary_of_closed _
      ((projectivePlaneModelDiffeo (-o)).symm (.mk ⟨fun _ => 1, by simp [funext_iff]⟩))))
  obtain ⟨V, j₁, j₂, hV⟩ := exists_isSumData (o := stdOrientation) hi hii (i₂ := c ∘ k)
    (fun v => IsLocalDiffeomorphAt.comp _ _ (hk v) (c.isLocalDiffeomorph _))
    (c.injective.comp hki) hip fun v => Manifold.Orientation.PreservesAt.comp (hc _) (hkp v)
      (c.contMDiff.mdifferentiableAt (by simp)) ((hk v).contMDiffAt.mdifferentiableAt (by simp))
  exact ⟨V, _, projectivePlaneModelDiffeo o, e', hV.isInteriorSum⟩

/-- **Two bordisms are `CP²`-stably diffeomorphic if and only if** their connected sums with equally
many projective planes of each orientation, taken in the interiors, are diffeomorphic by an
orientation-preserving map that carries each end to the same end, point by point. -/
theorem isProjectivePlaneStablyDiffeomorphic_iff_exists_diffeomorph (W W' : BordismB A B) :
    W.IsProjectivePlaneStablyDiffeomorphic W' ↔ ∃ (n m : ℕ) (U V U' V' : BordismB A B),
      IsProjectivePlaneSums ProjectivePlane.orientation n W U ∧
      IsProjectivePlaneSums (-ProjectivePlane.orientation) m U V ∧
      IsProjectivePlaneSums ProjectivePlane.orientation n W' U' ∧
      IsProjectivePlaneSums (-ProjectivePlane.orientation) m U' V' ∧
      ∃ φ : V.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ V'.carrier, V.orientation.Preserves V'.orientation φ ∧
        (∀ a, φ (V.inEnd a) = V'.inEnd a) ∧ ∀ b, φ (V.outEnd b) = V'.outEnd b := by
  constructor
  · rintro ⟨n, m, U, V, U', V', hU, hV, hU', hV', h⟩
    exact ⟨n, m, U, V, U', V', hU, hV, hU', hV', exists_boundary_fix h⟩
  · rintro ⟨n, m, U, V, U', V', hU, hV, hU', hV', φ, hφ, hi, ho⟩
    rcases isEmpty_or_nonempty V.carrier with he | hne
    · have hA : IsEmpty A.carrier := ⟨fun a => he.false (V.inEnd a)⟩
      have hB : IsEmpty B.carrier := ⟨fun b => he.false (V.outEnd b)⟩
      exact ⟨n, m, U, V, U', V', hU, hV, hU', hV', φ, hφ,
        ⟨1, one_pos, fun p => (hA.false p.2).elim⟩, ⟨1, one_pos, fun p => (hB.false p.2).elim⟩⟩
    · obtain ⟨x, hx⟩ := ((𝓡∂ 4).dense_interior (M := V.carrier)).nonempty
      obtain ⟨X, S, ψ, hψ, hs⟩ := exists_isProjectivePlaneSum (-ProjectivePlane.orientation) V hx
      obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := hs.exists_sumData
      exact ⟨n, m + 1, U, X, U', X, hU, ⟨V, hV, S, ψ, hψ, hs⟩, hU',
        ⟨V', hV', S, ψ, hψ, (hd.map φ hφ hi ho).isInteriorSum⟩, Equiv.refl X⟩

end BordismB
