/-
The lattice of a surface without banded points is spanned by 3-manifolds without links.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.KnotVector

/-!
# The lattice without links

The lattice `S_p` of a connected surface without banded points is spanned by the vectors of
connected 3-manifolds that may contain links.  Those without links have the same span: an
uncoloured component of a link is a polynomial with coefficients in `O_p` in the colour
`v = (z + 2) / (1 - A ^ 2)`, and the colours that surgeries give span the same polynomials.

## Main results

* `WRT.PointStateSpace.connectedLattice_eq_span_manifolds`.
-/

open scoped Manifold ContDiff
open Set Polynomial BordismB Skein FurtherTheorems.GraphLikeBasis

noncomputable section

namespace WRT.PointStateSpace

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface}

/-- **The lattice is spanned by 3-manifolds alone.**  For an odd prime `p` and a connected surface
without banded points, the vectors of the connected 3-manifolds with boundary the surface that
contain no link span the lattice `S_p` over `O_p`. -/
theorem connectedLattice_eq_span_manifolds (hp : p.Prime) (hp2 : p ≠ 2)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) [ConnectedSpace S.surface.carrier] :
    connectedLattice p A (BandedPoints.empty S) =
      Submodule.span (integralRing p A) {v | ∃ F : PointFilling (BandedPoints.empty S),
        ConnectedSpace F.2.1.toBordismB.carrier ∧ (F.2.2 : Set F.2.1.toBordismB.carrier) = ∅ ∧
          mk p A F = v} := by
  have : Fact p.Prime := ⟨hp⟩
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨⟨⟨E, hE⟩, M, L, hL⟩, hM, rfl⟩
    obtain ⟨L', rfl⟩ := (isTangle_empty_outCollar_iff M L).1 hL
    obtain ⟨n, b, hb, hLb⟩ := L'.exists_bands
    have : ConnectedSpace M.toBordismB.carrier := hM
    have h := sum_cable_mem_span_manifolds hp2 hA M hb (P := fun _ => X)
      fun _ => X_mem_span_vColour hA
    have hX : (Fintype.piFinset fun _ : Fin n => (X : ℂ[X]).support) = {fun _ => 1} := by
      rw [support_X]
      exact Fintype.piFinset_singleton _
    rw [hX, Finset.sum_singleton] at h
    simp only [coeff_X_one, Finset.prod_const_one, one_smul] at h
    have hset : ((cable (𝓡∂ (2 + 1)) b fun _ => 1 : FramedLink _ _) :
        Set M.toBordismB.carrier) = L' := by
      refine Eq.trans ?_ hLb.symm
      rw [coe_cable hb, parallelStrip_one]
      rfl
    have hmk : ∀ (T : Set M.toBordismB.carrier)
        (hT : (BandedPoints.empty S).IsTangle M.toBordismB.outCollar T), T = L' →
          mk p A (P := BandedPoints.empty S) ⟨⟨E, hE⟩, M, T, hT⟩ = mk p A ⟨⟨E, hE⟩, M, L', hL⟩ := by
      rintro _ _ rfl
      rfl
    exact hmk _ _ hset ▸ h
  · rintro _ ⟨F, hF, -, rfl⟩
    exact ⟨F, hF, rfl⟩

end WRT.PointStateSpace
