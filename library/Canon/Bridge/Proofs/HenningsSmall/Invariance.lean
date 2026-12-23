/-
Independence of the presentation for the Hennings invariant of closed 3-manifolds.
-/
import Canon.Bridge.Proofs.HenningsSmall.Presentation
import Canon.Hennings.BottomTangle.Proofs

/-!
# The Hennings invariant of a closed 3-manifold has one value

For a finite-dimensional ribbon Hopf algebra with a left integral that does not vanish at the
ribbon element and at its inverse, all presentations of a closed oriented 3-manifold
have the same value.

## Main results

* `Hennings.isBottomTangleInvariant_iff_of_closed`
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Hennings

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}
  {lam : A →ₗ[k] k}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
  {o : Manifold.Orientation (𝓡∂ 3) M}

/-- All presentations of a closed oriented 3-manifold have the same value, and it is the one and
only value of the invariant. -/
theorem isBottomTangleInvariant_iff_of_closed [Module.Finite k A]
    (hv : Hopf.IsRibbonElement k R v)
    (had : Hopf.IsAdInvariant k lam) (hlam : Hopf.IsLeftIntegralOn k lam)
    (hv0 : lam v ≠ 0) (hu0 : lam (Ring.inverse v) ≠ 0)
    {w : List (List Diagram.Elementary)} {n : ℕ} {f : Fin n → ℤ} (hw : IsPresentation w f M o)
    (x : k) :
    IsBottomTangleInvariant k R v lam M o x ↔ x = surgeryValue k R v lam w f := by
  refine ⟨?_, fun hx => ⟨⟨hv, had, hlam, hv0.isUnit, hu0.isUnit⟩, n, w, f, hw, hx.symm⟩⟩
  rintro ⟨-, n', w', f', hw', rfl⟩
  obtain ⟨T, hT⟩ := o.exists_otherCopy finrank_euclideanSpace_fin
  have hχ := hlam.isHenningsIntegral hv hv0 hu0
  obtain ⟨hd, K, hK, hs⟩ := hw
  obtain ⟨hd', K', hK', hs'⟩ := hw'
  exact (isHenningsTangleInvariant_surgeryValue hv hχ hT hd' hK' hs').unique hχ
    (isHenningsTangleInvariant_surgeryValue hv hχ hT hd hK hs)

end Hennings

end
