import Canon.Bordism.SigmaManifold
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# Classes of manifolds with a given boundary

Calegari, Freedman and Walker identify two compact manifolds with the boundary `S` when some
diffeomorphism between them extends the identity of `S`. The library's classes ask in addition that
the diffeomorphism preserve orientation. If every component of the manifold meets the boundary, this
is no further condition: a diffeomorphism which is the identity on the boundary preserves the
orientation there, and so everywhere. Only for closed components do the orientations matter.

## Main results

* `Checks.MarkedManifolds.preserves_of_extends`: the orientation is preserved by itself.
* `Checks.MarkedManifolds.mk_eq_mk_iff`: the classes are those of the source.
-/

open scoped Manifold ContDiff
open Module

namespace Checks.MarkedManifolds

open BordismB Manifold

variable {m : ℕ} {S : ClosedOrientedManifold m}

/-- Two orientations of a manifold that induce the same orientation of the boundary agree at the
boundary points. -/
theorem toFun_eq_of_isBoundary {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) 1 W]
    {o o' : Manifold.Orientation (𝓡∂ (m + 1)) W} {j : S.carrier → W}
    (h : S.orientation.IsBoundary j o) (h' : S.orientation.IsBoundary j o') (x : S.carrier) :
    o.toFun (j x) = o'.toFun (j x) := by
  obtain ⟨hj, -, hrange, hinj, hd, hor⟩ := h
  obtain ⟨-, -, -, -, hd', hor'⟩ := h'
  have hbd : (𝓡∂ (m + 1)).IsBoundaryPoint (j x) := by
    have hx : j x ∈ (𝓡∂ (m + 1)).boundary W := hrange ▸ Set.mem_range_self x
    exact hx
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (TangentSpace (𝓡 m) x) :=
    Module.finBasis ℝ (EuclideanSpace ℝ (Fin m))
  obtain ⟨c, hc0, hci⟩ := exists_basis_isOutwardPointing ((hj x).mdifferentiableAt one_ne_zero)
    BoundarylessManifold.isInteriorPoint hbd (hinj x) hd b
  have key : c.orientation = o.toFun (j x) ↔ c.orientation = o'.toFun (j x) :=
    (hor x b c hc0 hci).symm.trans (hor' x b c hc0 hci)
  by_cases hc : c.orientation = o.toFun (j x)
  · exact hc.symm.trans (key.1 hc)
  · rw [(c.orientation_ne_iff_eq_neg _).1 (Ne.symm hc),
      (c.orientation_ne_iff_eq_neg _).1 (Ne.symm fun h => hc (key.2 h))]

variable {A B : SigmaManifold S}

/-- A diffeomorphism that extends the identity of `S` preserves orientation, if every component of
the manifold meets the boundary. -/
theorem preserves_of_extends (hA : ∀ x : A.carrier, ∃ p, A.boundaryMap p ∈ connectedComponent x)
    (f : A.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier)
    (hf : ∀ p, f (A.boundaryMap p) = B.boundaryMap p) :
    A.orientation.Preserves B.orientation f := by
  have hbij : ∀ x, Function.Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) f x) := fun x =>
    ((f.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hf1 : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) 1 f := f.contMDiff.of_le (by simp)
  obtain ⟨o, ho, -⟩ := Manifold.Orientation.existsUnique_preserves B.orientation hf1 hbij
  -- the orientation that `f` carries to that of `B` induces the same orientation of `S`
  let g : A.carrier ≃ₘ^1⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier :=
    ⟨f.toEquiv, hf1, f.symm.contMDiff.of_le (by simp)⟩
  have hbd : S.orientation.IsBoundary A.boundaryMap o := by
    have h := B.isBoundary_boundaryMap.of_diffeomorph rfl g ho
    rwa [show ⇑g.symm ∘ B.boundaryMap = A.boundaryMap from
      funext fun p => f.toEquiv.symm_apply_eq.2 (hf p).symm] at h
  intro x
  obtain ⟨p, hp⟩ := hA x
  have h0 : A.orientation.PreservesAt B.orientation f (A.boundaryMap p) := by
    rw [Manifold.Orientation.preservesAt_iff_carriesOrientation,
      toFun_eq_of_isBoundary A.isBoundary_boundaryMap hbd p]
    exact ho _
  exact h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_connectedComponent (fun y _ => f.isLocalDiffeomorph y) hp mem_connectedComponent

/-- The classes of the source: if every component of `A` meets the boundary, then `A` and `B` have
the same class exactly when a diffeomorphism between them extends the identity of `S`. -/
theorem mk_eq_mk_iff (hA : ∀ x : A.carrier, ∃ p, A.boundaryMap p ∈ connectedComponent x) :
    SigmaManifold.Class.mk A = SigmaManifold.Class.mk B ↔
      ∃ f : A.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier,
        ∀ p, f (A.boundaryMap p) = B.boundaryMap p := by
  rw [SigmaManifold.Class.mk_eq_mk]
  exact ⟨fun ⟨f, _, hf⟩ => ⟨f, hf⟩, fun ⟨f, hf⟩ => ⟨f, preserves_of_extends hA f hf, hf⟩⟩

end Checks.MarkedManifolds
