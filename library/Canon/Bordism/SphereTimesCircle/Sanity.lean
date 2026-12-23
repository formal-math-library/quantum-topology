/-
Tests for `S² × S¹` as a closed oriented 3-manifold.
-/
import Canon.Bordism.SphereTimesCircle
import Canon.Lemmas.Bordism.ThickenedCircle
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.Bordism.CircleWeight

/-!
# Tests for `BordismB.ClosedOrientedManifold.IsSphereTimesCircle`

`S² × S¹`, charted over `ℝ³`, is one; the 3-sphere, being simply connected, and the empty manifold
are none, and neither is a disconnected manifold, such as two copies of `S² × S¹`; the notion
depends only on the oriented diffeomorphism class, and, since reflecting the circle reverses the
orientation, it is unchanged when the orientation is reversed.
-/

namespace BordismB.SphereTimesCircleSanity

open ClosedOrientedManifold
open scoped Manifold ContDiff

/-- The product itself, charted over `ℝ³`. -/
theorem exists_isSphereTimesCircle : ∃ P : ClosedOrientedManifold 3, P.IsSphereTimesCircle :=
  ⟨SphereCircle.manifold, SphereCircle.prod, SphereCircle.preserves_prod⟩

/-- The 3-sphere is not `S² × S¹`. -/
theorem not_isSphereTimesCircle_sphere :
    ¬ ({ carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
         orientation := Manifold.sphereOrientation 3 } : ClosedOrientedManifold 3).IsSphereTimesCircle := by
  rintro ⟨ψ, -⟩
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  exact Manifold3.not_simplyConnectedSpace_prod_circle (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    ψ.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

/-- The empty manifold is not `S² × S¹`. -/
theorem not_isSphereTimesCircle_empty : ¬ (ClosedOrientedManifold.empty 3).IsSphereTimesCircle := by
  rintro ⟨ψ, -⟩
  obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3)))
    (r := (1 : ℝ)) |>.2 zero_le_one
  exact isEmptyElim (ψ.symm (⟨v, hv⟩, 1))

/-- An oriented diffeomorphism carries the property along. -/
theorem isSphereTimesCircle_of_diffeomorph {P Q : ClosedOrientedManifold 3}
    (e : Q.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ P.carrier) (he : Q.orientation.Preserves P.orientation e)
    (h : P.IsSphereTimesCircle) : Q.IsSphereTimesCircle := by
  obtain ⟨ψ, hψ⟩ := h
  exact ⟨e.trans ψ, fun x => (hψ (e x)).comp (he x) (ψ.mdifferentiable (by simp) _)
    (e.mdifferentiable (by simp) x)⟩

/-- A copy of `S² × S¹` is connected. -/
theorem connectedSpace_of_isSphereTimesCircle {P : ClosedOrientedManifold 3}
    (h : P.IsSphereTimesCircle) : ConnectedSpace P.carrier := by
  obtain ⟨ψ, -⟩ := h
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  exact ψ.toHomeomorph.symm.surjective.connectedSpace ψ.toHomeomorph.symm.continuous

/-- Two copies of `S² × S¹` are not `S² × S¹`. -/
theorem not_isSphereTimesCircle_sum_self {P : ClosedOrientedManifold 3}
    (hP : P.IsSphereTimesCircle) : ¬ (P.sum P).IsSphereTimesCircle := fun h => by
  have : ConnectedSpace (P.carrier ⊕ P.carrier) := connectedSpace_of_isSphereTimesCircle h
  have hne := (connectedSpace_of_isSphereTimesCircle hP).toNonempty
  have hc : IsClopen (Set.range (Sum.inl : P.carrier → P.carrier ⊕ P.carrier)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  rcases isClopen_iff.1 hc with he | he
  · exact (Set.range_nonempty Sum.inl).ne_empty he
  · obtain ⟨y, hy⟩ := he.symm ▸ Set.mem_univ (Sum.inr hne.some : P.carrier ⊕ P.carrier)
    exact Sum.inl_ne_inr hy

/-- The orientation does not matter: reflecting the circle carries a copy of `S² × S¹` to the
oppositely oriented one. -/
theorem isSphereTimesCircle_reverse {P : ClosedOrientedManifold 3}
    (h : P.IsSphereTimesCircle) : P.reverse.IsSphereTimesCircle := by
  obtain ⟨ψ, hψ⟩ := h
  have h1 : ((Manifold.sphereOrientation 2).prod Surface.circleOrientation).Preserves
      ((Manifold.sphereOrientation 2).prod (-Surface.circleOrientation))
      (Manifold.prodCongrDiffeomorph
        (Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
        circleConjugation) :=
    Manifold.Orientation.Preserves.prodMap
      (Manifold.Orientation.preserves_diffeomorph_refl _) Surface.reverses_circleOrientation_inv
      ((Diffeomorph.refl (𝓡 2) _ ∞).mdifferentiable (by simp))
      (circleConjugation.mdifferentiable (by simp))
  rw [Manifold.Orientation.prod_neg] at h1
  refine ⟨ψ.trans (Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡 2) _ ∞) circleConjugation),
    ?_⟩
  have h2 := Manifold.Orientation.Preserves.diffeomorph_trans hψ h1
  have h3 := Manifold.Orientation.preserves_neg_neg_iff.2 h2
  rw [Manifold.Orientation.neg_neg] at h3
  exact h3

end BordismB.SphereTimesCircleSanity
