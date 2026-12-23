/-
The feet of handles of index one in diffeomorphic surfaces correspond.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Basic
import Canon.Lemmas.BordismPresentation.Generation.Proofs.SurfaceDiscs

/-!
# Feet in corresponding components

Let two closed oriented surfaces be identified by an orientation preserving diffeomorphism, and
let each carry a pair of disjoint smooth planes, with the centres in corresponding components and
corresponding planes of one sign.  Then an orientation preserving diffeomorphism carries the
closed unit discs of the first pair onto those of the second, parameters kept.

## Main results

* `BordismPresentation.Generation.exists_diffeomorph_eqOn_discPairs`: the correspondence.
-/

open Set Function Metric BordismB
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Generation

/-- The reflection of the plane keeps the norm. -/
theorem norm_reflectPlane (v : EuclideanSpace ℝ (Fin 2)) :
    ‖Canon.Cone.reflectPlane v‖ = ‖v‖ := by
  unfold Canon.Cone.reflectPlane
  exact LinearIsometryEquiv.norm_map _ v

/-- The reflection of the plane is an involution. -/
theorem reflectPlane_reflectPlane (v : EuclideanSpace ℝ (Fin 2)) :
    Canon.Cone.reflectPlane (Canon.Cone.reflectPlane v) = v := by
  ext i
  fin_cases i <;> simp [Canon.Cone.reflectPlane]

variable {L L' : ClosedOrientedManifold 2} {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
  {d' : Bool → EuclideanSpace ℝ (Fin 2) → L'.carrier}

/-- **Pairs of feet correspond.**  Two disc pairs with centres in components which correspond
under an orientation preserving diffeomorphism, and with corresponding planes of one sign, are
carried to each other on the closed unit discs by such a diffeomorphism. -/
theorem exists_diffeomorph_eqOn_discPairs (hd : Handle.IsDiscPair d) (hd' : Handle.IsDiscPair d')
    (a : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier) (ha : L.orientation.Preserves L'.orientation a)
    (hcomp : ∀ i, d' i 0 ∈ connectedComponent (a (d i 0)))
    (hsign : ∀ i, (Manifold.Orientation.euclidean 2).Preserves L.orientation (d i) ↔
      (Manifold.Orientation.euclidean 2).Preserves L'.orientation (d' i)) :
    ∃ ψ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier, L.orientation.Preserves L'.orientation ψ ∧
      ∀ i, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ψ (d i v) = d' i v := by
  classical
  -- the sign of each plane, and the planes made positive
  let R : Bool → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := fun i =>
    if (Manifold.Orientation.euclidean 2).Preserves L.orientation (d i) then
      ContinuousLinearEquiv.refl ℝ _
    else Canon.Cone.reflectPlane
  have hRn : ∀ i v, ‖R i v‖ = ‖v‖ := fun i v => by
    by_cases h : (Manifold.Orientation.euclidean 2).Preserves L.orientation (d i) <;>
      simp [R, h, norm_reflectPlane]
  have hRR : ∀ i v, R i (R i v) = v := fun i v => by
    by_cases h : (Manifold.Orientation.euclidean 2).Preserves L.orientation (d i) <;>
      simp [R, h, reflectPlane_reflectPlane]
  have hR : ∀ i v, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (R i) v := fun i v =>
    (R i).toDiffeomorph.isLocalDiffeomorph v
  let e : Bool → EuclideanSpace ℝ (Fin 2) → L'.carrier := fun i => a ∘ d i ∘ R i
  let e' : Bool → EuclideanSpace ℝ (Fin 2) → L'.carrier := fun i => d' i ∘ R i
  have he : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (e i) := fun i v =>
    ((hR i v).comp (g := d i) (hg := hd.isLocalDiffeomorph i _)).comp (g := a)
      (hg := a.isLocalDiffeomorph _)
  have he' : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (e' i) := fun i v =>
    (hR i v).comp (g := d' i) (hg := hd'.isLocalDiffeomorph i _)
  have heo : ∀ i, (Manifold.Orientation.euclidean 2).Preserves L'.orientation (e i) := fun i => by
    refine ha.comp (g := d i ∘ R i) ?_ (a.contMDiff.mdifferentiable (by simp))
      (((hd.isLocalDiffeomorph i).contMDiff.comp (R i).toDiffeomorph.contMDiff).mdifferentiable
        (by simp))
    by_cases h : (Manifold.Orientation.euclidean 2).Preserves L.orientation (d i)
    · simp [R, h]
    · simpa [R, h] using
        (preserves_or_preserves_comp_reflectPlane _ (hd.isLocalDiffeomorph i)).resolve_left h
  have heo' : ∀ i, (Manifold.Orientation.euclidean 2).Preserves L'.orientation (e' i) := fun i => by
    by_cases h : (Manifold.Orientation.euclidean 2).Preserves L.orientation (d i)
    · simpa [e', R, h] using (hsign i).1 h
    · simpa [e', R, h] using (preserves_or_preserves_comp_reflectPlane _
        (hd'.isLocalDiffeomorph i)).resolve_left fun h' => h ((hsign i).2 h')
  obtain ⟨g, hgo, hg⟩ := exists_diffeomorph_eqOn_two_discs L'.orientation he
    (fun i => a.injective.comp
      ((hd.injective.comp (Prod.mk_right_injective i)).comp (R i).injective))
    (disjoint_left.2 fun _ ⟨u, hu⟩ ⟨v, hv⟩ => hd.ne _ _ (a.injective (hu.trans hv.symm)))
    heo he'
    (fun i => (hd'.injective.comp (Prod.mk_right_injective i)).comp (R i).injective)
    (disjoint_left.2 fun _ ⟨u, hu⟩ ⟨v, hv⟩ => hd'.ne _ _ (hu.trans hv.symm))
    heo' (fun i => by simpa [e, e'] using hcomp i)
  refine ⟨a.trans g, (hgo _).comp ha (g.contMDiff.mdifferentiable (by simp))
    (a.contMDiff.mdifferentiable (by simp)), fun i v hv => ?_⟩
  have h := hg i (R i v) (mem_closedBall_zero_iff.2 ((hRn i v).trans_le
    (mem_closedBall_zero_iff.1 hv)))
  simp only [e, e', comp_apply, hRR] at h
  exact h

end BordismPresentation.Generation
