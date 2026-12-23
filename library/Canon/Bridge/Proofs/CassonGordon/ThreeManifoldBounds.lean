/-
Closed oriented 3-manifolds bound.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Spin.FillingCopy
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Bordism.SingularBordism
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceBall
import Canon.Other.Proofs.Manifold.Surgery.Presentation.Proofs.LickorishWallace

/-!
# Closed oriented 3-manifolds bound

By Lickorish and Wallace a closed connected oriented 3-manifold is an integral surgery on a link,
so it bounds the trace of the surgery; a closed manifold is the disjoint union of its
components.  So the oriented bordism classes of 3-manifolds over a point vanish.

## Main results

* `BordismB.nonempty_bordism_empty_of_connected`: a connected 3-manifold bounds.
* `BordismB.SingularBordismGroup.mk_const_punit_eq_zero`: the classes over a point vanish.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

/-- **A closed connected oriented 3-manifold bounds.** -/
theorem nonempty_bordism_empty_of_connected (L : ClosedOrientedManifold 3)
    [ConnectedSpace L.carrier] : Nonempty (BordismB L (ClosedOrientedManifold.empty 3)) := by
  obtain ⟨F, N, ⟨F', -, τ, ψ, σ, -, g⟩, h, hh⟩ := Canon.lickorish_wallace_proved L.toOther
  have : ConnectedSpace N.carrier :=
    Function.Surjective.connectedSpace h.surjective h.continuous
  obtain ⟨Φ, -⟩ := Canon.exists_diffeomorph_of_homeomorph L.toOther.orientation N.orientation h hh
  obtain ⟨B, -⟩ := g.exists_connected_filling
  obtain ⟨W, _, _, _, oW, D, -⟩ := B.exists_copy
  have : T2Space W := D.toHomeomorph.symm.t2Space
  have : CompactSpace W := D.toHomeomorph.symm.compactSpace
  let E : (EuclideanHalfSpace 1 × L.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 3), (𝓡 3).prod (𝓡∂ 1)⟯
      N.carrier × EuclideanHalfSpace 1 :=
    (Diffeomorph.prodComm (𝓡∂ 1) (𝓡 3) (EuclideanHalfSpace 1) L.carrier ∞).trans
      (Φ.prodCongr (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞))
  let c : EuclideanHalfSpace 1 × L.carrier → W := fun p => D.symm (B.inCollar (E p))
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c := fun p =>
    ((E.isLocalDiffeomorph p).comp _ _ (B.isLocalDiffeomorph_inCollar _)).comp _ _
      (D.symm.isLocalDiffeomorph _)
  have hci : Injective c :=
    D.symm.injective.comp (B.isOpenEmbedding_inCollar.injective.comp E.injective)
  have hbij : ∀ p, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c p) :=
    fun p => (hc p).bijective_mfderiv (by simp)
  have hpc := Manifold.Orientation.preserves_comap oW c (hc.contMDiff.of_le (by simp)) hbij
  have : PreconnectedSpace (EuclideanHalfSpace 1) :=
    (Function.Surjective.connectedSpace
      (fun t => ⟨Manifold.halfLineCoord t, Manifold.halfLineMk_coord t⟩)
      Manifold.continuous_halfLineMk).toPreconnectedSpace
  obtain ⟨o', ho'⟩ : ∃ o' : Manifold.Orientation (𝓡∂ 4) W,
      (halfLine.prod L.orientation).Preserves o' c := by
    rcases Manifold.Orientation.eq_or_eq_neg
      (oW.comap c (hc.contMDiff.of_le (by simp)) hbij) (halfLine.prod L.orientation) with h' | h'
    · exact ⟨oW, h' ▸ hpc⟩
    · rw [h'] at hpc
      exact ⟨-oW, Manifold.Orientation.neg_preserves_iff.1 hpc⟩
  have hbd : (𝓡∂ 4).boundary W = c '' {p | p.1.1 0 = 0} := by
    have h0 : D '' (𝓡∂ 4).boundary W = B.inCollar '' {p | p.2 = 0} := by
      rw [D.image_boundary (by simp), B.boundary_eq,
        show B.outCollar '' {p | p.2 = 0} = ∅ from image_eq_empty.2
          (eq_empty_of_forall_notMem fun q _ => isEmptyElim q.1), union_empty]
    ext w
    constructor
    · intro hw
      obtain ⟨q, hq, hqw⟩ := h0.le ⟨w, hw, rfl⟩
      refine ⟨E.symm q, ?_, ?_⟩
      · show (q.2 : EuclideanHalfSpace 1).1 0 = 0
        rw [show q.2 = 0 from hq]
        rfl
      · show D.symm (B.inCollar (E (E.symm q))) = w
        rw [E.apply_symm_apply, hqw, D.symm_apply_apply]
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨w, hw, hwq⟩ := h0.ge
        ⟨E p, show p.1 = 0 from Manifold.halfLine_ext hp, rfl⟩
      show D.symm (B.inCollar (E p)) ∈ _
      rwa [← hwq, D.symm_apply_apply]
  exact ⟨{
    carrier := W
    orientation := o'
    inCollar := c
    outCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_inCollar := hc
    injective_inCollar := hci
    preserves_inCollar := ho'
    isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
    injective_outCollar := fun p => isEmptyElim p.2
    reverses_outCollar := fun p => isEmptyElim p.2
    disjoint_range := disjoint_left.2 fun _ _ ⟨p, _⟩ => isEmptyElim p.2
    boundary_eq := by
      rw [hbd, eq_empty_of_forall_notMem fun x (hx : x ∈ (fun p :
          EuclideanHalfSpace 1 × (ClosedOrientedManifold.empty 3).carrier =>
            (isEmptyElim p.2 : W)) '' {p | p.1.1 0 = 0}) =>
          hx.elim fun p _ => isEmptyElim p.2, union_empty] }⟩

namespace SingularBordismGroup

/-- **The oriented bordism classes of 3-manifolds over a point vanish.** -/
theorem mk_const_punit_eq_zero (L : ClosedOrientedManifold 3) :
    SingularBordismGroup.mk (ContinuousMap.const L.carrier PUnit.unit) = 0 := by
  induction L using ClosedOrientedManifold.induction_on_components with
  | hdiff M N φ hφ hM =>
    rw [← hM]
    exact (mk_eq_mk
      (IsBordantMap.of_diffeo φ hφ (ContinuousMap.const N.carrier PUnit.unit))).symm
  | hempty => exact mk_eq_mk (IsBordantMap.of_subsingleton (cylinder _))
  | hsum C N hC hN =>
    have h : ContinuousMap.const (C.sum N).carrier PUnit.unit =
        sumMap (ContinuousMap.const C.carrier PUnit.unit)
          (ContinuousMap.const N.carrier PUnit.unit) := ContinuousMap.ext fun _ => rfl
    obtain ⟨W⟩ := nonempty_bordism_empty_of_connected C
    rw [h, mk_sumMap, hN, add_zero]
    exact mk_eq_mk (IsBordantMap.of_subsingleton (g := emptyMap PUnit 3) W)

end SingularBordismGroup

end BordismB
