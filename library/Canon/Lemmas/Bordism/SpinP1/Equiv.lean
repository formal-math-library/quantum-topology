/-
Equivalence of spin bordisms with p₁-structure.
-/
import Canon.Bordism.SpinP1Bordism
import Canon.Lemmas.Bordism.P1.Equiv
import Canon.Lemmas.SpinTQFT.Rigid.Relative
import Canon.Lemmas.SpinTQFT.Rigid.SpinGluing

/-!
# Equivalence of spin bordisms with `p₁`-structure

To represent the same morphism is an equivalence relation.  A homotopy of the `p₁`-structure and an
isomorphism of the spin structure, both relative to the ends, do not change the morphism.

## Main results

* `BordismB.SpinP1Bordism.Equiv.refl`, `BordismB.SpinP1Bordism.Equiv.symm`,
  `BordismB.SpinP1Bordism.Equiv.trans`
* `BordismB.SpinP1Bordism.equiv_of_homotopic`
-/

open Manifold Manifold.OrientedFrameBundle
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- A diffeomorphism that respects the collars carries frames of the ends to frames of the ends. -/
theorem push_mem_endFrames {M N : ClosedOrientedManifold 2} {W W' : BordismB M N}
    {ψ : W.carrier → W'.carrier} (hψ : W.orientation.Preserves W'.orientation ψ)
    (hc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (W.inCollar p) = W'.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (W.outCollar p) = W'.outCollar p)
    {a : OrientedFrameBundle W.orientation} (h : a ∈ W.endFrames) :
    push hψ hc a ∈ W'.endFrames :=
  h.imp (fun ⟨p, h⟩ => ⟨p, h.push hψ hc W.isLocalDiffeomorph_inCollar.contMDiff hin⟩)
    fun ⟨p, h⟩ => ⟨p, h.push hψ hc W.isLocalDiffeomorph_outCollar.contMDiff hout⟩

namespace SpinP1Bordism

variable {S T : SpinP1Surface} {W W' W'' : SpinP1Bordism S T}

/-- Bordisms that differ by a homotopy of the `p₁`-structure and an isomorphism of the spin
structure, both relative to the ends, represent the same morphism. -/
theorem equiv_of_homotopic (W : SpinP1Bordism S T) {β : P1Lift W.bordism.orientation 0}
    {q : RigidSpinStructure W.bordism.orientation} (h : W.p1Structure.Homotopic β)
    (hq : W.spin.IsPullback id q W.bordism.endFrames) (h₀ h₁ h₂ h₃) :
    W.Equiv ⟨W.bordism, β, h₀, h₁, q, h₂, h₃⟩ := by
  refine ⟨Diffeomorph.refl _ _ _, fun x => W.bordism.orientation.preservesAt_id x,
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩, hq, β, h, fun x u => ?_⟩
  change _ = β.toFun x (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) id x u.2)
  rw [mfderiv_id]
  rfl

/-- The condition of `SpinP1Bordism.Equiv` on the `p₁`-structures in terms of the pull-back. -/
theorem exists_isPullback_iff {ψ : W.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W'.bordism.carrier}
    (hψ : W.bordism.orientation.Preserves W'.bordism.orientation ψ) :
    (∃ β, W.p1Structure.Homotopic β ∧ β.IsPullback ψ W'.p1Structure) ↔
      W.p1Structure.Homotopic
        (W'.p1Structure.comap hψ (ψ.contMDiff.of_le (by simp)) W.p1Structure.add_finrank) :=
  ⟨fun ⟨_, hβ, h⟩ => P1Lift.eq_comap hψ (ψ.contMDiff.of_le (by simp)) h ▸ hβ,
    fun h => ⟨_, h, fun _ _ => rfl⟩⟩

/-- A bordism represents the same morphism as itself. -/
theorem Equiv.refl (W : SpinP1Bordism S T) : W.Equiv W :=
  equiv_of_homotopic W (P1Lift.homotopic_equivalence.refl _) (RigidSpinStructure.isPullback_id _ _)
    W.p1_inCollar W.p1_outCollar W.spin_inCollar W.spin_outCollar

/-- To represent the same morphism is symmetric. -/
theorem Equiv.symm (h : W.Equiv W') : W'.Equiv W := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  obtain ⟨ψ, hψ, hin, hout, hσ, h⟩ := h
  have hψ' : W'.bordism.orientation.Preserves W.bordism.orientation ψ.symm := hψ.diffeomorph_symm
  have hc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ := ψ.contMDiff.of_le (by simp)
  have hd : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ.symm := ψ.symm.contMDiff.of_le (by simp)
  have hin' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.manifold.carrier, p.1.1 0 < ε →
      ψ.symm (W'.bordism.inCollar p) = W.bordism.inCollar p :=
    hin.imp fun ε h => ⟨h.1, fun p hp => by rw [← h.2 p hp, Diffeomorph.symm_apply_apply]⟩
  have hout' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × T.manifold.carrier, p.1.1 0 < ε →
      ψ.symm (W'.bordism.outCollar p) = W.bordism.outCollar p :=
    hout.imp fun ε h => ⟨h.1, fun p hp => by rw [← h.2 p hp, Diffeomorph.symm_apply_apply]⟩
  refine ⟨ψ.symm, hψ', hin', hout', (hσ.symm hψ hψ' hc hd ψ.apply_symm_apply
    ψ.symm_apply_apply).mono fun b hb => ⟨_, push_mem_endFrames hψ' hd hin' hout' hb, ?_⟩,
    (exists_isPullback_iff hψ').2 (P1Lift.homotopic_equivalence.symm ?_)⟩
  · refine (push_push hψ' hψ ?_ hd hc b).trans ((isImageFrame_push _ _ b).eq
      ⟨(ψ.apply_symm_apply _).symm, fun i => ?_⟩) <;>
      rw [show ψ ∘ ψ.symm = id from funext ψ.apply_symm_apply]
    · exact Orientation.Preserves.id _
    · rw [tangentMap_id]
      rfl
  · have h2 := ((exists_isPullback_iff hψ).1 h).comap hψ' hd
      W'.p1Structure.add_finrank fun x hx => by
        rw [← ψ.symm.image_boundary h1]
        exact Set.mem_image_of_mem _ hx
    rwa [P1Lift.comap_comap_of_rightInverse W'.p1Structure ψ.apply_symm_apply] at h2

/-- To represent the same morphism is transitive. -/
theorem Equiv.trans (h : W.Equiv W') (h' : W'.Equiv W'') : W.Equiv W'' := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  obtain ⟨ψ, hψ, hin, hout, hσ, h⟩ := h
  obtain ⟨φ, hφ, hin', hout', hσ', h'⟩ := h'
  have hc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ := ψ.contMDiff.of_le (by simp)
  have hd : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 φ := φ.contMDiff.of_le (by simp)
  have hφψ : W.bordism.orientation.Preserves W''.bordism.orientation (ψ.trans φ) :=
    Orientation.Preserves.comp (f := φ) (g := ψ) hφ hψ (φ.contMDiff.mdifferentiable h1)
      (ψ.contMDiff.mdifferentiable h1)
  refine ⟨ψ.trans φ, hφψ, ?_, ?_, hσ.comp hψ hφ hφψ hc hd hσ' fun a ha =>
    push_mem_endFrames hψ hc hin hout ha, (exists_isPullback_iff hφψ).2
      (P1Lift.homotopic_equivalence.trans ((exists_isPullback_iff hψ).1 h) ?_)⟩
  · obtain ⟨ε, hε, hin⟩ := hin
    obtain ⟨δ, hδ, hin'⟩ := hin'
    exact ⟨min ε δ, lt_min hε hδ, fun p hp => (congrArg φ (hin p (hp.trans_le
      (min_le_left _ _)))).trans (hin' p (hp.trans_le (min_le_right _ _)))⟩
  · obtain ⟨ε, hε, hout⟩ := hout
    obtain ⟨δ, hδ, hout'⟩ := hout'
    exact ⟨min ε δ, lt_min hε hδ, fun p hp => (congrArg φ (hout p (hp.trans_le
      (min_le_left _ _)))).trans (hout' p (hp.trans_le (min_le_right _ _)))⟩
  · have h2 := ((exists_isPullback_iff hφ).1 h').comap hψ hc
      W.p1Structure.add_finrank fun x hx => by
        rw [← ψ.image_boundary h1]
        exact Set.mem_image_of_mem _ hx
    rwa [P1Lift.comap_comap W''.p1Structure hψ hφ hφψ] at h2

end SpinP1Bordism

end BordismB
