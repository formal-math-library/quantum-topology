/-
Equivalences of bordisms from the other part of the library.
-/
import Canon.Bridge.Proofs.Bordism.SurgerySum
import Canon.DGGPR.Proofs.Spanning.Compression.CarrySurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgerySymm

/-!
# Surgery along no tube is an equivalence

An orientation-preserving diffeomorphism in the other part of the library that keeps the collars near the
boundary is an equivalence of bordisms.  In particular a surgery along no tube gives one.

## Main results

* `BordismB.exists_isBordismEquiv_of_toOther`, `BordismB.exists_isBordismEquiv_of_surgery`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace BordismB

variable {S T : ClosedOrientedManifold 2} {A B : BordismB S T}

/-- **An equivalence read in the other part of the library is one.** -/
theorem exists_isBordismEquiv_of_toOther
    (Φ : A.toOther.carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ B.toOther.carrier)
    (ho : Canon.IsOrientationPreserving A.toOther.orientation B.toOther.orientation Φ)
    (hin : ∀ x, Φ ∘ A.toOther.inCollar =ᶠ[𝓝 (x, 0)] B.toOther.inCollar)
    (hout : ∀ y, Φ ∘ A.toOther.outCollar =ᶠ[𝓝 (y, 0)] B.toOther.outCollar) :
    ∃ ψ : A.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv A B ψ ∧ ∀ a, B.toOtherPoint (ψ a) = Φ (A.toOtherPoint a) := by
  let ψ := (A.toOtherDiffeomorph.trans Φ).trans B.toOtherDiffeomorph.symm
  have key : ∀ a, B.toOtherPoint (ψ a) = Φ (A.toOtherPoint a) := fun a =>
    B.toOtherDiffeomorph.apply_symm_apply _
  have near : ∀ {Z : ClosedOrientedManifold 2}
      {c : EuclideanHalfSpace 1 × Z.carrier → A.carrier}
      {c' : EuclideanHalfSpace 1 × Z.carrier → B.carrier}
      {d : Z.carrier × EuclideanHalfSpace 1 → A.toOther.carrier}
      {d' : Z.carrier × EuclideanHalfSpace 1 → B.toOther.carrier},
      (∀ p, d p = A.toOtherPoint (c p.swap)) → (∀ p, d' p = B.toOtherPoint (c' p.swap)) →
      (∀ z, Φ ∘ d =ᶠ[𝓝 (z, 0)] d') →
      ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε → ψ (c p) = c' p := fun {Z c c' d d'} hd hd' h => by
    have h' : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ z ∈ (univ : Set Z.carrier),
        ψ (c (Manifold.halfLineMk u, z)) = c' (Manifold.halfLineMk u, z) := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
      have hcont : Continuous fun q : ℝ × Z.carrier => (q.2, Manifold.halfLineMk q.1) :=
        continuous_snd.prodMk (Manifold.continuous_halfLineMk.comp continuous_fst)
      have ht : Tendsto (fun q : ℝ × Z.carrier => (q.2, Manifold.halfLineMk q.1))
          (𝓝 (0, z)) (𝓝 (z, 0)) := by
        simpa [halfLineMk_zero] using hcont.tendsto (0, z)
      refine (ht.eventually (h z)).mono fun q hq => B.toOtherPoint.injective ?_
      rw [key]
      simpa [hd, hd'] using hq
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h'
    refine ⟨ε, hε, fun p hp => ?_⟩
    have hu : Manifold.halfLineCoord p.1 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg (Manifold.halfLineCoord_nonneg _)]
      exact hp
    have := hball hu p.2 (mem_univ _)
    rwa [Manifold.halfLineMk_coord] at this
  refine ⟨ψ, ⟨fun a => ?_, near (fun _ => rfl) (fun _ => rfl) hin,
    near (fun _ => rfl) (fun _ => rfl) hout⟩, key⟩
  refine DGGPR.Spanning.preservesAt_of_toOther (ψ.mdifferentiable (by simp) a) ?_
  exact Canon.PreservesOrientationAt.congr (ho (A.toOtherPoint a))
    (Eventually.of_forall fun b => by simp [key])

/-- **Surgery along no tube.** -/
theorem exists_isBordismEquiv_of_surgery {ι : Type*} [IsEmpty ι]
    {τ : ι → Circle × ℂ → A.toOther.carrier} {σ : ι → Circle × ℂ → B.toOther.carrier}
    {f : A.toOther.carrier → B.toOther.carrier}
    (h : A.toOther.IsSurgeryAlong B.toOther τ σ f) :
    ∃ ψ : A.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier, CGP.IsBordismEquiv A B ψ := by
  have hb : Bijective f := ⟨fun p q e => h.gluing.injOn (by simp) (by simp) e, fun w => by
    obtain ⟨p, -, hp⟩ := h.gluing.image_compl.ge (show w ∈ (⋃ i, Canon.coreCircle (σ i))ᶜ by simp)
    exact ⟨p, hp⟩⟩
  have hl : IsLocalDiffeomorph (Canon.collarModel 2) (Canon.collarModel 2) ∞ f := fun p =>
    h.isLocalDiffeomorphAt (by simp)
  obtain ⟨ψ, hψ, -⟩ := exists_isBordismEquiv_of_toOther (hl.diffeomorphOfBijective hb)
    (fun p => h.gluing.orientation p isEmptyElim) h.comp_inCollar h.comp_outCollar
  exact ⟨ψ, hψ⟩

end BordismB
