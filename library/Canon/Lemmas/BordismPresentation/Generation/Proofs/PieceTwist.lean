/-
Dehn twists inside a piece of a closed surface.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.InteriorPieces
import Canon.Lemmas.BordismPresentation.Generation.Proofs.ClosedMappingClass
import Canon.Lemmas.Surface.AnnulusExtension

/-!
# Twists inside a piece

An annulus inside a bordism has a twist which fixes the collars.  Wherever the bordism is a piece
of a closed surface, extending this twist by the identity gives a Dehn twist about the image of the
middle circle of the annulus.

## Main results

* `exists_pieceTwist`: the twist of the annulus as an isomorphism of the bordism.
* `isDehnTwist_of_pieceTwist`: its extension is a Dehn twist.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Generation

section Collars

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N}

/-- A compact set missed by the zero level of a collar is missed by all small levels. -/
theorem exists_forall_lt_notMem {Q : ClosedOrientedManifold m} {K : Set S.carrier}
    (hK : IsClosed K) {c : EuclideanHalfSpace 1 × Q.carrier → S.carrier} (hc : Continuous c)
    (h0 : ∀ y, c (halfLineMk 0, y) ∉ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Q.carrier, p.1.1 0 < ε → c p ∉ K := by
  obtain ⟨u, v, hu, -, hsu, hv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := halfLineMk 0)) (isCompact_univ (X := Q.carrier))
    (hK.isOpen_compl.preimage hc) (by rintro ⟨t, y⟩ ⟨rfl, -⟩; exact h0 y)
  have hu' : IsOpen (halfLineMk ⁻¹' u) := hu.preimage Manifold.continuous_halfLineMk
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu' 0 (hsu (mem_singleton _))
  refine ⟨ε, hε, fun p hp => huv ⟨?_, hv (mem_univ _)⟩⟩
  rw [← Manifold.halfLineMk_coord p.1]
  exact hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg
    (Manifold.halfLineCoord_nonneg _)]; exact hp)

end Collars

variable {M N M' N' : ClosedOrientedManifold 1} {S : BordismB M N}
  {e : Circle × Icc (0 : ℝ) 1 → S.carrier}

/-- **The twist of an annulus inside a bordism** is an isomorphism of the bordism which is the
identity off the annulus. -/
theorem exists_pieceTwist (he : Injective e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e)
    (hor : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      S.orientation e)
    (hint : ∀ p, (𝓡∂ 2).IsInteriorPoint (e p)) :
    ∃ q : CollarDiffeo S S, (∀ p, q (e p) = e (Surface.AnnulusTwist.twist 1 p)) ∧
      ∀ x, x ∉ range e → q x = x := by
  obtain ⟨f, hfe, hfo⟩ := Surface.AnnulusExtension.exists_twist S.orientation he hsm
    (Surface.AnnulusExtension.bijective_mfderiv_of_preserves hor) (P := ∅) (disjoint_empty _)
  have hK : IsClosed (range e) := (isCompact_range hsm.continuous).isClosed
  obtain ⟨ε, hε, hi⟩ := exists_forall_lt_notMem hK
    S.isLocalDiffeomorph_inCollar.contMDiff.continuous
    fun y ⟨p, hp⟩ => ((isInteriorPoint_iff_notMem S _).1 (hint p)).1 y hp
  obtain ⟨δ, hδ, ho⟩ := exists_forall_lt_notMem hK
    S.isLocalDiffeomorph_outCollar.contMDiff.continuous
    fun y ⟨p, hp⟩ => ((isInteriorPoint_iff_notMem S _).1 (hint p)).2 y hp
  exact ⟨⟨{ toEquiv := (f : S.carrier ≃ₜ S.carrier).toEquiv
            contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup f.2
            contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup f.2 },
      f.2.1.1.2.2, ⟨ε, hε, fun p hp => hfo _ (hi p hp)⟩,
      ⟨δ, hδ, fun p hp => hfo _ (ho p hp)⟩⟩, hfe, hfo⟩

/-- **The extension of a twist of a piece is a Dehn twist.**  An isomorphism of a closed surface
which is the twist of an annulus inside a piece, carried there, and fixes every other point has
the class of a Dehn twist about the image of the middle circle. -/
theorem isDehnTwist_of_pieceTwist [IsEmpty M'.carrier] [IsEmpty N'.carrier]
    {X : BordismB M' N'} {j : S.carrier → X.carrier} (hj : IsInteriorPiece S X j)
    (hjo : ∀ w, (𝓡∂ 2).IsInteriorPoint w → S.orientation.PreservesAt X.orientation j w)
    (he : Injective e) (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e)
    (hor : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      S.orientation e)
    (hint : ∀ p, (𝓡∂ 2).IsInteriorPoint (e p)) {q : CollarDiffeo S S}
    (hqe : ∀ p, q (e p) = e (Surface.AnnulusTwist.twist 1 p))
    (hqo : ∀ x, x ∉ range e → q x = x) {r : CollarDiffeo X X}
    (hr : ∀ w, r (j w) = j (q w)) (hro : ∀ z, z ∉ range j → r z = z) :
    Surface.IsDehnTwist X.orientation ∅ (j '' (e '' {p | (p.2 : ℝ) = 1 / 2}))
      (QuotientGroup.mk (toMember r)) := by
  refine ⟨j ∘ e, toMember r,
    ((hj.continuous.comp hsm.continuous).isClosedEmbedding (hj.injective.comp he)).isEmbedding,
    fun p => (hj.isLocalDiffeomorphAt _ (hint p)).contMDiffAt.comp p (hsm p), fun p => ?_,
    disjoint_empty _, image_comp j e _, fun p => ?_, fun x hx => ?_, rfl⟩
  · exact Manifold.Orientation.PreservesAt.comp (hjo _ (hint p)) (hor p)
      ((hj.isLocalDiffeomorphAt _ (hint p)).mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp))
  · exact (hr (e p)).trans (congrArg j (hqe p))
  · show r x = x
    by_cases h : x ∈ range j
    · obtain ⟨w, rfl⟩ := h
      exact (hr w).trans (congrArg j (hqo w fun ⟨p, hp⟩ => hx ⟨p, congrArg j hp⟩))
    · exact hro x h

end BordismPresentation.Generation
