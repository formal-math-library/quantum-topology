/-
The exterior of a tube in the 3-sphere as a piece.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.Exterior

/-!
# The exterior of a tube as a piece

Outside the open unit tube of an open embedding of the open solid torus in the 3-sphere there is a
piece whose height is the squared radius less one inside the tube of radius two and whose whole
edge is positive.

## Main results

* `FarFloer.FibredDetection.exists_exteriorPiece`
-/

noncomputable section

open Set Metric Function Topology Module Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

/-- **The exterior of a tube is a piece**, positive on its whole edge, with the squared radius less
one as height inside the tube of radius two. -/
theorem exists_exteriorPiece {f : Circle × ℂ → SphereThree} (hfe : IsOpenEmbedding f)
    (hfl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) :
    ∃ E : Piece SphereThree, E.side = (f '' (univ ×ˢ ball 0 1))ᶜ ∧
      (∀ z, ∀ w : ℂ, ‖w‖ < 2 → E.height (f (z, w)) = ‖w‖ ^ 2 - 1) ∧
      (∀ x ∉ f '' (univ ×ˢ ball 0 2), 1 ≤ E.height x) ∧ (∀ x, E.sign x = 2) ∧ E.filled = ∅ := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  let ψ : ℂ → ℝ := fun w =>
    (‖w‖ ^ 2 - 2) * (1 - Real.smoothTransition (‖w‖ ^ 2 - 4))
  have hψ : ContDiff ℝ ∞ ψ := ((contDiff_norm_sq ℝ).sub contDiff_const).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_norm_sq ℝ).sub contDiff_const)))
  have hψ0 : ∀ p ∉ (univ ×ˢ closedBall 0 3 : Set (Circle × ℂ)), ψ p.2 = 0 := fun p hp => by
    have h3 : 3 < ‖p.2‖ := by simpa using hp
    simp [ψ, Real.smoothTransition.one_of_one_le (show 1 ≤ ‖p.2‖ ^ 2 - 4 by nlinarith)]
  let H : SphereThree → ℝ := fun x => 1 + extend f (fun p => ψ p.2) (fun _ => (0 : ℝ)) x
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H := contMDiff_const.add (contMDiff_extend_zero hfe hfl
    (hψ.contMDiff.comp contMDiff_snd) (isCompact_univ.prod (isCompact_closedBall _ _)) hψ0)
  have hHf : ∀ p, H (f p) = 1 + ψ p.2 := fun p =>
    congrArg (1 + ·) (hfe.injective.extend_apply _ _ p)
  have hψ2 : ∀ w : ℂ, ‖w‖ < 2 → 1 + ψ w = ‖w‖ ^ 2 - 1 := fun w hw => by
    simp [ψ, Real.smoothTransition.zero_of_nonpos
      (show ‖w‖ ^ 2 - 4 ≤ 0 by nlinarith [norm_nonneg w])]
    ring
  have hout : ∀ x ∉ f '' (univ ×ˢ ball 0 2), 1 ≤ H x := fun x hx => by
    by_cases h : x ∈ range f
    · obtain ⟨p, rfl⟩ := h
      have hp : 2 ≤ ‖p.2‖ := not_lt.1 fun h => hx ⟨p, ⟨trivial, mem_ball_zero_iff.2 h⟩, rfl⟩
      rw [hHf]
      exact le_add_of_nonneg_right
        (mul_nonneg (by nlinarith) (sub_nonneg.2 (Real.smoothTransition.le_one _)))
    · simp [H, extend_apply' _ _ _ h]
  have hside : {x | 0 ≤ H x} = (f '' (univ ×ˢ ball 0 1))ᶜ := by
    refine Set.ext fun x => ⟨fun (h : 0 ≤ H x) ⟨p, ⟨_, hp⟩, hpx⟩ => ?_, fun h => ?_⟩
    · rw [mem_ball_zero_iff] at hp
      rw [← hpx, hHf, hψ2 _ (by linarith)] at h
      nlinarith [norm_nonneg p.2]
    · by_cases hx : x ∈ f '' (univ ×ˢ ball 0 2)
      · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx
        show 0 ≤ H (f p)
        rw [hHf, hψ2 _ (mem_ball_zero_iff.1 hp)]
        nlinarith [not_lt.1 fun h' => h ⟨p, ⟨trivial, mem_ball_zero_iff.2 h'⟩, rfl⟩]
      · exact zero_le_one.trans (hout x hx)
  have hreg : ∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0 := fun x hx h0 => by
    obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ : x ∈ f '' (univ ×ˢ ball 0 2) :=
      not_not.1 fun h => by linarith [hout x h]
    rw [hHf, hψ2 _ (mem_ball_zero_iff.1 hw)] at hx
    have hw1 : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
    have hL : HasFDerivAt (fun v => H (f (z, v))) ((2 : ℝ) • innerSL ℝ w) w := by
      have h : HasFDerivAt (fun v : ℂ => ‖v‖ ^ 2 - 1) ((2 : ℝ) • innerSL ℝ w) w := by
        simpa [two_smul] using (hasStrictFDerivAt_norm_sq w).hasFDerivAt.sub_const 1
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖w‖ < 2 by linarith)] with v hv
      rw [hHf, hψ2 _ hv]
    have h := mfderiv_comp w (hH.mdifferentiableAt (by simp))
      ((hfl.contMDiff.mdifferentiableAt (by simp)).comp w
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id) :
        MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun v : ℂ => f (z, v)) w)
    rw [show H ∘ f ∘ Prod.mk z = fun v => H (f (z, v)) from rfl,
      hL.hasMFDerivAt.mfderiv, show (f ∘ Prod.mk z) w = f (z, w) from rfl, h0,
      ContinuousLinearMap.zero_comp] at h
    have h' : (2 : ℝ) * inner ℝ w w = 0 := congrArg (fun T : ℂ →L[ℝ] ℝ => T w) h
    rw [real_inner_self_eq_norm_sq, hw1] at h'
    norm_num at h'
  have hconn : IsConnected {x | 0 ≤ H x} := by
    rw [hside]
    have : ConnectedSpace SphereThree := Subtype.connectedSpace (isConnected_sphere
      (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
    exact isConnected_compl_image_tube hfe
  exact ⟨{
      height := H
      sign := fun _ => 2
      filled := ∅
      isCompactSide := ⟨hH, hreg, (isClosed_le continuous_const hH.continuous).isCompact⟩
      contMDiff_sign := contMDiff_const
      transverse := fun _ _ h => absurd h (by norm_num)
      isConnected := hconn
      filled_subset := empty_subset _
      filled_components := fun _ h => absurd h (notMem_empty _) },
    hside, fun z w hw => (hHf (z, w)).trans (hψ2 w hw), hout, fun _ => rfl, rfl⟩

end FarFloer.FibredDetection
