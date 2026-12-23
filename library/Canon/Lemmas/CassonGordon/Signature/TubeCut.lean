/-
Cutting an invariant tube out of a closed manifold with a group action.
-/
import Canon.Lemmas.CassonGordon.Signature.Cut
import Canon.Lemmas.CassonGordon.Signature.TubePush

/-!
# Cutting out a tube

A tube `F × D` in a closed manifold is displaceable and a push along the radius moves the seam
out of it.  So if its inner part is invariant under a finite group which keeps the orientation,
every weighted signature is carried by the classes supported off the inner part.

## Main results

* `AlgebraicTopology.Oriented.signatureOn_weighted_eq_of_tube`.
-/

open Set Pointwise Topology

noncomputable section

namespace AlgebraicTopology.Oriented

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {G : Type} [CommGroup G]
  [MulAction G M] [ContinuousConstSMul G M] {F : Type} [TopologicalSpace F]
  [CompactSpace F] {n k : ℕ} {O : singularChain M n → M → Prop} {w : MonoidAlgebra ℚ G}

/-- **An invariant tube carries no weighted signature.** -/
theorem signatureOn_weighted_eq_of_tube (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : M ≃ₜ M) : C(M, M)) O O)
    (hn : n ≠ 0) (hk : k + k = n) (he : Even k) (hu : IsUnit w) (hw : w.mapDomain (·⁻¹) = w)
    {T : C(F × Metric.ball (0 : ℂ) 1, M)} (hT : IsOpenEmbedding T)
    (hinv : ∀ g : G, g • T '' {p | ‖(p.2 : ℂ)‖ < 1 / 4} = T '' {p | ‖(p.2 : ℂ)‖ < 1 / 4})
    (hinv' : ∀ g : G, g • T '' {p | ‖(p.2 : ℂ)‖ ≤ 1 / 4} = T '' {p | ‖(p.2 : ℂ)‖ ≤ 1 / 4}) :
    ((selfPairing hO hk).weighted (cohomologyRep G M k) w).signatureOn ⊤ =
      ((selfPairing hO hk).weighted (cohomologyRep G M k) w).signatureOn
        (classesIn (T '' {p | ‖(p.2 : ℂ)‖ ≤ 1 / 4})ᶜ k) := by
  set Z := T '' {p : F × Metric.ball (0 : ℂ) 1 | ‖(p.2 : ℂ)‖ < 1 / 4}
  set K := T '' {p : F × Metric.ball (0 : ℂ) 1 | ‖(p.2 : ℂ)‖ ≤ 1 / 4}
  set N := T '' {p : F × Metric.ball (0 : ℂ) 1 | 1 / 5 < ‖(p.2 : ℂ)‖ ∧ ‖(p.2 : ℂ)‖ < 3 / 10}
  have hc : Continuous fun p : F × Metric.ball (0 : ℂ) 1 => ‖(p.2 : ℂ)‖ :=
    continuous_norm.comp (continuous_subtype_val.comp continuous_snd)
  have hZ : IsOpen Z := hT.isOpenMap _ (isOpen_lt hc continuous_const)
  have hN : IsOpen N :=
    hT.isOpenMap _ ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const))
  have hK : IsClosed K := by
    have h : {p : F × Metric.ball (0 : ℂ) 1 | ‖(p.2 : ℂ)‖ ≤ 1 / 4} =
        univ ×ˢ (Subtype.val ⁻¹' Metric.closedBall (0 : ℂ) (1 / 4)) := by
      ext p
      simp
    refine (IsCompact.image ?_ T.continuous).isClosed
    rw [h]
    refine isCompact_univ.prod
      (IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall _ _) fun z hz => ?_)
    rw [mem_closedBall_zero_iff] at hz
    exact ⟨⟨z, mem_ball_zero_iff.2 (by linarith)⟩, rfl⟩
  -- the punctured tube
  let i : C(F × {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1}, F × Metric.ball (0 : ℂ) 1) :=
    ⟨fun p => (p.1, ⟨p.2, mem_ball_zero_iff.2 p.2.2.2⟩), by fun_prop⟩
  have hi : IsOpenEmbedding i := by
    have h2 : IsOpenEmbedding fun z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1} =>
        (⟨z, mem_ball_zero_iff.2 z.2.2⟩ : Metric.ball (0 : ℂ) 1) :=
      IsOpenEmbedding.of_comp _ Metric.isOpen_ball.isOpenEmbedding_subtypeVal
        ((isOpen_compl_singleton (x := (0 : ℂ))).inter
          (isOpen_lt continuous_norm continuous_const)).isOpenEmbedding_subtypeVal
    exact IsOpenEmbedding.id.prodMap h2
  obtain ⟨h, hh, hpush⟩ := exists_homotopic_radial_push (T := T.comp i) (hT.comp hi)
  have hmaps : MapsTo h N Kᶜ := by
    rintro _ ⟨⟨x, z⟩, ⟨h1, h2⟩, rfl⟩
    have h0 : (z : ℂ) ≠ 0 := fun e => by
      simp only [e, norm_zero] at h1
      linarith
    obtain ⟨z', hz', he'⟩ :=
      hpush x ⟨z, h0, mem_ball_zero_iff.1 z.2⟩ h1 h2
    rintro ⟨q, hq, hq'⟩
    have heq : q = i (x, z') := hT.injective (hq'.trans he')
    subst heq
    exact absurd (show ‖(z' : ℂ)‖ ≤ 1 / 4 from hq) (not_le.2 hz')
  obtain ⟨d, hd, hdisp⟩ := exists_homotopic_displacement hT
  have hcut := signatureOn_weighted_of_cut hO hg hn hk he hu hw (U := Kᶜ) (U' := Z) (N := N)
    hK.isOpen_compl hZ hN ?_ ?_ (fun g => by rw [Set.smul_set_compl, hinv']) hinv
    fun b hb hbU _ => mem_coboundariesOn_of_homotopic hb hbU hh hmaps
  · rw [hcut, signatureOn_classesIn_eq_zero_of_displaceable hO hk hn hZ d hd hdisp hinv w,
      add_zero]
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ K
    · obtain ⟨p, hp, rfl⟩ := hx
      rcases lt_or_eq_of_le (show ‖(p.2 : ℂ)‖ ≤ 1 / 4 from hp) with h' | h'
      · exact .inl (.inr ⟨p, h', rfl⟩)
      · exact .inr ⟨p, ⟨by rw [h']; norm_num, by rw [h']; norm_num⟩, rfl⟩
    · exact .inl (.inl hx)
  · exact disjoint_compl_left_iff_subset.2 (image_mono fun p hp => (show ‖(p.2 : ℂ)‖ < 1 / 4 from hp).le)

end AlgebraicTopology.Oriented

end
