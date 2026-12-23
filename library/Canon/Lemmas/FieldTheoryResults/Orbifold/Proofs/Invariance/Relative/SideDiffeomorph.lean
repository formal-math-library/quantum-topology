/-
A swap of the sides of a regular level made a diffeomorphism.
-/
import Canon.Bridge.Proofs.Heegaard.Waldhausen.SmoothPairs
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelModel

/-!
# A diffeomorphism between the sides of a level

A homeomorphism of a closed oriented smooth 3-manifold which exchanges the two sides of a regular
zero level and fixes the level gives a diffeomorphism which does so and is, on one side, the
homeomorphism after an isotopy relative to the level: a diffeomorphism with that effect near the
level is corrected inside the side.

## Main results

* `Manifold3.exists_diffeomorph_side`: the diffeomorphism.
-/

noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- A diffeomorphism of an open side that is the identity near the edge extends by the identity. -/
theorem exists_diffeomorph_extend_id {g : M → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε)
    {U : Opens M} (hU : ∀ x, x ∈ U ↔ 0 < g x) (G : U ≃ₘ⟮𝓡 3, 𝓡 3⟯ U)
    (hG : ∀ x : U, g x < ε → G x = x) :
    ∃ J : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, (∀ x : U, J x = G x) ∧ ∀ x, g x ≤ 0 → J x = x := by
  classical
  have key : ∀ G : U ≃ₘ⟮𝓡 3, 𝓡 3⟯ U, (∀ x : U, g x < ε → G x = x) →
      ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => if h : x ∈ U then (G ⟨x, h⟩ : M) else x := by
    intro G hG x
    by_cases hx : g x < ε
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hg continuous_const).mem_nhds hx] with y hy
      by_cases hyU : y ∈ U
      · rw [dif_pos hyU, hG ⟨y, hyU⟩ hy]
        rfl
      · exact dif_neg hyU
    · have hxU : x ∈ U := (hU x).2 (hε.trans_le (not_lt.1 hx))
      refine (contMDiffAt_subtype_iff (x := (⟨x, hxU⟩ : U))).1 ?_
      exact ((contMDiff_subtype_val.comp G.contMDiff) ⟨x, hxU⟩).congr_of_eventuallyEq
        (Eventually.of_forall fun y => dif_pos y.2)
  have hGi : ∀ x : U, g x < ε → G.symm x = x := fun x hx => by
    conv_lhs => rw [← hG x hx]
    exact G.symm_apply_apply x
  refine ⟨{
    toFun := fun x => if h : x ∈ U then (G ⟨x, h⟩ : M) else x
    invFun := fun x => if h : x ∈ U then (G.symm ⟨x, h⟩ : M) else x
    left_inv := fun x => by
      by_cases h : x ∈ U
      · simp only [dif_pos h, dif_pos (G ⟨x, h⟩).2, Subtype.coe_eta, G.symm_apply_apply]
      · simp only [dif_neg h]
    right_inv := fun x => by
      by_cases h : x ∈ U
      · simp only [dif_pos h, dif_pos (G.symm ⟨x, h⟩).2, Subtype.coe_eta, G.apply_symm_apply]
      · simp only [dif_neg h]
    contMDiff_toFun := key G hG
    contMDiff_invFun := key G.symm hGi }, fun x => dif_pos x.2,
    fun x hx => dif_neg fun h => hx.not_gt ((hU x).1 h)⟩

/-- **A diffeomorphism between the sides.**  A homeomorphism of a closed oriented 3-manifold which
exchanges the sides of a regular level and fixes it gives a diffeomorphism which fixes the level,
exchanges the sides, and is on the positive side the homeomorphism after an isotopy relative to
the level. -/
theorem exists_diffeomorph_side (o : Canon.ManifoldOrientation (𝓡 3) M) {g : M → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) (F : M ≃ₜ M)
    (hFp : ∀ x, 0 < g x ↔ g (F x) < 0) (hF0 : ∀ x, g x = 0 → F x = x) :
    ∃ (Θ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (φ : {x // 0 ≤ g x} ≃ₜ {x // 0 ≤ g x}),
      (∀ x, g x = 0 → Θ x = x) ∧ (∀ x, 0 < g x ↔ g (Θ x) < 0) ∧
        Canon.IsIsotopicToIdRel {x | g x.1 = 0} φ ∧ ∀ x, Θ x.1 = F (φ x).1 := by
  classical
  have hFz : ∀ x, g x = 0 ↔ g (F x) = 0 := fun x => by
    refine ⟨fun h => by rw [hF0 x h]; exact h, fun h => ?_⟩
    rw [F.injective (hF0 _ h)] at h
    exact h
  obtain ⟨m⟩ := Canon.Chartwise.nonempty_levelModel_of_isCompact o hg hreg (b := 1) one_pos
    (isClosed_le hg.continuous.abs continuous_const).isCompact
  -- the collar run the other way
  let ν : (m.surface.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯
      (m.surface.carrier × ℝ) :=
    (Diffeomorph.refl (𝓡 2) m.surface.carrier ∞).prodCongr
      (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph
  have hν : ∀ s t, ν (s, t) = (s, -t) := fun s t => rfl
  have hc' : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (m.collar ∘ ν) :=
    fun z => (ν.isLocalDiffeomorph z).comp (K := 𝓡 3) (P := M) (m.isLocalDiffeomorph _)
  obtain ⟨Φ, hΦp, hΦz, hΦc⟩ := exists_diffeomorph_collar_eq m.isLocalDiffeomorph m.injective hc'
    (m.injective.comp ν.injective) hg.continuous (g' := fun x => -g x) hg.continuous.neg
    m.pos_iff m.zero_iff (fun x hx => m.zeros_subset hx)
    (fun s t => by
      rw [comp_apply, hν, neg_pos, lt_iff_not_ge, le_iff_lt_or_eq, eq_comm (a := (0 : ℝ)),
        m.pos_iff, m.zero_iff, neg_pos, neg_eq_zero, not_or]
      exact ⟨fun h => lt_of_le_of_ne (not_lt.1 h.1) (Ne.symm h.2),
        fun h => ⟨h.not_gt, h.ne'⟩⟩)
    (fun s t => by rw [comp_apply, hν, neg_eq_zero, m.zero_iff, neg_eq_zero])
    (fun x hx => by
      obtain ⟨⟨s, t⟩, ht⟩ := m.zeros_subset (show g x = 0 from neg_eq_zero.1 hx)
      exact ⟨(s, -t), by rw [comp_apply, hν, neg_neg, ht]⟩)
    F (fun x => (hFp x).trans neg_pos.symm) (fun x => (hFz x).trans neg_eq_zero.symm)
    (b := Homeomorph.refl _) (fun s => by
      rw [hF0 _ ((m.zero_iff s 0).2 rfl), comp_apply, hν, neg_zero]
      rfl)
    (Diffeomorph.refl (𝓡 2) _ ∞) ⟨Homeomorph.refl _, fun p => rfl, fun x => rfl, fun x => rfl⟩
  have hΦ0 : ∀ x, g x = 0 → Φ x = x := fun x hx => by
    obtain ⟨⟨s, t⟩, rfl⟩ := m.zeros_subset hx
    obtain rfl := (m.zero_iff s t).1 hx
    rw [hΦc, comp_apply, hν, neg_zero]
    rfl
  have hΦn : ∀ x, 0 < g x ↔ g (Φ x) < 0 := fun x => (hΦp x).trans neg_pos
  -- the correction inside the side
  have hside : Canon.Chartwise.IsCompactSide g :=
    ⟨hg, hreg, (isClosed_le continuous_const hg.continuous).isCompact⟩
  have hkeep : ∀ x, 0 ≤ g x ↔ 0 ≤ g (F.trans Φ.symm.toHomeomorph x) := fun x => by
    have h1 := hΦn (Φ.symm (F x))
    have h2 : g (Φ.symm (F x)) = 0 ↔ g (F x) = 0 := by
      have := hΦz (Φ.symm (F x))
      rwa [Φ.apply_symm_apply, neg_eq_zero] at this
    rw [Φ.apply_symm_apply, ← hFp] at h1
    rw [← hFz] at h2
    show 0 ≤ g x ↔ 0 ≤ g (Φ.symm (F x))
    simp only [le_iff_lt_or_eq, eq_comm (a := (0 : ℝ))]
    exact or_congr h1.symm h2.symm
  obtain ⟨φ, hφ, ε, hε, hnear, G, hG⟩ := hside.exists_isIsotopicToIdRel_smooth
    ((F.trans Φ.symm.toHomeomorph).subtype (p := fun x => 0 ≤ g x) (q := fun x => 0 ≤ g x) hkeep)
    fun x hx => Subtype.ext (by
      show Φ.symm (F x.1) = x.1
      rw [hF0 _ hx]
      conv_lhs => rw [← hΦ0 _ hx]
      exact Φ.symm_apply_apply _)
  obtain ⟨J, hJ, hJout⟩ := exists_diffeomorph_extend_id hg.continuous hε (fun x => Iff.rfl) G
    fun x hx => Subtype.ext ((hG x).symm.trans (congrArg Subtype.val (hnear _ hx)))
  refine ⟨J.trans Φ, φ, fun x hx => ?_, fun x => ?_, hφ, fun x => ?_⟩
  · show Φ (J x) = x
    rw [hJout x hx.le, hΦ0 x hx]
  · show 0 < g x ↔ g (Φ (J x)) < 0
    rw [← hΦn]
    refine ⟨fun h => ?_, fun h => not_le.1 fun hle => hle.not_gt (by rwa [hJout x hle] at h)⟩
    rw [hJ ⟨x, h⟩]
    exact (G ⟨x, h⟩).2
  · show Φ (J x.1) = F (φ x).1
    rcases x.2.lt_or_eq with h | h
    · rw [hJ ⟨x.1, h⟩, ← hG ⟨x.1, h⟩]
      exact Φ.apply_symm_apply _
    · obtain ⟨H, -, -, hH1, hHA⟩ := hφ
      rw [hJout x.1 h.ge, hΦ0 _ h.symm,
        show φ x = x from congrArg Prod.snd ((hH1 x).symm.trans (hHA 1 x h.symm)), hF0 _ h.symm]

end Manifold3
