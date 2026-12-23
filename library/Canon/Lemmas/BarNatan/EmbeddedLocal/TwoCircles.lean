/-
Two circles in the disc, beside each other and one in the other.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.Equivalence

/-!
# Two circles in the disc

Curves in the disc with the same number of components, all of them closed, are isomorphic in the
category of embedded cobordisms modulo the local relations.  So two circles beside each other are
isomorphic to two circles of which one lies in the other, although no homeomorphism of the disc
carries the first two to the others.

## Main results

* `RefinedNotions.EmbeddedLocal.isSmoothing_sphere`, `RefinedNotions.EmbeddedLocal.isSmoothing_union`:
  disjoint circles are a smoothing.
* `RefinedNotions.EmbeddedLocal.nonempty_iso_of_ncard_pieces_eq`: smoothings without ends with the same
  number of components are isomorphic.
* `RefinedNotions.EmbeddedLocal.exists_iso_forall_image_ne`: isomorphic smoothings which no
  homeomorphism of the disc carries to each other.
-/

open CategoryTheory Set Metric Complex FurtherNotions
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

open BarNatan BarNatan.CylinderCobordism BarNatan.EmbeddedCob3 BarNatan.Underlying

/-- A circle in the open disc is a smoothing without ends. -/
theorem isSmoothing_sphere {c : ℂ} {r : ℝ} (hr : 0 < r) (h : sphere c r ⊆ ball 0 1) :
    IsSmoothing ∅ (sphere c r) := by
  refine ⟨finite_empty, isCompact_sphere c r, h.trans ball_subset_closedBall, fun p hp => ?_,
    eq_empty_of_forall_notMem fun q hq =>
      (mem_ball_zero_iff.1 (h hq.1)).ne (mem_sphere_zero_iff_norm.1 hq.2)⟩
  refine ⟨ball 0 1 ∩ {c}ᶜ, fun q => ‖q - c‖ ^ 2 - r ^ 2, isOpen_ball.inter isOpen_compl_singleton,
    ⟨h hp, ?_⟩, ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const, fun q hq => ?_, ?_⟩
  · rintro rfl
    simp [hr.ne] at hp
  · refine ⟨q - c, fun h1 => absurd (mem_ball_zero_iff.1 hq.1) h1.not_lt, ?_⟩
    have h1 : HasFDerivAt (fun q => ‖q - c‖ ^ 2 - r ^ 2)
        (2 • (innerSL ℝ (q - c)).comp (ContinuousLinearMap.id ℝ ℂ)) q :=
      (((hasFDerivAt_id q).sub_const c).norm_sq).sub_const _
    rw [h1.fderiv]
    have h2 : 0 < ‖q - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hq.2)
    exact (show (0 : ℝ) < 2 • inner ℝ (q - c) (q - c) by
      rw [real_inner_self_eq_norm_sq]
      positivity).ne'
  · ext q
    have h1 : ‖q - c‖ ^ 2 - r ^ 2 = 0 ↔ q ∈ sphere c r := by
      rw [mem_sphere_iff_norm, sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) hr.le]
    simp only [mem_inter_iff, mem_ofPred_eq, h1]
    exact ⟨fun ⟨h2, h3⟩ => ⟨h3, ball_subset_closedBall h3.1, h2⟩, fun ⟨h2, _, h3⟩ => ⟨h3, h2⟩⟩

/-- Disjoint smoothings together are a smoothing. -/
theorem isSmoothing_union {B B' T T' : Set ℂ} (h : IsSmoothing B T) (h' : IsSmoothing B' T')
    (hd : Disjoint T T') : IsSmoothing (B ∪ B') (T ∪ T') := by
  have key : ∀ {B B' T T' : Set ℂ}, IsSmoothing B T → IsSmoothing B' T' → Disjoint T T' → ∀ p ∈ T,
      ∃ (U : Set ℂ) (g : ℂ → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧
        (∀ q ∈ U, ∃ v, IsTangentToDisc q v ∧ fderiv ℝ g q v ≠ 0) ∧
          (T ∪ T') ∩ U = {q | q ∈ U ∧ q ∈ closedBall (0 : ℂ) 1 ∧ g q = 0} := by
    intro B B' T T' h h' hd p hp
    obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := h.2.2.2.1 p hp
    refine ⟨U \ T', g, hU.sdiff h'.2.1.isClosed, ⟨hpU, disjoint_left.1 hd hp⟩, hg,
      fun q hq => hv q hq.1, ?_⟩
    ext q
    have h1 := Set.ext_iff.1 heq q
    simp only [mem_inter_iff, mem_ofPred_eq, mem_union, mem_sdiff] at h1 ⊢
    tauto
  refine ⟨h.1.union h'.1, h.2.1.union h'.2.1, union_subset h.2.2.1 h'.2.2.1, ?_, ?_⟩
  · rintro p (hp | hp)
    · exact key h h' hd p hp
    · rw [union_comm]
      exact key h' h hd.symm p hp
  · rw [union_inter_distrib_right, h.2.2.2.2, h'.2.2.2.2]

/-- **Smoothings without ends with the same number of components** are isomorphic. -/
theorem nonempty_iso_of_ncard_pieces_eq {X Y : EmbeddedCob3l ∅}
    (h : (pieces (curve X.as)).ncard = (pieces (curve Y.as)).ncard) : Nonempty (X ≅ Y) := by
  have hb : StrictMono fun i => ((Fin.elim0 : Fin 0 → ℂ) i).arg := fun i => i.elim0
  have hB : range (Fin.elim0 : Fin 0 → ℂ) = ∅ := range_eq_empty _
  have := isEquivalence_forget hb hB fun i => i.elim0
  have key : ∀ Z : EmbeddedCob3l ∅, {K | K ∈ pieces (curve Z.as) ∧ Disjoint K (sphere 0 1)} =
      pieces (curve Z.as) := fun Z => by
    refine sep_eq_self_iff_mem_true.2 fun K hK => disjoint_left.2 fun z hz hz1 => ?_
    obtain ⟨x, -, rfl⟩ := hK
    exact Z.as.2.2.2.2.2.le ⟨connectedComponentIn_subset _ _ hz, hz1⟩
  have hc : ∀ Z : EmbeddedCob3l ∅,
      Nat.card ((EmbeddedCob3l.forget hb hB).obj Z).smoothing.Loop = (pieces (curve Z.as)).ncard :=
    fun Z => (Nat.card_coe_set_eq _).trans (congrArg ncard (key Z))
  obtain ⟨E⟩ := Finite.card_eq.1 ((hc X).trans (h.trans (hc Y).symm))
  exact ⟨(EmbeddedCob3l.forget hb hB).preimageIso
    (ComplementaryLemmas.PlanarMorphisms.renameLoops ⟨fun q => q.elim0, E⟩)⟩

/-- **Circles beside each other are not carried to concentric ones** by a homeomorphism of the plane
that keeps the points of the unit circle. -/
theorem image_union_sphere_ne (e : ℂ ≃ₜ ℂ) (he : ∀ z, ‖z‖ = 1 → e z = z) :
    e '' (sphere (1 / 2) (1 / 4) ∪ sphere (-1 / 2) (1 / 4)) ≠
      sphere 0 (1 / 2) ∪ sphere 0 (1 / 4) := by
  intro h
  have hmem : ∀ {z}, z ∈ sphere (1 / 2 : ℂ) (1 / 4) ∪ sphere (-1 / 2) (1 / 4) ↔
      ‖e z‖ = 1 / 2 ∨ ‖e z‖ = 1 / 4 := fun {z} => by
    rw [← e.injective.mem_set_image, h, mem_union, mem_sphere_zero_iff_norm,
      mem_sphere_zero_iff_norm]
  have hn : Continuous fun z => ‖e z‖ := e.continuous.norm
  -- a segment leads from each circle to the unit circle
  have key : ∀ c : ℝ, c = 1 / 2 ∨ c = -1 / 2 → ∀ z ∈ sphere (c : ℂ) (1 / 4), ‖e z‖ = 1 / 2 := by
    intro c hc
    have hcS : sphere (c : ℂ) (1 / 4) ⊆ sphere (1 / 2 : ℂ) (1 / 4) ∪ sphere (-1 / 2) (1 / 4) := by
      rcases hc with rfl | rfl
      · simp
      · simp [neg_div]
    have hc2 : c ^ 2 = 1 / 4 := by
      rcases hc with rfl | rfl <;> norm_num
    have hnorm : ∀ x t : ℝ, ‖(x + t * I : ℂ)‖ ^ 2 = x ^ 2 + t ^ 2 := fun x t => by
      rw [← normSq_eq_norm_sq, normSq_add_mul_I]
    have hγ : ∀ t : ℝ, 1 / 4 ≤ t → ‖e (c + t * I)‖ = 1 / 2 → t = 1 / 4 := fun t ht h1 => by
      have h2 : ∃ x : ℝ, (x = 0 ∨ x ^ 2 = 1) ∧ ‖(x + t * I : ℂ)‖ = 1 / 4 := by
        rcases hmem.2 (Or.inl h1) with h3 | h3 <;> rw [mem_sphere_iff_norm] at h3
        · refine ⟨c - 1 / 2, ?_, by rw [← h3]; congr 1; push_cast; ring⟩
          rcases hc with rfl | rfl <;> norm_num
        · refine ⟨c + 1 / 2, ?_, by rw [← h3]; congr 1; push_cast; ring⟩
          rcases hc with rfl | rfl <;> norm_num
      obtain ⟨x, hx, h3⟩ := h2
      have h4 := hnorm x t
      rw [h3] at h4
      rcases hx with rfl | hx <;> nlinarith
    have h1 : ‖e (c + (1 / 4 : ℝ) * I)‖ = 1 / 2 := by
      refine (hmem.1 (hcS ?_)).resolve_right fun h1 => ?_
      · simp
      · have h2 : ‖(c + (√3 / 2 : ℝ) * I : ℂ)‖ = 1 := by
          have h3 := hnorm c (√3 / 2)
          rw [div_pow, Real.sq_sqrt (by norm_num), hc2] at h3
          nlinarith [norm_nonneg (c + (√3 / 2 : ℝ) * I : ℂ)]
        have h3 : (1 / 4 : ℝ) ≤ √3 / 2 := by
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
        obtain ⟨t, ht, h4⟩ := intermediate_value_Icc h3
          (hn.comp (f := fun t : ℝ => (c + t * I : ℂ)) (by fun_prop)).continuousOn
          (show (1 / 2 : ℝ) ∈ _ by
            simp only [Function.comp_apply, h1, he _ h2, h2]
            norm_num)
        obtain rfl := hγ t ht.1 h4
        exact absurd (h1.symm.trans h4) (by norm_num)
    intro z hz
    refine (hmem.1 (hcS hz)).resolve_right fun h2 => ?_
    obtain ⟨w, hw, h3⟩ := (isPreconnected_sphere (rank_real_complex ▸ Nat.one_lt_ofNat) (c : ℂ)
      (1 / 4)).intermediate_value hz (show (c + (1 / 4 : ℝ) * I : ℂ) ∈ _ by simp) hn.continuousOn
        (show (3 / 8 : ℝ) ∈ _ by rw [h1, h2]; norm_num)
    rcases hmem.1 (hcS hw) with h4 | h4 <;> exact absurd (h3.symm.trans h4) (by norm_num)
  obtain ⟨z, hz, h1⟩ := h.ge (Or.inr (show (1 / 4 : ℂ) ∈ sphere 0 (1 / 4) by simp))
  have h2 : ‖e z‖ = 1 / 2 := by
    rcases hz with hz | hz
    · exact key (1 / 2) (Or.inl rfl) z (by simpa using hz)
    · exact key (-1 / 2) (Or.inr rfl) z (by simpa using hz)
  rw [h1] at h2
  norm_num at h2

/-- Disjoint circles have two components. -/
theorem ncard_pieces_union_sphere {c c' : ℂ} {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hd : Disjoint (sphere c r) (sphere c' r')) :
    (pieces (sphere c r ∪ sphere c' r')).ncard = 2 := by
  have h2 : 1 < Module.rank ℝ ℂ := rank_real_complex ▸ Nat.one_lt_ofNat
  have h : IsConnected (sphere c r) := isConnected_sphere h2 c hr
  rw [pieces_union isClosed_sphere isClosed_sphere hd, pieces_of_isConnected h,
    pieces_of_isConnected (isConnected_sphere h2 c' hr')]
  exact ncard_pair fun h1 => h.nonempty.ne_empty (disjoint_self.1 (h1 ▸ hd))

/-- **Isomorphic smoothings that no planar isotopy joins**: two circles beside each other and two
concentric circles. -/
theorem exists_iso_forall_image_ne : ∃ X Y : EmbeddedCob3l ∅, Nonempty (X ≅ Y) ∧
    ∀ e : ℂ ≃ₜ ℂ, (∀ z, ‖z‖ = 1 → e z = z) → e '' curve X.as ≠ curve Y.as := by
  have hd : Disjoint (sphere (1 / 2 : ℂ) (1 / 4)) (sphere (-1 / 2) (1 / 4)) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    have h := norm_sub_le (z - -1 / 2) (z - 1 / 2)
    rw [mem_sphere_iff_norm.1 hz, mem_sphere_iff_norm.1 hz'] at h
    norm_num at h
  have hd' : Disjoint (sphere (0 : ℂ) (1 / 2)) (sphere 0 (1 / 4)) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    rw [mem_sphere_zero_iff_norm] at hz hz'
    norm_num [hz] at hz'
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  have hc : ∀ {c : ℂ} {r : ℝ}, 0 < r → r + ‖c‖ < 1 → IsSmoothing ∅ (sphere c r) := fun hr h =>
    isSmoothing_sphere hr
      (sphere_subset_closedBall.trans (closedBall_subset_ball' (by rwa [dist_zero_right])))
  have hu : ∀ {T T' : Set ℂ}, IsSmoothing ∅ T → IsSmoothing ∅ T' → Disjoint T T' →
      IsSmoothing ∅ (T ∪ T') := fun h h' hd => union_self (∅ : Set ℂ) ▸ isSmoothing_union h h' hd
  refine ⟨.of (EmbeddedCob3.of _ (hu (hc h4 ?_) (hc h4 ?_) hd)),
    .of (EmbeddedCob3.of _ (hu (hc one_half_pos ?_) (hc h4 ?_) hd')),
    nonempty_iso_of_ncard_pieces_eq ((ncard_pieces_union_sphere h4.le h4.le hd).trans
      (ncard_pieces_union_sphere one_half_pos.le h4.le hd').symm), image_union_sphere_ne⟩
  all_goals norm_num

end RefinedNotions.EmbeddedLocal
