/-
Plane patches about the caps of a surgered surface.
-/
import Canon.Bridge.Proofs.Waldhausen.CapChart
import Canon.Bridge.Proofs.Waldhausen.SystemHeights

/-!
# Patches about the caps of a disc system

The surface surgered along a disc system meets each slab in two caps, one above and one below the
middle disc.  Each cap is the image of the closed unit disc under a plane patch of that surface on
the disc of radius two, and the patches of different caps are disjoint and as near to the slabs
as desired.  They are the patches to which the squeeze along a regular level applies.

## Main definitions

* `WaldhausenSphere.DiscSystem.cap`: one of the two caps in a slab.

## Main results

* `WaldhausenSphere.DiscSystem.iUnion_cap`: the caps are the surgered surface within the slabs.
* `WaldhausenSphere.DiscSystem.exists_capPatches`: the patches.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

/-- The reflection in the middle plane, or the identity. -/
def sheet (b : Bool) (p : ℂ × ℝ) : ℂ × ℝ := (p.1, bif b then p.2 else -p.2)

/-- The reflection in the middle plane is an involution. -/
theorem sheet_sheet (b : Bool) (p : ℂ × ℝ) : sheet b (sheet b p) = p := by
  cases b <;> simp [sheet]

/-- The reflection in the middle plane is smooth. -/
theorem contDiff_sheet (b : Bool) : ContDiff ℝ ∞ (sheet b) := by
  cases b
  · exact contDiff_fst.prodMk contDiff_snd.neg
  · exact contDiff_fst.prodMk contDiff_snd

/-- The model is symmetric in the middle plane. -/
theorem handleModel_sheet (τ : ℝ) (b : Bool) (p : ℂ × ℝ) :
    handleModel τ (sheet b p) = handleModel τ p := by
  cases b <;> simp [sheet, handleModel, neg_div]

/-- Above the middle plane the zeros of the model have a plane patch with a global left inverse,
in which the cap below the height of the cut is the closed unit disc. -/
theorem exists_modelPatch {τ T : ℝ} (hτ : 0 < τ) (hT : τ < T) :
    ∃ (P : ℂ → ℂ × ℝ) (L : ℂ × ℝ → ℂ), ContDiffOn ℝ ∞ P (ball 0 2) ∧ ContDiff ℝ ∞ L ∧
      (∀ w ∈ ball (0 : ℂ) 2, L (P w) = w ∧ handleModel τ (P w) = 0 ∧ (P w).2 ∈ Ioo 0 T ∧
        ((P w).2 ≤ τ ↔ ‖w‖ ≤ 1)) ∧
      ∀ p : ℂ × ℝ, 0 < p.2 → p.2 ≤ τ → handleModel τ p = 0 → ‖L p‖ ≤ 1 ∧ P (L p) = p := by
  -- stretch the heights so that the annulus beyond the cap fits below `T`
  set c : ℝ := (T - τ)⁻¹
  have hc : 0 < c := inv_pos.2 (sub_pos.2 hT)
  have hcτ : 0 < c * τ := mul_pos hc hτ
  have hgap : 2 * Real.exp (c * τ) ≤ Real.exp (c * T) := by
    have h1 : c * T = 1 + c * τ := by
      have h2 : c * (T - τ) = 1 := inv_mul_cancel₀ (sub_pos.2 hT).ne'
      linarith
    rw [h1, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)])
      (Real.exp_pos _).le
  have hscale : ∀ p : ℂ × ℝ, handleModel (c * τ) (p.1, c * p.2) = handleModel τ p := fun p => by
    simp [handleModel, mul_div_mul_left _ _ hc.ne']
  obtain ⟨X, hXs, hX, -, hXd⟩ := exists_capChart (T := c * T) hcτ
  -- a zero of the stretched model at height `u` has first coordinate inside the cylinder
  have hone : ∀ p : ℂ × ℝ, handleModel (c * τ) p = 0 → ‖p.1‖ ≤ 1 := fun p hp => by
    nlinarith [hp ▸ handleModel_le (c * τ) p, norm_nonneg p.1]
  have hn : ∀ p : ℂ × ℝ, ‖Real.exp p.2 • p.1‖ = Real.exp p.2 * ‖p.1‖ := fun p => by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsrc : ∀ p : ℂ × ℝ, 0 < p.2 → p.2 < c * T → handleModel (c * τ) p = 0 → p ∈ X.source :=
    fun p h0 hpT hp => by
      rw [hXs]
      exact ⟨h0, hpT, (hone p hp).trans_lt (by linarith), hp.trans_lt (by norm_num)⟩
  -- the patch covers the disc of radius `exp (c * T)`
  have hback : ∀ q : ℂ, ‖q‖ < Real.exp (c * T) → (q, (0 : ℝ)) ∈ X.target ∧
      0 < (X.symm (q, 0)).2 ∧ (X.symm (q, 0)).2 < c * T ∧
      handleModel (c * τ) (X.symm (q, 0)) = 0 ∧
      Real.exp (X.symm (q, 0)).2 • (X.symm (q, 0)).1 = q := fun q hq => by
    have hcont : Continuous fun u : ℝ => handleModel (c * τ) (Real.exp (-u) • q, u) :=
      (contDiff_handleModel (c * τ)).continuous.comp (by fun_prop)
    have hle : c * τ ≤ c * T := mul_le_mul_of_nonneg_left hT.le hc.le
    have hpos : 0 < handleModel (c * τ) (Real.exp (-(c * T)) • q, c * T) := by
      rw [handleModel_of_le hcτ (hle.trans (le_abs_self _)), norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, sub_pos, sq_lt_one_iff₀ (by positivity),
        Real.exp_neg, ← div_eq_inv_mul, div_lt_one (Real.exp_pos _)]
      exact hq
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Ioo (hcτ.le.trans hle) hcont.continuousOn
      (show (0 : ℝ) ∈ Ioo (handleModel (c * τ) (Real.exp (-0) • q, 0))
        (handleModel (c * τ) (Real.exp (-(c * T)) • q, c * T)) from ⟨handleModel_neg _, hpos⟩)
    have hs := hsrc (Real.exp (-u) • q, u) hu.1 hu.2 hu0
    have he : Real.exp u • Real.exp (-u) • q = q := by
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    have hXp : X (Real.exp (-u) • q, u) = (q, 0) := by
      rw [hX, he, show handleModel (c * τ) (Real.exp (-u) • q, u) = 0 from hu0]
    rw [← hXp, X.left_inv hs]
    exact ⟨X.map_source hs, hu.1, hu.2, hu0, he⟩
  have hr : ∀ w : ℂ, ‖Real.exp (c * τ) • w‖ = Real.exp (c * τ) * ‖w‖ := fun w => by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hball : ∀ w ∈ ball (0 : ℂ) 2, ‖Real.exp (c * τ) • w‖ < Real.exp (c * T) := fun w hw => by
    rw [hr, mul_comm]
    exact (mul_lt_mul_of_pos_right (mem_ball_zero_iff.1 hw) (Real.exp_pos _)).trans_le hgap
  refine ⟨fun w => ((X.symm (Real.exp (c * τ) • w, 0)).1,
      (X.symm (Real.exp (c * τ) • w, 0)).2 / c),
    fun p => Real.exp (-(c * τ)) • Real.exp (c * p.2) • p.1, ?_, ?_, fun w hw => ?_,
    fun p h0 hpτ hp => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun w : ℂ => X.symm (Real.exp (c * τ) • w, 0)) (ball 0 2) :=
      hXd.comp ((contDiff_id.const_smul _).prodMk contDiff_const).contDiffOn
        fun w hw => (hback _ (hball w hw)).1
    exact (contDiff_fst.comp_contDiffOn h1).prodMk
      ((contDiff_snd.comp_contDiffOn h1).div_const c)
  · exact (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).smul
      contDiff_fst).const_smul _)
  · obtain ⟨-, h0, hlt, hm, he⟩ := hback _ (hball w hw)
    set p := X.symm (Real.exp (c * τ) • w, 0) with hpdef
    have hp : c * (p.2 / c) = p.2 := mul_div_cancel₀ _ hc.ne'
    refine ⟨?_, ?_, ⟨div_pos h0 hc, (div_lt_iff₀' hc).2 hlt⟩, ?_⟩
    · show Real.exp (-(c * τ)) • Real.exp (c * (p.2 / c)) • p.1 = w
      rw [hp, he, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    · show handleModel τ (p.1, p.2 / c) = 0
      rw [← hscale]
      show handleModel (c * τ) (p.1, c * (p.2 / c)) = 0
      rw [hp]
      exact hm
    · have hnorm : Real.exp p.2 * ‖p.1‖ = Real.exp (c * τ) * ‖w‖ := by rw [← hn, he, hr]
      rw [div_le_iff₀' hc]
      constructor
      · intro hle
        refine le_of_mul_le_mul_left ?_ (Real.exp_pos (c * τ))
        rw [mul_one, ← hnorm]
        calc Real.exp p.2 * ‖p.1‖ ≤ Real.exp p.2 * 1 :=
              mul_le_mul_of_nonneg_left (hone p hm) (Real.exp_pos _).le
          _ ≤ _ := by rw [mul_one]; exact Real.exp_le_exp.2 hle
      · refine fun hw1 => not_lt.1 fun hgt => ?_
        have h1 : handleModel (c * τ) p = 1 - ‖p.1‖ ^ 2 :=
          handleModel_of_le hcτ (hgt.le.trans (le_abs_self _))
        rw [h1, sub_eq_zero, eq_comm, sq_eq_one_iff] at hm
        rw [hm.resolve_right (by linarith [norm_nonneg p.1]), mul_one] at hnorm
        nlinarith [Real.exp_lt_exp.2 hgt, Real.exp_pos (c * τ)]
  · have hm : handleModel (c * τ) (p.1, c * p.2) = 0 := (hscale p).trans hp
    have hle : c * p.2 ≤ c * τ := mul_le_mul_of_nonneg_left hpτ hc.le
    have he : Real.exp (c * τ) • Real.exp (-(c * τ)) • Real.exp (c * p.2) • p.1 =
        Real.exp (c * p.2) • p.1 := by
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    refine ⟨?_, ?_⟩
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      exact mul_le_one₀ (Real.exp_le_one_iff.2 (by linarith)) (norm_nonneg _) (hone (p.1, c * p.2)
        hm)
    · have hs := hsrc (p.1, c * p.2) (mul_pos hc h0)
        (hle.trans_lt (mul_lt_mul_of_pos_left hT hc)) hm
      have hXp : X (p.1, c * p.2) = (Real.exp (c * p.2) • p.1, 0) := by rw [hX, hm]
      simp only [he, ← hXp, X.left_inv hs]
      exact Prod.ext rfl (mul_div_cancel_left₀ _ hc.ne')

namespace DiscSystem

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h : N → ℝ} (D : DiscSystem h)

/-- The cap of the surgered surface above, or below, the middle disc of a slab. -/
def cap (i : Fin D.card) (b : Bool) : Set N :=
  D.chart i '' (slab (D.height i) ∩
    {p | handleModel (D.height i) p = 0 ∧ 0 < (sheet b p).2})

/-- The caps are the part of the surgered surface in the slabs. -/
theorem iUnion_cap : ⋃ (i) (b), D.cap i b = D.zeros ∩ D.slabs := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, b, p, ⟨hp, hm, -⟩, rfl⟩ := mem_iUnion₂.1 hx
    exact ⟨(D.mem_union_iUnion_iff _).2 (Or.inr ⟨i, p, hp, hm, rfl⟩), D.mem_slabs hp⟩
  · rintro ⟨hz, hs⟩
    rcases (D.mem_union_iUnion_iff x).1 hz with ⟨-, hn⟩ | ⟨i, p, hp, hm, rfl⟩
    · exact absurd hs hn
    · have hne : p.2 ≠ 0 := fun h0 => by
        have h1 : p = (p.1, 0) := Prod.ext rfl h0
        exact (handleModel_neg (τ := D.height i) p.1).ne (h1 ▸ hm)
      refine mem_iUnion₂.2 ⟨i, decide (0 < p.2), p, ⟨hp, hm, ?_⟩, rfl⟩
      rcases hne.lt_or_gt with h0 | h0
      · simp [sheet, h0, h0.not_gt]
      · simp [sheet, h0]

/-- Each cap is the closed unit disc of a patch of the surgered surface near the slabs; the
patches are disjoint, and outside the unit disc they run in the old surface off the slabs. -/
theorem exists_capPatches [T2Space N] {U : Set N} (hU : IsOpen U) (hDU : D.slabs ⊆ U) :
    ∃ c : Fin D.card × Bool → ℂ → N,
      (∀ j, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (c j) (ball 0 2)) ∧
      (∀ j, InjOn (c j) (ball 0 2)) ∧
      (∀ j, ∀ z ∈ ball (0 : ℂ) 2, ∃ P : N → ℂ,
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (c j z) ∧ ∀ᶠ v in 𝓝 z, P (c j v) = v) ∧
      (∀ j, c j '' ball 0 2 ⊆ U ∩ D.zeros) ∧
      Pairwise (Disjoint on fun j => c j '' ball 0 2) ∧
      (∀ j, c j '' closedBall 0 1 = D.cap j.1 j.2) ∧
      ∀ j, ∀ z ∈ ball (0 : ℂ) 2, 1 < ‖z‖ → c j z ∈ {x | h x = 0} \ D.slabs := by
  obtain ⟨R, hR, hRsub, hRd⟩ := D.exists_room
  -- how far above each slab there is room in `U`
  have hroom : ∀ i, ∃ T, D.height i < T ∧ T < R i ∧ ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 → |p.2| ≤ T →
      D.chart i p ∈ U := fun i => by
    set τ := D.height i
    have hτ : 0 < τ := D.height_pos i
    have hev : ∀ᶠ T : ℝ in 𝓝 τ, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1,
        (q.1, T * q.2) ∈ (D.chart i).source ∩ D.chart i ⁻¹' U := by
      refine ((isCompact_closedBall _ _).prod isCompact_Icc).eventually_forall_of_forall_eventually
        fun q hq => ?_
      have hmem : (q.1, τ * q.2) ∈ slab τ :=
        ⟨closedBall_subset_closedBall (by linarith) hq.1, abs_le.1 (by
          rw [abs_mul, abs_of_pos hτ]
          exact mul_le_of_le_one_right hτ.le (abs_le.2 hq.2))⟩
      exact ((by fun_prop : Continuous fun r : ℝ × ℂ × ℝ => (r.2.1, r.1 * r.2.2)).tendsto
        (τ, q)).eventually_mem (((D.chart i).isOpen_inter_preimage hU).mem_nhds
          ⟨D.slab_subset i hmem, hDU (D.mem_slabs hmem)⟩)
    obtain ⟨T, hT, hTτ⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (hR i))).exists
    have hT0 : 0 < T := hτ.trans hTτ.1
    refine ⟨T, hTτ.1, hTτ.2, fun p hp1 hp2 => ?_⟩
    have h1 := (hT (p.1, p.2 / T) ⟨mem_closedBall_zero_iff.2 hp1, abs_le.1 (by
      rwa [abs_div, abs_of_pos hT0, div_le_one hT0])⟩).2
    rwa [mul_div_cancel₀ _ hT0.ne'] at h1
  choose T hτT hTR hTU using hroom
  choose P L hP hL hPw hLp using fun i => exists_modelPatch (D.height_pos i) (hτT i)
  set q : Fin D.card × Bool → ℂ → ℂ × ℝ := fun j w => sheet j.2 (P j.1 w)
  -- the points of a patch in the coordinates of its chart
  have hq : ∀ j, ∀ w ∈ ball (0 : ℂ) 2, handleModel (D.height j.1) (q j w) = 0 ∧
      ‖(q j w).1‖ ≤ 1 ∧ |(q j w).2| = (P j.1 w).2 ∧
      q j w ∈ closedBall (0 : ℂ) (1 + D.height j.1) ×ˢ Icc (-R j.1) (R j.1) := fun j w hw => by
    obtain ⟨-, hm, ⟨h0, hlt⟩, -⟩ := hPw j.1 w hw
    have h1 : handleModel (D.height j.1) (q j w) = 0 := (handleModel_sheet _ _ _).trans hm
    have h2 : ‖(q j w).1‖ ≤ 1 := by
      nlinarith [h1 ▸ handleModel_le (D.height j.1) (q j w), norm_nonneg (q j w).1]
    have h3 : |(q j w).2| = (P j.1 w).2 := by
      obtain ⟨i, b⟩ := j
      cases b <;> simp [q, sheet, abs_of_pos h0]
    refine ⟨h1, h2, h3, mem_closedBall_zero_iff.2 (h2.trans ?_), abs_le.1 ?_⟩
    · linarith [D.height_pos j.1]
    · rw [h3]
      exact (hlt.trans (hTR j.1)).le
  have hout : ∀ j, ∀ w ∈ ball (0 : ℂ) 2, 1 < ‖w‖ →
      D.chart j.1 (q j w) ∈ {x | h x = 0} \ D.slabs := fun j w hw hw1 => by
    obtain ⟨hm, -, habs, hbox⟩ := hq j w hw
    have hlt : D.height j.1 < |(q j w).2| := by
      rw [habs]
      exact lt_of_not_ge fun hle => hw1.not_ge ((hPw j.1 w hw).2.2.2.1 hle)
    refine ⟨((D.isMeridianChart j.1).eq_zero_iff _ (hRsub j.1 hbox)).2 ?_, fun hs => ?_⟩
    · rw [handleModel_of_le (D.height_pos j.1) hlt.le, sub_eq_zero, eq_comm] at hm
      exact (sq_eq_one_iff.1 hm).resolve_right (by linarith [norm_nonneg (q j w).1])
    · obtain ⟨k, r, hr, he⟩ := mem_iUnion.1 hs
      have hrbox : r ∈ closedBall (0 : ℂ) (1 + D.height k) ×ˢ Icc (-R k) (R k) :=
        ⟨hr.1, Icc_subset_Icc (by linarith [hR k]) (hR k).le hr.2⟩
      obtain rfl : k = j.1 := by_contra fun hne => disjoint_left.1 (hRd hne)
        (mem_image_of_mem _ hrbox) (he ▸ mem_image_of_mem _ hbox)
      exact hlt.not_ge ((D.chart j.1).injOn (hRsub _ hrbox) (hRsub _ hbox) he ▸ abs_le.2 hr.2)
  refine ⟨fun j w => D.chart j.1 (q j w), fun j => ?_, fun j => ?_, fun j w hw => ?_, fun j => ?_,
    ?_, fun j => ?_, hout⟩
  · exact (D.isMeridianChart j.1).contMDiffOn.comp
      ((contDiff_sheet j.2).comp_contDiffOn (hP j.1)).contMDiffOn
      fun w hw => hRsub j.1 (hq j w hw).2.2.2
  · intro v hv w hw e
    have h1 := congrArg (sheet j.2) ((D.chart j.1).injOn (hRsub _ (hq j v hv).2.2.2)
      (hRsub _ (hq j w hw).2.2.2) e)
    simp only [q, sheet_sheet] at h1
    rw [← (hPw j.1 v hv).1, h1, (hPw j.1 w hw).1]
  · refine ⟨fun x => L j.1 (sheet j.2 ((D.chart j.1).symm x)), ?_, ?_⟩
    · exact ((hL j.1).comp (contDiff_sheet j.2)).contMDiff.contMDiffAt.comp _
        ((D.isMeridianChart j.1).contMDiffOn_symm.contMDiffAt ((D.chart j.1).open_target.mem_nhds
          ((D.chart j.1).map_source (hRsub _ (hq j w hw).2.2.2))))
    · filter_upwards [isOpen_ball.mem_nhds hw] with v hv
      rw [(D.chart j.1).left_inv (hRsub _ (hq j v hv).2.2.2)]
      simp only [q, sheet_sheet]
      exact (hPw j.1 v hv).1
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hm, hn, habs, hbox⟩ := hq j w hw
    refine ⟨hTU j.1 _ hn (habs.trans_le (hPw j.1 w hw).2.2.1.2.le),
      (D.mem_union_iUnion_iff _).2 ?_⟩
    by_cases hw1 : ‖w‖ ≤ 1
    · refine Or.inr ⟨j.1, q j w, ⟨hbox.1, abs_le.1 ?_⟩, hm, rfl⟩
      exact habs.trans_le ((hPw j.1 w hw).2.2.2.2 hw1)
    · exact Or.inl (hout j w hw (not_le.1 hw1))
  · rintro ⟨i, b⟩ ⟨k, d⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, he⟩
    replace he : D.chart k (q (k, d) w) = D.chart i (q (i, b) v) := he
    obtain rfl : i = k := by_contra fun hik => disjoint_left.1 (hRd hik)
      (mem_image_of_mem _ (hq (i, b) v hv).2.2.2)
      (he ▸ mem_image_of_mem _ (hq (k, d) w hw).2.2.2)
    have h1 := congrArg Prod.snd ((D.chart i).injOn (hRsub _ (hq (i, d) w hw).2.2.2)
      (hRsub _ (hq (i, b) v hv).2.2.2) he)
    have hv0 := (hPw i v hv).2.2.1.1
    have hw0 := (hPw i w hw).2.2.1.1
    cases b <;> cases d <;> simp [q, sheet] at h1 hne <;> linarith
  · have hball : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨hm, -, habs, hbox⟩ := hq j w (hball hw)
      refine mem_image_of_mem _ ⟨⟨hbox.1, abs_le.1 ?_⟩, hm, ?_⟩
      · exact habs.trans_le ((hPw j.1 w (hball hw)).2.2.2.2 (mem_closedBall_zero_iff.1 hw))
      · simp only [q, sheet_sheet]
        exact (hPw j.1 w (hball hw)).2.2.1.1
    · rintro _ ⟨p, ⟨hp, hm, hpos⟩, rfl⟩
      have hle : (sheet j.2 p).2 ≤ D.height j.1 := by
        obtain ⟨i, b⟩ := j
        cases b <;> simp [sheet] <;> linarith [hp.2.1, hp.2.2]
      obtain ⟨h1, h2⟩ := hLp j.1 _ hpos hle ((handleModel_sheet _ _ _).trans hm)
      exact ⟨_, mem_closedBall_zero_iff.2 h1, by simp only [q, h2, sheet_sheet]⟩

end DiscSystem

end WaldhausenSphere
