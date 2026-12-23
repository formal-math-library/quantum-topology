/-
A null knot of a straightened arc with a null square.
-/
import Canon.Bridge.Proofs.Skein.Marked.NullLoop.Basic
import Canon.Bridge.Proofs.Skein.Marked.NullLoop.Squeeze
import Canon.Bridge.Proofs.Skein.Marked.Sweep.NullKnot
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Wall

/-!
# Existence of null knots

A straightened arc with a square between it and the wall has a null knot: the square, pushed off
the other boundary circles and compressed over the collar, is the input of the null loop, and the
collar coordinates in units `δ⁻¹` are those of the knot.

## Main results

* `Skein.MarkedBridge.exists_isNullKnot`.
-/

noncomputable section

open Set Function Metric Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}
  {α : Canon.Skein.StatedTangle S.punctured} {i : Fin α.numArcs} {δ : ℝ} {x : α.End → ℝ × ℝ}

/-- The core is smooth and immersed inside the interval. -/
theorem arcCurve_smooth :
    ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (arcCurve α i) (Ioo 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, Injective (mfderiv 𝓘(ℝ) thickeningModel (arcCurve α i) t) := by
  have hp : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun t => (α.arc i t).proj) (Icc 0 1) :=
    (Bundle.contMDiff_proj (IB := thickeningModel)
      (TangentSpace thickeningModel : S.punctured × ℝ → Type _)).comp_contMDiffOn
      (α.isTangleBand.smooth i)
  have hc : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (arcCurve α i) (Icc 0 1) :=
    contMDiff_inclMap.comp_contMDiffOn hp
  refine ⟨hc.mono Ioo_subset_Icc_self, fun t ht => ?_⟩
  have ht' := Ioo_subset_Icc_self ht
  have hne : arcVelocity (arcCurve α i) t ≠ 0 := by
    rw [show arcVelocity (arcCurve α i) t = arcVelocity (fun u => (α.arc i u).proj) t from
      arcVelocity_inclMap ht' ((hp t ht').mdifferentiableWithinAt (by simp))]
    exact (α.isTangleBand.independent i t ht').ne_zero 0
  rw [← mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  intro (a : ℝ) (b : ℝ) hab
  set D : ℝ →L[ℝ] TangentSpace thickeningModel (arcCurve α i t) :=
    mfderivWithin 𝓘(ℝ) thickeningModel (arcCurve α i) (Icc 0 1) t
  have hsmul : ∀ c : ℝ, D c = c • D 1 := fun c => by rw [← map_smul, smul_eq_mul, mul_one]
  replace hab : a • D 1 = b • D 1 := by rw [← hsmul, ← hsmul]; exact hab
  exact smul_left_injective ℝ hne hab

namespace IsStraightened

variable (hs : IsStraightened π α δ x)

include hs

/-- The collar coordinates are periodic in the angle. -/
theorem depthCollar_add_deck {r : ℝ} (hr : r ∈ Icc 0 δ) (y : ℝ × ℝ) (l : ℤ) :
    depthCollar π δ (r, y + NullLoop.deck l) = depthCollar π δ (r, y) := by
  simp only [depthCollar, wallMap, NullLoop.deck, Prod.fst_add, Prod.snd_add, add_zero]
  rw [hs.strip.apply_add_int (p := (y.1, r / δ))
    ⟨trivial, div_nonneg hr.1 hs.pos.le, ((div_le_one hs.pos).2 hr.2).trans_lt one_lt_two⟩ l]

/-- The collar coordinates separate points up to whole turns. -/
theorem depthCollar_inj {r r' : ℝ} (hr : r ∈ Icc 0 δ) (hr' : r' ∈ Icc 0 δ) {y y' : ℝ × ℝ}
    (he : depthCollar π δ (r, y) = depthCollar π δ (r', y')) :
    r = r' ∧ ∃ l, y = y' + NullLoop.deck l := by
  simp only [depthCollar, wallMap, Prod.mk.injEq] at he
  obtain ⟨h1, m, hm⟩ := (hs.strip.eq_iff (y.1, r / δ)
    ⟨trivial, div_nonneg hr.1 hs.pos.le, ((div_le_one hs.pos).2 hr.2).trans_lt one_lt_two⟩
    (y'.1, r' / δ)
    ⟨trivial, div_nonneg hr'.1 hs.pos.le, ((div_le_one hs.pos).2 hr'.2).trans_lt one_lt_two⟩).1 he.1
  simp only at h1 hm
  refine ⟨(div_left_inj' hs.pos.ne').1 h1, -m, Prod.ext ?_ ?_⟩
  · simp only [Prod.fst_add, NullLoop.deck, hm]; push_cast; ring
  · simp [NullLoop.deck, he.2]

/-- A component other than the arc `i` is met in the collar exactly over its straight ends, and
the heights outside the thickening at all depths. -/
theorem depthCollar_mem_otherSet_iff {r : ℝ} (hr : r ∈ Icc 0 δ) (y : ℝ × ℝ) :
    depthCollar π δ (r, y) ∈ otherSet α i ↔ y.2 ∉ Ioo (0 : ℝ) 1 ∨
      ∃ p ∈ collarEnds π α, p.1 ≠ i ∧ ∃ l, y = x p + NullLoop.deck l := by
  have hδ := hs.pos
  have hδ4 := hs.lt_quarter
  have hcol : (depthCollar π δ (r, y)).1 ∈ closedCollar π :=
    (mem_image_depthCollar hδ).1 ⟨(r, y), ⟨hr, trivial⟩, rfl⟩
  constructor
  · rintro ((hl | ha) | hh)
    · simp only [mem_iUnion, mem_range] at hl
      obtain ⟨j, t, he⟩ := hl
      have h2 : (inclMap S.punctured (α.loop j t).proj).1 ∈ closedCollar π := by
        rw [congrArg Prod.fst he]; exact hcol
      exact absurd h2 (hs.loop_collar j t)
    · simp only [mem_iUnion, mem_image] at ha
      obtain ⟨j, hj, t, ht, he⟩ := ha
      obtain ⟨b, hb, hτ⟩ := hs.arc_collar j t ht (he ▸ hcol)
      refine Or.inr ⟨(j, b), hb, hj, ?_⟩
      have hτ0 : 0 ≤ cond b (1 - t) t := by cases b <;> simp [ht.1, ht.2]
      have h2 : cond b (1 - cond b (1 - t) t) (cond b (1 - t) t) = t := by cases b <;> simp
      have h1 := hs.straight (j, b) hb (cond b (1 - t) t) ⟨hτ0, by linarith⟩
      simp only [h2] at h1
      rw [h1, show wallMap π (cond b (1 - t) t / δ) (x (j, b)) =
        depthCollar π δ (cond b (1 - t) t, x (j, b)) from rfl] at he
      obtain ⟨-, l, hl⟩ := hs.depthCollar_inj ⟨hτ0, hτ⟩ hr he
      exact ⟨-l, by rw [hl, NullLoop.deck_neg, add_neg_cancel_right]⟩
    · exact Or.inl hh.2
  · rintro (hh | ⟨⟨j, b⟩, hb, hj, l, rfl⟩)
    · exact Or.inr ⟨trivial, hh⟩
    · refine Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, hj, cond b (1 - r) r, ?_, ?_⟩))
      · cases b
        · exact ⟨hr.1, by simp only [cond_false]; linarith [hr.2]⟩
        · simp only [cond_true]
          exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
      · rw [hs.depthCollar_add_deck hr]
        exact hs.straight (j, b) hb r ⟨hr.1, by linarith [hr.2]⟩

/-- Points of the collar at positive depth are interior. -/
theorem isInteriorPoint_depthCollar {r : ℝ} (hr : r ∈ Ioc 0 δ) (y : ℝ × ℝ) :
    (𝓡∂ 2).IsInteriorPoint (depthCollar π δ (r, y)).1 := by
  refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ?_
  have := (hs.strip.mem_boundary_iff (y.1, r / δ)
    ⟨trivial, div_nonneg hr.1.le hs.pos.le, ((div_le_one hs.pos).2 hr.2).trans_lt one_lt_two⟩).1 hb
  exact (div_pos hr.1 hs.pos).ne' this

/-- The collar coordinates are smooth and immersive at positive depth. -/
theorem contMDiffOn_depthCollar :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (depthCollar π δ) (Ioo 0 δ ×ˢ univ) ∧
      ∀ p ∈ Ioo 0 δ ×ˢ (univ : Set (ℝ × ℝ)),
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel (depthCollar π δ) p) := by
  have hδ := hs.pos
  let L₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (δ⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  let L₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have he : depthCollar π δ = fun p => (π (L₁ p), L₂ p) := funext fun p => by
    simp [depthCollar, wallMap, L₁, L₂, div_eq_inv_mul]
  have hmem : ∀ p ∈ Ioo 0 δ ×ˢ (univ : Set (ℝ × ℝ)), (L₁ p).2 ∈ Ioo (0 : ℝ) 2 := fun p hp => by
    have h1 : δ⁻¹ * p.1 < 1 := by rw [inv_mul_lt_one₀ hδ]; exact hp.1.2
    simp only [L₁, ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul]
    exact ⟨mul_pos (inv_pos.2 hδ) hp.1.1, by linarith⟩
  rw [he]
  refine ⟨fun p hp => (ContMDiffAt.prodMk ((hs.strip.isLocalDiffeomorphAt _
    (hmem p hp)).contMDiffAt.comp p L₁.contDiff.contMDiff.contMDiffAt)
      L₂.contDiff.contMDiff.contMDiffAt).contMDiffWithinAt, fun p hp => ?_⟩
  have hld := hs.strip.isLocalDiffeomorphAt _ (hmem p hp)
  have h1 := HasMFDerivAt.comp p (hld.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    L₁.hasFDerivAt.hasMFDerivAt
  show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel (fun y => ((π ∘ L₁) y, L₂ y)) p)
  rw [(h1.prodMk L₂.hasFDerivAt.hasMFDerivAt).mfderiv]
  intro (v : ℝ × ℝ × ℝ) (w : ℝ × ℝ × ℝ) hvw
  have e1 := congrArg Prod.fst hvw
  have e2 : v.2.2 = w.2.2 := (congrArg Prod.snd hvw :)
  have e3 : (v.2.1, δ⁻¹ * v.1) = (w.2.1, δ⁻¹ * w.1) :=
    (hld.mfderivToContinuousLinearEquiv (by simp)).injective e1
  simp only [Prod.mk.injEq, mul_eq_mul_left_iff, inv_eq_zero, hδ.ne', or_false] at e3
  exact Prod.ext e3.2 (Prod.ext e3.1 e2)

end IsStraightened

variable {w : ℝ → ℝ × ℝ} {Q : ℝ × ℝ → S.carrier × ℝ}

/-- The hypotheses of the null loop hold for the arc, a pushed square and the compressions. -/
theorem exists_wallBand (hs : IsStraightened π α δ x) (hq : IsNullSquare π α i x w Q) :
    ∃ Q' C, NullLoop.WallBand thickeningModel (depthCollar π δ) δ (arcCurve α i) Q' C w
      (otherSet α i) {p | (𝓡∂ 2).IsInteriorPoint p.1} := by
  have hδ := hs.pos
  have hδ4 := hs.lt_quarter
  obtain ⟨l₀, hl₀⟩ := hq.side_last
  obtain ⟨dA, hdA⟩ := hq.horizontal_first
  obtain ⟨dB, hdB⟩ := hq.horizontal_last
  obtain ⟨C, hCc, hCK, hCo⟩ := exists_compression hs.strip hδ
  obtain ⟨hKs, hKi⟩ := hs.contMDiffOn_depthCollar
  obtain ⟨hks, hki⟩ := arcCurve_smooth (α := α) (i := i)
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hw0 : ∀ y, wallMap π 0 y = depthCollar π δ (0, y) := fun y => by simp [depthCollar]
  have hstart : ∀ t ∈ Icc 0 δ, arcCurve α i t = depthCollar π δ (t, w 3) := fun t ht => by
    rw [hl₀, show ((l₀ : ℝ), (0 : ℝ)) = NullLoop.deck l₀ from rfl, hs.depthCollar_add_deck ht]
    exact hs.straight (i, false) (hq.mem_collarEnds false) t ⟨ht.1, by linarith [ht.2]⟩
  have hstop : ∀ t ∈ Icc 0 δ, arcCurve α i (1 - t) = depthCollar π δ (t, w 0) := fun t ht => by
    rw [hq.side_first]
    exact hs.straight (i, true) (hq.mem_collarEnds true) t ⟨ht.1, by linarith [ht.2]⟩
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, (arcCurve α i t).1 ∈ S.boundary →
      (arcCurve α i t).1 ∈ closedCollar π := fun t ht hb => by
    rcases ht.1.eq_or_lt with rfl | h1
    · rw [hstart 0 h0]
      exact (mem_image_depthCollar hδ).1 ⟨_, ⟨h0, trivial⟩, rfl⟩
    rcases ht.2.eq_or_lt with rfl | h2
    · rw [← sub_zero (1 : ℝ), hstop 0 h0]
      exact (mem_image_depthCollar hδ).1 ⟨_, ⟨h0, trivial⟩, rfl⟩
    exact absurd hb (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).not.2 (not_not.2
      ((𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1
        (α.isTangleBand.arc_interior i t ⟨h1, h2⟩))))
  have hAc : IsCompact (arcCurve α i '' Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn (contMDiff_inclMap.continuous.comp_continuousOn
      ((Bundle.contMDiff_proj (IB := thickeningModel) (n := ∞)
        (TangentSpace thickeningModel : S.punctured × ℝ → Type _)).continuous.comp_continuousOn
        (α.isTangleBand.smooth i).continuousOn))
  obtain ⟨Q', hQc, hQeq, hQb, hQA, hQZ⟩ := exists_pushed_square hs.strip
      (IsStraightened.isClosed_otherSet α i)
    (Z := otherSet α i) hAc (by rintro _ ⟨t, ht, rfl⟩; exact hbd t ht) (Q := Q)
    hq.continuousOn (fun p hp h => hq.off_arc p hp h) (fun p hp h => by
      obtain ⟨t, s⟩ := p
      obtain rfl : s = 0 := le_antisymm h hp.2.1
      exact ⟨t, hp.1, (hq.bottom t hp.1).symm⟩) hq.off
  have hside : ∀ p ∈ NullLoop.unitSquare, ∀ y, Q p = wallMap π 0 y →
      Q' p = depthCollar π δ (0, y) := fun p hp y he => by
    rw [hQeq p hp (Or.inl ?_), he, hw0]
    rw [he, hw0]
    exact (mem_image_depthCollar hδ).1 ⟨_, ⟨h0, trivial⟩, rfl⟩
  have hsub : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨Q', C, {
    pos := hδ
    lt_half := by linarith
    K_cont := ?_
    K_smooth := hKs
    K_imm := hKi
    K_per := fun r hr y l => hs.depthCollar_add_deck hr y l
    K_inj := fun r hr r' hr' y y' he => hs.depthCollar_inj hr hr' he
    K_mem := fun r hr y => hs.isInteriorPoint_depthCollar hr y
    X_closed := (IsStraightened.isClosed_otherSet α i)
    X_straight := fun r hr y => by
      rw [hs.depthCollar_mem_otherSet_iff hr, hs.depthCollar_mem_otherSet_iff h0]
    k_smooth := hks
    k_imm := hki
    k_inj := fun s hs' t ht he => by
      refine (α.isTangleBand.injective i i s hs' t ht ?_).2
      simp only [arcCurve, inclMap, Prod.mk.injEq] at he
      exact Prod.ext (Subtype.ext he.1) he.2
    k_avoid := fun t ht h => ?_
    k_mem := fun t ht =>
      (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1 (α.isTangleBand.arc_interior i t ht)
    k_start := hstart
    k_stop := hstop
    k_collar := fun t ht q hq' he => by
      obtain ⟨b, -, hb⟩ := hs.arc_collar i t ht
        ((mem_image_depthCollar hδ).1 ⟨q, hq', he.symm⟩)
      cases b
      · exact Or.inl hb
      · exact Or.inr (by simp only [cond_true] at hb; linarith)
    γ_cont := hq.continuousOn_side
    γ_inj := fun t ht t' ht' l he => hq.side_injective t ht t' ht' l he
    γ_avoid := fun t ht h => by
      rcases (hs.depthCollar_mem_otherSet_iff h0 _).1 h with h' | ⟨p, hp, hpi, l, hl⟩
      · exact h' (hq.side_height t ht)
      · exact hq.side_avoid t ht p hp hpi l hl
    γ_lineA := fun t ht => by
      have h1 := hdA 1 ⟨zero_le_one, le_rfl⟩
      rw [hdA t ht, h1, one_mul, add_sub_cancel_left, Prod.smul_mk, smul_eq_mul, smul_zero]
    γ_lineB := fun t ht => by
      have h1 := hdB 1 ⟨zero_le_one, le_rfl⟩
      have h2 := hdB (3 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [sub_sub_cancel] at h2
      rw [show (3 : ℝ) - 1 = 2 by norm_num] at h1
      rw [h2, h1, one_mul, add_sub_cancel_left, Prod.smul_mk, smul_eq_mul, smul_zero]
    Q_cont := hQc
    Q_bottom := fun t ht => by
      rw [hQeq (t, 0) ⟨ht, le_rfl, zero_le_one⟩ (Or.inr le_rfl), hq.bottom t ht]
    Q_right := fun s hs' => hside (1, s) ⟨⟨zero_le_one, le_rfl⟩, hs'⟩ _ (hq.right s hs')
    Q_top := fun t ht => hside (1 - t, 1) ⟨hsub t ht, ⟨zero_le_one, le_rfl⟩⟩ _ (hq.top t ht)
    Q_left := fun s hs' => hside (0, 1 - s) ⟨⟨le_rfl, zero_le_one⟩, hsub s hs'⟩ _ (hq.left s hs')
    Q_off_core := hQA
    Q_avoid := hQZ
    C_cont := hCc
    C_collar := hCK
    C_off := hCo
    C_mem := fun ε hε p hp h0' => ?_ }⟩
  · refine ((hs.strip.continuousOn.comp (f := fun p : ℝ × ℝ × ℝ => (p.2.1, p.1 / δ))
      (by fun_prop) fun p hp => ?_).prodMk (continuous_snd.comp continuous_snd).continuousOn)
    exact ⟨trivial, div_nonneg hp.1.1 hδ.le, ((div_le_one hδ).2 hp.1.2).trans_lt one_lt_two⟩
  · rcases h with (hl | ha) | hh
    · simp only [mem_iUnion, mem_range] at hl
      obtain ⟨j, s, he⟩ := hl
      simp only [arcCurve, inclMap, Prod.mk.injEq] at he
      exact α.isTangleBand.disjoint j i s t ht (Prod.ext (Subtype.ext he.1) he.2)
    · simp only [mem_iUnion, mem_image] at ha
      obtain ⟨j, hj, s, hs', he⟩ := ha
      simp only [arcCurve, inclMap, Prod.mk.injEq] at he
      exact hj (α.isTangleBand.injective j i s hs' t ht (Prod.ext (Subtype.ext he.1) he.2)).1
    · exact hh.2 (α.isTangleBand.arc_height i t ht)
  · show (𝓡∂ 2).IsInteriorPoint (C (ε, Q' p)).1
    by_cases hc : Q' p ∈ depthCollar π δ '' NullLoop.collarDom δ
    · obtain ⟨⟨r, y⟩, ⟨hr, -⟩, he⟩ := hc
      rw [← he, hCK ε hε r hr y]
      refine hs.isInteriorPoint_depthCollar ⟨?_, ?_⟩ y
      · rw [NullLoop.squeeze]
        have : 0 ≤ r / δ * (δ - (δ / 2 + ε * (δ / 16))) :=
          mul_nonneg (div_nonneg hr.1 hδ.le) (by nlinarith [hε.2])
        nlinarith [hε.1]
      · rw [NullLoop.squeeze]
        have h1 := mul_le_mul_of_nonneg_right ((div_le_one hδ).2 hr.2)
          (show 0 ≤ δ - (δ / 2 + ε * (δ / 16)) by nlinarith [hε.2])
        linarith
    · rw [hCo ε hε _ hc]
      refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => hc ?_
      exact (mem_image_depthCollar hδ).2 (hQb p hp hb)

/-- **A straightened arc with a null square has a null knot.** -/
theorem exists_isNullKnot (hs : IsStraightened π α δ x) (hq : IsNullSquare π α i x w Q) :
    ∃ a b P ρ g G, IsNullKnot π α i δ x a b P ρ g G := by
  have hδ := hs.pos
  have hδ4 := hs.lt_quarter
  obtain ⟨l₀, hl₀⟩ := hq.side_last
  obtain ⟨Q', C, hb⟩ := exists_wallBand hs hq
  obtain ⟨v, n, ⟨hv⟩⟩ := NullLoop.exists_wallPolygon hb.isClosed_wallTrace hb.γ_cont hb.γ_inj
    hb.γ_avoid hb.γ_lineA hb.γ_lineB
  obtain ⟨G, hGc, hGrim, hGcl, hGop, hGst⟩ := hb.exists_nullDisc hv
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hv.pos
  set β := NullLoop.turnWidth δ n with hβ'
  obtain ⟨hβ, hβ16, hβn⟩ := hb.turnWidth_mem hv
  rw [← hβ'] at hβ hβ16 hβn
  set m := 1 - δ / 4 with hm
  set a := m - β with ha
  set b := m + (2 * n - 1) * β with hb'
  have hck : ∀ u, NullLoop.wallClock δ n u = 1 / 2 + (u - m) / (2 * β) := fun u => rfl
  have hca : NullLoop.wallClock δ n a = 0 := by rw [hck, ha]; field_simp; ring
  have hcb : NullLoop.wallClock δ n b = n := by rw [hck, hb']; field_simp; ring
  have hmono := hb.wallClock_strictMono hv
  have hab : a < b := hmono.lt_iff_lt.1 (by rw [hca, hcb]; linarith)
  have hbβ : m + β ≤ b := by rw [hb']; nlinarith
  have hPle : ∀ u ≤ a, NullLoop.wallPos δ v n u = x (i, true) := fun u hu => by
    rw [NullLoop.wallPos, NullLoop.polyCurve_of_nonpos (hca ▸ hmono.monotone hu), hv.first,
      hq.side_first]
  have hclI : ∀ u ∈ Icc a b, NullLoop.wallClock δ n u ∈ Icc (0 : ℝ) n := fun u hu =>
    ⟨hca ▸ hmono.monotone hu.1, hcb ▸ hmono.monotone hu.2⟩
  have hI : ∀ u ∈ Icc a b, u ∈ Icc (1 - δ / 2) 1 := fun u hu =>
    ⟨by simp only [ha, hm] at hu ⊢; linarith [hu.1],
      by simp only [hb', hm] at hu ⊢; linarith [hu.2]⟩
  -- derivatives next to the two ends
  have hderiv : ∀ j < n, ∀ u, NullLoop.wallClock δ n u ∈ Ioo (j : ℝ) (j + 1) →
      (deriv (NullLoop.wallPos δ v n) u ≠ 0 ↔ v (j + 1) - v j ≠ 0) := fun j hj u hu => by
    have hc : HasDerivAt (NullLoop.wallClock δ n) (1 / (2 * β)) u :=
      (((hasDerivAt_id u).sub_const m).div_const _).const_add (1 / 2)
    have hd := (NullLoop.hasDerivAt_polyCurve (v := v) hj hu).scomp u hc
    rw [show deriv (NullLoop.wallPos δ v n) u = _ from hd.deriv, smul_smul, ne_eq, smul_eq_zero,
      not_or]
    exact ⟨fun h => h.2, fun h => ⟨(mul_pos (by positivity)
      (Real.deriv_smoothTransition_pos (by linarith [hu.1]) (by linarith [hu.2]))).ne', h⟩⟩
  have hne : ∀ t₁ ∈ Icc (0 : ℝ) 3, ∀ t₂ ∈ Icc (0 : ℝ) 3, t₁ ≠ t₂ → w t₁ - w t₂ ≠ 0 :=
    fun t₁ h₁ t₂ h₂ hne h => hne (hb.γ_inj t₁ h₁ t₂ h₂ 0 (by simpa [sub_eq_zero] using h))
  have hρd : ∀ u, u ≠ m → ∃ d, 0 < d * (u - m) ∧ HasDerivAt (NullLoop.wallDepth δ n) d u :=
    fun u hu => by
      obtain ⟨d, hd, hd'⟩ := NullLoop.exists_deriv_smoothAbs hβ (sub_ne_zero.2 hu)
      refine ⟨d, hd, ?_⟩
      have := (hd'.comp u ((hasDerivAt_id u).sub_const m)).const_add (δ / 4)
      rwa [mul_one] at this
  refine ⟨a, b, NullLoop.wallPos δ v n, NullLoop.wallDepth δ n,
    NullLoop.knot (depthCollar π δ) δ (arcCurve α i) v n hb.period_pos, G, {
    lt_a := by simp only [ha, hm]; linarith
    a_lt_b := hab
    b_lt := by simp only [hb', hm]; linarith
    contDiff_wall := (NullLoop.contDiff_wallPair (R := δ) (v := v) (n := n)).snd
    wall_of_le := hPle
    wall_of_ge := ⟨l₀, fun u hu => by
      rw [NullLoop.wallPos, NullLoop.polyCurve_of_le (hcb ▸ hmono.monotone hu), hv.last, hl₀]⟩
    wall_injective := fun u hu u' hu' l he => by
      have hc := hv.clamp_eq (k := l) he
      rw [min_eq_left (hclI u hu).2, max_eq_right (hclI u hu).1, min_eq_left (hclI u' hu').2,
        max_eq_right (hclI u' hu').1] at hc
      exact hmono.injective hc
    wall_height := fun u => by_contra fun h => hv.avoid (NullLoop.wallClock δ n u)
      ((hs.depthCollar_mem_otherSet_iff ⟨le_rfl, hδ.le⟩ _).2 (Or.inl h))
    wall_avoid := fun u p hp hpi l he => hv.avoid (NullLoop.wallClock δ n u)
      ((hs.depthCollar_mem_otherSet_iff ⟨le_rfl, hδ.le⟩ _).2 (Or.inr ⟨p, hp, hpi, l, he⟩))
    contDiff_depth := (NullLoop.contDiff_wallPair (R := δ) (v := v) (n := n)).fst
    depth_of_le := fun u hu => by
      have h1 : β ≤ -(u - m) := by simp only [ha] at hu; linarith
      rw [NullLoop.wallDepth, ← NullLoop.smoothAbs_neg hβ, NullLoop.smoothAbs_of_le hβ h1, hm]
      ring
    depth_of_ge := fun u hu => by
      have h1 : β ≤ u - m := by linarith
      rw [NullLoop.wallDepth, NullLoop.smoothAbs_of_le hβ h1, hm]
      ring
    depth_mem := fun u hu => ⟨by linarith [(hb.wallDepth_mem hv u).1], (hb.wallDepth_le hv hu).1⟩
    first_bit := ⟨β / 2, by positivity, fun u hu => ⟨?_, ?_⟩⟩
    last_bit := ⟨β / 2, by positivity, fun u hu => ⟨?_, ?_⟩⟩
    contMDiff := hb.contMDiff_knot hv
    periodic := NullLoop.periodic_periodicExt _ hb.period_pos _
    injective := fun u u' he => by
      obtain ⟨l, hl⟩ := (hb.knot_eq_iff hv).1 he
      exact ⟨-l, by rw [hl, NullLoop.period]; push_cast; ring⟩
    immersed := hb.injective_mfderiv_knot hv
    eq_arc := fun u hu => by
      rw [hb.knot_eq hv ⟨hu.1, by linarith [hu.2]⟩, NullLoop.knotTurn_eq_core (by linarith [hu.2])]
    eq_wall := fun u hu => by
      rw [hb.knot_eq hv ⟨by linarith [hu.1], hu.2⟩,
        hb.knotTurn_eq_wallCurve hv (by linarith [hu.1])]
      rfl
    continuousOn := hGc
    rim := fun t => by
      rw [Canon.Smoothing.turnPoint, hGrim t, NullLoop.period, mul_comm t]
    off_knot := fun z hz => (hGop z hz).1
    off := fun z hz => (hGcl z hz).2
    off_segment := fun z hz u hu r hr => ?_
    interior := fun z hz => (hGcl z hz).1
    straight := fun uA uB hA hAB hB => ?_ }⟩
  · refine (hderiv 0 hv.pos u ?_).2 ?_
    · rw [hck]
      simp only [ha] at hu
      have e1 : -(1 / 2) < (u - m) / (2 * β) := by rw [lt_div_iff₀ (by linarith)]; linarith [hu.1]
      have e2 : (u - m) / (2 * β) < 0 := div_neg_of_neg_of_pos (by linarith [hu.2]) (by linarith)
      push_cast
      exact ⟨by linarith, by linarith⟩
    · rw [zero_add, hv.dirA]
      exact smul_ne_zero hv.cA_pos.ne' (hne 1 ⟨by norm_num, by norm_num⟩ 0 ⟨le_rfl, by norm_num⟩
        one_ne_zero)
  · have hum : u < m := by simp only [ha] at hu; linarith [hu.2]
    obtain ⟨d, hd, hd'⟩ := hρd u hum.ne
    rw [hd'.deriv]
    nlinarith
  · have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hv.pos
    refine (hderiv (n - 1) (by omega) u ?_).2 ?_
    · rw [hck]
      simp only [hb'] at hu
      rw [Nat.cast_sub hv.pos, Nat.cast_one]
      have e1 : (n : ℝ) - 3 / 4 < (u - m) / (2 * β) := by
        rw [lt_div_iff₀ (by linarith)]; linarith [hu.1]
      have e2 : (u - m) / (2 * β) < n - 1 / 2 := by
        rw [div_lt_iff₀ (by linarith)]; linarith [hu.2]
      exact ⟨by linarith, by linarith⟩
    · rw [hn1, ← neg_sub, hv.dirB, neg_ne_zero]
      exact smul_ne_zero hv.cB_pos.ne' (hne 2 ⟨by norm_num, by norm_num⟩ 3 ⟨by norm_num, le_rfl⟩
        (by norm_num))
  · have hum : m < u := by linarith [hu.1]
    obtain ⟨d, hd, hd'⟩ := hρd u hum.ne'
    rw [hd'.deriv]
    nlinarith
  · intro he
    have he' : G z = depthCollar π δ (r, NullLoop.wallPos δ v n u) := he
    rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with h1 | h1
    · obtain ⟨t, rfl⟩ : ∃ t : ℝ, Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) = z :=
        ⟨z.arg / (2 * Real.pi), by
          rw [mul_div_cancel₀ _ (by positivity)]
          simpa [h1] using Complex.norm_mul_exp_arg_mul_I z⟩
      rw [hGrim t] at he'
      exact hb.knot_ne_below hv (hI u hu) (hclI u hu) hr _ he'
    · refine (hGop z (mem_ball_zero_iff.2 h1)).2 ?_
      exact ⟨u, hI u hu, r, ⟨hr.1, hr.2.le⟩, he'⟩
  · obtain ⟨η, hη, hηst⟩ := hGst uA uB (hca ▸ hmono hA) (hcb ▸ hmono hB)
    refine ⟨δ / 8, by positivity, η, hη.1, fun u hu r hr => ?_⟩
    set t := (u - δ / 2) / (1 - δ / 2) with ht
    have htu : δ / 2 + t * NullLoop.period δ = u := by
      rw [ht, NullLoop.period, div_mul_cancel₀ _ (by linarith)]; ring
    have hu1 := hI u ⟨hA.le.trans hu.1, hu.2.trans hB.le⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hu1.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hu1.2])⟩
    have := hηst (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ t htI (by rwa [htu])
    rw [htu] at this
    rw [show r • Canon.Smoothing.turnPoint t = NullLoop.discPoint (1 - r, t) by
      rw [NullLoop.discPoint, Canon.Smoothing.turnPoint, sub_sub_cancel, Complex.real_smul], this,
      mul_comm (1 - r) (δ / 8)]
    rfl

end Skein.MarkedBridge
