/-
The number of points over the basepoint of holomorphic maps near a disc.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.CLS.WindingStable
import Canon.Lemmas.FloerAnalysis.SheetCurves.DiscMultiplicity
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip
import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# The points over the basepoint of maps near a disc

Let a holomorphic map to the symmetric product, on a part of the strip, be near a disc whose edges
lie on tori of curves. It has as many points over a point off the curves as the class of the disc
says.

## Main results

* `FloerAnalysis.HasWindingAt.exists_finsum_eq`: the winding in the coordinate of the strip.
* `FloerAnalysis.exists_forall_finsum_eq`: the number of points of maps near a disc.
-/

open Complex Filter HeegaardFloer Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {z : S}
  {n : ℤ} {u v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {r : ℝ}

/-- Discs that are near a disc have its winding about the divisor of a point. -/
theorem HasWindingAt.exists_mem_nhdsSet_diagonal [CompactSpace S] (hn : HasWindingAt z u n)
    (hu : ∀ w : ℂ, ‖w‖ = 1 → z ∉ points (diskExtension u w)) :
    ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)),
      ∀ v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g),
        (∀ w, (v w, u w) ∈ O) → HasWindingAt z v n := by
  have : CompactSpace (SymmetricProductSpace S g) :=
    mk_surjective.compactSpace isOpenQuotientMap_mk.continuous
  let := uniformSpaceOfCompactR1 (γ := SymmetricProductSpace S g)
  have h : {v | HasWindingAt z v n} ∈ 𝓝 u := hn.eventually_nhds hu
  obtain ⟨O, hO, h1⟩ := ContinuousMap.hasBasis_compactConvergenceUniformity_of_compact.mem_iff.1
    (mem_nhds_uniformity_iff_left.1 h)
  exact ⟨O, nhdsSet_diagonal_eq_uniformity (α := SymmetricProductSpace S g) ▸ hO,
    fun v hv => h1 (a := (v, u)) hv rfl⟩

/-- The winding of a smaller concentric disc. -/
theorem HasWindingAt.of_mul (hn : HasWindingAt z u n) (hr : r ∈ Ioc 0 1)
    (hu : ∀ w : ℂ, ‖w‖ ≤ 1 → r ≤ ‖w‖ → z ∉ points (diskExtension u w))
    (hv : ∀ w ∈ closedBall (0 : ℂ) 1, diskExtension v w = diskExtension u (r * w)) :
    HasWindingAt z v n := by
  have h1 {q : ℝ × ℂ} (hq : q.1 ∈ Icc (0 : ℝ) 1) :
      ‖(1 - q.1 * (1 - r) : ℂ) * q.2‖ = (1 - q.1 * (1 - r)) * ‖q.2‖ := by
    rw [norm_mul, show (1 - q.1 * (1 - r) : ℂ) = (1 - q.1 * (1 - r) : ℝ) by push_cast; rfl,
      norm_real, Real.norm_of_nonneg (by nlinarith [hq.1, hq.2, hr.1, hr.2])]
  refine (HasDiscWinding.of_homotopy isQuotientMap_mk mk_fibres
    (F := fun q => diskExtension u ((1 - q.1 * (1 - r)) * q.2))
      ((MultiplicityUnique.continuousOn_diskExtension u).comp (by fun_prop)
        fun q hq => mem_closedBall_zero_iff.2 ?_) (fun s hs w hw p hp k hk => ?_)
          (hn.congr fun w _ => by simp)).congr fun w hw => by simp [hv w hw]
  · rw [h1 hq.1]
    have := mem_closedBall_zero_iff.1 hq.2
    nlinarith [norm_nonneg q.2, mul_nonneg hq.1.1 (sub_nonneg.2 hr.2)]
  · have h2 := h1 (q := (s, w)) hs
    rw [mem_sphere_zero_iff_norm.1 hw, mul_one] at h2
    refine hu _ (h2.trans_le ?_) ((?_ : r ≤ _).trans h2.ge) (hp ▸ mem_points_mk.2 ⟨k, hk⟩)
    · nlinarith [mul_nonneg hs.1 (sub_nonneg.2 hr.2)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hr.2)]

variable [Nonempty S]

open Classical in
/-- **The winding in the coordinate of the strip** counts the points of a holomorphic map on a part
`Ω` of the strip. -/
theorem HasWindingAt.exists_finsum_eq (hn : HasWindingAt z v n) (hr : r ∈ Ioo 0 1) {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hΩ' : ∀ ζ ∈ Ω, ζ.re ∈ Ioo 0 1) (hrΩ : MapsTo stripInv (closedBall 0 r) Ω)
    {U : ℂ → SymmetricProductSpace S g}
    (hU : ∀ ζ ∈ Ω, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ)
    (hv : ∀ w ∈ closedBall (0 : ℂ) 1, diskExtension v w = U (stripInv (r * w)))
    (hz : ∀ ζ ∈ Ω, r ≤ ‖stripMap ζ‖ → z ∉ points (U ζ)) :
    ∃ m : ℂ → ℕ,
      (∀ ζ ∈ Ω, MeetsPlaneAt (fun ζ p => ((points (U ζ)).count p : ℕ∞)) (ζ, z) (m ζ)) ∧
        ∑ᶠ ζ ∈ Ω, m ζ = n := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.1.ne'
  have hmul {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : ‖r * w‖ < r := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr.1.le]
    exact mul_lt_of_lt_one_right hr.1 (mem_ball_zero_iff.1 hw)
  obtain ⟨m, hm, hsum⟩ := hn.exists_meetsPlaneAt fun w hw => by
    have h1 : r * w ∈ closedBall (0 : ℂ) r := mem_closedBall_zero_iff.2 (hmul hw).le
    have h2 : AnalyticAt ℂ (fun w => stripInv (r * w)) w :=
      (differentiableOn_stripInv.analyticAt (isOpen_ball.mem_nhds
        (closedBall_subset_ball hr.2 h1))).comp (analyticAt_const.mul analyticAt_id)
    refine ((hU _ (hrΩ h1)).comp w h2.contDiffAt.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hw] with w h using hv w (ball_subset_closedBall h)
  let T : Set ℂ := {ζ | ζ ∈ Ω ∧ ‖stripMap ζ‖ < r}
  have hmaps : MapsTo (fun ζ => stripMap ζ / r) T (ball 0 1) := fun ζ hζ => by
    rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hr.1.le, div_lt_one hr.1]
    exact hζ.2
  have hleft {ζ : ℂ} (hζ : ζ ∈ T) : stripInv (r * (stripMap ζ / r)) = ζ := by
    rw [mul_div_cancel₀ _ hr0, stripInv_stripMap (Ioo_subset_Icc_self (hΩ' ζ hζ.1))]
  have hright {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : stripMap (stripInv (r * w)) = r * w :=
    stripMap_stripInv ((hmul hw).trans hr.2)
  refine ⟨fun ζ => if ζ ∈ T then m (stripMap ζ / r) else 0, fun ζ hζ => ?_, ?_⟩
  · dsimp only
    split_ifs with hT
    · obtain ⟨h4, h5⟩ := analyticAt_stripMap (hΩ' ζ hζ)
      refine (hm _ (hmaps hT)).comp (h := fun ζ => stripMap ζ / r) h4.div_const ?_ ?_
      · rw [deriv_div_const]
        exact div_ne_zero h5 hr0
      · filter_upwards [hΩ.mem_nhds hζ,
          h4.continuousAt.norm.eventually_lt continuousAt_const hT.2] with σ h6 h7
        rw [hv _ (ball_subset_closedBall (hmaps ⟨h6, h7⟩)), hleft ⟨h6, h7⟩]
    · exact meetsPlaneAt_count_zero (hU ζ hζ) (hz ζ hζ (not_lt.1 fun h => hT ⟨hζ, h⟩))
  · rw [← hsum]
    refine congrArg _ ((finsum_mem_inter_support_eq' _ _ T fun ζ hζ => ?_).trans
      (finsum_mem_eq_of_bijOn _ (InvOn.bijOn (f' := fun w => stripInv (r * w))
        ⟨fun ζ hζ => hleft hζ, fun w hw => ?_⟩ hmaps fun w hw => ⟨?_, ?_⟩) fun ζ hζ => if_pos hζ))
    · have hT : ζ ∈ T := by_contra fun h => hζ (if_neg h)
      exact iff_of_true hT.1 hT
    · simp only [hright hw, mul_div_cancel_left₀ _ hr0]
    · exact hrΩ (mem_closedBall_zero_iff.2 (hmul hw).le)
    · exact (congrArg norm (hright hw)).trans_lt (hmul hw)

open Classical in
/-- **The number of points over the basepoint** is the same for holomorphic maps near a disc. -/
theorem exists_forall_finsum_eq [CompactSpace S] {a b : Fin g → Set S} (ha : ∀ j, z ∉ a j)
    (hb : ∀ j, z ∉ b j) {x y : SymmetricProductSpace S g}
    (hu : IsWhitneyDisk (torus a) (torus b) x y u)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a b z (Quot.mk _ ⟨u, hu⟩) n) :
    ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)), ∃ s₁ > 0, ∀ s₀ ∈ Ioo 0 s₁, ∀ ε ∈ Ioo 0 s₀,
      ∀ U : ℂ → SymmetricProductSpace S g,
      (∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ) →
      (∀ ζ : ℂ, ζ.re ∈ Icc s₀ (1 - s₀) → (U ζ, stripForm u (ζ.re, ζ.im)) ∈ O) →
      (∀ ζ : ℂ, ζ.re ∈ Ioo ε s₀ ∪ Ioo (1 - s₀) (1 - ε) → z ∉ points (U ζ)) →
      ∃ m : ℂ → ℕ, (∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) →
          MeetsPlaneAt (fun ζ p => ((points (U ζ)).count p : ℕ∞)) (ζ, z) (m ζ)) ∧
        ∑ᶠ ζ ∈ {ζ : ℂ | ζ.re ∈ Ioo ε (1 - ε)}, m ζ = n := by
  have hW : IsOpen {x : SymmetricProductSpace S g | z ∉ points x} := by
    convert isOpen_setOf_forall_mem (d := g) (isOpen_compl_singleton (x := z)) using 3 with x
    exact ⟨fun h p hp hpz => h (hpz ▸ hp), fun h hz => h z hz rfl⟩
  have huc := MultiplicityUnique.continuousOn_diskExtension u
  obtain ⟨r, hr, hK⟩ := exists_pos_lt_subset_ball one_pos
    (huc.preimage_isClosed_of_isClosed isClosed_closedBall hW.isClosed_compl) (x := 0)
    fun w ⟨hw, hz⟩ => by
      refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).lt_of_ne fun h => hz ?_)
      rw [diskExtension, dif_pos hw]
      exact (le_total 0 w.re).elim
        (fun h1 => Stab.notMem_points_of_mem_torus ha (hu.2.2.1 ⟨w, hw⟩ h h1))
        fun h1 => Stab.notMem_points_of_mem_torus hb (hu.2.2.2 ⟨w, hw⟩ h h1)
  have hK' (w : ℂ) (hw : ‖w‖ ≤ 1) (h : r ≤ ‖w‖) : z ∉ points (diskExtension u w) := fun hz =>
    h.not_gt (mem_ball_zero_iff.1 (hK ⟨mem_closedBall_zero_iff.2 hw, not_not.2 hz⟩))
  -- a smaller concentric disc
  have hmul {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) : ‖r * w‖ ≤ r := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr.1.le]
    exact mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 hw)
  let v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g) :=
    u.comp ⟨fun w => ⟨r * w, mem_closedBall_zero_iff.2 ((hmul w.2).trans hr.2.le)⟩, by fun_prop⟩
  have hv (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1) :
      diskExtension v w = diskExtension u (r * w) := by
    rw [diskExtension, dif_pos hw, diskExtension,
      dif_pos (mem_closedBall_zero_iff.2 ((hmul hw).trans hr.2.le))]
    rfl
  obtain ⟨O₁, hO₁, h1⟩ := (((CLS.hasClassMultiplicity_iff_hasWindingAt ha hb hu).1 hn).of_mul
    (Ioo_subset_Ioc_self hr) hK' hv).exists_mem_nhdsSet_diagonal fun w hw => by
      have hw' : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw.le
      rw [hv w hw']
      refine hK' _ ((hmul hw').trans hr.2.le) ?_
      rw [norm_mul, hw, mul_one, norm_real]
      exact le_abs_self r
  -- maps near the disc have no points over `z` off the smaller disc
  let C := diskExtension u '' (closedBall 0 1 ∩ (ball 0 r)ᶜ)
  have hC : IsClosed C := (((isCompact_closedBall 0 1).inter_right
    isOpen_ball.isClosed_compl).image_of_continuousOn (huc.mono inter_subset_left)).isClosed
  have hO₂ : Prod.fst ⁻¹' {x | z ∉ points x} ∪ Prod.snd ⁻¹' Cᶜ ∈
      𝓝ˢ (diagonal (SymmetricProductSpace S g)) := by
    refine ((hW.preimage continuous_fst).union (hC.isOpen_compl.preimage
      continuous_snd)).mem_nhdsSet.2 fun q (hq : q.1 = q.2) => or_iff_not_imp_right.2 fun h => ?_
    obtain ⟨w, hw, hwq⟩ := not_not.1 h
    rw [mem_preimage, hq, ← hwq]
    exact hK' w (mem_closedBall_zero_iff.1 hw.1) (not_lt.1 fun h => hw.2 (mem_ball_zero_iff.2 h))
  have hinv : ContinuousOn stripInv (closedBall 0 r) :=
    differentiableOn_stripInv.continuousOn.mono (closedBall_subset_ball hr.2)
  obtain ⟨s₁, hs₁, h3⟩ := (isCompact_closedBall (0 : ℂ) r).exists_forall_le' (a := (0 : ℝ))
    (f := fun w => min (stripInv w).re (1 - (stripInv w).re))
    ((continuous_re.comp_continuousOn hinv).inf (continuousOn_const.sub
      (continuous_re.comp_continuousOn hinv))) fun w hw => by
        have h := (mem_closedBall_zero_iff.1 hw).trans_lt hr.2
        exact lt_min (re_stripInv_pos h) (sub_pos.2 (re_stripInv_lt_one h))
  refine ⟨_, inter_mem hO₁ hO₂, s₁, hs₁, fun s₀ hs₀ ε hε U hU hUO hUz => ?_⟩
  have hs {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) r) : (stripInv w).re ∈ Icc s₀ (1 - s₀) := by
    have h := le_min_iff.1 (h3 w hw)
    exact ⟨hs₀.2.le.trans h.1, by linarith [hs₀.2]⟩
  have hsε {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) r) : (stripInv w).re ∈ Ioo ε (1 - ε) :=
    ⟨hε.2.trans_le (hs hw).1, (hs hw).2.trans_lt (by linarith [hε.2])⟩
  have hε1 {ζ : ℂ} (hζ : ζ.re ∈ Ioo ε (1 - ε)) : ζ.re ∈ Ioo 0 1 :=
    ⟨hε.1.trans hζ.1, hζ.2.trans (by linarith [hε.1])⟩
  let V : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g) :=
    ⟨fun w => U (stripInv (r * w)), continuous_iff_continuousAt.2 fun w => by
      have h := mem_closedBall_zero_iff.2 (hmul w.2)
      exact ((hU _ (hsε h)).continuousAt.comp (differentiableOn_stripInv.differentiableAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball hr.2 h))).continuousAt).comp
          (f := fun w : closedBall (0 : ℂ) 1 => (r * w : ℂ)) (by fun_prop)⟩
  have hwV : HasWindingAt z V n := h1 V fun w => by
    have h := (hUO _ (hs (mem_closedBall_zero_iff.2 (hmul w.2)))).1
    rwa [stripForm, re_add_im, stripMap_stripInv ((hmul w.2).trans_lt hr.2), ← hv w w.2,
      diskExtension, dif_pos w.2] at h
  refine hwV.exists_finsum_eq hr (isOpen_Ioo.preimage continuous_re) (fun ζ hζ => hε1 hζ)
    (fun w hw => hsε hw) hU (fun w hw => dif_pos hw) fun ζ hζ hT => ?_
  by_cases h4 : ζ.re ∈ Icc s₀ (1 - s₀)
  · refine (hUO ζ h4).2.resolve_right fun h5 => h5 ⟨stripMap ζ, ⟨?_, ?_⟩, ?_⟩
    · exact mem_closedBall_zero_iff.2 (norm_stripMap_lt (hε1 hζ).1 (hε1 hζ).2).le
    · exact fun h => hT.not_gt (mem_ball_zero_iff.1 h)
    · rw [stripForm, re_add_im]
  · rw [mem_Icc, not_and_or, not_le, not_le] at h4
    exact hUz ζ (h4.imp (fun h => ⟨hζ.1, h⟩) fun h => ⟨h, hζ.2⟩)

end FloerAnalysis
