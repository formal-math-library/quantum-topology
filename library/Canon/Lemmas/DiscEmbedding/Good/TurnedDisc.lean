/-
A dual disc carried by a tube onto the first sheet of a double point.
-/
import Canon.Lemmas.DiscEmbedding.Good.DiscSwap
import Canon.Lemmas.DiscEmbedding.Good.TubeTurn
import Canon.Lemmas.DiscEmbedding.Grope.Slide.Crossing
import Canon.Lemmas.DiscEmbedding.LocalInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A turned dual disc

At a pair of plumbed discs `D` let a framed torus be, near its point `0`, the parallel at height
`h` of the first sheet, and let a thickened disc `δ` leave a circle about that point as the torus
does.  For every small `r` there is a thickened disc which is `D` outside a smaller circle of the
small disc of radius `r`, climbs the tube to the torus, follows it out and becomes `δ`.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_turnedDisc`: the disc.
-/

open Set Filter Function Metric Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace DiscEmbedding

/-- Conjugation commutes with the change of coordinates at a double point. -/
theorem conj_sheetFlip (b : Bool) (z : ℂ) : conj (sheetFlip b z) = sheetFlip b (conj z) := by
  cases b <;> simp [sheetFlip]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [T2Space M]
  {ι : Type*}

namespace PlumbedDiscs

/-- **The turned disc.**  The new disc is `D` outside the radius `exp 1 / 4` of the small disc of
radius `r`; inside it runs up the tube over that disc, along the torus and into `δ`, whose double
points it keeps, at the preimages `fun x => l • conj x`. -/
theorem exists_turnedDisc (D : PlumbedDiscs J M ι) {pq : (ι × ℂ) × (ι × ℂ)} (hpq : pq ∈ D.pairs)
    {h : ℝ} (hh : 0 < h) (hhr : h < D.radius) {T : ℂ × ℂ → M} (hT : IsTube J gaussLattice T)
    {ε : ℝ} (hpar : ∀ p : ℂ × ℂ, ‖p.1‖ < ε → ‖p.2‖ < ε →
      T p = D.toFun pq.1.1 (pq.1.2 + p.1, h + p.2))
    (δ : PlumbedDiscs J M Unit) {c r' : ℝ} (hc : 0 < c ∧ c < 1 / 4) (hr' : r' < 1)
    (hgerm : ∀ x v : ℂ, r' < ‖x‖ → ‖x‖ < 2 → ‖v‖ < δ.radius →
      δ.toFun () (x, v) = T (c / x, v))
    (hTδ : ∀ z : ℂ, ‖z‖ < c → T (z, 0) ∉ δ.support)
    {r : ℝ} (hr : 0 < r) (hrc : r < c) (hrε : r < ε) (hrD : 2 * r < D.radius)
    (hmiss : ∀ a : ℂ, ∀ t ∈ Icc 0 h, ‖a‖ ≤ r →
      D.toFun pq.1.1 (pq.1.2 + a, (t : ℂ)) ∉ δ.support ∧
        ∀ z : ℂ, ‖z‖ < c → T (z, 0) = D.toFun pq.1.1 (pq.1.2 + a, (t : ℂ)) → t = h ∧ z = a) :
    ∃ (δ' : PlumbedDiscs J M Unit) (l : ℝ), 0 < l ∧ l < 1 ∧
      (∀ y v : ℂ, Real.exp 1 / 4 ≤ ‖y‖ →
        δ'.toFun () (y, v) = D.toFun pq.1.1 (pq.1.2 + r • y, r • v)) ∧
      (∀ x : ℂ, ‖x‖ ≤ 1 → δ'.toFun () (l • conj x, 0) = δ.toFun () (x, 0)) ∧
      (∀ z, z ∈ δ'.pairs ↔
        ∃ w ∈ δ.pairs, z = (((), l • conj w.1.2), ((), l • conj w.2.2))) ∧
      (∀ w ∈ δ.pairs, δ'.sign (((), l • conj w.1.2), ((), l • conj w.2.2)) = δ.sign w) ∧
      ∀ y : ℂ, ‖y‖ < Real.exp 1 / 4 → δ'.toFun () (y, 0) ∈ δ.support ∨
        (∃ z : ℂ, z ≠ 0 ∧ ‖z‖ < c ∧ δ'.toFun () (y, 0) = T (z, 0)) ∨
        ∃ a : ℂ, ∃ t ∈ Ioc 0 h, a ≠ 0 ∧ ‖a‖ ≤ r ∧
          δ'.toFun () (y, 0) = D.toFun pq.1.1 (pq.1.2 + a, (t : ℂ)) := by
  classical
  set e := Real.exp 1
  have he2 : 2 < e := (by norm_num : (2 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  have he3 : e < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  set m : ℝ := 1 / 4 with hmdef
  have hm : 0 < m := by norm_num [hmdef]
  set lam : ℝ := c / (r * m ^ 2) with hlamdef
  have hlam : 0 < lam := div_pos hc.1 (by positivity)
  have hlam1 : 16 < lam := by
    rw [hlamdef, lt_div_iff₀ (by positivity), hmdef]
    nlinarith
  set q := D.toFun pq.1.1
  set p₀ := pq.1.2
  -- the disc continued over the puncture
  set E : ℂ × ℂ → M := fun w => if ‖w.1‖ ≤ 1 then δ.toFun () w else T (c / w.1, w.2)
  have hEin : ∀ {x v : ℂ}, ‖x‖ ≤ 1 → E (x, v) = δ.toFun () (x, v) := fun h => if_pos h
  have hEout : ∀ {x v : ℂ}, r' < ‖x‖ → ‖v‖ < δ.radius → E (x, v) = T (c / x, v) := by
    intro x v h1 h2
    by_cases h3 : ‖x‖ ≤ 1
    · exact (hEin h3).trans (hgerm x v h1 (by linarith) h2)
    · exact if_neg h3
  set L : ℂ × ℂ → ℂ × ℂ := fun w => (lam • conj w.1, lam • conj w.2)
  set outer : ℂ × ℂ → M := fun w =>
    q (p₀ + (turnMap r h m lam w).1, (turnMap r h m lam w).2)
  set G : ℂ × ℂ → M := fun w => if ‖w.1‖ < m / e then E (L w) else outer w
  have hn : ∀ a : ℝ, 0 ≤ a → ∀ x : ℂ, ‖a • conj x‖ = a * ‖x‖ := fun a ha x => by
    rw [norm_smul, Complex.norm_conj, Real.norm_of_nonneg ha]
  have hinv : ∀ x : ℂ, x ≠ 0 → (c : ℂ) / (lam • conj x) = (r * m ^ 2 / ‖x‖ ^ 2) • x := by
    intro x hx
    have hx' : conj x ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).2 hx
    rw [real_smul, real_smul, div_eq_iff (mul_ne_zero (ofReal_ne_zero.2 hlam.ne') hx')]
    have hnx : x * conj x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj']; push_cast; rfl
    rw [show ((r * m ^ 2 / ‖x‖ ^ 2 : ℝ) : ℂ) * x * ((lam : ℂ) * conj x) =
      ((r * m ^ 2 / ‖x‖ ^ 2 * lam : ℝ) : ℂ) * (x * conj x) by push_cast; ring, hnx, ← ofReal_mul,
      ofReal_inj, hlamdef]
    field_simp
  -- the two formulas agree beyond the puncture
  have hagree : ∀ᶠ v in 𝓝 (0 : ℂ), ∀ y : ℂ, r * m ^ 2 / ε < ‖y‖ → r' / lam < ‖y‖ →
      0 < ‖y‖ → ‖y‖ ≤ m / e → E (L (y, v)) = outer (y, v) := by
    have h1 : ∀ᶠ v in 𝓝 (0 : ℂ), ‖lam • conj v‖ < δ.radius ∧ ‖lam • conj v‖ < ε :=
      (((Continuous.norm (by fun_prop : Continuous fun v : ℂ => lam • conj v)).tendsto' 0 0
        (by simp)).eventually_lt_const δ.radius_pos).and
      (((Continuous.norm (by fun_prop : Continuous fun v : ℂ => lam • conj v)).tendsto' 0 0
        (by simp)).eventually_lt_const (hr.trans hrε))
    filter_upwards [h1] with v hv y hyε hy' hy0 hy
    have hyne : y ≠ 0 := norm_pos_iff.1 hy0
    rw [div_lt_iff₀ hlam, mul_comm] at hy'
    show E (lam • conj y, lam • conj v) = _
    rw [hEout (by rwa [hn _ hlam.le]) hv.1, hinv y hyne, hpar _ ?_ hv.2]
    · simp only [outer, turnMap_of_ge hm hyne hy]
    · dsimp only
      have hε : 0 < ε := hr.trans hrε
      rw [norm_smul, Real.norm_of_nonneg (by positivity), pow_two ‖y‖, ← div_div,
        div_mul_cancel₀ _ hy0.ne', div_lt_iff₀ hy0]
      rw [div_lt_iff₀ hε] at hyε
      linarith
  -- near every point of the core one formula holds
  have hloc : ∀ y : ℂ, ‖y‖ ≤ 2 → ∀ᶠ w in 𝓝 (y, (0 : ℂ)),
      (‖y‖ < m / e → G w = E (L w)) ∧ (m / e ≤ ‖y‖ → G w = outer w) := by
    intro y _
    rcases lt_or_ge ‖y‖ (m / e) with hy | hy
    · filter_upwards [((by fun_prop : Continuous fun w : ℂ × ℂ => ‖w.1‖).tendsto
        (y, (0 : ℂ))).eventually_lt_const hy] with w hw
      exact ⟨fun _ => if_pos hw, fun h' => absurd h' hy.not_ge⟩
    · have hme : r * m ^ 2 / ε < m / e ∧ r' / lam < m / e := by
        constructor
        · rw [div_lt_div_iff₀ (hr.trans hrε) (by positivity), hmdef]
          nlinarith
        · rw [div_lt_div_iff₀ hlam (by positivity), hmdef]
          nlinarith
      filter_upwards [((by fun_prop : Continuous fun w : ℂ × ℂ => ‖w.1‖).tendsto
        (y, (0 : ℂ))).eventually_const_lt
          (max_lt (max_lt (hme.1.trans_le hy) (hme.2.trans_le hy))
            ((div_pos hm (Real.exp_pos 1)).trans_le hy)),
        (continuous_snd.tendsto (y, (0 : ℂ))).eventually hagree] with w hw hw'
      refine ⟨fun h' => absurd h' hy.not_gt, fun _ => ?_⟩
      simp only [max_lt_iff] at hw
      by_cases hwy : ‖w.1‖ < m / e
      · exact (if_pos hwy).trans (hw' w.1 hw.1.1 hw.1.2 hw.2 hwy.le)
      · exact if_neg hwy
  -- it is a local diffeomorphism along the core
  have hLd : ∀ w, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ L w := fun w => by
    have hs : ∀ a : ℝ, ContDiff ℝ ∞ fun w : ℂ × ℂ => (a • conj w.1, a • conj w.2) := fun a =>
      ((conjCLE.contDiff.comp contDiff_fst).const_smul a).prodMk
        ((conjCLE.contDiff.comp contDiff_snd).const_smul a)
    refine isLocalDiffeomorphAt_of_leftInverse (Eventually.of_forall fun _ => (hs lam).contDiffAt)
      (((hs lam⁻¹).differentiable (by simp)) _) (Eventually.of_forall fun x => ?_)
    simp [L, hlam.ne']
  have hqd : ∀ a b : ℂ, ‖a‖ < D.radius → ‖b‖ < D.radius →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ q (p₀ + a, b) := fun a b ha hb =>
    D.isLocalDiffeomorphAt_toFun _ ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt
      (by linarith [(D.norm_pairs pq hpq).1])), mem_ball_zero_iff.2 hb⟩
  have hr2 : ∀ y : ℂ, m / e ≤ ‖y‖ → ∀ s, e / 4 ≤ s → ‖y‖ ≤ s →
      ‖(turnMap r h m lam (y, 0)).1‖ ≤ r * s := fun y hy s hs hys => by
    refine (norm_turnMap_zero_le hr hm (norm_pos_iff.1 ((div_pos hm (Real.exp_pos 1)).trans_le hy))
      hy).trans (mul_le_mul_of_nonneg_left (max_le ?_ hys) hr.le)
    rw [hmdef]
    linarith
  have hheight : ∀ y : ℂ, (turnMap r h m lam (y, 0)).2 =
      ((turnHeight h (Real.log (‖y‖ / m)) : ℝ) : ℂ) := fun y => by rw [turnMap_zero]
  have hbox : ∀ y : ℂ, m / e ≤ ‖y‖ → ‖y‖ ≤ 2 →
      ‖(turnMap r h m lam (y, 0)).1‖ < D.radius ∧ ‖(turnMap r h m lam (y, 0)).2‖ < D.radius :=
    fun y hy hy2 => by
      refine ⟨(hr2 y hy 2 (by linarith) hy2).trans_lt (by linarith), ?_⟩
      rw [hheight, norm_real, Real.norm_of_nonneg (turnHeight_mem hh.le _).1]
      exact (turnHeight_mem hh.le _).2.trans_lt hhr
  have hdiffeo : ∀ y : ℂ, ‖y‖ ≤ 2 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ G (y, 0) := by
    intro y hy2
    rcases lt_or_ge ‖y‖ (m / e) with hy | hy
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ?_ (Filter.EventuallyEq.symm
        ((hloc y hy2).mono fun w hw => hw.1 hy))
      refine IsLocalDiffeomorphAt.comp J M (hLd _) (g := E) ?_
      simp only [L, map_zero, smul_zero]
      rcases le_or_gt ‖lam • conj y‖ r' with hx | hx
      · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (f := δ.toFun ())
          (δ.isLocalDiffeomorphAt_toFun ()
            ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self δ.radius_pos⟩) ?_
        filter_upwards [((by fun_prop : Continuous fun w : ℂ × ℂ => ‖w.1‖).tendsto
          (lam • conj y, (0 : ℂ))).eventually_lt_const (hx.trans_lt hr')] with w hw
        exact (hEin hw.le).symm
      · have hx0 : lam • conj y ≠ 0 := by
          intro h0
          have h1 := hEout (x := lam • conj y) (v := 0) hx (by simpa using δ.radius_pos)
          rw [hEin (by simp [h0])] at h1
          refine hTδ 0 (by simpa using hc.1) ?_
          rw [h0, div_zero] at h1
          exact h1 ▸ mem_iUnion.2 ⟨(), 0, by simp, by simp⟩
        refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (f := fun w => T (c / w.1, w.2)) ?_ ?_
        swap
        · filter_upwards [((by fun_prop : Continuous fun w : ℂ × ℂ => ‖w.1‖).tendsto
            (lam • conj y, (0 : ℂ))).eventually_const_lt hx,
            ((by fun_prop : Continuous fun w : ℂ × ℂ => ‖w.2‖).tendsto' (lam • conj y, (0 : ℂ)) 0
              (by simp)).eventually_lt_const δ.radius_pos] with w h1 h2
          exact (hEout h1 h2).symm
        · refine IsLocalDiffeomorphAt.comp J M (g := T) ?_ (hT.isLocalDiffeomorphAt _)
          have hne : ∀ᶠ w in 𝓝 ((lam • conj y, (0 : ℂ))), w.1 ≠ (0 : ℂ) :=
            continuousAt_fst.eventually_ne hx0
          have hdiv : ∀ w : ℂ × ℂ, w.1 ≠ 0 →
              ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => ((c : ℂ) / w.1, w.2)) w := fun w hw =>
            (contDiffAt_const.mul (contDiffAt_fst.inv hw)).prodMk contDiffAt_snd
          refine isLocalDiffeomorphAt_of_leftInverse (g := fun w => ((c : ℂ) / w.1, w.2))
            (hne.mono hdiv) ?_ (hne.mono fun w hw => ?_)
          · exact (hdiv _ (div_ne_zero (ofReal_ne_zero.2 hc.1.ne') hx0)).differentiableAt (by simp)
          · refine Prod.ext ?_ rfl
            simp [hc.1.ne']
    · have hy0 : y ≠ 0 := norm_pos_iff.1 ((div_pos hm (Real.exp_pos 1)).trans_le hy)
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ?_ (Filter.EventuallyEq.symm
        ((hloc y hy2).mono fun w hw => hw.2 hy))
      have hsh : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
          (fun w : ℂ × ℂ => (p₀ + w.1, w.2)) (turnMap r h m lam (y, 0)) :=
        isLocalDiffeomorphAt_of_leftInverse (g := fun w => (w.1 - p₀, w.2))
          (Eventually.of_forall fun _ => by fun_prop) (by fun_prop)
          (Eventually.of_forall fun w => by simp)
      have htm : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (turnMap r h m lam) (y, 0) := by
        refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          BoundarylessManifold.isInteriorPoint ?_ ?_
        · have hne : ∀ᶠ w in 𝓝 (y, (0 : ℂ)), w.1 ≠ (0 : ℂ) := continuousAt_fst.eventually_ne hy0
          exact hne.mono fun w hw => (contDiffAt_turnMap hm hw).contMDiffAt
        · rw [mfderiv_eq_fderiv]
          have hi := injective_fderiv_turnMap (m := m) hr hh.ne' hm hlam hy0
          exact ⟨hi, (LinearMap.injective_iff_surjective
            (f := (fderiv ℝ (turnMap r h m lam) (y, 0) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))).1 hi⟩
      exact IsLocalDiffeomorphAt.comp J M (htm.comp _ _ hsh) (g := q)
        (hqd _ _ (hbox y hy hy2).1 (hbox y hy hy2).2)
  have hint : ∀ y : ℂ, ‖y‖ ≤ 2 → G (y, 0) ∈ J.interior M := by
    intro y hy2
    rcases lt_or_ge ‖y‖ (m / e) with hy | hy
    · rw [show G (y, 0) = E (lam • conj y, lam • conj 0) from if_pos hy, map_zero, smul_zero]
      by_cases hx : ‖lam • conj y‖ ≤ 1
      · rw [hEin hx]
        exact δ.mem_interior () _ ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self δ.radius_pos⟩
      · rw [show E (lam • conj y, 0) = T (c / (lam • conj y), 0) from if_neg hx]
        exact hT.mem_interior _
    · rw [(hloc y hy2).self_of_nhds.2 hy]
      exact D.mem_interior _ _ ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt
        (by linarith [(hbox y hy hy2).1, (D.norm_pairs pq hpq).1])),
        mem_ball_zero_iff.2 (hbox y hy hy2).2⟩
  obtain ⟨ρ, hρ, hρG⟩ : ∃ ρ > 0, ∀ w ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) ρ,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ G w ∧ G w ∈ J.interior M := by
    have hopen : IsOpen {w | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ G w} :=
      isOpen_iff_mem_nhds.2 fun w ⟨Φ, hw, hΦ⟩ =>
        mem_of_superset (Φ.open_source.mem_nhds hw) fun w' hw' => ⟨Φ, hw', hΦ⟩
    obtain ⟨ρ, hρ, hsub⟩ := (((isCompact_closedBall (0 : ℂ) 2).prod
      (isCompact_singleton (x := (0 : ℂ))))).exists_thickening_subset_open
        ((show IsOpen {w | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ G w ∧ G w ∈ J.interior M} from
          isOpen_iff_mem_nhds.2 fun w ⟨h1, h2⟩ => inter_mem (hopen.mem_nhds h1)
            (h1.contMDiffAt.continuousAt.preimage_mem_nhds
              ((J.isOpen_interior (n := ∞) (by simp)).mem_nhds h2))))
        (by
          rintro ⟨y, v⟩ ⟨hy, rfl : v = 0⟩
          rw [mem_closedBall_zero_iff] at hy
          exact ⟨hdiffeo y hy, hint y hy⟩)
    refine ⟨ρ, hρ, fun w hw => hsub (mem_thickening_iff.2 ⟨(w.1, 0),
      ⟨ball_subset_closedBall hw.1, rfl⟩, ?_⟩)⟩
    have := mem_ball_zero_iff.1 hw.2
    simp [Prod.dist_eq, this]
  -- the pairs
  set l : ℝ := lam⁻¹ with hldef
  have hl : 0 < l := inv_pos.2 hlam
  have hl1 : l < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  set f : Unit × ℂ → Unit × ℂ := fun a => ((), l • conj a.2) with hf
  have hfinj : Injective f := fun a b hab => by
    refine Prod.ext rfl ((starRingEnd ℂ).injective (smul_right_injective ℂ hl.ne' ?_))
    simpa [hf] using hab
  have hG₁ : ∀ x v : ℂ, ‖x‖ ≤ 1 → G (l • conj x, v) = δ.toFun () (x, lam • conj v) := by
    intro x v hx
    have hlt : ‖l • conj x‖ < m / e := by
      rw [hn _ hl.le, lt_div_iff₀ (Real.exp_pos 1), hmdef]
      have : l < 1 / 16 := by
        rw [hldef, inv_lt_comm₀ hlam (by norm_num)]
        linarith
      calc l * ‖x‖ * e ≤ l * 1 * e := by gcongr
        _ < _ := by nlinarith
    rw [show G (l • conj x, v) = E (L (l • conj x, v)) from if_pos hlt]
    simp only [L, hldef, conj_ofReal, real_smul, map_mul, conj_conj]
    rw [show (lam : ℂ) * ((lam⁻¹ : ℝ) * x) = x by
      rw [← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hlam.ne', ofReal_one, one_mul]]
    exact hEin hx
  set P := δ.pairs.image (Prod.map f f) with hP
  have hmemP : ∀ {z}, z ∈ P ↔ ∃ w ∈ δ.pairs, Prod.map f f w = z := by simp [hP]
  set sgn : (Unit × ℂ) × (Unit × ℂ) → Bool := fun z =>
    δ.sign (((), lam • conj z.1.2), ((), lam • conj z.2.2))
  have hsgn : ∀ w, sgn (Prod.map f f w) = δ.sign w := fun w => by simp [sgn, hf, hldef, hlam.ne']
  -- where the core lies
  have hclass : ∀ y : ℂ, ‖y‖ ≤ 1 →
      (∃ x, ‖x‖ ≤ 1 ∧ y = l • conj x ∧ G (y, 0) = δ.toFun () (x, 0)) ∨
      (y ≠ 0 ∧ ‖y‖ < m / e ∧ ‖(r * m ^ 2 / ‖y‖ ^ 2) • y‖ < c ∧
        G (y, 0) = T ((r * m ^ 2 / ‖y‖ ^ 2) • y, 0)) ∨
      (m / e ≤ ‖y‖ ∧
        G (y, 0) = q (p₀ + (turnMap r h m lam (y, 0)).1, (turnMap r h m lam (y, 0)).2)) := by
    intro y hy
    rcases lt_or_ge ‖y‖ (m / e) with h1 | h1
    swap
    · exact Or.inr (Or.inr ⟨h1, (hloc y (by linarith)).self_of_nhds.2 h1⟩)
    by_cases hx : ‖lam • conj y‖ ≤ 1
    · have hyx : y = l • conj (lam • conj y) := by simp [hldef, hlam.ne']
      exact Or.inl ⟨_, hx, hyx, by conv_lhs => rw [hyx, hG₁ _ 0 hx, map_zero, smul_zero]⟩
    · have hy0 : y ≠ 0 := fun h0 => hx (by simp [h0])
      refine Or.inr (Or.inl ⟨hy0, h1, ?_, ?_⟩)
      · rw [← hinv y hy0, norm_div, norm_real, Real.norm_of_nonneg hc.1.le,
          div_lt_iff₀ (one_pos.trans (not_le.1 hx))]
        exact lt_mul_of_one_lt_right hc.1 (not_le.1 hx)
      · rw [show G (y, 0) = E (L (y, 0)) from if_pos h1, ← hinv y hy0]
        simp only [L, map_zero, smul_zero]
        exact if_neg hx
  have htube : ∀ y : ℂ, m / e ≤ ‖y‖ → ‖y‖ ≤ 1 →
      ‖(turnMap r h m lam (y, 0)).1‖ ≤ r ∧ turnHeight h (Real.log (‖y‖ / m)) ∈ Icc 0 h :=
    fun y hy hy1 => ⟨(hr2 y hy 1 (by linarith) hy1).trans (mul_one r).le, turnHeight_mem hh.le _⟩
  refine Exists.elim (Plumbing.exists_plumbedDiscs_of_core (J := J) (fun _ : Unit => G) hρ P sgn
    (fun _ w hw => (hρG w hw).1.contMDiffAt.contMDiffWithinAt)
    (fun _ w hw => ((hρG w hw).1.mfderivToContinuousLinearEquiv (by simp)).bijective)
    (fun _ w hw => (hρG w hw).2) ?hnorm ?hdist ?hplumb ?hcore) fun δ' ⟨_, hfun, hpairs, hsign⟩ =>
      ?main
  case hnorm =>
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hmemP.1 hz
    have := δ.norm_pairs w hw
    simp only [Prod.map_fst, Prod.map_snd, hf, hn _ hl.le]
    constructor <;> nlinarith [δ.radius_pos, norm_nonneg w.1.2, norm_nonneg w.2.2]
  case hdist =>
    rintro ⟨⟨z, hz⟩, b⟩ ⟨⟨z', hz'⟩, b'⟩ he
    obtain ⟨w, hw, rfl⟩ := hmemP.1 hz
    obtain ⟨w', hw', rfl⟩ := hmemP.1 hz'
    have hsel : ∀ (w : (Unit × ℂ) × (Unit × ℂ)) (b : Bool),
        (if b then (Prod.map f f w).1 else (Prod.map f f w).2) = f (if b then w.1 else w.2) :=
      fun w b => by cases b <;> rfl
    dsimp only at he
    rw [hsel, hsel] at he
    have := δ.injective_preimage (a₁ := (⟨w, hw⟩, b)) (a₂ := (⟨w', hw'⟩, b')) (hfinj he)
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at this ⊢
    exact ⟨congrArg _ this.1, this.2⟩
  case hplumb =>
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hmemP.1 hz
    obtain ⟨hw1, hw2⟩ := δ.norm_pairs w hw
    have hsc : ∀ᶠ a : ℂ in 𝓝 0, ‖lam • conj a‖ < δ.radius :=
      ((by fun_prop : Continuous fun a : ℂ => ‖lam • conj a‖).tendsto' 0 0
        (by simp)).eventually_lt_const δ.radius_pos
    filter_upwards [(continuous_fst.tendsto' (0 : ℂ × ℂ) 0 rfl).eventually hsc,
      (continuous_snd.tendsto' (0 : ℂ × ℂ) 0 rfl).eventually hsc] with s hs1 hs2
    have hshift : ∀ x a : ℂ, l • conj x + a = l • conj (x + lam • conj a) := fun x a => by
      simp [smul_add, hldef, hlam.ne']
    have hin : ∀ x a : ℂ, ‖x‖ + δ.radius < 1 → ‖lam • conj a‖ < δ.radius →
        ‖x + lam • conj a‖ ≤ 1 := fun x a h1 h2 => (norm_add_le _ _).trans (by linarith)
    have hflip : ∀ a : ℂ, lam • conj (sheetFlip (δ.sign w) a) =
        sheetFlip (δ.sign w) (lam • conj a) := fun a => by
      rw [conj_sheetFlip, sheetFlip_smul]
    rw [hsgn]
    simp only [Prod.map_fst, Prod.map_snd, hf]
    rw [hshift, hshift, hG₁ _ _ (hin _ _ hw1 hs1),
      hG₁ _ _ (hin _ _ hw2 (by rw [hflip, norm_sheetFlip]; exact hs2)), hflip, hflip]
    exact δ.plumbed w hw _ _ hs1 hs2
  case hcore =>
    intro i j x hx y hy heq
    rw [mem_closedBall_zero_iff] at hx hy
    have hsmall : ∀ {z z' : ℂ}, ‖z‖ < c → ‖z'‖ < c → T (z, 0) = T (z', 0) → z = z' := by
      intro z z' hz hz' he'
      have hc4 : c < 1 / 4 := hc.2
      refine (sub_eq_zero.1 (eq_zero_of_mem_gaussLattice ((hT.eq_iff _ _).1 he').2 ?_)).symm
      exact (norm_sub_le z' z).trans_lt (by linarith)
    have hinj : ∀ {a b : ℂ}, a ≠ 0 → b ≠ 0 →
        (r * m ^ 2 / ‖a‖ ^ 2) • a = (r * m ^ 2 / ‖b‖ ^ 2) • b → a = b := by
      intro a b ha hb hab
      rw [← hinv a ha, ← hinv b hb, div_eq_mul_inv, div_eq_mul_inv] at hab
      exact (starRingEnd ℂ).injective (smul_right_injective ℂ hlam.ne'
        (inv_injective (mul_left_cancel₀ (ofReal_ne_zero.2 hc.1.ne') hab)))
    have hAB : ∀ {a z : ℂ}, ‖a‖ ≤ 1 → ‖z‖ < c → δ.toFun () (a, 0) ≠ T (z, 0) :=
      fun ha hz he' => hTδ _ hz (he' ▸ mem_iUnion.2 ⟨(), _, mem_closedBall_zero_iff.2 ha, rfl⟩)
    have hAC : ∀ {a b : ℂ}, ‖a‖ ≤ 1 → m / e ≤ ‖b‖ → ‖b‖ ≤ 1 →
        δ.toFun () (a, 0) ≠
          q (p₀ + (turnMap r h m lam (b, 0)).1, (turnMap r h m lam (b, 0)).2) := by
      intro a b ha hb hb1 he'
      rw [hheight] at he'
      exact (hmiss _ _ (htube b hb hb1).2 (htube b hb hb1).1).1
        (he' ▸ mem_iUnion.2 ⟨(), _, mem_closedBall_zero_iff.2 ha, rfl⟩)
    have hBC : ∀ {a b : ℂ}, a ≠ 0 → ‖(r * m ^ 2 / ‖a‖ ^ 2) • a‖ < c → ‖a‖ < m / e →
        m / e ≤ ‖b‖ → ‖b‖ ≤ 1 → T ((r * m ^ 2 / ‖a‖ ^ 2) • a, 0) ≠
          q (p₀ + (turnMap r h m lam (b, 0)).1, (turnMap r h m lam (b, 0)).2) := by
      intro a b ha hac hae hb hb1 he'
      rw [hheight] at he'
      obtain ⟨ht, hz⟩ := (hmiss _ _ (htube b hb hb1).2 (htube b hb hb1).1).2 _ hac he'
      have hb0 : b ≠ 0 := norm_pos_iff.1 ((div_pos hm (Real.exp_pos 1)).trans_le hb)
      have hu : Real.log (‖b‖ / m) ≤ -1 := by
        by_contra hu
        exact (turnHeight_lt hh (not_le.1 hu)).ne ht
      have hbe : ‖b‖ ≤ m / e := by
        rw [Real.log_le_iff_le_exp (div_pos (norm_pos_iff.2 hb0) hm), Real.exp_neg,
          div_le_iff₀ hm, inv_mul_eq_div] at hu
        exact hu
      rw [turnMap_of_ge hm hb0 hbe] at hz
      exact hae.not_ge (hinj ha hb0 hz ▸ hb)
    rcases hclass x hx with ⟨a, ha, rfl, hGx⟩ | ⟨hx0, hxe, hxc, hGx⟩ | ⟨hxe, hGx⟩ <;>
      rcases hclass y hy with ⟨b, hb, rfl, hGy⟩ | ⟨hy0, hye, hyc, hGy⟩ | ⟨hye, hGy⟩ <;>
      rw [hGx, hGy] at heq
    · rcases eq_cases (D := δ) (mem_closedBall_zero_iff.2 ha) (mem_closedBall_zero_iff.2 hb)
        (by simpa using δ.radius_pos) (by simpa using δ.radius_pos) heq with
          ⟨-, rfl, -⟩ | ⟨w, hw, hcw⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · refine Or.inr ⟨Prod.map f f w, hmemP.2 ⟨w, hw, rfl⟩, ?_⟩
        simp only [sheetFlip_zero, add_zero] at hcw
        rcases hcw with ⟨-, -, e1, e2⟩ | ⟨-, -, e1, e2⟩ <;> subst e1 e2
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd heq (hAB ha hyc)
    · exact absurd heq (hAC ha hye hy)
    · exact absurd heq.symm (hAB hb hxc)
    · exact Or.inl ⟨rfl, hinj hx0 hy0 (hsmall hxc hyc heq)⟩
    · exact absurd heq (hBC hx0 hxc hxe hye hy)
    · exact absurd heq.symm (hAC hb hxe hx)
    · exact absurd heq.symm (hBC hy0 hyc hye hxe hx)
    · have hd : ∀ {a : ℂ}, m / e ≤ ‖a‖ → ‖a‖ ≤ 1 →
          (p₀ + (turnMap r h m lam (a, 0)).1, (turnMap r h m lam (a, 0)).2) ∈
            ball p₀ D.radius ×ˢ ball (0 : ℂ) D.radius := fun ha ha1 =>
        ⟨by simpa [dist_eq_norm] using (hbox _ ha (by linarith)).1,
          mem_ball_zero_iff.2 (hbox _ ha (by linarith)).2⟩
      have h2 := Prod.ext_iff.1 (injOn_box hpq (hd hxe hx) (hd hye hy) heq)
      have hne : ∀ {a : ℂ}, m / e ≤ ‖a‖ → a ≠ 0 := fun ha =>
        norm_pos_iff.1 ((div_pos hm (Real.exp_pos 1)).trans_le ha)
      exact Or.inl ⟨rfl, turnMap_zero_inj hr hh hm (hne hxe) (hne hye)
        (Prod.ext (add_left_cancel h2.1) h2.2)⟩
  case main =>
  refine ⟨δ', l, hl, hl1, fun y v hy => ?_, fun x hx => ?_, fun z => ?_, fun w _ => ?_,
    fun y hy => ?_⟩
  · have hy' : ¬‖y‖ < m / e := by
      rw [not_lt, div_le_iff₀ (Real.exp_pos 1), hmdef]
      nlinarith
    rw [hfun]
    show G (y, v) = _
    rw [show G (y, v) = outer (y, v) from if_neg hy']
    simp only [outer, turnMap_of_le hm (show m * e ≤ ‖y‖ by rw [hmdef]; linarith)]
  · rw [hfun]
    simpa using hG₁ x 0 hx
  · rw [hpairs, hmemP]
    simp [hf, Prod.map, eq_comm]
  · rw [hsign, ← hsgn w]
    rfl
  · have hy1 : ‖y‖ ≤ 1 := by linarith
    rw [hfun]
    rcases hclass y hy1 with ⟨a, ha, -, hGy⟩ | ⟨hy0, -, hac, hGy⟩ | ⟨hye, hGy⟩
    · exact Or.inl (mem_iUnion.2 ⟨(), a, mem_closedBall_zero_iff.2 ha, hGy.symm⟩)
    · refine Or.inr (Or.inl ⟨_, smul_ne_zero ?_ hy0, hac, hGy⟩)
      have : 0 < ‖y‖ := norm_pos_iff.2 hy0
      positivity
    · have hy0 : 0 < ‖y‖ := (div_pos hm (Real.exp_pos 1)).trans_le hye
      refine Or.inr (Or.inr ⟨_, turnHeight h (Real.log (‖y‖ / m)),
        ⟨turnHeight_pos hh ?_, (turnHeight_mem hh.le _).2⟩, ?_, (htube y hye hy1).1,
        hGy.trans (by rw [hheight])⟩)
      · rw [Real.log_lt_iff_lt_exp (div_pos hy0 hm), div_lt_iff₀ hm, hmdef]
        linarith
      · rw [turnMap_zero]
        exact smul_ne_zero (by positivity) (norm_pos_iff.1 hy0)

end PlumbedDiscs

end DiscEmbedding
