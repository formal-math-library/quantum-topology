import Canon.Bridge.Proofs.CGP.Exists.Shrink
import Canon.Bridge.Proofs.CGP.Exists.Turn
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Setting moving squares upright

A finite family of disjoint embedded squares that move with the time is set upright at all times
by one move of space, which keeps upright, through all its stages, the squares at the first and
at the last time if they are upright there. Each square is shrunk and then turned to a fixed
upward direction that is never opposite to its middle line.

## Main results

* `RibbonGraphB.Exists.exists_uprightMove`
-/

open Set Function Filter
open scoped ContDiff Topology
open TangleB.Tube (dot)

noncomputable section

namespace RibbonGraphB.Exists

/-- A square points upwards at all its points. -/
def IsUpright (f : ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∀ q ∈ unitSquare, 0 < (fderiv ℝ f q (0, 1)).2.2

/-- A point near a slice is in its thickening. -/
theorem mem_cthickening_slice {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {S : Set X} {a : X} {y y' : Y} {δ : ℝ} (ha : a ∈ S) (h : dist y y' ≤ δ) :
    (a, y) ∈ Metric.cthickening δ (S ×ˢ {y'}) := by
  refine Metric.mem_cthickening_of_dist_le _ (a, y') δ _ (mem_prod.2 ⟨ha, mem_singleton y'⟩) ?_
  rw [Prod.dist_eq, dist_self]
  exact max_le (dist_nonneg.trans h) h

theorem fderiv_eq_of_eqOn_square {f g : ℝ × ℝ → ℝ × ℝ × ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (h : EqOn f g unitSquare) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    fderiv ℝ f q = fderiv ℝ g q := by
  have hu : UniqueDiffWithinAt ℝ unitSquare q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
  rw [← (hf q).fderivWithin hu, ← (hg q).fderivWithin hu]
  exact fderivWithin_congr h (h hq)

theorem IsUpright.congr {f g : ℝ × ℝ → ℝ × ℝ × ℝ} (hg : IsUpright g) (hf : Differentiable ℝ f)
    (hgd : Differentiable ℝ g) (h : EqOn f g unitSquare) : IsUpright f := fun q hq => by
  rw [fderiv_eq_of_eqOn_square hf hgd h hq]
  exact hg q hq

/-- The turn at `1` carries `u` to `e`. -/
theorem turn_one {e u : ℝ × ℝ × ℝ} (he : dot e e = 1) (hu : dot u u = 1) (hne : u ≠ -e) :
    turn e u 1 u = e := by
  have hW := TangleB.Tube.dot_self_pos (smul_add_ne_zero he hu hne zero_le_one)
  have h1 : 2 * dot ((1 : ℝ) • u + e) u = dot ((1 : ℝ) • u + e) ((1 : ℝ) • u + e) := by
    simp only [dot] at he hu
    simp only [dot, one_smul, Prod.fst_add, Prod.snd_add]
    linear_combination hu - he
  rw [turn, reflectIn, reflectIn, h1, div_self hW.ne', one_smul, one_smul,
    show u - (u + e) = (-1 : ℝ) • e by simp, dot_smul_right, he]
  module

/-- A turn as a linear map. -/
def turnL (e u : ℝ × ℝ × ℝ) (a : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := turn e u a
      map_add' := turn_add a
      map_smul' := fun t x => by simp [turn_smul] }

theorem turnL_apply (e u : ℝ × ℝ × ℝ) (a : ℝ) (x : ℝ × ℝ × ℝ) :
    turnL e u a x = turn e u a x :=
  rfl

/-- A moving nonzero vector has a moving direction, and there is an upward direction that is
never opposite to it. -/
theorem exists_upwardDirection {v : ℝ → ℝ × ℝ × ℝ} (hvs : ContDiff ℝ ∞ v)
    (hv0 : ∀ s ∈ Icc (0 : ℝ) 1, v s ≠ 0) :
    ∃ (u : ℝ → ℝ × ℝ × ℝ) (e : ℝ × ℝ × ℝ), ContDiff ℝ ∞ u ∧ (∀ s, dot (u s) (u s) = 1) ∧
      dot e e = 1 ∧ 0 < e.2.2 ∧ (∀ s, u s ≠ -e) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ l > (0 : ℝ), v s = l • u s := by
  obtain ⟨η, hη, hηv⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_cthickening_subset_open
    (isOpen_ne.preimage hvs.continuous : IsOpen (v ⁻¹' {x | x ≠ 0})) hv0
  set σ : ℝ → ℝ := fun s => s * intervalBump η s with hσ
  have hσs : ∀ s ∈ Icc (0 : ℝ) 1, σ s = s := fun s hs => by simp [hσ, intervalBump_one hη hs]
  have hσd : ContDiff ℝ ∞ σ := contDiff_id.mul contDiff_intervalBump
  have hσv : ∀ s, v (σ s) ≠ 0 := fun s => by
    refine hηv (Metric.mem_cthickening_of_dist_le _ (max 0 (min 1 (σ s))) _ _
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ ?_)
    have hb := intervalBump_mem (η := η) s
    have hlo : -η ≤ σ s ∧ σ s ≤ 1 + η := by
      by_cases h : s ∈ Ioo (-η) (1 + η)
      · simp only [hσ]
        constructor <;> nlinarith [h.1, h.2, hb.1, hb.2]
      · simp only [hσ, intervalBump_zero hη h, mul_zero]
        constructor <;> linarith
    rw [Real.dist_eq, abs_le]
    rcases le_total (σ s) 0 with h | h <;> rcases le_total 1 (σ s) with h' | h' <;>
      constructor <;> simp [h, h'] <;> linarith [hlo.1, hlo.2]
  set len : ℝ → ℝ := fun s => Real.sqrt (dot (v (σ s)) (v (σ s))) with hlen
  have hlenpos : ∀ s, 0 < len s := fun s =>
    Real.sqrt_pos.2 (TangleB.Tube.dot_self_pos (hσv s))
  set u : ℝ → ℝ × ℝ × ℝ := fun s => (len s)⁻¹ • v (σ s) with hu
  have hus : ContDiff ℝ ∞ u :=
    (((contDiff_dot (hvs.comp hσd) (hvs.comp hσd)).sqrt
      fun s => (TangleB.Tube.dot_self_pos (hσv s)).ne').inv fun s => (hlenpos s).ne').smul
      (hvs.comp hσd)
  have hu1 : ∀ s, dot (u s) (u s) = 1 := fun s => by
    rw [hu, dot_smul_right, dot_comm, dot_smul_right, ← mul_assoc, ← mul_inv, hlen,
      Real.mul_self_sqrt (TangleB.Tube.dot_self_pos (hσv s)).le,
      inv_mul_cancel₀ (TangleB.Tube.dot_self_pos (hσv s)).ne']
  -- an upward direction that is never opposite
  obtain ⟨w, hw3, hwr⟩ : ∃ w : ℝ × ℝ × ℝ, 0 < w.2.2 ∧
      w ∉ range fun p : ℝ × ℝ => p.2 • -u p.1 := by
    have hd : Dense (range fun p : ℝ × ℝ => p.2 • -u p.1)ᶜ :=
      ContDiff.dense_compl_range_of_finrank_lt_finrank
        ((contDiff_snd.smul (hus.comp contDiff_fst).neg).of_le (by simp)) (by simp)
    obtain ⟨w, hw⟩ := hd.inter_open_nonempty {w : ℝ × ℝ × ℝ | 0 < w.2.2}
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)) ⟨(0, 0, 1), by simp⟩
    exact ⟨w, hw.1, hw.2⟩
  have hwpos : 0 < dot w w := TangleB.Tube.dot_self_pos fun h => by simp [h] at hw3
  set e : ℝ × ℝ × ℝ := (Real.sqrt (dot w w))⁻¹ • w with he'
  have he : dot e e = 1 := by
    rw [he', dot_smul_right, dot_comm ((Real.sqrt (dot w w))⁻¹ • w) w, dot_smul_right, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hwpos.le, inv_mul_cancel₀ hwpos.ne']
  have he3 : 0 < e.2.2 := by
    simp only [he', Prod.smul_snd, smul_eq_mul]
    exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 hwpos)) hw3
  have hne : ∀ s, u s ≠ -e := fun s h => hwr ⟨(s, Real.sqrt (dot w w)), by
    simp only [h, neg_neg, he', smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hwpos).ne', one_smul]⟩
  exact ⟨u, e, hus, hu1, he, he3, hne, fun s hs => ⟨len s, hlenpos s, by
    simp only [hu, smul_smul, mul_inv_cancel₀ (hlenpos s).ne', one_smul, hσs s hs]⟩⟩

/-- A turn depends continuously on its arguments. -/
theorem continuous_turn {X : Type*} [TopologicalSpace X] {e : ℝ × ℝ × ℝ}
    {u x : X → ℝ × ℝ × ℝ} {a : X → ℝ} (he : dot e e = 1) (hu : Continuous u)
    (hu1 : ∀ p, dot (u p) (u p) = 1) (hne : ∀ p, u p ≠ -e) (ha : Continuous a)
    (ha0 : ∀ p, 0 ≤ a p) (hx : Continuous x) :
    Continuous fun p => turn e (u p) (a p) (x p) := by
  have h1 : Continuous fun p => a p • u p + e := (ha.smul hu).add continuous_const
  have h3 : Continuous fun p => reflectIn (a p • u p + e) (x p) :=
    hx.sub (((continuous_const.mul (TangleB.Tube.continuous_dot h1 hx)).div
      (TangleB.Tube.continuous_dot h1 h1) fun p => (TangleB.Tube.dot_self_pos
        (smul_add_ne_zero he (hu1 _) (hne _) (ha0 _))).ne').smul h1)
  exact h3.sub (((continuous_const.mul (TangleB.Tube.continuous_dot continuous_const h3)).div
    continuous_const fun _ => by rw [he]; exact one_ne_zero).smul continuous_const)

/-- The derivative along the middle of a homothetically shrunk square. -/
theorem fderiv_shrunk {κ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ) (s β : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (fun q => κ (s, mid + β • (q - mid)))
      (β • (fderiv ℝ (fun q => κ (s, q)) (mid + β • (q - mid)))) q := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => mid + β • (q - mid))
      (β • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
    (((hasFDerivAt_id q).sub_const mid).const_smul β).const_add mid
  refine ((((hκ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    (mid + β • (q - mid))).hasFDerivAt).comp q h1).congr_fderiv ?_
  ext <;> simp [Function.comp_def]

/-- The derivative of a shrunk and turned square. -/
theorem fderiv_turned {κ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ)
    {f : ℝ × ℝ → ℝ × ℝ × ℝ} (hf : Differentiable ℝ f) {c e u : ℝ × ℝ × ℝ} {s a μ : ℝ}
    (h : ∀ q ∈ unitSquare, f q = c + turn e u a (κ (s, mid + μ • (q - mid)) - c)) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    fderiv ℝ f q (0, 1) = μ • turn e u a (fderiv ℝ κ (s, mid + μ • (q - mid)) (0, (0, 1))) := by
  have hd : ∀ p, HasFDerivAt (fun q => c + turnL e u a (κ (s, mid + μ • (q - mid)) - c))
      ((turnL e u a).comp (μ • fderiv ℝ (fun q => κ (s, q)) (mid + μ • (p - mid)))) p := fun p =>
    ((turnL e u a).hasFDerivAt.comp p ((fderiv_shrunk hκ s μ p).sub_const c)).const_add c
  rw [fderiv_eq_of_eqOn_square hf (fun p => (hd p).differentiableAt) h hq, (hd q).fderiv,
    ContinuousLinearMap.comp_apply, smul_apply, map_smul, turnL_apply, fderiv_slice hκ]

/-- Near the middle of an upright square every stage of the turn keeps the middle line upward. -/
theorem exists_turn_radius {D : ℝ × ℝ → ℝ × ℝ × ℝ} (hD : Continuous D) {e u : ℝ × ℝ × ℝ} {l : ℝ}
    (he : dot e e = 1) (he3 : 0 < e.2.2) (hu : dot u u = 1) (hne : u ≠ -e) (hl : 0 < l)
    (hDm : D mid = l • u) (hup : 0 < (D mid).2.2) :
    ∃ δ > (0 : ℝ), ∀ a ∈ Icc (0 : ℝ) 1, ∀ q, dist q mid ≤ δ → 0 < (turn e u a (D q)).2.2 := by
  have hcont : Continuous fun p : ℝ × ℝ × ℝ => turn e u (max 0 p.1) (D p.2) :=
    continuous_turn (u := fun _ => u) (a := fun p : ℝ × ℝ × ℝ => max 0 p.1)
      (x := fun p : ℝ × ℝ × ℝ => D p.2) he continuous_const (fun _ => hu) (fun _ => hne)
      (continuous_const.max continuous_fst) (fun _ => le_max_left _ _) (hD.comp continuous_snd)
  obtain ⟨δ, hδ, hδO⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_singleton (x := mid))).exists_cthickening_subset_open
    (isOpen_lt continuous_const hcont.snd.snd)
    (fun p hp => by
      obtain ⟨ha, hp2⟩ := hp
      simp only [mem_singleton_iff] at hp2
      show 0 < (turn e u (max 0 p.1) (D p.2)).2.2
      rw [hp2, max_eq_right ha.1, hDm, turn_smul]
      obtain ⟨a, b, hp, hq, hpq, e'⟩ := turn_self he hu hne ha
      rw [hDm] at hup
      simp only [Prod.smul_snd, smul_eq_mul] at hup
      have hu3 : 0 < u.2.2 := pos_of_mul_pos_right hup hl.le
      simp only [Prod.smul_snd, smul_eq_mul, e', Prod.snd_add]
      refine mul_pos hl ?_
      rcases lt_or_eq_of_le hp with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos h hu3) (mul_nonneg hq he3.le)
      · rw [← h, zero_mul, zero_add]
        exact mul_pos (by linarith) he3)
  refine ⟨δ, hδ, fun a ha q hq => ?_⟩
  simpa [max_eq_right ha.1] using hδO (mem_cthickening_slice ha hq)

/-- A move that turns a small ball about a moving point and moves nothing of a closed set that
avoids the point. -/
theorem exists_turnMove_avoiding {e : ℝ × ℝ × ℝ} (he : dot e e = 1) {c u : ℝ → ℝ × ℝ × ℝ}
    (hcs : ContDiff ℝ ∞ c) (hus : ContDiff ℝ ∞ u) (hu1 : ∀ s, dot (u s) (u s) = 1)
    (hne : ∀ s, u s ≠ -e) {K : Set (ℝ × ℝ × ℝ × ℝ)} (hK : IsClosed K)
    (hcK : ∀ s ∈ Icc (0 : ℝ) 1, (s, c s) ∉ K) :
    ∃ r > (0 : ℝ), ∃ H, IsMove H ∧
      (∀ τ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (s, x) ∈ K → H τ s x = x) ∧
      ∀ τ s x, dot (x - c s) (x - c s) ≤ r →
        H τ s x = c s + turn e (u s) (Real.smoothTransition τ) (x - c s) := by
  obtain ⟨ρ, hρ, hρK⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_singleton (x := (0 : ℝ × ℝ × ℝ)))).exists_cthickening_subset_open
    (hK.isOpen_compl.preimage (continuous_fst.prodMk
      ((hcs.continuous.comp continuous_fst).add continuous_snd)))
    (fun p hp => by
      obtain ⟨hs, hp2⟩ := hp
      simp only [mem_singleton_iff] at hp2
      simpa [hp2] using hcK p.1 hs)
  obtain ⟨H, hH, hHfix, hHturn⟩ :=
    exists_turnMove he hcs hus hu1 hne (r := ρ ^ 2 / 2) (R := ρ ^ 2) (by nlinarith)
  refine ⟨ρ ^ 2 / 2, by positivity, H, hH, fun τ s hs x hx => ?_, hHturn⟩
  refine hHfix τ s x (not_lt.1 fun hlt => ?_)
  have hb : ∀ y : ℝ, y * y ≤ dot (x - c s) (x - c s) → |y| ≤ ρ := fun y hy =>
    abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hmem : ((s, x - c s) : ℝ × ℝ × ℝ × ℝ) ∈ Metric.cthickening ρ (Icc (0 : ℝ) 1 ×ˢ {0}) := by
    refine Metric.mem_cthickening_of_dist_le _ (s, 0) _ _ ⟨hs, rfl⟩ ?_
    simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, Prod.fst_zero, Prod.snd_zero,
      sub_zero, max_le_iff]
    refine ⟨hρ.le, hb _ ?_, hb _ ?_, hb _ ?_⟩ <;> simp only [dot] <;>
      nlinarith [mul_self_nonneg (x - c s).1, mul_self_nonneg (x - c s).2.1,
        mul_self_nonneg (x - c s).2.2]
  exact hρK hmem (by simpa using hx)

/-- **Setting one moving square upright.** -/
theorem exists_uprightMove_one {κ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ)
    (himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
      Injective (fderiv ℝ (fun q => κ (s, q)) q))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun q => κ (s, q)) unitSquare)
    {K : Set (ℝ × ℝ × ℝ × ℝ)} (hK : IsClosed K)
    (hdisj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, (s, κ (s, q)) ∉ K) :
    ∃ G, IsMove G ∧ (∀ τ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (s, x) ∈ K → G τ s x = x) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsUpright fun q => G 1 s (κ (s, q))) ∧
      ∀ s : ℝ, (s = 0 ∨ s = 1) → IsUpright (fun q => κ (s, q)) →
        ∀ τ, IsUpright fun q => G τ s (κ (s, q)) := by
  set D : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => fderiv ℝ κ p (0, (0, 1)) with hDdef
  have hD : ContDiff ℝ ∞ D := (hκ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hmid : mid ∈ unitSquare := ⟨⟨by norm_num [mid], by norm_num [mid]⟩,
    ⟨by norm_num [mid], by norm_num [mid]⟩⟩
  have hv0 : ∀ s ∈ Icc (0 : ℝ) 1, D (s, mid) ≠ 0 := fun s hs h => by
    have e : fderiv ℝ (fun q => κ (s, q)) mid (0, 1) = 0 := by rw [fderiv_slice hκ]; exact h
    simpa using himm s hs mid hmid (e.trans (map_zero _).symm)
  obtain ⟨u, e, hus, hu1, he, he3, hne, hvu⟩ :=
    exists_upwardDirection (v := fun s : ℝ => D (s, mid))
      (hD.comp (contDiff_id.prodMk contDiff_const)) hv0
  -- the radii
  set c : ℝ → ℝ × ℝ × ℝ := fun s => κ (s, mid) with hc
  have hcs : ContDiff ℝ ∞ c := hκ.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨r, hr, H, hH, hHK, hHturn⟩ := exists_turnMove_avoiding he hcs hus hu1 hne hK
    fun s hs => hdisj s hs mid hmid
  -- how far to shrink
  have hcont : Continuous fun p : ℝ × ℝ × ℝ => turn e (u p.1) 1 (D p) :=
    continuous_turn (u := fun p : ℝ × ℝ × ℝ => u p.1) (a := fun _ => 1) (x := D) he
      (hus.continuous.comp continuous_fst) (fun _ => hu1 _) (fun _ => hne _) continuous_const
      (fun _ => zero_le_one) hD.continuous
  have hdist : Continuous fun p : ℝ × ℝ × ℝ => dot (κ p - c p.1) (κ p - c p.1) :=
    TangleB.Tube.continuous_dot (hκ.continuous.sub (hcs.continuous.comp continuous_fst))
      (hκ.continuous.sub (hcs.continuous.comp continuous_fst))
  obtain ⟨δ, hδ, hδO⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_singleton (x := mid))).exists_cthickening_subset_open
    ((isOpen_lt hdist (continuous_const (y := r))).inter
      (isOpen_lt continuous_const hcont.snd.snd))
    (fun p hp => by
      obtain ⟨hs, hp2⟩ := hp
      simp only [mem_singleton_iff] at hp2
      obtain ⟨s, q⟩ := p
      subst hp2
      refine ⟨by simpa [hc, dot] using hr, ?_⟩
      obtain ⟨l, hl, hl'⟩ := hvu s hs
      show 0 < (turn e (u s) 1 (D (s, mid))).2.2
      rw [hl', turn_smul, turn_one he (hu1 s) (hne s)]
      simpa using mul_pos hl he3)
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ : ∃ δ₀ > (0 : ℝ), ∀ s : ℝ, (s = 0 ∨ s = 1) →
      IsUpright (fun q => κ (s, q)) →
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ q, dist q mid ≤ δ₀ → 0 < (turn e (u s) a (D (s, q))).2.2 := by
    have hex : ∀ s ∈ Icc (0 : ℝ) 1, ∃ δ' > (0 : ℝ), IsUpright (fun q => κ (s, q)) →
        ∀ a ∈ Icc (0 : ℝ) 1, ∀ q, dist q mid ≤ δ' → 0 < (turn e (u s) a (D (s, q))).2.2 := by
      intro s hs
      by_cases hup : IsUpright (fun q => κ (s, q))
      · obtain ⟨l, hl, hl'⟩ := hvu s hs
        obtain ⟨d, hd, h⟩ := exists_turn_radius (D := fun q => D (s, q))
          (hD.continuous.comp (continuous_const.prodMk continuous_id)) he he3 (hu1 s) (hne s) hl hl'
          (by simpa [hDdef, fderiv_slice hκ] using hup mid hmid)
        exact ⟨d, hd, fun _ => h⟩
      · exact ⟨1, one_pos, fun h => absurd h hup⟩
    obtain ⟨d0, hd0, h0⟩ := hex 0 (by simp)
    obtain ⟨d1, hd1, h1⟩ := hex 1 (by simp)
    refine ⟨min d0 d1, lt_min hd0 hd1, ?_⟩
    rintro s (rfl | rfl) hup a ha q hq
    · exact h0 hup a ha q (hq.trans (min_le_left _ _))
    · exact h1 hup a ha q (hq.trans (min_le_right _ _))
  set μ := min (min δ δ₀) 1 with hμdef
  have hμ : μ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (lt_min hδ hδ₀) one_pos, min_le_right _ _⟩
  obtain ⟨G, hG, hGK, hGsq⟩ := exists_shrinkMove hκ himm hinj hK hdisj hμ
  -- the derivative of the moved squares
  have hκd : ∀ s, Differentiable ℝ fun q => κ (s, q) := fun s =>
    (hκ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hsq : ∀ β ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, mid + β • (q - mid) ∈ unitSquare :=
    fun β hβ q hq => by
      obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
      simp only [unitSquare, mem_prod, mem_Icc, mid, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hβ.1, hβ.2]
  have hnear : ∀ q ∈ unitSquare, dist (mid + μ • (q - mid)) mid ≤ min δ δ₀ := fun q hq => by
    obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
    have := min_le_left (min δ δ₀) 1
    simp only [Prod.dist_eq, Real.dist_eq, max_le_iff, mid, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, add_sub_cancel_left,
      abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hμ.1]
  have hturned : ∀ s ∈ Icc (0 : ℝ) 1, ∀ τ, ∀ q ∈ unitSquare,
      fderiv ℝ (fun q => H τ s (G 1 s (κ (s, q)))) q (0, 1) =
        μ • turn e (u s) (Real.smoothTransition τ) (D (s, mid + μ • (q - mid))) := by
    intro s hs τ q hq
    refine fderiv_turned (c := c s) hκ ((((hH.contDiff_apply τ s).differentiable (by simp)).comp
      (((hG.contDiff_apply 1 s).differentiable (by simp)).comp (hκd s)))) (fun q hq => ?_) hq
    show H τ s (G 1 s (κ (s, q))) = _
    rw [hGsq 1 s hs q hq, Real.smoothTransition.one_of_one_le le_rfl, one_mul, sub_sub_cancel]
    exact hHturn τ s _
      (le_of_lt (hδO (mem_cthickening_slice hs ((hnear q hq).trans (min_le_left _ _)))).1)
  refine ⟨thenMove G H, hG.then_isMove hH, fun τ s hs x hx => ?_, fun s hs q hq => ?_,
    fun s hs01 hup τ => ?_⟩
  · show H _ s (G _ s x) = x
    rw [hGK _ s hs x hx, hHK _ s hs x hx]
  · simp only [thenMove_one]
    rw [hturned s hs 1 q hq, Real.smoothTransition.one_of_one_le le_rfl]
    have hmem := hδO (mem_cthickening_slice hs ((hnear q hq).trans (min_le_left δ δ₀)))
    simpa using mul_pos hμ.1 hmem.2
  · have hs : s ∈ Icc (0 : ℝ) 1 := by rcases hs01 with rfl | rfl <;> simp
    intro q hq
    rcases thenMove_cases (G := G) hH τ s with ⟨σ', hσ', e'⟩ | ⟨σ', hσ', e'⟩
    · simp only [e']
      set β := 1 - Real.smoothTransition σ' * (1 - μ) with hβ
      have hβm : β ∈ Ioc (0 : ℝ) 1 := by
        have h0 := Real.smoothTransition.nonneg σ'
        have h1 := Real.smoothTransition.le_one σ'
        constructor <;> nlinarith [hμ.1, hμ.2]
      rw [fderiv_eq_of_eqOn_square (f := fun q => G σ' s (κ (s, q)))
        (g := fun q => κ (s, mid + β • (q - mid)))
        (((hG.contDiff_apply σ' s).differentiable (by simp)).comp (hκd s))
        (fun p => (fderiv_shrunk hκ s β p).differentiableAt)
        (fun p hp => hGsq σ' s hs p hp) hq, (fderiv_shrunk hκ s β q).fderiv, smul_apply,
        fderiv_slice hκ]
      have := hup _ (hsq β (Ioc_subset_Icc_self hβm) q hq)
      rw [fderiv_slice hκ] at this
      simpa using mul_pos hβm.1 this
    · simp only [e']
      rw [hturned s hs σ' q hq]
      simpa using mul_pos hμ.1 (hδ₀' s hs01 hup _
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ _
        ((hnear q hq).trans (min_le_right _ _)))

/-- **Setting a family of moving squares upright.** -/
theorem exists_uprightMove {n : ℕ} {κ : Fin n → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hκ : ∀ c, ContDiff ℝ ∞ (κ c))
    (himm : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
      Injective (fderiv ℝ (fun q => κ c (s, q)) q))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
      κ c (s, q) = κ c' (s, q') → c = c' ∧ q = q') :
    ∃ G, IsMove G ∧ (∀ c, ∀ s ∈ Icc (0 : ℝ) 1, IsUpright fun q => G 1 s (κ c (s, q))) ∧
      ∀ c, ∀ s : ℝ, (s = 0 ∨ s = 1) → IsUpright (fun q => κ c (s, q)) →
        ∀ τ, IsUpright fun q => G τ s (κ c (s, q)) := by
  suffices h : ∀ S : Finset (Fin n), ∃ G, IsMove G ∧
      (∀ τ, ∀ c ∉ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, G τ s (κ c (s, q)) = κ c (s, q)) ∧
      (∀ c ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, IsUpright fun q => G 1 s (κ c (s, q))) ∧
      ∀ c ∈ S, ∀ s : ℝ, (s = 0 ∨ s = 1) → IsUpright (fun q => κ c (s, q)) →
        ∀ τ, IsUpright fun q => G τ s (κ c (s, q)) by
    obtain ⟨G, hG, -, h1, h2⟩ := h Finset.univ
    exact ⟨G, hG, fun c => h1 c (Finset.mem_univ c), fun c => h2 c (Finset.mem_univ c)⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨_, isMove_id, fun _ _ _ _ _ _ _ => rfl, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨G, hG, hfix, hup, hend⟩ := ih
    set K : Set (ℝ × ℝ × ℝ × ℝ) := ⋃ c ∈ ({a}ᶜ : Set (Fin n)),
      (fun p : ℝ × ℝ × ℝ => (p.1, G 1 p.1 (κ c p))) '' (Icc 0 1 ×ˢ unitSquare) with hK
    have hKc : IsClosed K := (toFinite _).isClosed_biUnion fun c _ =>
      ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image (continuous_fst.prodMk
        ((hG.contDiff_time 1).continuous.comp
          (continuous_fst.prodMk (hκ c).continuous)))).isClosed
    obtain ⟨H, hH, hHfix, hHup, hHend⟩ := exists_uprightMove_one (hκ a) (himm a)
      (fun s hs q hq q' hq' h => (hinj s hs a a q hq q' hq' h).2) hKc fun s hs q hq hmem => by
        simp only [hK, mem_iUnion, mem_image] at hmem
        obtain ⟨c, hc, ⟨s', q'⟩, ⟨hs', hq'⟩, heq⟩ := hmem
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, heq⟩ := heq
        rw [← hfix 1 a ha s' hs' q hq] at heq
        exact hc (hinj s' hs' c a q' hq' q hq (hG.injective 1 s' heq)).1
    have hout : ∀ c ≠ a, ∀ τ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
        H τ s (G 1 s (κ c (s, q))) = G 1 s (κ c (s, q)) := fun c hc τ s hs q hq =>
      hHfix τ s hs _ (mem_iUnion₂.2 ⟨c, hc, (s, q), ⟨hs, hq⟩, rfl⟩)
    have hd : ∀ c τ s, Differentiable ℝ fun q => thenMove G H τ s (κ c (s, q)) := fun c τ s =>
      (((hG.then_isMove hH).contDiff_apply τ s).comp
        ((hκ c).comp (contDiff_const.prodMk contDiff_id))).differentiable (by simp)
    have hdG : ∀ c τ s, Differentiable ℝ fun q => G τ s (κ c (s, q)) := fun c τ s =>
      ((hG.contDiff_apply τ s).comp
        ((hκ c).comp (contDiff_const.prodMk contDiff_id))).differentiable (by simp)
    have hdH : ∀ c τ s, Differentiable ℝ fun q => H τ s (κ c (s, q)) := fun c τ s =>
      ((hH.contDiff_apply τ s).comp
        ((hκ c).comp (contDiff_const.prodMk contDiff_id))).differentiable (by simp)
    refine ⟨thenMove G H, hG.then_isMove hH, fun τ c hc s hs q hq => ?_, fun c hc s hs => ?_,
      fun c hc s hs01 hu τ => ?_⟩
    · simp only [Finset.mem_insert, not_or] at hc
      show H _ s (G _ s _) = _
      rw [hfix _ c hc.2 s hs q hq]
      have := hout c hc.1 (Real.smoothTransition (2 * τ - 1)) s hs q hq
      rwa [hfix 1 c hc.2 s hs q hq] at this
    · rcases eq_or_ne c a with rfl | hne
      · refine (hHup s hs).congr (hd c 1 s) (hdH c 1 s) fun q hq => ?_
        simp only [thenMove_one, hfix 1 c ha s hs q hq]
      · refine (hup c (Finset.mem_of_mem_insert_of_ne hc hne) s hs).congr (hd c 1 s) (hdG c 1 s)
          fun q hq => ?_
        simp only [thenMove_one, hout c hne 1 s hs q hq]
    · have hs : s ∈ Icc (0 : ℝ) 1 := by rcases hs01 with rfl | rfl <;> simp
      rcases thenMove_cases (G := G) hH τ s with ⟨σ', hσ', e⟩ | ⟨σ', hσ', e⟩
      · rcases eq_or_ne c a with rfl | hne
        · refine hu.congr (hd c τ s)
            (((hκ c).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
            fun q hq => ?_
          rw [e, hfix σ' c ha s hs q hq]
        · exact (hend c (Finset.mem_of_mem_insert_of_ne hc hne) s hs01 hu σ').congr (hd c τ s)
            (hdG c σ' s) fun q _ => by rw [e]
      · rcases eq_or_ne c a with rfl | hne
        · exact (hHend s hs01 hu σ').congr (hd c τ s) (hdH c σ' s) fun q hq => by
            rw [e]
            simp only [hfix 1 c ha s hs q hq]
        · exact (hend c (Finset.mem_of_mem_insert_of_ne hc hne) s hs01 hu 1).congr (hd c τ s)
            (hdG c 1 s) fun q hq => by
              rw [e]
              exact hout c hne σ' s hs q hq

end RibbonGraphB.Exists

end
