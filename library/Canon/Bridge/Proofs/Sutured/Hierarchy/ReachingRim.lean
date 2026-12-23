/-
Banded sheets have rims whose circles off the sutures reach the sutures.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Banded
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Mathlib.Analysis.Convex.PathConnected

/-!
# Reaching rims

The rim of a sheet reaches the sutures when, of any union of its circles inside `R₊` or inside
`R₋`, some circle has the side from which the sheet can be pushed over a suture joined to the
sutures off that union.  For `R₊` it is the side `Im φ < 0`, for `R₋` the side `0 < Im φ`.  A
banded sheet has such a rim: the first circle in the band is pushed along a fibre, and circles off
the band that all fail would border a part that is to be cleared.

## Main definitions

* `Canon.Sutured.Piece.HasReachingRim`
* `Canon.Sutured.Piece.joinedPart`: the points of the part of sign `a` joined to the sutures off a
  union of rim components; the rest is the cut-off part.

## Main results

* `Canon.Sutured.Piece.IsBanded.hasReachingRim`
* `Canon.Sutured.Piece.IsSheet.exists_rimBox`
* `Canon.Sutured.Piece.IsSheet.exists_cutOffHalves`: next to a circle that fails to reach, the failing
  half is cut off.
-/

noncomputable section

open Set Filter Function Topology Metric Real
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A union of some components of the rim. -/
def IsRimPart (P : Piece N) (φ : N → ℂ) (W : Set N) : Prop :=
  W ⊆ P.rim φ ∧ IsClosed W ∧ IsClosed (P.rim φ \ W)

/-- Of any union of rim components inside the part of the edge of sign `a`, some point has the
side `a * Im φ < 0` joined to the sutures inside that part, off the union. -/
def HasReachingRim (P : Piece N) (φ : N → ℂ) : Prop :=
  ∀ a : ℝ, a = 1 ∨ a = -1 → ∀ W, P.IsRimPart φ W → W.Nonempty → (∀ x ∈ W, 0 < a * P.sign x) →
    ∃ x ∈ W, ∀ᶠ y in 𝓝[{y ∈ P.edge | a * (φ y).im < 0}] x, ∃ z ∈ P.sutures,
      JoinedIn ({y ∈ P.edge | 0 ≤ a * P.sign y} \ W) y z

/-- The points of the part of the edge of sign `a` that are joined in it to the sutures without
meeting `W`. -/
def joinedPart (P : Piece N) (a : ℝ) (W : Set N) : Set N :=
  {y | ∃ z ∈ P.sutures, JoinedIn ({y ∈ P.edge | 0 ≤ a * P.sign y} \ W) y z}

/-- The part of the edge of sign `a` that is cut off by `W` from the sutures. -/
def cutOffPart (P : Piece N) (a : ℝ) (W : Set N) : Set N :=
  {y ∈ P.edge | 0 ≤ a * P.sign y} \ closure (P.joinedPart a W)

/-- Whether the rim reaches the sutures depends on the map on the edge only. -/
theorem HasReachingRim.congr {P : Piece N} {φ φ' : N → ℂ} (h : P.HasReachingRim φ)
    (he : EqOn φ' φ P.edge) : P.HasReachingRim φ' := by
  have hrim : P.rim φ' = P.rim φ := Set.ext fun x => and_congr_right fun hx => by rw [he hx]
  intro a ha W hW
  have hset : {y ∈ P.edge | a * (φ' y).im < 0} = {y ∈ P.edge | a * (φ y).im < 0} :=
    Set.ext fun y => and_congr_right fun hy => by rw [he hy]
  rw [hset]
  exact h a ha W (by unfold IsRimPart at hW ⊢; rwa [← hrim])

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] {P : Piece N} {φ : N → ℂ} {x : N}

omit [T2Space N] in
/-- About a point of the rim the edge is a square in which the rim is the middle segment and each
side of it is connected by paths. -/
theorem IsSheet.exists_rimBox (hφ : P.IsSheet φ) (hx : x ∈ P.rim φ) {U : Set N} (hU : U ∈ 𝓝 x) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧
      (∀ y ∈ O, y ∈ P.edge → (y ∈ P.rim φ ↔ (φ y).im = 0)) ∧
      IsPreconnected (O ∩ P.rim φ) ∧
      ∀ s : ℝ, s ≠ 0 →
        (∀ y ∈ O ∩ {y ∈ P.edge | 0 < s * (φ y).im},
          ∀ z ∈ O ∩ {y ∈ P.edge | 0 < s * (φ y).im},
            JoinedIn (O ∩ {y ∈ P.edge | 0 < s * (φ y).im}) y z) ∧
        O ∩ P.rim φ ⊆ closure (O ∩ {y ∈ P.edge | 0 < s * (φ y).im}) := by
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (P.height y, (φ y).im) :=
    P.isCompactSide.contMDiff.prodMk_space hφ.contMDiff_im
  obtain ⟨c, hxc, hc⟩ := exists_submersionChart hG (hφ.transverse x hx.1 hx.2) (k := 1) (by simp)
  set G₀ := U ∩ {y | 0 < (φ y).re}
  have hG₀ : G₀ ∈ 𝓝 x := inter_mem hU ((isOpen_lt continuous_const
    (Complex.continuous_re.comp hφ.contMDiff.continuous)).mem_nhds (by simp [hx.2]))
  obtain ⟨r, hr, hball⟩ : ∃ r > (0 : ℝ), ball (c x) r ⊆ c.target ∩ c.symm ⁻¹' G₀ := by
    refine Metric.mem_nhds_iff.1 (inter_mem (c.open_target.mem_nhds (c.map_source hxc)) ?_)
    exact (c.tendsto_symm hxc) hG₀
  set B := ball (c x) r
  set O := c.source ∩ c ⁻¹' B
  have hsymm : ∀ v ∈ B, c.symm v ∈ O ∧ c (c.symm v) = v := fun v hv =>
    ⟨⟨c.map_target (hball hv).1, by rw [mem_preimage, c.right_inv (hball hv).1]; exact hv⟩,
      c.right_inv (hball hv).1⟩
  have hval : ∀ v ∈ B, P.height (c.symm v) = v.1.1 ∧ (φ (c.symm v)).im = v.1.2 := fun v hv => by
    have h := hc _ (c.map_target (hball hv).1)
    rw [c.right_inv (hball hv).1] at h
    exact ⟨by rw [h], by rw [h]⟩
  have hinv : ∀ y ∈ O, c y ∈ B ∧ c.symm (c y) = y := fun y hy => ⟨hy.2, c.left_inv hy.1⟩
  have hre : ∀ y ∈ O, y ∈ G₀ := fun y hy => by
    have h := (hball hy.2).2
    rwa [mem_preimage, c.left_inv hy.1] at h
  have hrim : ∀ y ∈ O, y ∈ P.edge → (y ∈ P.rim φ ↔ (φ y).im = 0) := fun y hy he =>
    ⟨fun h => by simp [h.2], fun h => ⟨he, hφ.eq_one_of_im_eq_zero
      (show (0 : ℝ) ≤ P.height y from (he : P.height y = 0).ge) h (le_of_lt (hre y hy).2)⟩⟩
  have hc0 : c x = ((0, 0), (c x).2) := Prod.ext (by
    rw [hc x hxc, show P.height x = 0 from hx.1, hx.2]; simp) rfl
  have hcont : ContinuousOn c.symm B := c.continuousOn_symm.mono fun v hv => (hball hv).1
  refine ⟨O, c.isOpen_inter_preimage isOpen_ball, ⟨hxc, mem_ball_self hr⟩,
    fun y hy => (hre y hy).1, hrim, ?_, fun s hs => ?_⟩
  · have hK : Convex ℝ (B ∩ {v | v.1.1 = 0 ∧ v.1.2 = 0}) := by
      refine (convex_ball _ _).inter fun u hu v hv a b _ _ _ => ?_
      simp [hu.1, hu.2, hv.1, hv.2]
    convert hK.isPreconnected.image _ (hcont.mono inter_subset_left) using 1
    ext y
    constructor
    · rintro ⟨hy, hyr⟩
      exact ⟨c y, ⟨hy.2, by rw [mem_ofPred_eq, hc y hy.1]; exact ⟨hyr.1, by simp [hyr.2]⟩⟩,
        (hinv y hy).2⟩
    · rintro ⟨v, ⟨hv, hv1, hv2⟩, rfl⟩
      exact ⟨(hsymm v hv).1, (hrim _ (hsymm v hv).1 ((hval v hv).1.trans hv1)).2
        ((hval v hv).2.trans hv2)⟩
  · set H := B ∩ {v | v.1.1 = 0 ∧ 0 < s * v.1.2}
    have hH : Convex ℝ H := by
      refine (convex_ball _ _).inter fun u hu v hv a b ha hb hab => ⟨by simp [hu.1, hv.1], ?_⟩
      have h : 0 < a * (s * u.1.2) + b * (s * v.1.2) := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · obtain rfl : b = 1 := by linarith
          linarith [hv.2]
        · nlinarith [mul_pos ha' hu.2, mul_nonneg hb hv.2.le]
      simpa [mul_add, mul_left_comm] using h
    have hto : ∀ y ∈ O ∩ {y ∈ P.edge | 0 < s * (φ y).im}, c y ∈ H := fun y hy =>
      ⟨hy.1.2, by rw [mem_ofPred_eq, hc y hy.1.1]; exact ⟨hy.2.1, hy.2.2⟩⟩
    have himg : MapsTo c.symm H (O ∩ {y ∈ P.edge | 0 < s * (φ y).im}) := fun v hv =>
      ⟨(hsymm v hv.1).1, (hval v hv.1).1.trans hv.2.1, by rw [(hval v hv.1).2]; exact hv.2.2⟩
    refine ⟨fun y hy z hz => ?_, fun y hy => ?_⟩
    · have hj := (hH.isPathConnected ⟨c y, hto y hy⟩).joinedIn _ (hto y hy) _ (hto z hz)
      obtain ⟨p, hp⟩ := hj
      refine JoinedIn.ofLine (f := fun t => c.symm (p.extend t))
        (hcont.comp p.continuous_extend.continuousOn fun t ht => ?_) ?_ ?_ ?_
      · rw [p.extend_apply ht]; exact (hp _).1
      · simpa using (hinv y hy.1).2
      · simpa using (hinv z hz.1).2
      · rintro _ ⟨t, ht, rfl⟩
        show c.symm (p.extend t) ∈ _
        rw [p.extend_apply ht]
        exact himg (hp _)
    · let w : ℝ → (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1) := fun t => ((0, s * t), (c y).2)
      have hw0 : w 0 = c y := Prod.ext (by
        rw [hc y hy.1.1, show P.height y = 0 from hy.2.1, hy.2.2]; simp [w]) rfl
      have hwc : Continuous w :=
        (continuous_const.prodMk (continuous_const.mul continuous_id)).prodMk continuous_const
      have hw : Tendsto w (𝓝[>] 0) (𝓝 (c y)) :=
        hw0 ▸ (hwc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ((c.tendsto_symm hy.1.1).comp hw) ?_
      filter_upwards [hw.eventually (isOpen_ball.mem_nhds hy.1.2), self_mem_nhdsWithin] with t ht ht0
      exact himg ⟨ht, rfl, by
        show 0 < s * (s * t)
        rw [← mul_assoc]
        exact mul_pos (mul_self_pos.2 hs) ht0⟩

omit [T2Space N] in
omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
private theorem surjective_of_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {L : V →L[ℝ] ℝ} (hL : L ≠ 0) : Surjective L := by
  obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := not_forall.1 fun h => hL (ContinuousLinearMap.ext h)
  exact fun r => ⟨(r / L v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ r hv]⟩

omit [T2Space N] in
/-- About a point of the edge every two points of the edge are joined in it. -/
private theorem exists_edgeBox (hx : x ∈ P.edge) {U : Set N} (hU : U ∈ 𝓝 x) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ ∀ y ∈ O ∩ P.edge, ∀ z ∈ O ∩ P.edge,
      JoinedIn (O ∩ P.edge) y z := by
  obtain ⟨c, hxc, hc⟩ := exists_submersionChart P.isCompactSide.contMDiff
    (surjective_of_ne_zero (P.isCompactSide.regular x hx)) (k := 2) (by simp)
  obtain ⟨r, hr, hball⟩ : ∃ r > (0 : ℝ), ball (c x) r ⊆ c.target ∩ c.symm ⁻¹' U :=
    Metric.mem_nhds_iff.1 (inter_mem (c.open_target.mem_nhds (c.map_source hxc))
      ((c.tendsto_symm hxc) hU))
  have hcont : ContinuousOn c.symm (ball (c x) r) :=
    c.continuousOn_symm.mono fun v hv => (hball hv).1
  refine ⟨c.source ∩ c ⁻¹' ball (c x) r, c.isOpen_inter_preimage isOpen_ball,
    ⟨hxc, mem_ball_self hr⟩, fun y hy => ?_, fun y hy z hz => ?_⟩
  · have h := (hball hy.2).2
    rwa [mem_preimage, c.left_inv hy.1] at h
  · have hH : Convex ℝ (ball (c x) r ∩ {v | v.1 = 0}) :=
      (convex_ball _ _).inter fun u hu v hv a b _ _ _ => by
        rw [mem_ofPred_eq] at hu hv ⊢
        simp [hu, hv]
    have hyH : c y ∈ ball (c x) r ∩ {v | v.1 = 0} := ⟨hy.1.2, (hc y hy.1.1).trans hy.2⟩
    obtain ⟨p, hp⟩ := (hH.isPathConnected ⟨c y, hyH⟩).joinedIn _ hyH (c z)
      ⟨hz.1.2, (hc z hz.1.1).trans hz.2⟩
    refine JoinedIn.ofLine (f := fun t => c.symm (p.extend t))
      (hcont.comp p.continuous_extend.continuousOn fun t ht => ?_) ?_ ?_ ?_
    · rw [p.extend_apply ht]; exact (hp _).1
    · simpa using c.left_inv hy.1.1
    · simpa using c.left_inv hz.1.1
    · rintro _ ⟨t, ht, rfl⟩
      show c.symm (p.extend t) ∈ _
      rw [p.extend_apply ht]
      obtain ⟨hb, h0⟩ := hp ⟨t, ht⟩
      have hm := c.map_target (hball hb).1
      exact ⟨⟨hm, by rw [mem_preimage, c.right_inv (hball hb).1]; exact hb⟩,
        (hc _ hm).symm.trans (by rw [c.right_inv (hball hb).1]; exact h0)⟩

omit [T2Space N] in
/-- About a suture every point of a part is joined to the suture in it. -/
private theorem exists_suturesBox (hx : x ∈ P.sutures) (a : ℝ) {U : Set N} (hU : U ∈ 𝓝 x) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ ∀ y ∈ O ∩ {y ∈ P.edge | 0 ≤ a * P.sign y},
      JoinedIn (O ∩ {y ∈ P.edge | 0 ≤ a * P.sign y}) y x := by
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (P.height y, P.sign y) :=
    P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign
  obtain ⟨c, hxc, hc⟩ := exists_submersionChart hG
    (P.transverse x hx.1 (by rw [hx.2, abs_zero]; exact zero_le_one)) (k := 1) (by simp)
  obtain ⟨r, hr, hball⟩ : ∃ r > (0 : ℝ), ball (c x) r ⊆ c.target ∩ c.symm ⁻¹' U :=
    Metric.mem_nhds_iff.1 (inter_mem (c.open_target.mem_nhds (c.map_source hxc))
      ((c.tendsto_symm hxc) hU))
  have hcont : ContinuousOn c.symm (ball (c x) r) :=
    c.continuousOn_symm.mono fun v hv => (hball hv).1
  refine ⟨c.source ∩ c ⁻¹' ball (c x) r, c.isOpen_inter_preimage isOpen_ball,
    ⟨hxc, mem_ball_self hr⟩, fun y hy => ?_, fun y hy => ?_⟩
  · have h := (hball hy.2).2
    rwa [mem_preimage, c.left_inv hy.1] at h
  · have hH : Convex ℝ (ball (c x) r ∩ {v | v.1.1 = 0 ∧ 0 ≤ a * v.1.2}) := by
      refine (convex_ball _ _).inter fun u hu v hv p q hp hq hpq => ⟨by simp [hu.1, hv.1], ?_⟩
      have h : 0 ≤ p * (a * u.1.2) + q * (a * v.1.2) :=
        add_nonneg (mul_nonneg hp hu.2) (mul_nonneg hq hv.2)
      simpa [mul_add, mul_left_comm] using h
    have hyH : c y ∈ ball (c x) r ∩ {v | v.1.1 = 0 ∧ 0 ≤ a * v.1.2} :=
      ⟨hy.1.2, by rw [mem_ofPred_eq, hc y hy.1.1]; exact ⟨hy.2.1, hy.2.2⟩⟩
    have hxH : c x ∈ ball (c x) r ∩ {v | v.1.1 = 0 ∧ 0 ≤ a * v.1.2} :=
      ⟨mem_ball_self hr, by
        rw [mem_ofPred_eq, hc x hxc]
        exact ⟨hx.1, by rw [show P.sign x = 0 from hx.2, mul_zero]⟩⟩
    obtain ⟨p, hp⟩ := (hH.isPathConnected ⟨c y, hyH⟩).joinedIn _ hyH _ hxH
    refine JoinedIn.ofLine (f := fun t => c.symm (p.extend t))
      (hcont.comp p.continuous_extend.continuousOn fun t ht => ?_) ?_ ?_ ?_
    · rw [p.extend_apply ht]; exact (hp _).1
    · simpa using c.left_inv hy.1.1
    · simpa using c.left_inv hxc
    · rintro _ ⟨t, ht, rfl⟩
      show c.symm (p.extend t) ∈ _
      rw [p.extend_apply ht]
      obtain ⟨hb, h1, h2⟩ := hp ⟨t, ht⟩
      have hm := c.map_target (hball hb).1
      have hv := hc _ hm
      rw [c.right_inv (hball hb).1] at hv
      exact ⟨⟨hm, by rw [mem_preimage, c.right_inv (hball hb).1]; exact hb⟩,
        by rw [hv] at h1; exact h1, by rw [hv] at h2; exact h2⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The joined part lies in the part of sign `a` off `W`. -/
theorem joinedPart_subset (P : Piece N) (a : ℝ) (W : Set N) :
    P.joinedPart a W ⊆ {y ∈ P.edge | 0 ≤ a * P.sign y} \ W :=
  fun _ hy => hy.choose_spec.2.source_mem

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- What is joined to a joined point is joined. -/
theorem mem_joinedPart_of_joinedIn {a : ℝ} {W : Set N} {y y' : N}
    (h : JoinedIn ({y ∈ P.edge | 0 ≤ a * P.sign y} \ W) y y') (hy : y' ∈ P.joinedPart a W) :
    y ∈ P.joinedPart a W :=
  ⟨_, hy.choose_spec.1, h.trans hy.choose_spec.2⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Off the sutures the cut-off part is open in the edge. -/
theorem cutOffPart_mem_nhdsWithin {a : ℝ} {W : Set N} {y : N} (hy : y ∈ P.cutOffPart a W)
    (hpos : 0 < a * P.sign y) : P.cutOffPart a W ∈ 𝓝[P.edge] y :=
  mem_nhdsWithin.2 ⟨{y | 0 < a * P.sign y} ∩ (closure (P.joinedPart a W))ᶜ,
    (isOpen_lt continuous_const (P.continuous_sign.const_mul a)).inter
      isClosed_closure.isOpen_compl, ⟨hpos, hy.2⟩, fun _ hw => ⟨⟨hw.2, le_of_lt hw.1.1⟩, hw.1.2⟩⟩

section CutOff

variable {a : ℝ} (ha : a = 1 ∨ a = -1) {W : Set N} (hW : P.IsRimPart φ W)
  (hpos : ∀ x ∈ W, 0 < a * P.sign x)
include ha hW hpos

omit [T2Space N] ha in
/-- Near a suture everything of the part of sign `a` is joined. -/
theorem eventually_mem_joinedPart {z : N} (hz : z ∈ P.sutures) :
    ∀ᶠ y in 𝓝 z, y ∈ {y ∈ P.edge | 0 ≤ a * P.sign y} → y ∈ P.joinedPart a W := by
  have hzW : z ∉ W := fun h => (hpos z h).ne' (by rw [show P.sign z = 0 from hz.2, mul_zero])
  obtain ⟨B, hBo, hzB, hBW, hj⟩ := exists_suturesBox hz a (hW.2.1.isOpen_compl.mem_nhds hzW)
  filter_upwards [hBo.mem_nhds hzB] with y hy hyV
  exact ⟨z, hz, (hj y ⟨hy, hyV⟩).mono fun v hv => ⟨hv.2, hBW hv.1⟩⟩

omit [T2Space N] in
/-- The cut-off part is off the sutures. -/
theorem pos_of_mem_cutOffPart {y : N} (hy : y ∈ P.cutOffPart a W) : 0 < a * P.sign y := by
  refine lt_of_le_of_ne hy.1.2 fun h0 => hy.2 (subset_closure ?_)
  have hys : y ∈ P.sutures :=
    ⟨hy.1.1, (mul_eq_zero.1 h0.symm).resolve_left (by rcases ha with rfl | rfl <;> norm_num)⟩
  exact (eventually_mem_joinedPart hW hpos hys).self_of_nhds hy.1

/-- The border of the cut-off part lies on `W`. -/
theorem closure_cutOffPart_diff_subset :
    closure (P.cutOffPart a W) \ P.cutOffPart a W ⊆ W := by
  intro p hp
  have hVc : IsClosed {y ∈ P.edge | 0 ≤ a * P.sign y} := P.isCompact_edge.isClosed.inter
    (isClosed_le continuous_const (P.continuous_sign.const_mul a))
  have hpV := closure_minimal sdiff_subset hVc hp.1
  have hpO : p ∈ closure (P.joinedPart a W) := by
    by_contra hcl
    exact hp.2 ⟨hpV, hcl⟩
  by_contra hpW
  rcases eq_or_lt_of_le hpV.2 with h0 | hpa
  · have hps : p ∈ P.sutures :=
      ⟨hpV.1, (mul_eq_zero.1 h0.symm).resolve_left (by rcases ha with rfl | rfl <;> norm_num)⟩
    obtain ⟨w, hw, hwZ⟩ :=
      mem_closure_iff_nhds.1 hp.1 _ (eventually_mem_joinedPart hW hpos hps)
    exact hwZ.2 (subset_closure (hw hwZ.1))
  · obtain ⟨B, hBo, hpB, hBU, hj⟩ := exists_edgeBox hpV.1
      (((isOpen_lt continuous_const (P.continuous_sign.const_mul a)).inter
        hW.2.1.isOpen_compl).mem_nhds ⟨hpa, hpW⟩)
    obtain ⟨z, hzB, hzO⟩ := mem_closure_iff_nhds.1 hpO B (hBo.mem_nhds hpB)
    obtain ⟨w, hwB, hwZ⟩ := mem_closure_iff_nhds.1 hp.1 B (hBo.mem_nhds hpB)
    refine hwZ.2 (subset_closure (mem_joinedPart_of_joinedIn
      ((hj w ⟨hwB, hwZ.1.1⟩ z ⟨hzB, (P.joinedPart_subset a W hzO).1.1⟩).mono fun v hv => ?_) hzO))
    exact ⟨⟨hv.2, le_of_lt (hBU hv.1).1⟩, (hBU hv.1).2⟩

omit [T2Space N] ha in
/-- Next to `W` each side is joined to the sutures as a whole or not at all. -/
theorem IsSheet.exists_sideBox (hφ : P.IsSheet φ) {p : N} (hp : p ∈ W) :
    ∃ B, IsOpen B ∧ p ∈ B ∧ (∀ y ∈ B, 0 < a * P.sign y) ∧
      (∀ y ∈ B ∩ P.edge, y ∈ W ↔ (φ y).im = 0) ∧
      ∀ s : ℝ, s ≠ 0 →
        (∀ y ∈ B ∩ {y ∈ P.edge | 0 < s * (φ y).im},
          ∀ z ∈ B ∩ {y ∈ P.edge | 0 < s * (φ y).im},
            y ∈ P.joinedPart a W → z ∈ P.joinedPart a W) ∧
        W ∩ B ⊆ closure (B ∩ {y ∈ P.edge | 0 < s * (φ y).im}) := by
  have hU : {y | 0 < a * P.sign y} ∩ (P.rim φ \ W)ᶜ ∈ 𝓝 p :=
    ((isOpen_lt continuous_const (P.continuous_sign.const_mul a)).inter
      hW.2.2.isOpen_compl).mem_nhds ⟨hpos p hp, fun h => h.2 hp⟩
  obtain ⟨B, hBo, hpB, hBU, hrim, -, hside⟩ := hφ.exists_rimBox (hW.1 hp) hU
  refine ⟨B, hBo, hpB, fun y hy => (hBU hy).1, fun y hy =>
    ⟨fun h => (hrim y hy.1 hy.2).1 (hW.1 h), fun h => by
      by_contra hyW
      exact (hBU hy.1).2 ⟨(hrim y hy.1 hy.2).2 h, hyW⟩⟩, fun s hs => ?_⟩
  obtain ⟨hj, hcl⟩ := hside s hs
  refine ⟨fun y hy z hz hyO => mem_joinedPart_of_joinedIn ((hj z hz y hy).mono fun w hw => ?_) hyO,
    fun y hy => hcl ⟨hy.2, hW.1 hy.1⟩⟩
  refine ⟨⟨hw.2.1, (show 0 < a * P.sign w from (hBU hw.1).1).le⟩, fun hwW => ?_⟩
  have h0 := hw.2.2
  rw [(hW.1 hwW).2, Complex.one_im, mul_zero] at h0
  exact lt_irrefl _ h0

omit [T2Space N] ha in
/-- Next to a point of `W` whose side `s` is not joined to the sutures that side is cut off, and
the other one lies in the closure of the joined part if the point does. -/
theorem IsSheet.exists_cutOffHalves (hφ : P.IsSheet φ) {s : ℝ} (hs : s ≠ 0) {p : N} (hp : p ∈ W)
    (hno : ¬ ∀ᶠ y in 𝓝[{y ∈ P.edge | 0 < s * (φ y).im}] p, y ∈ P.joinedPart a W) :
    ∃ B, IsOpen B ∧ p ∈ B ∧ (∀ y ∈ B ∩ P.edge, y ∈ W ↔ (φ y).im = 0) ∧
      (∀ y ∈ B ∩ P.edge, 0 < s * (φ y).im → y ∈ P.cutOffPart a W) ∧
      (∃ y ∈ B ∩ P.edge, 0 < s * (φ y).im) ∧
      (p ∈ closure (P.joinedPart a W) →
        ∀ y ∈ B ∩ P.edge, s * (φ y).im ≤ 0 → y ∈ closure (P.joinedPart a W)) := by
  obtain ⟨B, hBo, hpB, hBpos, hzero, hside⟩ := hφ.exists_sideBox hW hpos hp
  obtain ⟨hjs, hcls⟩ := hside s hs
  obtain ⟨hjo, hclo⟩ := hside (-s) (neg_ne_zero.2 hs)
  have hnO : ∀ y ∈ B ∩ P.edge, 0 < s * (φ y).im → y ∉ P.joinedPart a W := fun y hy hys hyO =>
    hno (eventually_nhdsWithin_iff.2 (by
      filter_upwards [hBo.mem_nhds hpB] with w hw hws
      exact hjs y ⟨hy.1, hy.2, hys⟩ w ⟨hw, hws.1, hws.2⟩ hyO))
  refine ⟨B, hBo, hpB, hzero, fun y hy hys => ⟨⟨hy.2, le_of_lt (hBpos y hy.1)⟩, fun hcl => ?_⟩,
    ?_, fun hpO y hy hys => ?_⟩
  · obtain ⟨w, hw, hwO⟩ := mem_closure_iff_nhds.1 hcl _ ((hBo.inter (isOpen_lt continuous_const
      (hφ.contMDiff_im.continuous.const_mul s))).mem_nhds ⟨hy.1, hys⟩)
    exact hnO w ⟨hw.1, (P.joinedPart_subset a W hwO).1.1⟩ hw.2 hwO
  · obtain ⟨y, -, hy⟩ := mem_closure_iff_nhds.1 (hcls ⟨hp, hpB⟩) univ univ_mem
    exact ⟨y, ⟨hy.1, hy.2.1⟩, hy.2.2⟩
  · obtain ⟨w, hwB, hwO⟩ := mem_closure_iff_nhds.1 hpO B (hBo.mem_nhds hpB)
    have hwE := (P.joinedPart_subset a W hwO).1.1
    have hws : 0 < -s * (φ w).im := by
      rcases lt_trichotomy (s * (φ w).im) 0 with h | h | h
      · linarith
      · exact absurd ((hzero w ⟨hwB, hwE⟩).2 ((mul_eq_zero.1 h).resolve_left hs))
          (P.joinedPart_subset a W hwO).2
      · exact absurd hwO (hnO w ⟨hwB, hwE⟩ h)
    have hall : B ∩ {y ∈ P.edge | 0 < -s * (φ y).im} ⊆ P.joinedPart a W := fun u hu =>
      hjo w ⟨hwB, hwE, hws⟩ u hu hwO
    rcases eq_or_lt_of_le hys with h | h
    · exact closure_mono hall
        (hclo ⟨(hzero y hy).2 ((mul_eq_zero.1 h).resolve_left hs), hy.1⟩)
    · exact subset_closure (hall ⟨hy.1, hy.2, by linarith⟩)

omit [T2Space N] in
/-- A cut-off part that is not empty has a border: every component of the edge has a suture. -/
theorem closure_cutOffPart_diff_nonempty
    (hE : ∀ x ∈ P.edge, (connectedComponentIn P.edge x ∩ P.sutures).Nonempty)
    (hne : (P.cutOffPart a W).Nonempty) :
    (closure (P.cutOffPart a W) \ P.cutOffPart a W).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro h0
  set Z := P.cutOffPart a W
  have hZc : IsClosed Z := closure_subset_iff_isClosed.1 (sdiff_eq_empty.1 h0)
  obtain ⟨w, hw⟩ := hne
  obtain ⟨z, hzK, hz⟩ := hE w hw.1.1
  have hzO : z ∈ P.joinedPart a W := (eventually_mem_joinedPart hW hpos hz).self_of_nhds
    ⟨hz.1, by rw [show P.sign z = 0 from hz.2, mul_zero]⟩
  obtain ⟨v, hvK, hvU, hvZ⟩ := isPreconnected_connectedComponentIn (F := P.edge) (x := w)
    ({y : N | 0 < a * P.sign y} ∩ (closure (P.joinedPart a W))ᶜ) Zᶜ
    ((isOpen_lt continuous_const (P.continuous_sign.const_mul a)).inter
      isClosed_closure.isOpen_compl) hZc.isOpen_compl
    (fun y hy => (em (y ∈ Z)).imp (fun h => ⟨pos_of_mem_cutOffPart ha hW hpos h, h.2⟩) id)
    ⟨w, mem_connectedComponentIn hw.1.1, pos_of_mem_cutOffPart ha hW hpos hw, hw.2⟩
    ⟨z, hzK, fun h => h.2 (subset_closure hzO)⟩
  exact hvZ ⟨⟨connectedComponentIn_subset _ _ hvK, le_of_lt hvU.1⟩, hvU.2⟩

end CutOff

/-- **The rim of a banded sheet reaches the sutures**, if every component of the edge has one. -/
theorem IsBanded.hasReachingRim {δ : ℝ} {o : N → ℝ} {e : N × ℝ → N} (hb : P.IsBanded δ o e φ)
    (hφ : P.IsSheet φ)
    (hE : ∀ x ∈ P.edge, (connectedComponentIn P.edge x ∩ P.sutures).Nonempty) :
    P.HasReachingRim φ := by
  intro a ha W hW hne hpos
  set V := {y ∈ P.edge | 0 ≤ a * P.sign y}
  set O := P.joinedPart a W
  have hOV : O ⊆ V \ W := P.joinedPart_subset a W
  have hWc : IsCompact W :=
    P.isCompact_edge.of_isClosed_subset hW.2.1 fun y hy => (hW.1 hy).1
  by_contra hno
  have hcon : ∀ p ∈ W, ¬ ∀ᶠ y in 𝓝[{y ∈ P.edge | a * (φ y).im < 0}] p, y ∈ O :=
    fun p hp h => hno ⟨p, hp, h⟩
  -- no circle in the band
  have hfib : ∀ y ∈ P.sutures, ∀ t ∈ Icc (-δ) δ, 0 ≤ a * t →
      (∀ r ∈ Icc (0 : ℝ) 1, e (y, r * t) ∉ W) → e (y, t) ∈ O := by
    intro y hy t ht hat hoff
    have hrt : ∀ r ∈ Icc (0 : ℝ) 1, r * t ∈ Icc (-δ) δ := fun r hr => abs_le.1 <| by
      rw [abs_mul, abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (abs_le.2 ht)
    have hl : JoinedIn (V \ W) y (e (y, t)) := by
      refine JoinedIn.ofLine (f := fun r => e (y, r * t))
        (hb.chart.continuousOn.comp (by fun_prop) fun r hr => mk_mem_prod hy (hrt r hr)) ?_ ?_ ?_
      · simp [hb.chart.zero y hy]
      · simp
      · rintro _ ⟨r, hr, rfl⟩
        refine ⟨⟨(hb.chart.bijOn.mapsTo (mk_mem_prod hy (hrt r hr))).1, ?_⟩, hoff r hr⟩
        rw [hb.chart.sign y hy _ (hrt r hr), mul_left_comm]
        exact mul_nonneg hr.1 hat
    exact ⟨y, hy, hl.symm⟩
  have hfar : ∀ p ∈ W, δ / 2 < |P.sign p| := by
    intro q hq
    by_contra hqb
    obtain ⟨p, hp, hmin⟩ := hWc.exists_isMinOn hne P.continuous_sign.abs.continuousOn
    have hp2 : |P.sign p| ≤ δ / 2 := (hmin hq).trans (not_lt.1 hqb)
    have hpδ : |P.sign p| ≤ δ := hp2.trans (by linarith [hb.pos])
    obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hb.chart.bijOn.surjOn
      (show p ∈ {x | x ∈ P.edge ∧ |P.sign x| ≤ δ} from ⟨(hW.1 hp).1, hpδ⟩)
    have hst : P.sign (e (y, t)) = t := hb.chart.sign y hy t ht
    have hat : 0 < a * t := hst ▸ hpos _ hp
    obtain ⟨B, hBo, hpB, -, hzero, hside⟩ := hφ.exists_sideBox hW hpos hp
    obtain ⟨U, hUc, hUm, -, -, -, -, hUv⟩ := hb.band y hy
    set g : ℝ → ℝ := fun r => 2 * π * (U (r * t) - U t)
    have hrt : ∀ r ∈ Icc (0 : ℝ) 1, r * t ∈ Icc (-δ) δ := fun r hr => abs_le.1 <| by
      rw [abs_mul, abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (abs_le.2 ht)
    have hgv : ∀ r ∈ Icc (0 : ℝ) 1, φ (e (y, r * t)) = (Circle.exp (g r) : ℂ) := fun r hr => by
      have h1 : φ y * (Circle.exp (2 * π * U t) : ℂ) = 1 :=
        ((hUv y (mem_connectedComponentIn hy) t ht).symm.trans (hW.1 hp).2)
      rw [hUv y (mem_connectedComponentIn hy) _ (hrt r hr),
        show g r = 2 * π * U (r * t) - 2 * π * U t by simp only [g]; ring, Circle.exp_sub,
        Circle.coe_div, eq_div_iff (Circle.coe_ne_zero _), mul_right_comm, h1, one_mul]
    have hgc : ContinuousOn g (Icc 0 1) :=
      continuousOn_const.mul ((hUc.comp (by fun_prop) hrt).sub continuousOn_const)
    have hag : ∀ r ∈ Icc (0 : ℝ) 1, a * g r ≤ 0 := fun r hr => by
      have h1 : (0 : ℝ) ≤ 2 * π := by positivity
      rcases ha with rfl | rfl
      · have h2 := hUm (hrt r hr) ht (mul_le_of_le_one_left (by linarith) hr.2)
        simp only [g, one_mul]
        nlinarith
      · have h2 := hUm ht (hrt r hr) (le_mul_of_le_one_left (by linarith) hr.2)
        simp only [g]
        nlinarith
    have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), e (y, r * t) ∈ B ∧ r ∈ Ico (0 : ℝ) 1 ∧ |g r| < π := by
      have hI : Ico (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ico_mem_nhdsLT zero_lt_one
      have hmem : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 1 := by
        rw [nhdsWithin_le_iff]
        exact mem_of_superset hI Ico_subset_Icc_self
      have h1 : Tendsto (fun r => e (y, r * t)) (𝓝[<] 1) (𝓝 (e (y, t))) := by
        have hc := (hb.chart.continuousOn.comp
          (show ContinuousOn (fun r : ℝ => (y, r * t)) (Icc 0 1) by fun_prop)
          fun r hr => mk_mem_prod hy (hrt r hr)) 1 ⟨zero_le_one, le_rfl⟩
        simpa [ContinuousWithinAt, Function.comp_def] using hc.tendsto.mono_left hmem
      have h2 : Tendsto g (𝓝[<] 1) (𝓝 0) := by
        have hc := (hgc 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left hmem
        rwa [show g 1 = 0 by simp [g]] at hc
      refine (h1.eventually (hBo.mem_nhds hpB)).and (Eventually.and hI ?_)
      filter_upwards [h2.eventually (ball_mem_nhds (0 : ℝ) pi_pos)] with r hr
      simpa using hr
    obtain ⟨r, hrB, hr, hgr⟩ := hev.exists
    have hoff : ∀ u ∈ Icc (0 : ℝ) 1, e (y, u * (r * t)) ∉ W := fun u hu hmem => by
      have h1 : |u * (r * t)| < |t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg hr.1, ← mul_assoc]
        have : 0 < |t| := abs_pos.2 fun h0 => by rw [h0, mul_zero] at hat; exact lt_irrefl _ hat
        have hur : u * r < 1 := (mul_le_of_le_one_left hr.1 hu.2).trans_lt hr.2
        nlinarith
      have h2 := hmin hmem
      simp only [mem_ofPred_eq, hst] at h2
      rw [hb.chart.sign y hy _ (by
        rw [← mul_assoc]; exact hrt _ ⟨mul_nonneg hu.1 hr.1, by nlinarith [hu.2, hr.2, hu.1]⟩)] at h2
      linarith
    have hrO : e (y, r * t) ∈ O := hfib y hy _ (hrt r (Ico_subset_Icc_self hr))
      (by rw [mul_left_comm]; exact mul_nonneg hr.1 hat.le) hoff
    have hedge := (hb.chart.bijOn.mapsTo (mk_mem_prod hy (hrt r (Ico_subset_Icc_self hr)))).1
    have him : a * (φ (e (y, r * t))).im < 0 := by
      rw [hgv r (Ico_subset_Icc_self hr), Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      have hne0 : g r ≠ 0 := fun h0 => by
        refine (hOV hrO).2 ((hzero _ ⟨hrB, hedge⟩).2 ?_)
        rw [hgv r (Ico_subset_Icc_self hr), h0]
        simp
      obtain ⟨hl, hu⟩ := abs_lt.1 hgr
      rcases ha with rfl | rfl
      · have := sin_neg_of_neg_of_neg_pi_lt
          (lt_of_le_of_ne (by simpa using hag r (Ico_subset_Icc_self hr)) hne0) hl
        linarith
      · have h' := hag r (Ico_subset_Icc_self hr)
        have := sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne (by linarith) (Ne.symm hne0)) hu
        linarith
    obtain ⟨hj, -⟩ := hside (-a) (by rcases ha with rfl | rfl <;> norm_num)
    refine hcon _ hp (eventually_nhdsWithin_iff.2 ?_)
    filter_upwards [hBo.mem_nhds hpB] with w hw hwa
    exact hj _ ⟨hrB, hedge, by linarith⟩ w ⟨hw, hwa.1, by linarith [hwa.2]⟩ hrO
  -- off the band: the part that is not joined to the sutures
  have hband : ∀ w ∈ V, |P.sign w| ≤ δ / 2 → w ∈ O := by
    intro w hw hws
    obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hb.chart.bijOn.surjOn
      (show w ∈ {x | x ∈ P.edge ∧ |P.sign x| ≤ δ} from
        ⟨hw.1, hws.trans (by linarith [hb.pos])⟩)
    have hst : P.sign (e (y, t)) = t := hb.chart.sign y hy t ht
    refine hfib y hy t ht (hst ▸ hw.2) fun r hr hmem => ?_
    have h2 := hfar _ hmem
    rw [hb.chart.sign y hy _ (abs_le.1 <| by
      rw [abs_mul, abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (abs_le.2 ht)), abs_mul,
      abs_of_nonneg hr.1] at h2
    rw [hst] at hws
    nlinarith [abs_nonneg t, hr.2]
  set Z := P.cutOffPart a W
  have hZs : ∀ w ∈ Z, δ / 2 < |P.sign w| := fun w hw => by
    by_contra hcl
    exact hw.2 (subset_closure (hband w hw.1 (not_lt.1 hcl)))
  have hhalf : ∀ p ∈ W, ∃ B, IsOpen B ∧ p ∈ B ∧ (∀ y ∈ B ∩ P.edge, y ∈ W ↔ (φ y).im = 0) ∧
      (∀ y ∈ B ∩ P.edge, 0 < -a * (φ y).im → y ∈ Z) ∧
      (∃ y ∈ B ∩ P.edge, 0 < -a * (φ y).im) ∧
      (p ∈ closure O → ∀ y ∈ B ∩ P.edge, -a * (φ y).im ≤ 0 → y ∈ closure O) := fun p hp =>
    hφ.exists_cutOffHalves hW hpos (by rcases ha with rfl | rfl <;> norm_num) hp (by
      rw [show {y ∈ P.edge | 0 < -a * (φ y).im} = {y ∈ P.edge | a * (φ y).im < 0} from
        Set.ext fun y => and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩]
      exact hcon p hp)
  have hborder : closure Z \ Z ⊆ W := closure_cutOffPart_diff_subset ha hW hpos
  have hZne : Z.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    obtain ⟨B, -, -, -, hminus, ⟨y, hy, hy'⟩, -⟩ := hhalf p hp
    exact ⟨y, hminus y hy hy'⟩
  refine hb.cleared Z (fun w hw => ⟨hw.1.1, by linarith [hZs w hw, hb.pos]⟩) (-a)
    (fun w hw => nhdsWithin_mono w (fun y hy => hy.1)
      (cutOffPart_mem_nhdsWithin hw (pos_of_mem_cutOffPart ha hW hpos hw)))
    (closure_cutOffPart_diff_nonempty ha hW hpos hE hZne)
    (fun p hp => hfar p (hborder hp)) fun p hp => ⟨(hW.1 (hborder hp)).2, ?_⟩
  obtain ⟨B, hBo, hpB, -, hminus, -, hplus⟩ := hhalf p (hborder hp)
  have hpO : p ∈ closure O := by
    by_contra hcl
    exact hp.2 ⟨closure_minimal sdiff_subset (P.isCompact_edge.isClosed.inter
      (isClosed_le continuous_const (P.continuous_sign.const_mul a))) hp.1, hcl⟩
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [hBo.mem_nhds hpB] with y hy hyR
  refine ⟨fun hyZ => ?_, fun h => hminus y ⟨hy, hyR.1⟩ h⟩
  by_contra hcl
  exact hyZ.2 (hplus hpO y ⟨hy, hyR.1⟩ (not_lt.1 hcl))

end Canon.Sutured.Piece
