/-
Linking integrals of smooth curves that stay near integer polygons.
-/
import Canon.Lemmas.Knot.PolygonChain.Linking
import Canon.Lemmas.Knot.PolygonChain.Class
import Canon.Lemmas.Diagram.PolygonSmooth
import Canon.Lemmas.Knot.Mollify
import Canon.Lemmas.Knot.LinkingJump
import Canon.Lemmas.Knot.PushoffLinkingNumber

/-!
# Linking integrals near polygons

A closed curve runs in a list of convex sets round the edges of a polygon if, for some break
points, it stays in the sets in turn.  It is joined inside them to a curve that moves smoothly
along the polygon and stands still at the vertices.  So two curves in such sets round two
apart integer polygons have the linking integral given by the signs of the crossings.

## Main definitions and results

* `FarFloer.HaydenSundberg.stair`, `FarFloer.HaydenSundberg.stepCurve`.
* `FarFloer.HaydenSundberg.RunsIn`.
* `FarFloer.HaydenSundberg.linkingIntegral_eq_crossingSum_of_runsIn`.
-/

open Set Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- One step up in each unit interval, made between the places `a` and `b` of the interval. -/
def stair (a b x : ℝ) : ℝ :=
  ⌊x⌋ + Real.smoothTransition ((Int.fract x - a) / (b - a))

/-- The staircase rises by one in each period. -/
theorem stair_add_one (a b x : ℝ) : stair a b (x + 1) = stair a b x + 1 := by
  simp only [stair, Int.floor_add_one, Int.fract_add_one]
  push_cast
  ring

/-- Inside the first period the staircase is the step alone. -/
theorem stair_of_mem {a b x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    stair a b x = Real.smoothTransition ((x - a) / (b - a)) := by
  have h : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.2 hx
  simp [stair, Int.fract, h]

/-- The staircase is smooth in the places and the parameter. -/
theorem contDiffAt_stair {p : ℝ × ℝ × ℝ} (ha : 0 < p.1) (hab : p.1 < p.2.1) (hb : p.2.1 < 1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => stair q.1 q.2.1 q.2.2) p := by
  set n := ⌊p.2.2⌋ with hn
  have hx := continuous_snd.comp (continuous_snd (X := ℝ) (Y := ℝ × ℝ))
  have hbc := continuous_fst.comp (continuous_snd (X := ℝ) (Y := ℝ × ℝ))
  by_cases hint : (n : ℝ) = p.2.2
  · have e1 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, q.2.2 - (n : ℝ) < q.1 :=
      (hx.sub continuous_const).continuousAt.eventually_lt continuous_fst.continuousAt
        (by show p.2.2 - (n : ℝ) < p.1; linarith)
    have e2 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, (n : ℝ) - q.2.2 < 1 - q.2.1 :=
      (continuous_const.sub hx).continuousAt.eventually_lt
        (continuous_const.sub hbc).continuousAt
        (by show (n : ℝ) - p.2.2 < 1 - p.2.1; linarith)
    have e3 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, q.1 < q.2.1 :=
      continuous_fst.continuousAt.eventually_lt hbc.continuousAt hab
    have e4 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, 0 < q.1 :=
      continuousAt_const.eventually_lt continuous_fst.continuousAt ha
    have e5 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, q.2.1 < 1 :=
      hbc.continuousAt.eventually_lt continuousAt_const hb
    refine (contDiffAt_const (c := (n : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e1, e2, e3, e4, e5] with q h1 h2 h3 h4 h5
    rcases le_or_gt (n : ℝ) q.2.2 with h | h
    · have hf : ⌊q.2.2⌋ = n := Int.floor_eq_iff.2 ⟨h, by linarith⟩
      rw [stair, Int.fract, hf, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), add_zero]
    · have hf : ⌊q.2.2⌋ = n - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by
        push_cast; linarith⟩
      rw [stair, Int.fract, hf, Real.smoothTransition.one_of_one_le (by
        rw [one_le_div (by linarith)]
        push_cast
        linarith)]
      push_cast
      ring
  · have hlt : (n : ℝ) < p.2.2 := lt_of_le_of_ne (Int.floor_le _) hint
    have hev : ∀ᶠ q in 𝓝 p, q.2.2 ∈ Ioo (n : ℝ) (n + 1) :=
      (isOpen_Ioo.preimage hx).mem_nhds ⟨hlt, Int.lt_floor_add_one _⟩
    have hsm : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
        (n : ℝ) + Real.smoothTransition ((q.2.2 - n - q.1) / (q.2.1 - q.1))) p :=
      contDiffAt_const.add (Real.smoothTransition.contDiff.contDiffAt.comp p
        ((((contDiff_snd.comp contDiff_snd).sub contDiff_const).sub contDiff_fst).contDiffAt.div
          ((contDiff_fst.comp contDiff_snd).sub contDiff_fst).contDiffAt
          (sub_ne_zero.2 hab.ne')))
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [hev] with q hq
    have hf : ⌊q.2.2⌋ = n := Int.floor_eq_iff.2 ⟨hq.1.le, hq.2⟩
    rw [stair, Int.fract, hf]

/-- Where the step on the interval number `k` begins, as a part of the period. -/
def stepStart (e : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((2 * e k + e (k + 1)) / 3 - e 0) / (2 * Real.pi)

/-- Where it ends. -/
def stepEnd (e : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((e k + 2 * e (k + 1)) / 3 - e 0) / (2 * Real.pi)

/-- The closed curve that runs along a polygon of `N` edges, one edge in the middle of each
interval between break points. -/
def stepCurve (N : ℕ) (v : ℕ → E3) (e : ℕ → ℝ) (t : ℝ) : E3 :=
  v 0 + ∑ k ∈ Finset.range N,
    stair (stepStart e k) (stepEnd e k) ((t - e 0) / (2 * Real.pi)) • (v (k + 1) - v k)

/-- Break points of one period. -/
def IsBreaks (N : ℕ) (e : ℕ → ℝ) : Prop :=
  0 < N ∧ (∀ k < N, e k < e (k + 1)) ∧ e N = e 0 + 2 * Real.pi

namespace IsBreaks

variable {N : ℕ} {e : ℕ → ℝ}

/-- Break points increase. -/
theorem mono (h : IsBreaks N e) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : e i ≤ e j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.2.1 j (by omega)).le

/-- The places of the steps lie inside the period, in order. -/
theorem step_mem (h : IsBreaks N e) {k : ℕ} (hk : k < N) :
    0 < stepStart e k ∧ stepStart e k < stepEnd e k ∧ stepEnd e k < 1 := by
  have h1 := h.mono (Nat.zero_le k) hk.le
  have h2 := h.mono (Nat.succ_le_of_lt hk) le_rfl
  have h3 := h.2.1 k hk
  have h4 := h.2.2
  have hπ := Real.two_pi_pos
  simp only [stepStart, stepEnd]
  refine ⟨div_pos (by linarith) hπ, div_lt_div_of_pos_right (by linarith) hπ, ?_⟩
  rw [div_lt_one hπ]
  linarith

/-- A combination of break points gives break points. -/
theorem combine {e' : ℕ → ℝ} (h : IsBreaks N e) (h' : IsBreaks N e') {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsBreaks N fun k => (1 - u) * e k + u * e' k := by
  refine ⟨h.1, fun k hk => ?_, by simp only [h.2.2, h'.2.2]; ring⟩
  have h1 := h.2.1 k hk
  have h2 := h'.2.1 k hk
  rcases hu.2.lt_or_eq with hlt | rfl
  · nlinarith [mul_nonneg hu.1 (sub_nonneg.2 h2.le)]
  · linarith

/-- Every parameter is, up to periods, in one of the intervals. -/
theorem exists_interval (h : IsBreaks N e) (t : ℝ) :
    ∃ (k : ℕ) (m : ℤ), k < N ∧ t - m • (2 * Real.pi) ∈ Ico (e k) (e (k + 1)) := by
  have hm := toIcoMod_mem_Ico Real.two_pi_pos (e 0) t
  rw [← h.2.2] at hm
  set x := toIcoMod Real.two_pi_pos (e 0) t with hx
  have hex : ∃ k, x < e (k + 1) := ⟨N - 1, by rw [Nat.sub_add_cancel h.1]; exact hm.2⟩
  classical
  refine ⟨Nat.find hex, toIcoDiv Real.two_pi_pos (e 0) t, ?_, ?_, Nat.find_spec hex⟩
  · have := Nat.find_le (h := hex) (n := N - 1) (by rw [Nat.sub_add_cancel h.1]; exact hm.2)
    have := h.1
    omega
  · show e (Nat.find hex) ≤ x
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0]
      exact hm.1
    · have := Nat.find_min hex (Nat.sub_lt h0 one_pos)
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0.ne')] at this
      exact not_lt.1 this

end IsBreaks

variable {N : ℕ} {v : ℕ → E3} {e : ℕ → ℝ}

/-- The stepped curve of a closed polygon has period `2π`. -/
theorem periodic_stepCurve (hv : v N = v 0) :
    Function.Periodic (stepCurve N v e) (2 * Real.pi) := fun t => by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : (t + 2 * Real.pi - e 0) / (2 * Real.pi) = (t - e 0) / (2 * Real.pi) + 1 := by
    field_simp
    ring
  simp only [stepCurve, h1, stair_add_one, add_smul, one_smul, Finset.sum_add_distrib,
    Finset.sum_range_sub, hv, sub_self, add_zero]

/-- The stepped curve is smooth in break points moved smoothly and the parameter. -/
theorem contDiff_stepCurve (E : ℝ → ℕ → ℝ) (hE : ∀ k, ContDiff ℝ ∞ fun u => E u k)
    (h : ∀ u, IsBreaks N (E u)) (v : ℕ → E3) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => stepCurve N v (E p.1) p.2 := by
  refine contDiff_const.add (ContDiff.sum fun k hk => ?_)
  suffices hst : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      stair (stepStart (E p.1) k) (stepEnd (E p.1) k) ((p.2 - E p.1 0) / (2 * Real.pi)) from
    hst.smul contDiff_const
  have hek : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => E p.1 j := fun j => (hE j).comp contDiff_fst
  have hin : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (stepStart (E p.1) k, stepEnd (E p.1) k, (p.2 - E p.1 0) / (2 * Real.pi)) :=
    (((((contDiff_const.mul (hek k)).add (hek (k + 1))).div_const _).sub (hek 0)).div_const
      _).prodMk
      ((((((hek k).add (contDiff_const.mul (hek (k + 1)))).div_const _).sub (hek 0)).div_const
        _).prodMk ((contDiff_snd.sub (hek 0)).div_const _))
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  obtain ⟨h1, h2, h3⟩ := (h p.1).step_mem (Finset.mem_range.1 hk)
  exact (contDiffAt_stair (p := (stepStart (E p.1) k, stepEnd (E p.1) k,
    (p.2 - E p.1 0) / (2 * Real.pi))) h1 h2 h3).comp p hin.contDiffAt

/-- On each interval the stepped curve lies on the edge. -/
theorem stepCurve_mem_segment (he : IsBreaks N e) (hv : v N = v 0) {k : ℕ} (hk : k < N) {t : ℝ}
    (ht : t ∈ Icc (e k) (e (k + 1))) : stepCurve N v e t ∈ segment ℝ (v k) (v (k + 1)) := by
  have hπ := Real.two_pi_pos
  rcases lt_or_eq_of_le (ht.2.trans (he.mono (Nat.succ_le_of_lt hk) le_rfl)) with hlt | heq
  · have hx : (t - e 0) / (2 * Real.pi) ∈ Ico (0 : ℝ) 1 := by
      have := he.mono (Nat.zero_le k) hk.le
      refine ⟨div_nonneg (by linarith [ht.1]) hπ.le, ?_⟩
      rw [div_lt_one hπ]
      linarith [he.2.2]
    set x := (t - e 0) / (2 * Real.pi) with hxdef
    set c : ℕ → ℝ := fun j => stair (stepStart e j) (stepEnd e j) x with hc
    have hbelow : ∀ j < k, c j = 1 := fun j hj => by
      obtain ⟨-, h2, -⟩ := he.step_mem (hj.trans hk)
      simp only [hc, stair_of_mem hx]
      refine Real.smoothTransition.one_of_one_le ?_
      rw [one_le_div (by linarith), sub_le_sub_iff_right, hxdef, stepEnd]
      refine div_le_div_of_nonneg_right ?_ hπ.le
      linarith [he.2.1 j (hj.trans hk), he.mono (Nat.succ_le_of_lt hj) hk.le, ht.1]
    have habove : ∀ j ∈ Finset.Ico (k + 1) N, c j = 0 := fun j hj => by
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
      obtain ⟨-, h2, -⟩ := he.step_mem hj2
      simp only [hc, stair_of_mem hx]
      refine Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
      rw [sub_nonpos, hxdef, stepStart]
      refine div_le_div_of_nonneg_right ?_ hπ.le
      linarith [he.2.1 j hj2, he.mono hj1 hj2.le, ht.2]
    have hsum : stepCurve N v e t = v k + c k • (v (k + 1) - v k) := by
      have h1 : ∑ j ∈ Finset.range k, c j • (v (j + 1) - v j) = v k - v 0 := by
        rw [← Finset.sum_range_sub]
        exact Finset.sum_congr rfl fun j hj => by rw [hbelow j (Finset.mem_range.1 hj), one_smul]
      have h2 : ∑ j ∈ Finset.Ico (k + 1) N, c j • (v (j + 1) - v j) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [habove j hj, zero_smul]
      show v 0 + ∑ j ∈ Finset.range N, c j • (v (j + 1) - v j) = _
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hk), Finset.sum_range_succ, h1, h2]
      abel
    rw [hsum, segment_eq_image']
    refine ⟨c k, ?_, rfl⟩
    simp only [hc, stair_of_mem hx]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · obtain rfl : N = k + 1 := by
      by_contra hne
      have h1 := he.2.1 (k + 1) (by omega)
      have h2 := he.mono (show k + 1 + 1 ≤ N by omega) le_rfl
      linarith [ht.2]
    have h1 : (t - e 0) / (2 * Real.pi) = 1 := by
      rw [heq, he.2.2, add_sub_cancel_left, div_self hπ.ne']
    have h2 : ∀ j ∈ Finset.range (k + 1),
        stair (stepStart e j) (stepEnd e j) ((t - e 0) / (2 * Real.pi)) • (v (j + 1) - v j) =
          v (j + 1) - v j := fun j hj => by
      obtain ⟨h0, h2, -⟩ := he.step_mem (Finset.mem_range.1 hj)
      rw [h1, stair]
      simp [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : -stepStart e j ≤ 0)
          (sub_nonneg.2 h2.le))]
    rw [stepCurve, Finset.sum_congr rfl h2, Finset.sum_range_sub, add_sub_cancel]
    exact right_mem_segment ℝ _ _

/-- A closed curve that stays in turn in the sets `C k`, for some break points. -/
def RunsIn (N : ℕ) (C : ℕ → Set E3) (e : ℕ → ℝ) (γ : ℝ → E3) : Prop :=
  IsBreaks N e ∧ ∀ k < N, ∀ t ∈ Icc (e k) (e (k + 1)), γ t ∈ C k

namespace RunsIn

variable {C : ℕ → Set E3} {γ γ' : ℝ → E3}

/-- The stepped curve runs in convex sets that hold the ends of their edges. -/
theorem stepCurve (he : IsBreaks N e) (hv : v N = v 0)
    (hC : ∀ k < N, Convex ℝ (C k) ∧ v k ∈ C k ∧ v (k + 1) ∈ C k) :
    RunsIn N C e (stepCurve N v e) :=
  ⟨he, fun k hk _ ht =>
    (hC k hk).1.segment_subset (hC k hk).2.1 (hC k hk).2.2 (stepCurve_mem_segment he hv hk ht)⟩

/-- Combinations of curves in convex sets with the same break points run in them. -/
theorem combine (hC : ∀ k < N, Convex ℝ (C k)) (h : RunsIn N C e γ) (h' : RunsIn N C e γ')
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : RunsIn N C e fun t => (1 - u) • γ t + u • γ' t :=
  ⟨h.1, fun k hk t ht =>
    hC k hk (h.2 k hk t ht) (h'.2 k hk t ht) (sub_nonneg.2 hu.2) hu.1 (by ring)⟩

/-- A periodic curve in the sets is in one of them at every parameter. -/
theorem exists_mem (h : RunsIn N C e γ) (hper : Function.Periodic γ (2 * Real.pi)) (t : ℝ) :
    ∃ k < N, γ t ∈ C k := by
  obtain ⟨k, m, hk, hm⟩ := h.1.exists_interval t
  exact ⟨k, hk, hper.sub_zsmul_eq m ▸ h.2 k hk _ (Ico_subset_Icc_self hm)⟩

variable {M : ℕ} {D : ℕ → Set E3} {w : ℕ → E3} {e' f f' : ℕ → ℝ} {α β α' β' : ℝ → E3}

/-- Curves in disjoint sets do not meet. -/
theorem ne (hα : RunsIn N C e α) (hβ : RunsIn M D f β)
    (hpα : Function.Periodic α (2 * Real.pi)) (hpβ : Function.Periodic β (2 * Real.pi))
    (hd : ∀ j < N, ∀ k < M, Disjoint (C j) (D k)) (s t : ℝ) : α s ≠ β t := fun he => by
  obtain ⟨j, hj, hjs⟩ := hα.exists_mem hpα s
  obtain ⟨k, hk, hkt⟩ := hβ.exists_mem hpβ t
  exact Set.disjoint_left.1 (hd j hj k hk) hjs (he ▸ hkt)

/-- A pair of curves in disjoint convex sets has the linking integral of the stepped curves. -/
theorem linkingIntegral_eq_stepCurve (hα : RunsIn N C e α) (hβ : RunsIn M D f β)
    (hcα : ContDiff ℝ 2 α) (hcβ : ContDiff ℝ 2 β) (hpα : Function.Periodic α (2 * Real.pi))
    (hpβ : Function.Periodic β (2 * Real.pi)) (hv : v N = v 0) (hw : w M = w 0)
    (hC : ∀ k < N, Convex ℝ (C k) ∧ v k ∈ C k ∧ v (k + 1) ∈ C k)
    (hD : ∀ k < M, Convex ℝ (D k) ∧ w k ∈ D k ∧ w (k + 1) ∈ D k)
    (hd : ∀ j < N, ∀ k < M, Disjoint (C j) (D k)) :
    Knot.linkingIntegral α β =
      Knot.linkingIntegral (HaydenSundberg.stepCurve N v e) (HaydenSundberg.stepCurve M w f) := by
  have hsa : ContDiff ℝ 2 (HaydenSundberg.stepCurve N v e) :=
    ((contDiff_stepCurve (fun _ => e) (fun _ => contDiff_const) (fun _ => hα.1) v).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), t))).of_le
      ENat.LEInfty.out
  have hsb : ContDiff ℝ 2 (HaydenSundberg.stepCurve M w f) :=
    ((contDiff_stepCurve (fun _ => f) (fun _ => contDiff_const) (fun _ => hβ.1) w).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), t))).of_le
      ENat.LEInfty.out
  have hσ : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hu : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hperu : ∀ {γ γ' : ℝ → E3}, Function.Periodic γ (2 * Real.pi) →
      Function.Periodic γ' (2 * Real.pi) → ∀ u : ℝ,
      Function.Periodic (fun t => (1 - u) • γ t + u • γ' t) (2 * Real.pi) :=
    fun h h' u t => by simp only [h t, h' t]
  have key := Knot.linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u t => (1 - Real.smoothTransition u) • α t +
      Real.smoothTransition u • HaydenSundberg.stepCurve N v e t)
    (g₂ := fun u t => (1 - Real.smoothTransition u) • β t +
      Real.smoothTransition u • HaydenSundberg.stepCurve M w f t)
    (((contDiff_const.sub hσ).smul (hcα.comp contDiff_snd)).add
      (hσ.smul (hsa.comp contDiff_snd)))
    (((contDiff_const.sub hσ).smul (hcβ.comp contDiff_snd)).add
      (hσ.smul (hsb.comp contDiff_snd)))
    (fun u => hperu hpα (periodic_stepCurve hv) _) (fun u => hperu hpβ (periodic_stepCurve hw) _)
    (fun u => (hα.combine (fun k hk => (hC k hk).1) (RunsIn.stepCurve hα.1 hv hC) (hu u)).ne
      (hβ.combine (fun k hk => (hD k hk).1) (RunsIn.stepCurve hβ.1 hw hD) (hu u))
      (hperu hpα (periodic_stepCurve hv) _) (hperu hpβ (periodic_stepCurve hw) _) hd) 0 1
  simpa [Real.smoothTransition.zero, Real.smoothTransition.one] using key

/-- The linking integral of stepped curves of disjoint polygons does not see the break points. -/
theorem linkingIntegral_stepCurve_eq (he : IsBreaks N e) (he' : IsBreaks N e')
    (hf : IsBreaks M f) (hf' : IsBreaks M f') (hv : v N = v 0) (hw : w M = w 0)
    (hd : ∀ j < N, ∀ k < M,
      Disjoint (segment ℝ (v j) (v (j + 1))) (segment ℝ (w k) (w (k + 1)))) :
    Knot.linkingIntegral (HaydenSundberg.stepCurve N v e) (HaydenSundberg.stepCurve M w f) =
      Knot.linkingIntegral (HaydenSundberg.stepCurve N v e')
        (HaydenSundberg.stepCurve M w f') := by
  have hu : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hE : ∀ (a b : ℕ → ℝ) (k : ℕ), ContDiff ℝ ∞ fun u =>
      (1 - Real.smoothTransition u) * a k + Real.smoothTransition u * b k := fun a b k =>
    ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const)
  have hseg : ∀ {K : ℕ} {x : ℕ → E3}, ∀ k < K, Convex ℝ (segment ℝ (x k) (x (k + 1))) ∧
      x k ∈ segment ℝ (x k) (x (k + 1)) ∧ x (k + 1) ∈ segment ℝ (x k) (x (k + 1)) :=
    fun k _ => ⟨convex_segment _ _, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
  have key := Knot.linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u => HaydenSundberg.stepCurve N v fun k =>
      (1 - Real.smoothTransition u) * e k + Real.smoothTransition u * e' k)
    (g₂ := fun u => HaydenSundberg.stepCurve M w fun k =>
      (1 - Real.smoothTransition u) * f k + Real.smoothTransition u * f' k)
    ((contDiff_stepCurve _ (hE e e') (fun u => he.combine he' (hu u)) v).of_le ENat.LEInfty.out)
    ((contDiff_stepCurve _ (hE f f') (fun u => hf.combine hf' (hu u)) w).of_le ENat.LEInfty.out)
    (fun u => periodic_stepCurve hv) (fun u => periodic_stepCurve hw)
    (fun u => (RunsIn.stepCurve (he.combine he' (hu u)) hv hseg).ne
      (RunsIn.stepCurve (hf.combine hf' (hu u)) hw hseg) (periodic_stepCurve hv)
      (periodic_stepCurve hw) hd) 0 1
  simpa [Real.smoothTransition.zero, Real.smoothTransition.one] using key

end RunsIn

/-- The points within `r` of a segment form a convex set. -/
theorem convex_near_segment (a b : E3) (r : ℝ) :
    Convex ℝ {x : E3 | ∃ p ∈ segment ℝ a b, ‖x - p‖ ≤ r} := by
  rintro x ⟨p, hp, hpr⟩ y ⟨q, hq, hqr⟩ c d hc hd hcd
  refine ⟨c • p + d • q, convex_segment _ _ hp hq hc hd hcd, ?_⟩
  calc ‖c • x + d • y - (c • p + d • q)‖
      = ‖c • (x - p) + d • (y - q)‖ := by congr 1; module
    _ ≤ c * ‖x - p‖ + d * ‖y - q‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc, Real.norm_of_nonneg hd]
    _ ≤ c * r + d * r := add_le_add (mul_le_mul_of_nonneg_left hpr hc)
        (mul_le_mul_of_nonneg_left hqr hd)
    _ = r := by rw [← add_mul, hcd, one_mul]

/-- Finitely many pairs of disjoint segments have a gap. -/
theorem exists_gap {M : ℕ} {w : ℕ → E3} (hd : ∀ j < N, ∀ k < M,
    Disjoint (segment ℝ (v j) (v (j + 1))) (segment ℝ (w k) (w (k + 1)))) :
    ∃ r > 0, ∀ j < N, ∀ k < M, ∀ p ∈ segment ℝ (v j) (v (j + 1)),
      ∀ q ∈ segment ℝ (w k) (w (k + 1)), 2 * r < ‖p - q‖ := by
  have hc : ∀ (K : ℕ) (x : ℕ → E3),
      IsCompact (⋃ k ∈ Finset.range K, segment ℝ (x k) (x (k + 1))) := fun K x =>
    (Finset.range K).isCompact_biUnion fun k _ => by
      rw [segment_eq_image']
      exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hball⟩ := ((Set.disjoint_iUnion₂_left.2 fun j hj =>
    Set.disjoint_iUnion₂_right.2 fun k hk =>
      hd j (Finset.mem_range.1 hj) k (Finset.mem_range.1 hk)) :
    Disjoint (⋃ j ∈ Finset.range N, segment ℝ (v j) (v (j + 1)))
      (⋃ k ∈ Finset.range M, segment ℝ (w k) (w (k + 1)))).exists_thickenings (hc N v)
      (hc M w).isClosed
  refine ⟨δ / 4, by positivity, fun j hj k hk p hp q hq => ?_⟩
  by_contra hle
  have hmem : ∀ {K : ℕ} {x : ℕ → E3} {i : ℕ} {y : E3}, i < K → y ∈ segment ℝ (x i) (x (i + 1)) →
      ∀ {z : E3}, dist z y < δ →
      z ∈ Metric.thickening δ (⋃ k ∈ Finset.range K, segment ℝ (x k) (x (k + 1))) :=
    fun hi hy _ hz => Metric.mem_thickening_iff.2
      ⟨_, Set.mem_biUnion (Finset.mem_range.2 hi) hy, hz⟩
  exact Set.disjoint_left.1 hball (hmem hj hp (by simpa using hδ))
    (hmem hk hq (z := p) (by rw [dist_eq_norm]; linarith))

open Knot Knot.PolygonChain in
/-- The vertices of an integer polygon, repeated with its length as period. -/
def cyclicVertex (s : ℝ) (l : List Point) (k : ℕ) : E3 :=
  point s (l.getD (k % l.length) (0, 0, 0))

/-- The vertices close up. -/
theorem cyclicVertex_length (s : ℝ) (l : List Knot.PolygonChain.Point) :
    cyclicVertex s l l.length = cyclicVertex s l 0 := by
  simp [cyclicVertex]

open Knot Knot.PolygonChain in
/-- **Curves in disjoint convex sets round the edges of two integer polygons link as the crossings
of the polygons say.** -/
theorem linkingIntegral_eq_crossingSum_of_runsIn {s : ℝ} (hs : 0 < s) {A B : List Point}
    (hS : (polyLink 2 s [A, B]).Embedded) (hG : IsGeneric [A, B]) {C D : ℕ → Set E3}
    {e f : ℕ → ℝ} {α β : ℝ → E3} (hα : RunsIn A.length C e α) (hβ : RunsIn B.length D f β)
    (hcα : ContDiff ℝ 2 α) (hcβ : ContDiff ℝ 2 β) (hpα : Function.Periodic α (2 * Real.pi))
    (hpβ : Function.Periodic β (2 * Real.pi))
    (hC : ∀ k < A.length, Convex ℝ (C k) ∧ cyclicVertex s A k ∈ C k ∧
      cyclicVertex s A (k + 1) ∈ C k)
    (hD : ∀ k < B.length, Convex ℝ (D k) ∧ cyclicVertex s B k ∈ D k ∧
      cyclicVertex s B (k + 1) ∈ D k)
    (hd : ∀ j < A.length, ∀ k < B.length, Disjoint (C j) (D k)) :
    Knot.linkingIntegral α β = 4 * Real.pi * (crossingSum A B : ℤ) := by
  classical
  have hsd : ∀ j < A.length, ∀ k < B.length,
      Disjoint (segment ℝ (cyclicVertex s A j) (cyclicVertex s A (j + 1)))
        (segment ℝ (cyclicVertex s B k) (cyclicVertex s B (k + 1))) := fun j hj k hk =>
    (hd j hj k hk).mono ((hC j hj).1.segment_subset (hC j hj).2.1 (hC j hj).2.2)
      ((hD k hk).1.segment_subset (hD k hk).2.1 (hD k hk).2.2)
  obtain ⟨r, hr, hgap⟩ := exists_gap hsd
  let m : Fin 2 → ℕ := fun i => ([A, B].getD i []).length - 1
  have hlen : ∀ i : Fin 2, m i + 1 = ([A, B].getD i []).length := fun i => by
    have h3 := hS.three_le i
    simp only [polyLink, List.length_map] at h3
    simp only [m]
    omega
  let u : (i : Fin 2) → Fin (m i + 1) → E3 := fun i a =>
    cyclicVertex s ([A, B].getD i []) a
  have hof : (fun i => List.ofFn (u i)) = polyLink 2 s [A, B] := funext fun i => by
    refine List.ext_getElem (by simp [polyLink, hlen]) fun a h h' => ?_
    simp only [List.length_ofFn, hlen] at h
    simp only [u, cyclicVertex, polyLink, List.getElem_ofFn, List.getElem_map,
      Nat.mod_eq_of_lt h, List.getD_eq_getElem _ _ h]
  have hE : PolyLink.Embedded fun i => List.ofFn (u i) := hof.symm ▸ hS
  have hinj : ∀ i, Function.Injective (u i) := fun i =>
    List.nodup_ofFn.1 (hE.nodup i)
  have hv := Knot.injOn_polygonPoint hinj hE
  obtain ⟨ρ, hρ, ε, hε, H⟩ := Diagram.PD.exists_forall_isotopic_of_isNear_polygonLoop hv
  obtain ⟨δ, hδ, hloc⟩ := Diagram.exists_locDir_polygonLoop hv
  obtain ⟨M, hM⟩ := Link.exists_isNear (fun i => Diagram.continuous_polygonLoop (u i))
    (fun i => Diagram.polygonLoop_periodic (u i)) hδ (Diagram.polygonLoop_injective hv) hloc hρ
    (lt_min hε hr)
  have hR : IsRoundedBy (polyLink 2 s [A, B]) M := hof ▸
    isRoundedBy_ofFn hinj ⟨ρ, hρ, min ε r, lt_min hε hr, fun L' hL' =>
      H L' M (hL'.mono le_rfl (min_le_left _ _)) (hM.mono le_rfl (min_le_left _ _))⟩
  let N : Fin 2 → ℕ → Set E3 := fun i k => {x : E3 | ∃ p ∈ segment ℝ
    (cyclicVertex s ([A, B].getD i []) k) (cyclicVertex s ([A, B].getD i []) (k + 1)), ‖x - p‖ ≤ r}
  have hN : ∀ (i : Fin 2) (k : ℕ), Convex ℝ (N i k) ∧ cyclicVertex s ([A, B].getD i []) k ∈ N i k ∧
      cyclicVertex s ([A, B].getD i []) (k + 1) ∈ N i k := fun i k =>
    ⟨convex_near_segment _ _ r, ⟨_, left_mem_segment ℝ _ _, by simpa using hr.le⟩,
      ⟨_, right_mem_segment ℝ _ _, by simpa using hr.le⟩⟩
  have hruns : ∀ i : Fin 2, RunsIn ([A, B].getD i []).length (N i)
      (fun k => Diagram.polygonAngle (m i) (k : ℝ)) (M i) := fun i => by
    refine ⟨⟨by rw [← hlen]; exact Nat.succ_pos _,
      fun k _ => Diagram.polygonAngle_strictMono _ (by push_cast; linarith), ?_⟩,
      fun k hk t ht => ?_⟩
    · rw [← hlen]
      simp [Diagram.polygonAngle]
      field_simp
    · refine ⟨Diagram.polygonLoop (u i) t, ?_, (hM.1 i t).trans (min_le_right _ _)⟩
      obtain ⟨x, hx, rfl⟩ : ∃ x, x ∈ Icc (k : ℝ) (k + 1) ∧ t = Diagram.polygonAngle (m i) x := by
        refine ⟨t * ((m i : ℝ) + 1) / (2 * Real.pi), ?_, ?_⟩
        · have hπ := Real.two_pi_pos
          have h1 := ht.1
          have h2 := ht.2
          simp only [Diagram.polygonAngle] at h1 h2
          push_cast at h1 h2
          rw [mem_Icc, le_div_iff₀ hπ, div_le_iff₀ hπ]
          rw [div_le_iff₀ (by positivity)] at h1
          rw [le_div_iff₀ (by positivity)] at h2
          constructor <;> linarith
        · simp only [Diagram.polygonAngle]
          field_simp
      rw [Diagram.polygonLoop_polygonAngle, Diagram.polygonRun_eq]
      rw [hlen i |>.symm] at hk
      rcases hx.2.lt_or_eq with hlt | heq
      · have hedge : Diagram.polygonEdgeAt (m i) x = ⟨k, hk⟩ := by
          have h := Diagram.polygonEdgeAt_natCast_add (n := m i) ⟨k, hk⟩
            (s := x - k) ⟨by linarith [hx.1], by linarith⟩
          rwa [add_sub_cancel] at h
        rw [hedge, segment_eq_image_lineMap]
        refine ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩
        congr 1
        simp [u, cyclicVertex, Fin.val_add, hlen]
      · have hedge : Diagram.polygonEdgeAt (m i) x = ⟨k, hk⟩ + 1 := by
          have h := Diagram.polygonEdgeAt_natCast_add (n := m i) ⟨k, hk⟩
            (s := 0) ⟨le_rfl, one_pos⟩
          rw [add_zero] at h
          rw [heq, Diagram.polygonEdgeAt_add_one, h]
        rw [hedge, heq, show Int.fract ((k : ℝ) + 1) = 0 by simp, AffineMap.lineMap_apply_zero]
        convert right_mem_segment ℝ _ _ using 1
        simp [u, cyclicVertex, Fin.val_add, hlen]
  have hc : ∀ i, ContDiff ℝ 2 (M i) := fun i => (M.contDiff i).of_le ENat.LEInfty.out
  have hlA := cyclicVertex_length s A
  have hlB := cyclicVertex_length s B
  have hNd : ∀ j < A.length, ∀ k < B.length, Disjoint (N 0 j) (N 1 k) := fun j hj k hk =>
    Set.disjoint_left.2 fun x ⟨p, hp, hpr⟩ ⟨q, hq, hqr⟩ => by
      have h := hgap j hj k hk p hp q hq
      have := norm_sub_le_norm_sub_add_norm_sub p x q
      rw [norm_sub_rev x p] at hpr
      linarith
  have hM' : Knot.linkingIntegral (M 0) (M 1) = Knot.linkingIntegral
      (stepCurve A.length (cyclicVertex s A) fun k => Diagram.polygonAngle (m 0) k)
      (stepCurve B.length (cyclicVertex s B) fun k => Diagram.polygonAngle (m 1) k) :=
    (hruns 0).linkingIntegral_eq_stepCurve (hruns 1) (hc 0) (hc 1) (M.periodic 0) (M.periodic 1)
      hlA hlB (fun k _ => hN 0 k) (fun k _ => hN 1 k) hNd
  rw [hα.linkingIntegral_eq_stepCurve hβ hcα hcβ hpα hpβ hlA hlB hC hD hd,
    RunsIn.linkingIntegral_stepCurve_eq hα.1 (hruns 0).1 hβ.1 (hruns 1).1 hlA hlB hsd, ← hM',
    Link.linkingIntegral_eq_four_pi_mul_linkingNumber M (i := 0) (j := 1) (by decide),
    linkingNumber_eq_crossingSum (n := 2) (S := [A, B]) hs rfl hS hG hR (by decide)]
  rfl

end FarFloer.HaydenSundberg

end
