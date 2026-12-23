/-
Increasing functions that are smooth off a finite set.
-/
import Canon.Lemmas.Analysis.ReparamGluing

/-!
# Piecewise smooth increasing functions

An increasing function that is smooth with positive derivative off a finite set is made smooth near
this set.

## Main definitions

* `TangleB.IsPiecewiseDiffeo B φ`: the function `φ` is an increasing bijection of the line and
  smooth with positive derivative off the finite set `B`.

## Main results

* `Real.exists_contDiff_deriv_pos_of_piecewise`
* `TangleB.IsPiecewiseDiffeo.exists_isIncrDiffeo`: the same for increasing bijections.
* `TangleB.IsPiecewiseDiffeo.glue`: two such functions with one value at a point are glued there.
-/

open Set Filter Topology Function
open scoped ContDiff

namespace Real

/-- A strictly increasing function that is smooth with positive derivative off a finite set agrees,
away from this set, with a smooth function with positive derivative. -/
theorem exists_contDiff_deriv_pos_of_piecewise (B : Finset ℝ) : ∀ {φ : ℝ → ℝ}, StrictMono φ →
    (∀ z ∉ B, ContDiffAt ℝ ∞ φ z ∧ 0 < deriv φ z) → ∀ {ε : ℝ}, 0 < ε →
      ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ z, 0 < deriv ψ z) ∧
        ∀ z, (∀ b ∈ B, ε ≤ |z - b|) → ψ z = φ z := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    intro φ hφ h ε hε
    exact ⟨φ, contDiff_iff_contDiffAt.2 fun z => (h z (Finset.notMem_empty z)).1,
      fun z => (h z (Finset.notMem_empty z)).2, fun z _ => rfl⟩
  | insert b B hb ih =>
    intro φ hφ h ε hε
    obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.1 (B.finite_toSet.isClosed.isOpen_compl.mem_nhds
      (x := b) hb)
    obtain ⟨η, hη, hηδ, hηε⟩ : ∃ η > 0, η < δ ∧ η ≤ ε :=
      ⟨min (δ / 2) ε, by positivity, (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
    have hout : ∀ z ∈ Icc (b - η) (b + η), z ∉ B := fun z hz => by
      refine hδB (Metric.mem_ball.2 ?_)
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hz.1, hz.2]
    have hp : ∀ z ∈ Icc (b - η) (b + η), z ≠ b → z ∉ insert b B := fun z hz hne h => by
      rcases Finset.mem_insert.1 h with h | h
      exacts [hne h, hout z hz h]
    have hev : ∀ z ∉ insert b B, ∀ᶠ t in 𝓝 z, ContDiffAt ℝ ∞ φ t := fun z hz =>
      eventually_of_mem ((insert b B).finite_toSet.isClosed.isOpen_compl.mem_nhds hz)
        fun t ht => (h t ht).1
    have h1 := hp (b - η) ⟨le_rfl, by linarith⟩ (by linarith)
    have h2 := hp (b + η) ⟨by linarith, le_rfl⟩ (by linarith)
    obtain ⟨χ, hχ, hχd, hχp, hχq⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between
      (by linarith : b - η < b + η) (hev _ h1) (hev _ h2) (hφ (by linarith)) (h _ h1).2 (h _ h2).2
    have hχm := strictMono_of_deriv_pos hχd
    have e1 := hχp.self_of_nhds
    have e2 := hχq.self_of_nhds
    let φ₁ : ℝ → ℝ := fun z => if z ∈ Icc (b - η) (b + η) then χ z else φ z
    have hin : ∀ z ∈ Icc (b - η) (b + η), φ₁ z = χ z := fun z hz => if_pos hz
    have hnot : ∀ z ∉ Icc (b - η) (b + η), φ₁ z = φ z := fun z hz => if_neg hz
    have hev₁ : ∀ {z}, χ =ᶠ[𝓝 z] φ → φ₁ =ᶠ[𝓝 z] φ := fun {z} hz => by
      filter_upwards [hz] with t ht
      by_cases h : t ∈ Icc (b - η) (b + η)
      exacts [(hin t h).trans ht, hnot t h]
    have hφ₁ : StrictMono φ₁ := fun x y hxy => by
      by_cases hx : x ∈ Icc (b - η) (b + η) <;> by_cases hy : y ∈ Icc (b - η) (b + η)
      · rw [hin x hx, hin y hy]
        exact hχm hxy
      · have hy' : b + η < y := not_le.1 fun h => hy ⟨hx.1.trans hxy.le, h⟩
        rw [hin x hx, hnot y hy]
        exact (hχm.monotone hx.2).trans_lt (e2 ▸ hφ hy')
      · have hx' : x < b - η := not_le.1 fun h => hx ⟨h, hxy.le.trans hy.2⟩
        rw [hnot x hx, hin y hy]
        exact (hφ hx').trans_le (e1 ▸ hχm.monotone hy.1)
      · rw [hnot x hx, hnot y hy]
        exact hφ hxy
    obtain ⟨ψ, hψ, hψd, hψe⟩ := ih hφ₁ (fun z hz => by
      have h3 : ∀ {g : ℝ → ℝ}, φ₁ =ᶠ[𝓝 z] g → ContDiffAt ℝ ∞ g z → 0 < deriv g z →
          ContDiffAt ℝ ∞ φ₁ z ∧ 0 < deriv φ₁ z := fun he hg hg' =>
        ⟨hg.congr_of_eventuallyEq he, he.deriv_eq ▸ hg'⟩
      by_cases h4 : z ∈ Ioo (b - η) (b + η)
      · exact h3 (eventually_of_mem (Ioo_mem_nhds h4.1 h4.2) fun t ht => hin t ⟨ht.1.le, ht.2.le⟩)
          hχ.contDiffAt (hχd z)
      have h5 : φ₁ =ᶠ[𝓝 z] φ := by
        by_cases h5 : z ∈ Icc (b - η) (b + η)
        · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc h5 with rfl | rfl | h
          exacts [hev₁ hχp, hev₁ hχq, absurd h h4]
        · exact eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds h5) hnot
      have h6 : z ∉ insert b B := fun h => by
        rcases Finset.mem_insert.1 h with rfl | h
        exacts [h4 ⟨by linarith, by linarith⟩, hz h]
      exact h3 h5 (h z h6).1 (h z h6).2) hε
    refine ⟨ψ, hψ, hψd, fun z hz => ?_⟩
    rw [hψe z fun b' hb' => hz b' (Finset.mem_insert_of_mem hb')]
    by_cases h3 : z ∈ Icc (b - η) (b + η)
    · rw [hin z h3]
      have h4 := hηε.trans (hz b (Finset.mem_insert_self b B))
      rcases le_abs.1 h4 with h4 | h4
      · rwa [show z = b + η by linarith [h3.2]]
      · rwa [show z = b - η by linarith [h3.1]]
    · exact hnot z h3

end Real

namespace TangleB

/-- The function `φ` is an increasing bijection of the line which is smooth with positive derivative
off the finite set `B`. -/
structure IsPiecewiseDiffeo (B : Finset ℝ) (φ : ℝ → ℝ) : Prop where
  strictMono : StrictMono φ
  surjective : Surjective φ
  contDiffAt : ∀ z ∉ B, ContDiffAt ℝ ∞ φ z
  deriv_pos : ∀ z ∉ B, 0 < deriv φ z

variable {B B' : Finset ℝ} {φ ψ : ℝ → ℝ}

theorem IsIncrDiffeo.isPiecewiseDiffeo (h : IsIncrDiffeo φ) : IsPiecewiseDiffeo ∅ φ :=
  ⟨h.strictMono, h.surjective, fun _ _ => h.contDiff.contDiffAt, fun z _ => h.deriv_pos z⟩

/-- Increasing affine functions are diffeomorphisms of the line. -/
theorem isIncrDiffeo_affine {k : ℝ} (hk : 0 < k) (c : ℝ) : IsIncrDiffeo fun z => k * z + c :=
  ⟨(contDiff_const.mul contDiff_id).add contDiff_const, fun z => by simpa using hk,
    fun y => ⟨(y - c) / k, by field_simp; ring⟩⟩

namespace IsPiecewiseDiffeo

/-- An increasing bijection of the line that is smooth with positive derivative off a finite set
agrees, away from this set, with an increasing diffeomorphism. -/
theorem exists_isIncrDiffeo (h : IsPiecewiseDiffeo B φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℝ → ℝ, IsIncrDiffeo ψ ∧ ∀ z, (∀ b ∈ B, ε ≤ |z - b|) → ψ z = φ z := by
  obtain ⟨ψ, hψ, hψd, he⟩ := Real.exists_contDiff_deriv_pos_of_piecewise B h.strictMono
    (fun z hz => ⟨h.contDiffAt z hz, h.deriv_pos z hz⟩) hε
  refine ⟨ψ, ⟨hψ, hψd, fun y => ?_⟩, he⟩
  obtain ⟨z, rfl⟩ := h.surjective y
  obtain ⟨m, hm⟩ := B.finite_toSet.bddBelow
  obtain ⟨M, hM⟩ := B.finite_toSet.bddAbove
  refine mem_range_of_exists_le_of_exists_ge hψ.continuous ⟨min z (m - ε), ?_⟩ ⟨max z (M + ε), ?_⟩
  · rw [he _ fun b hb => le_abs.2 (Or.inr ?_)]
    · exact h.strictMono.monotone (min_le_left _ _)
    · linarith [hm hb, min_le_right z (m - ε)]
  · rw [he _ fun b hb => le_abs.2 (Or.inl ?_)]
    · exact h.strictMono.monotone (le_max_left _ _)
    · linarith [hM hb, le_max_right z (M + ε)]

/-- Two piecewise smooth increasing bijections with one value at a point are glued there. -/
theorem glue (h : IsPiecewiseDiffeo B φ) (h' : IsPiecewiseDiffeo B' ψ) {b : ℝ} (hb : φ b = ψ b) :
    IsPiecewiseDiffeo (insert b (B ∪ B')) fun z => if z ≤ b then φ z else ψ z := by
  have key : ∀ z ∉ insert b (B ∪ B'),
      ContDiffAt ℝ ∞ (fun z => if z ≤ b then φ z else ψ z) z ∧
        0 < deriv (fun z => if z ≤ b then φ z else ψ z) z := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
    obtain ⟨hz, hzB, hzB'⟩ := hz
    rcases lt_or_gt_of_ne hz with hz | hz
    · have e : (fun z => if z ≤ b then φ z else ψ z) =ᶠ[𝓝 z] φ :=
        eventually_of_mem (Iio_mem_nhds hz) fun t ht => if_pos (le_of_lt ht)
      exact ⟨(h.contDiffAt z hzB).congr_of_eventuallyEq e, e.deriv_eq ▸ h.deriv_pos z hzB⟩
    · have e : (fun z => if z ≤ b then φ z else ψ z) =ᶠ[𝓝 z] ψ :=
        eventually_of_mem (Ioi_mem_nhds hz) fun t ht => if_neg (not_le.2 ht)
      exact ⟨(h'.contDiffAt z hzB').congr_of_eventuallyEq e, e.deriv_eq ▸ h'.deriv_pos z hzB'⟩
  refine ⟨fun x y hxy => ?_, fun y => ?_, fun z hz => (key z hz).1, fun z hz => (key z hz).2⟩
  · by_cases hy : y ≤ b
    · simp only [if_pos hy, if_pos (hxy.le.trans hy)]
      exact h.strictMono hxy
    · by_cases hx : x ≤ b
      · simp only [if_pos hx, if_neg hy]
        exact (h.strictMono.monotone hx).trans_lt (hb ▸ h'.strictMono (not_le.1 hy))
      · simp only [if_neg hx, if_neg hy]
        exact h'.strictMono hxy
  · rcases le_total y (φ b) with hy | hy
    · obtain ⟨z, rfl⟩ := h.surjective y
      exact ⟨z, if_pos (h.strictMono.le_iff_le.1 hy)⟩
    · obtain ⟨z, rfl⟩ := h'.surjective y
      rcases (h'.strictMono.le_iff_le.1 (hb ▸ hy)).eq_or_lt with rfl | hz
      exacts [⟨b, (if_pos le_rfl).trans hb⟩, ⟨z, if_neg (not_le.2 hz)⟩]

/-- There is an increasing bijection of the line that keeps `0` and `1`, takes `s` to `t` and is
affine on both sides of `s`. -/
theorem exists_bend {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ φ : ℝ → ℝ, IsPiecewiseDiffeo {s} φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ (∀ z ≤ s, φ z = t / s * z) ∧
      ∀ z, s ≤ z → φ z = 1 - (1 - t) / (1 - s) * (1 - z) := by
  have h0 : s ≠ 0 := hs.1.ne'
  have h1 : 1 - s ≠ 0 := (sub_pos.2 hs.2).ne'
  have e : t / s * s + 0 = (1 - t) / (1 - s) * s + (1 - (1 - t) / (1 - s)) := by
    field_simp
    ring
  have hl : ∀ z ≤ s, (if z ≤ s then t / s * z + 0 else
      (1 - t) / (1 - s) * z + (1 - (1 - t) / (1 - s))) = t / s * z := fun z hz => by
    rw [if_pos hz, add_zero]
  have hr : ∀ z, s ≤ z → (if z ≤ s then t / s * z + 0 else
      (1 - t) / (1 - s) * z + (1 - (1 - t) / (1 - s))) = 1 - (1 - t) / (1 - s) * (1 - z) := by
    intro z hz
    rcases hz.eq_or_lt with rfl | hz
    · rw [if_pos le_rfl, e]
      ring
    · rw [if_neg (not_le.2 hz)]
      ring
  have h := (isIncrDiffeo_affine (div_pos ht.1 hs.1) 0).isPiecewiseDiffeo.glue
    (isIncrDiffeo_affine (div_pos (sub_pos.2 ht.2) (sub_pos.2 hs.2))
      (1 - (1 - t) / (1 - s))).isPiecewiseDiffeo e
  rw [Finset.empty_union, insert_empty_eq] at h
  exact ⟨_, h, (hl 0 hs.1.le).trans (mul_zero _), (hr 1 hs.2.le).trans (by ring), hl, hr⟩

/-- There is an increasing bijection of the line that takes the quarters `[0, 1 / 4]` and
`[1 / 4, 1 / 2]` and the half `[1 / 2, 1]` to `[0, 1 / 2]`, `[1 / 2, 3 / 4]` and `[3 / 4, 1]` and is
affine on each of them. -/
theorem exists_regroup : ∃ φ : ℝ → ℝ, IsPiecewiseDiffeo {1 / 2, 1 / 4} φ ∧
    (∀ z, z ≤ 1 / 4 → φ z = 2 * z) ∧ (∀ z, 1 / 4 ≤ z → z ≤ 1 / 2 → φ z = z + 1 / 4) ∧
      ∀ z, 1 / 2 ≤ z → φ z = z / 2 + 1 / 2 := by
  have hφ := ((isIncrDiffeo_affine two_pos 0).isPiecewiseDiffeo.glue
    (isIncrDiffeo_affine one_pos (1 / 4)).isPiecewiseDiffeo (b := 1 / 4) (by norm_num)).glue
    (isIncrDiffeo_affine (half_pos one_pos) (1 / 2)).isPiecewiseDiffeo (b := 1 / 2) (by norm_num)
  refine ⟨fun z => if z ≤ 1 / 2 then if z ≤ 1 / 4 then 2 * z + 0 else 1 * z + 1 / 4 else
    1 / 2 * z + 1 / 2, by simpa using hφ, ?_, ?_, ?_⟩ <;> intros <;> simp only <;> split_ifs <;>
    linarith

end IsPiecewiseDiffeo

end TangleB
