/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.DrawnBook

/-!
# The support of the straight picture of an open book

The spiders of the flips with their legs closed up, and the strands of the triangles over their
closed spans, form a compact set inside the straight page at times of the turn.  It contains the
straight picture.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.straightSupport`: the compact set.

## Main results

* `Cell.isCompact_straightSupport`, `Cell.straightSupport_mem`: it is compact and inside.
* `Cell.fst_straightFigure_mem`, `Cell.snd_straightFigure_mem`: it contains the picture.
-/

open Set Filter Topology CategoryTheory RibbonGraphB
open scoped ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule InSpan after)

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open MoveBall (solid lowerDepth upperDepth)

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} (hr : Schedule W T l)

/-- The table of a stretch is that of the span of its times. -/
theorem mem_laneSpan {k : ℕ} {i : Fin N} {s : ℝ} (hs : s ∈ laneSpan l k i)
    (hl : 0 < l.length) : InSpan l.length k s := by
  classical
  obtain ⟨-, h₀, h₁⟩ := hs
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 hl
  rw [div_le_iff₀ hF] at h₀
  rw [le_div_iff₀ hF] at h₁
  have hr₀ : (0 : ℝ) ≤ MoveBall.rate / 12 := by norm_num [MoveBall.rate]
  refine ⟨Or.inr ?_, Or.inr ?_⟩
  · split_ifs at h₀ <;> linarith
  · split_ifs at h₁ <;> linarith

/-- **The support of the straight picture**: the spiders with closed legs and the strands of the
triangles over their spans. -/
def straightSupport (S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  (⋃ k : Fin l.length, spider ((centres W ∘ hr.time) (((k.1 : ℝ) + 1 / 2) / l.length)) l[k.1]
      (S k) l.length k '' (DualModel.square '' unitSquare ∪
        ⋃ j, DualModel.leg j '' Icc (0 : ℝ) 1)) ∪
    ⋃ (k : Fin (l.length + 1)) (i : Fin N),
      (fun s => toSpace (centroid ((centres W ∘ hr.time) s) (after T (l.take k) i)) s) ''
        laneSpan l k i

variable {e : Fin l.length → ℝ × ℝ} {δ : Fin l.length → ℝ}
  {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hS : ∀ k, IsStraightening (e k) (δ k) (S k))

include hS in
/-- **The support is compact.** -/
theorem isCompact_straightSupport : IsCompact (straightSupport hr S) := by
  classical
  refine (isCompact_iUnion fun k => IsCompact.image (((isCompact_Icc.prod isCompact_Icc :
    IsCompact unitSquare).image DualModel.contDiff_square.continuous).union
      (isCompact_iUnion fun j => isCompact_Icc.image (DualModel.contDiff_leg j).continuous))
    (contDiff_spider _ _ (hS k).contDiff _ _).continuous).union
    (isCompact_iUnion fun k => isCompact_iUnion fun i =>
      IsCompact.image (isCompact_Icc.inter_right isClosed_Icc) ?_)
  have hc : ∀ v : Vertex n, Continuous fun s => position ((centres W ∘ hr.time) s) v :=
    fun v => (contDiff_position (contDiff_centres_time hr) v).continuous
  have h : Continuous fun s => centroid ((centres W ∘ hr.time) s) (after T (l.take k.1) i) :=
    (continuous_finsetSum _ fun m _ => hc _).const_smul (1 / 3 : ℝ)
  exact (Complex.continuous_re.comp h).prodMk
    ((Complex.continuous_im.comp h).prodMk continuous_id)

variable {M : Type*} [TopologicalSpace M] {Q : C(page n × Icc (0 : ℝ) 1, M)}
  (hQ : ∀ x : page n, Q (x, 1) = Q (pageMonodromy W x, 0))

include hS hQ in
/-- A point of a closed piece in straight coordinates is inside the page at a time of the turn. -/
theorem spider_mem (k : Fin l.length) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Icc (0 : ℝ) 1) :
    let v := spider ((centres W ∘ hr.time) (((k.1 : ℝ) + 1 / 2) / l.length)) l[k.1] (S k)
      l.length k.1 p
    v.2.2 ∈ Icc (0 : ℝ) 1 ∧ straightPoint v ∈ straightDomain (centres W (hr.time v.2.2)) := by
  intro v
  set ρ := l[k.1].order
  -- the point is in the model and on one face at most
  obtain ⟨j₀, hpos⟩ : ∃ j₀, ∀ i, i ≠ j₀ → 0 < DualModel.bary p i := by
    rcases hp with ⟨q, hq, rfl⟩ | hp
    · exact ⟨0, fun i _ => DualModel.square_mem_openTetrahedron hq i⟩
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact ⟨j, fun i hi =>
        lt_of_lt_of_le (by norm_num) (DualModel.tenth_le_bary_leg hi ht)⟩
  have hps : p ∈ solid := by
    rcases hp with ⟨q, hq, rfl⟩ | hp
    · exact fun i => (DualModel.square_mem_openTetrahedron hq i).le
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hp
      rcases ht.2.lt_or_eq with h | rfl
      · exact fun i => (DualModel.leg_mem_openTetrahedron j ⟨ht.1, h⟩ i).le
      · intro i
        rw [TetraSystem.bary_leg_one]
        cases i using Fin.succAboveCases j <;> simp
  have hws : slot ρ p ∈ solid := slot_mem_solid ρ hps
  set u := S k (slot ρ p)
  have hus : u ∈ solid := (hS k).bijOn.mapsTo hws
  have hzero : ∀ a, DualModel.bary u a = 0 → ρ a = j₀ := fun a ha => by
    have h := (hS k).bijOn.injOn hus hws ((hS k).boundary u hus a ha)
    by_contra hne
    rw [h, bary_slot] at ha
    exact (hpos _ hne).ne' ha
  have hdepth : 0 < lowerDepth u ∨ 0 < upperDepth u := by
    by_contra! hc
    obtain ⟨hl, hu⟩ := hc
    rw [MoveBall.lowerDepth_eq] at hl
    rw [MoveBall.upperDepth_eq] at hu
    obtain ⟨a, ha, ha'⟩ : ∃ a, (a = 0 ∨ a = 2) ∧ DualModel.bary u a = 0 := by
      rcases min_cases (DualModel.bary u 0) (DualModel.bary u 2) with ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨0, Or.inl rfl, le_antisymm (by linarith) (hus 0)⟩
      · exact ⟨2, Or.inr rfl, le_antisymm (by linarith) (hus 2)⟩
    obtain ⟨b, hb, hb'⟩ : ∃ b, (b = 1 ∨ b = 3) ∧ DualModel.bary u b = 0 := by
      rcases min_cases (DualModel.bary u 1) (DualModel.bary u 3) with ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨1, Or.inl rfl, le_antisymm (by linarith) (hus 1)⟩
      · exact ⟨3, Or.inr rfl, le_antisymm (by linarith) (hus 3)⟩
    have hab : a = b := ρ.injective ((hzero a ha').trans (hzero b hb').symm)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> exact absurd hab (by decide)
  obtain ⟨ht, ht₀, ht₁⟩ := abs_windowTime_sub_le k hus
  have ht' : |(l.length : ℝ) * (⟨_, ht₀.le, ht₁.le⟩ : Icc (0 : ℝ) 1) - (k.1 + 1 / 2)| ≤ 1 / 10 :=
    ht.trans (by norm_num)
  have h := (bookChart_quad hr hQ k ht'
    ((proj_fibrePoint_mem_iff ρ (hr.ratios k) hus).2 hdepth)).1
  rw [sum_fibrePoint_smul ρ _ hus,
    show centres W (hr.time _) = _ from centres_time_of_window hr k ht',
    ← centres_time_middle hr k] at h
  refine ⟨⟨ht₀.le, ht₁.le⟩, ?_⟩
  show place _ u ∈ straightDomain (centres W (hr.time (windowTime l.length k.1 u)))
  rw [show centres W (hr.time _) = _ from centres_time_of_window hr k ht',
    ← centres_time_middle hr k]
  exact h

include hS hQ in
/-- **The support is inside the straight page** at times of the turn. -/
theorem straightSupport_mem (hl : 0 < l.length) :
    ∀ p ∈ straightSupport hr S, p.2.2 ∈ Icc (0 : ℝ) 1 ∧
      straightPoint p ∈ straightDomain (centres W (hr.time p.2.2)) := by
  rintro p (hp | hp) <;> simp only [mem_iUnion] at hp
  · obtain ⟨k, q, hq, rfl⟩ := hp
    exact spider_mem hr hS hQ k hq
  · obtain ⟨k, i, s, hs, rfl⟩ := hp
    exact ⟨hs.1, centroid_mem_straightDomain
      (hr.isStage_time (Nat.lt_succ_iff.1 k.2) (mem_laneSpan hs hl)) i⟩

variable {C : Type u} [Category.{v} C]
  (obj : Fin l.length → Fin 4 → C) (coupon : Fin l.length → Arrow C) (col : ℕ → Fin N → C)

/-- **The strands of the straight picture are in the support.** -/
theorem fst_straightFigure_mem :
    ∀ z ∈ (straightFigure (centres W ∘ hr.time) T l S obj coupon col).1,
      z.1 ∈ straightSupport hr S := by
  intro z hz
  simp only [straightFigure, Prod.fst_sup, Prod.fst_iSup, sup_eq_union, iSup_eq_iUnion,
    mem_union, mem_iUnion] at hz
  simp only [straightSupport, mem_union, mem_iUnion]
  rcases hz with ⟨k, y, ⟨j, t, ht, _, -, _, -, _, rfl⟩, rfl⟩ | ⟨k, i, hz⟩
  · exact Or.inl ⟨k, _, Or.inr (mem_iUnion.2 ⟨j, t, Ico_subset_Icc_self ht, rfl⟩), rfl⟩
  · obtain ⟨s, hs, _, -, _, -, _, rfl⟩ := hz
    exact Or.inr ⟨k, i, s, hs, rfl⟩

/-- **The coupons of the straight picture are in the support.** -/
theorem snd_straightFigure_mem :
    ∀ z ∈ (straightFigure (centres W ∘ hr.time) T l S obj coupon col).2, ∀ e,
      z.1 e ∈ straightSupport hr S := by
  intro z hz e
  simp only [straightFigure, lane, curveFigureOn, Prod.snd_sup, Prod.snd_iSup, sup_eq_union,
    iSup_eq_iUnion, mem_union, mem_iUnion, mem_empty_iff_false, exists_false, or_false] at hz
  obtain ⟨k, y, hy, rfl⟩ := hz
  obtain rfl : y = _ := hy
  simp only [straightSupport, mem_union, mem_iUnion]
  refine Or.inl ⟨k, _, Or.inl ⟨_, ?_, rfl⟩, rfl⟩
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := e.2
  refine ⟨⟨h₁, h₂⟩, ?_⟩
  split <;> constructor <;> simp only <;> linarith

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
