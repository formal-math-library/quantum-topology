/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.BookChart
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Cells
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Rays
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Spans
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.SpiderSign
import Canon.Lemmas.RibbonGraph.SpaceDrawing

/-!
# Systems drawn in an open book

The straight picture of a run along the braid of a word is inside the straight page: the pieces of
a flip lie inside its quadrilateral and a strand is at the middle of a triangle of the stage of its
time.  So the straight coordinates of the open book are charts along the picture, and a system
drawn by them is regular, the spider of a flip having its sign.

## Main results

* `Cell.spider_mem_straightDomain`, `Cell.centroid_mem_straightDomain`: the picture is inside.
* `Cell.IsDrawn.exists_table`: the table of the time of a point next to a face.
* `Cell.eventually_seam`: the strands through the seam.
* `Cell.IsDrawn.isRegular_bookChart`: a system drawn in the open book is regular.
-/

open Set Filter Function Topology RibbonGraphB
open scoped Manifold ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule InSpan IsStage after renameTri)

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open MoveBall (solid)

variable {n N : ℕ}

/-- Between two windows with nothing between them there is a span at every time. -/
theorem exists_inSpan {F j k : ℕ} (hjk : j ≤ k) {t : ℝ} (h₀ : j = 0 ∨ (j : ℝ) - 3 / 5 ≤ F * t)
    (h₁ : k = F ∨ (F : ℝ) * t ≤ k + 3 / 5) : ∃ p, j ≤ p ∧ p ≤ k ∧ InSpan F p t := by
  induction k, hjk using Nat.le_induction with
  | base => exact ⟨j, le_rfl, le_rfl, h₀, h₁⟩
  | succ k hjk ih =>
    rcases le_or_gt ((F : ℝ) * t) (k + 3 / 5) with h | h
    · obtain ⟨p, hjp, hpk, hp⟩ := ih (Or.inr h)
      exact ⟨p, hjp, hpk.trans k.le_succ, hp⟩
    · exact ⟨k + 1, hjk.trans k.le_succ, le_rfl, Or.inr (by push_cast; linarith), h₁⟩

/-- The middle of a triangle of a stage is inside the straight page. -/
theorem centroid_mem_straightDomain {c : Fin n → ℂ} {T : Fin N → Ordered (Vertex n)}
    (h : IsStage c T) (i : Fin N) : centroid c (T i) ∈ straightDomain c := by
  have hpos : ∀ m, 0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) m := fun m => by
    rw [show (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) m = (Fintype.card (Fin 3) : ℝ)⁻¹ from rfl]
    positivity
  have := point_mem_straightDomain h (i := i) (h.not_isBound_of_pos hpos)
  convert this using 1
  simp only [centroid, point, Finset.smul_sum]
  refine (Equiv.sum_comp (Stages.turnover (T i).2)
    fun m => (1 / 3 : ℝ) • position c ((T i).1 m)).symm.trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [show (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) m = (Fintype.card (Fin 3) : ℝ)⁻¹ from rfl]
  simp [Stages.anticlockwise]

/-- The straight point at a middle of the last axis. -/
theorem straightPoint_laneMap_axis (c : ℝ → Fin n → ℂ) (t : Ordered (Vertex n)) (s : ℝ) :
    straightPoint (laneMap c t.1 (0, 0, s)) = centroid (c s) t ∧
      (laneMap c t.1 (0, 0, s)).2.2 = s := by
  rw [laneMap_axis]
  exact ⟨rfl, rfl⟩

/-! ### The picture in the straight page -/

section Picture

variable {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} (hr : Schedule W T l)

/-- **In a window the centres stand still.** -/
theorem centres_time_of_window (k : Fin l.length) {t : ℝ}
    (ht : |(l.length : ℝ) * t - (k.1 + 1 / 2)| ≤ 1 / 10) :
    (centres W ∘ hr.time) t = centres W (hr.depth (k.1 + 1)) :=
  congrArg (centres W) (Stages.staircase_of_window k.isLt ht)

/-- In the middle of a window they are those of its flip. -/
theorem centres_time_middle (k : Fin l.length) :
    (centres W ∘ hr.time) (((k.1 : ℝ) + 1 / 2) / l.length) =
      centres W (hr.depth (k.1 + 1)) := by
  refine centres_time_of_window hr k ?_
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 k.pos.ne'), sub_self, abs_zero]
  norm_num

theorem contDiff_centres_time : ContDiff ℝ ∞ (centres W ∘ hr.time) :=
  (contDiff_pi.2 fun k => Braid.contDiff_strand W k).comp (Stages.contDiff_staircase _ _)

/-- The straight page at a time of a turn is that at the time within the turn. -/
theorem straightDomain_fract {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    straightDomain (centres W (hr.time (Int.fract t))) = straightDomain (centres W (hr.time t)) := by
  rcases ht.2.lt_or_eq with h | rfl
  · rw [Int.fract_eq_self.2 ⟨ht.1, h⟩]
  · rw [Int.fract_one, (time_ends hr).1, (time_ends hr).2.1, centres_length, straightDomain_comp]

/-- The time of a window of a point of the model is within it. -/
theorem abs_windowTime_sub_le (k : Fin l.length) {v : ℝ × ℝ × ℝ} (hv : v ∈ solid) :
    |(l.length : ℝ) * windowTime l.length k.1 v - (k.1 + 1 / 2)| ≤ 1 / 200 ∧
      windowTime l.length k.1 v ∈ Ioo (0 : ℝ) 1 := by
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 k.pos
  have e : (l.length : ℝ) * windowTime l.length k.1 v - (k.1 + 1 / 2) =
      MoveBall.rate * (v.2.2 / 4) := by
    rw [windowTime, mul_div_cancel₀ _ hF.ne']
    ring
  obtain ⟨z₀, z₁⟩ := abs_le.1 (MoveBall.abs_vertical_le hv)
  refine ⟨abs_le.2 ?_, ?_, ?_⟩
  · rw [e, MoveBall.rate]
    constructor <;> linarith
  · rw [windowTime, MoveBall.rate]
    exact div_pos (by linarith [(Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]) hF
  · rw [windowTime, MoveBall.rate, div_lt_one hF]
    linarith [(by exact_mod_cast k.isLt : (k.1 : ℝ) + 1 ≤ l.length)]

/-- The points of the piece are inside the model. -/
theorem piece_subset_openTetrahedron : DualModel.square '' unitSquare ∪
    ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1 ⊆ DualModel.openTetrahedron := by
  rintro p (⟨q, hq, rfl⟩ | hp)
  · exact DualModel.square_mem_openTetrahedron hq
  · obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hp
    exact DualModel.leg_mem_openTetrahedron j hs

variable {M : Type*} [TopologicalSpace M] {q : C(page n × Icc (0 : ℝ) 1, M)}
  (hq : ∀ x : page n, q (x, 1) = q (pageMonodromy W x, 0))
  {e : Fin l.length → ℝ × ℝ} {δ : Fin l.length → ℝ}
  {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hS : ∀ k, IsStraightening (e k) (δ k) (S k))

include hq hS in
/-- **A spider is inside the straight page** along its piece. -/
theorem spider_mem_straightDomain (k : Fin l.length) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.openTetrahedron) :
    straightPoint (spider ((centres W ∘ hr.time) (((k.1 : ℝ) + 1 / 2) / l.length)) l[k.1] (S k)
        l.length k.1 p) ∈
      straightDomain (centres W (hr.time (Int.fract (spider
        ((centres W ∘ hr.time) (((k.1 : ℝ) + 1 / 2) / l.length)) l[k.1] (S k)
          l.length k.1 p).2.2))) := by
  set ρ := l[k.1].order
  have hu : slot ρ p ∈ DualModel.openTetrahedron := fun i => by
    rw [bary_slot]
    exact hp _
  have hv := (hS k).mem_openTetrahedron hu
  set v := S k (slot ρ p) with hvdef
  have hvs : v ∈ solid := fun i => (hv i).le
  have hin : proj ρ (hr.ratios k) (fibrePoint ρ v) ∈ innerSquare :=
    (proj_fibrePoint_mem_iff ρ _ hvs).2 (Or.inl (by
      rw [MoveBall.lowerDepth_eq]
      exact mul_pos four_pos (lt_min (hv 0) (hv 2))))
  obtain ⟨ht, ht₀, ht₁⟩ := abs_windowTime_sub_le k hvs
  have ht' : |(l.length : ℝ) * (⟨_, ht₀.le, ht₁.le⟩ : Icc (0 : ℝ) 1) - (k.1 + 1 / 2)| ≤ 1 / 10 :=
    ht.trans (by norm_num)
  have h := (bookChart_quad hr hq k ht' hin).1
  rw [sum_fibrePoint_smul ρ _ hvs,
    show centres W (hr.time _) = _ from centres_time_of_window hr k ht',
    ← centres_time_middle hr k] at h
  have hf : Int.fract (windowTime l.length k.1 v) = windowTime l.length k.1 v :=
    Int.fract_eq_self.2 ⟨ht₀.le, ht₁⟩
  show place _ v ∈ straightDomain (centres W (hr.time (Int.fract (windowTime l.length k.1 v))))
  rw [hf, show centres W (hr.time _) = _ from centres_time_of_window hr k ht',
    ← centres_time_middle hr k]
  exact h

end Picture

/-! ### The charts along the picture -/

section Chart

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}
  {M : Type} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold J ∞ M] {o : Manifold.Orientation J M} {g : C(M, X)}
  {w W : List (Fin (n - 1) × Bool)} {f : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  (P : Presentation φ w f d o g) (hW : ∀ z, monodromy W z = monodromy w z)
  {T : Fin N → Ordered (Vertex n)} {l : List (Flip (Vertex n) N)}
  (hr : Schedule W T l)

include hW

/-- **The straight coordinates after a spider** are charts with the sign of its flip. -/
theorem isLocalDiffeomorphAt_bookChart_spider {e : Fin l.length → ℝ × ℝ} {δ : Fin l.length → ℝ}
    {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hS : ∀ k, IsStraightening (e k) (δ k) (S k))
    (k : Fin l.length) {p : ℝ × ℝ × ℝ} (hp : p ∈ DualModel.openTetrahedron) :
    let s := spider ((centres W ∘ hr.time) (((k.1 : ℝ) + 1 / 2) / l.length)) l[k.1] (S k)
      l.length k.1
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ (bookChart P.quot W hr.time ∘ s) p ∧
      (if l[k.1].positive then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
        else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
          (bookChart P.quot W hr.time ∘ s) p := by
  intro s
  set std := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
  obtain ⟨h₀, h₁, ε, hε, he₀, he₁⟩ := time_ends hr
  obtain ⟨hB, hBo⟩ := isLocalDiffeomorphAt_bookChart P hW hε he₀ he₁
    (Stages.contDiff_staircase _ _) (spider_mem_straightDomain hr (quot_one P hW) hS k hp)
  have hslot : slot l[k.1].order p ∈ solid :=
    slot_mem_solid _ fun i => (hp i).le
  have hsign := det3_spider_neg (c := (centres W ∘ hr.time) (((k.1 : ℝ) + 1 / 2) / l.length))
    (hr.valid k.isLt) (by rw [centres_time_middle hr k]; exact hr.isStage_end k.isLt.le)
    k.pos k.1 (w := p) ((hS k).contDiff.differentiable (by simp) _) ((hS k).det_pos _ hslot)
  have hsm : ContDiff ℝ ∞ s := contDiff_spider _ _ (hS k).contDiff _ _
  have hs : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ s p :=
    isLocalDiffeomorphAt_of_det3_ne_zero (Eventually.of_forall fun v => hsm.contDiffAt)
      (right_ne_zero_of_mul hsign.ne)
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) s p :=
    (hsm.differentiable (by simp) p).mdifferentiableAt
  refine ⟨IsLocalDiffeomorphAt.comp J M hs hB,
    hBo.comp ?_ (hB.mdifferentiableAt (by simp)) hd⟩
  cases hpos : l[k.1].positive <;> simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hsign ⊢
  · refine (preservesAt_space_of_det3_pos ?_).neg
    rw [outward_false] at hsign
    linarith
  · refine (Manifold.Orientation.preservesAt_or_neg _ _
      ((hs.mfderivToContinuousLinearEquiv (by simp)).bijective)).resolve_left
        (not_preservesAt_space_of_det3_neg ?_)
    rw [outward_true] at hsign
    linarith

/-- **The straight coordinates after those about a strand** are charts along it. -/
theorem isLocalDiffeomorphAt_bookChart_lane {p : ℕ} (hp : p ≤ l.length) (i : Fin N) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hspan : InSpan l.length p t) :
    straightPoint (laneMap (centres W ∘ hr.time) (after T (l.take p) i).1 (0, 0, t)) ∈
        straightDomain (centres W (hr.time (Int.fract t))) ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞
        (bookChart P.quot W hr.time ∘ laneMap (centres W ∘ hr.time) (after T (l.take p) i).1)
        ((0 : ℝ), (0 : ℝ), t) := by
  set tri := after T (l.take p) i
  have hst : IsStage ((centres W ∘ hr.time) t) (after T (l.take p)) := hr.isStage_time hp hspan
  obtain ⟨hz, htime⟩ := straightPoint_laneMap_axis (centres W ∘ hr.time) tri t
  have hmem : straightPoint (laneMap (centres W ∘ hr.time) tri.1 (0, 0, t)) ∈
      straightDomain (centres W (hr.time (Int.fract t))) := by
    rw [hz, straightDomain_fract hr ht]
    exact centroid_mem_straightDomain hst i
  refine ⟨hmem, ?_⟩
  obtain ⟨h₀, h₁, ε, hε, he₀, he₁⟩ := time_ends hr
  have hsm := contDiff_laneMap (contDiff_centres_time hr) tri.1
  refine IsLocalDiffeomorphAt.comp J M (isLocalDiffeomorphAt_of_det3_ne_zero
    (Eventually.of_forall fun v => hsm.contDiffAt) ?_)
    (isLocalDiffeomorphAt_bookChart P hW hε he₀ he₁ (Stages.contDiff_staircase _ _)
      (by rwa [htime])).1
  rw [det3_laneMap tri.1 ((contDiff_centres_time hr).differentiable (by simp) _)]
  have := hst.cross_pos i
  intro e0
  cases hb : tri.2 <;>
    simp only [tri, hb, cond_true, cond_false] at this e0 <;> linarith

omit hW [FiniteDimensional ℝ E] in
/-- **The strands through the seam.** -/
theorem eventually_seam {σ : Fin N → Fin N}
    (hclose : ∀ i, T (σ i) = renameTri (rename (Braid.strandPerm W)) (after T l i)) (i : Fin N) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 0,
      bookChart P.quot W hr.time
          (laneMap (centres W ∘ hr.time) (after T l i).1 (z.1, z.2.1, 1 + z.2.2)) =
        bookChart P.quot W hr.time
          (laneMap (centres W ∘ hr.time) (T (σ i)).1 (z.1, z.2.1, 0 + z.2.2)) := by
  obtain ⟨-, -, ε, hε, he₀, he₁⟩ := time_ends hr
  filter_upwards [(continuous_snd.comp continuous_snd).tendsto' (0 : ℝ × ℝ × ℝ) 0 rfl
    |>.eventually (Ioo_mem_nhds (neg_neg_of_pos hε) hε)] with z hz
  obtain ⟨hz₀, hz₁⟩ : z.2.2 ∈ Ioo (-ε) ε := hz
  have h := laneChart_renameTri (W := W) (tm := hr.time) P.quot (after T l i)
    (u := z.1) (v := z.2.1) (τ := 1 + z.2.2) (he₀ _ (by linarith))
    (he₁ _ (by linarith))
  rw [← hclose i, show 1 + z.2.2 - 1 = 0 + z.2.2 by ring] at h
  exact h

end Chart

/-! ### Drawn systems -/

variable {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q}
  {𝒯 : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
  {Ψ : ℝ × ℝ × ℝ → V.carrier} {c : ℝ → Fin n → ℂ} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} {e : Fin l.length → ℝ × ℝ} {δ : Fin l.length → ℝ}
  {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {idx : Fin 𝒯.card ≃ Fin l.length}
  {τ : Fin 𝒯.card × Fin 4 → ℝ × ℝ × ℝ → ℝ} {L dr : Fin 𝒯.card × Fin 4 → ℝ}

section Tables

variable {F : ℕ} {idx' : Fin F ≃ Fin l.length} {L' : Fin F × Fin 4 → ℝ}

/-- The span of a time from that of a lower face to the window of its flip. -/
theorem exists_table_lower
    (hmem : ∀ a : Fin F × Fin 4, if sense l[(idx' a.1).1] a.2 = 1
      then L' a ∈ Icc (0 : ℝ) ((idx' a.1).1 / l.length)
      else L' a ∈ Icc ((((idx' a.1).1 : ℝ) + 1) / l.length) 1)
    (hnext : ∀ k k' b b', (idx' k).1 < (idx' k').1 →
      l[(idx' k').1].pair b' = l[(idx' k).1].pair b →
      (∀ m (hm : m < l.length) b'', (idx' k).1 < m → m < (idx' k').1 →
        l[m].pair b'' ≠ l[(idx' k).1].pair b) →
      L' (k, upperFace l[(idx' k).1].order b) = L' (k', lowerFace l[(idx' k').1].order b'))
    (hvalid : ∀ m : Fin l.length, l[m.1].Valid (after T (l.take m.1)))
    (k : Fin F) (b : Bool) {θ : ℝ} (h₀ : L' (k, lowerFace l[(idx' k).1].order b) ≤ θ)
    (h₁ : (l.length : ℝ) * θ ≤ (idx' k).1 + 3 / 5) :
    ∃ p, p ≤ (idx' k).1 ∧ InSpan l.length p θ ∧
      after T (l.take p) (l[(idx' k).1].pair b) = l[(idx' k).1].lower b ∧
      ∀ q (hq : q < l.length) b', p ≤ q → q < (idx' k).1 →
        l[q].pair b' ≠ l[(idx' k).1].pair b := by
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 (idx' k).pos
  obtain ⟨j, hj, hkeep, hlow⟩ : ∃ j ≤ (idx' k).1, (∀ q (hq : q < l.length) b', j ≤ q →
      q < (idx' k).1 → l[q].pair b' ≠ l[(idx' k).1].pair b) ∧
        (j = 0 ∨ (j : ℝ) - 3 / 5 ≤ l.length * θ) := by
    by_cases hpv : ∃ m : Fin l.length, m.1 < (idx' k).1 ∧ ∃ b', l[m.1].pair b' = l[(idx' k).1].pair b
    · obtain ⟨m, ⟨hmK, b', hb'⟩, hmax⟩ := exists_last_of_lt hpv
      obtain ⟨k', rfl⟩ := idx'.surjective m
      have hkeep : ∀ q (hq : q < l.length) b'', (idx' k').1 < q → q < (idx' k).1 →
          l[q].pair b'' ≠ l[(idx' k).1].pair b :=
        fun q hq b'' h₁ h₂ e₂ => hmax ⟨q, hq⟩ h₁ h₂ ⟨b'', e₂⟩
      have hnext := hnext k' k b' b hmK hb'.symm
        fun q hq b'' h₁ h₂ e₂ => hkeep q hq b'' h₁ h₂ (e₂.trans hb')
      have hup := hmem (k', upperFace l[(idx' k').1].order b')
      rw [sense_upperFace, if_neg (by norm_num), hnext] at hup
      refine ⟨(idx' k').1 + 1, hmK, fun q hq b'' h₁ => hkeep q hq b'' h₁, Or.inr ?_⟩
      have := (div_le_iff₀ hF).1 (hup.1.trans h₀)
      push_cast
      linarith
    · exact ⟨0, Nat.zero_le _, fun q hq b' _ h₂ e₂ => hpv ⟨⟨q, hq⟩, h₂, b', e₂⟩, Or.inl rfl⟩
  obtain ⟨p, hjp, hpk, hp⟩ := exists_inSpan hj hlow (Or.inr h₁)
  exact ⟨p, hpk, hp,
    after_eq_lower hvalid (idx' k) b hpk fun q hq b' h₁ => hkeep q hq b' (hjp.trans h₁),
    fun q hq b' h₁ => hkeep q hq b' (hjp.trans h₁)⟩

/-- The span of a time from the window of a flip to that of an upper face. -/
theorem exists_table_upper
    (hmem : ∀ a : Fin F × Fin 4, if sense l[(idx' a.1).1] a.2 = 1
      then L' a ∈ Icc (0 : ℝ) ((idx' a.1).1 / l.length)
      else L' a ∈ Icc ((((idx' a.1).1 : ℝ) + 1) / l.length) 1)
    (hnext : ∀ k k' b b', (idx' k).1 < (idx' k').1 →
      l[(idx' k').1].pair b' = l[(idx' k).1].pair b →
      (∀ m (hm : m < l.length) b'', (idx' k).1 < m → m < (idx' k').1 →
        l[m].pair b'' ≠ l[(idx' k).1].pair b) →
      L' (k, upperFace l[(idx' k).1].order b) = L' (k', lowerFace l[(idx' k').1].order b'))
    (hvalid : ∀ m : Fin l.length, l[m.1].Valid (after T (l.take m.1)))
    (k : Fin F) (b : Bool) {θ : ℝ} (h₀ : θ ≤ L' (k, upperFace l[(idx' k).1].order b))
    (h₁ : ((idx' k).1 : ℝ) + 2 / 5 ≤ l.length * θ) :
    ∃ p, (idx' k).1 < p ∧ p ≤ l.length ∧ InSpan l.length p θ ∧
      after T (l.take p) (l[(idx' k).1].pair b) = l[(idx' k).1].upper b ∧
      ∀ q (hq : q < l.length) b', (idx' k).1 < q → q < p →
        l[q].pair b' ≠ l[(idx' k).1].pair b := by
  classical
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 (idx' k).pos
  obtain ⟨j, hj, hjl, hkeep, hhigh⟩ : ∃ j, (idx' k).1 + 1 ≤ j ∧ j ≤ l.length ∧
      (∀ q (hq : q < l.length) b', (idx' k).1 < q → q < j →
        l[q].pair b' ≠ l[(idx' k).1].pair b) ∧
          (j = l.length ∨ (l.length : ℝ) * θ ≤ j + 3 / 5) := by
    by_cases hnx : ∃ m : ℕ, (idx' k).1 < m ∧ ∃ (hm : m < l.length) (b' : Bool),
        l[m].pair b' = l[(idx' k).1].pair b
    · obtain ⟨m, ⟨hKm, hm, b', hb'⟩, hmin⟩ := Nat.findX hnx
      have hkeep : ∀ q (hq : q < l.length) b'', (idx' k).1 < q → q < m →
          l[q].pair b'' ≠ l[(idx' k).1].pair b :=
        fun q hq b'' h₁ h₂ e₂ => hmin q h₂ ⟨h₁, hq, b'', e₂⟩
      obtain ⟨k', hk'⟩ := idx'.surjective ⟨m, hm⟩
      obtain rfl : (idx' k').1 = m := congrArg Fin.val hk'
      have hnext := hnext k k' b b' hKm hb' hkeep
      have hlow := hmem (k', lowerFace l[(idx' k').1].order b')
      rw [sense_lowerFace, if_pos rfl, ← hnext] at hlow
      refine ⟨(idx' k').1, hKm, hm.le, hkeep, Or.inr ?_⟩
      have := (le_div_iff₀ hF).1 (h₀.trans hlow.2)
      linarith
    · exact ⟨l.length, (idx' k).isLt, le_rfl,
        fun q hq b' h₁ _ e₂ => hnx ⟨q, h₁, hq, b', e₂⟩, Or.inl rfl⟩
  obtain ⟨p, hkp, hpj, hp⟩ :=
    exists_inSpan hj (Or.inr (by push_cast; linarith)) hhigh
  exact ⟨p, hkp, hpj.trans hjl, hp, after_eq_upper hvalid (idx' k) b hkp (hpj.trans hjl)
    fun q hq b' h₁ h₂ => hkeep q hq b' h₁ (h₂.trans_le hpj),
    fun q hq b' h₁ h₂ => hkeep q hq b' h₁ (h₂.trans_le hpj)⟩

end Tables

/-- **A time next to a face is in the span of a table with the face as a triangle.** -/
theorem IsDrawn.exists_table (hD : IsDrawn 𝒯 Ψ c l S idx τ L dr)
    (hS : ∀ k, IsStraightening (e k) (δ k) (S k))
    (hvalid : ∀ m : Fin l.length, l[m.1].Valid (after T (l.take m.1)))
    (a : Fin 𝒯.card × Fin 4) {s : ℝ} (hs : s ∈ Icc 0 (dr a)) :
    ∃ p i, p ≤ l.length ∧ InSpan l.length p (τ a (0, 0, s)) ∧ τ a (0, 0, s) ∈ Icc (0 : ℝ) 1 ∧
      (after T (l.take p) i).1 = faceCorners l[(idx a.1).1] a.2 := by
  obtain ⟨k, j⟩ := a
  obtain ⟨hd₀, hd₁⟩ := hD.reach (k, j)
  have hin : TetraSystem.inward j 0 0 (dr (k, j)) ∈ solid :=
    inward_mem_solid j (by norm_num) hd₀.le (by linarith)
  obtain ⟨hE, hE₀, hE₁⟩ := abs_windowTime_sub_le (idx k)
    ((hS (idx k)).bijOn.mapsTo (slot_mem_solid l[(idx k).1].order hin))
  have hreach := hD.time_reach (k, j)
  rw [← hreach] at hE hE₀ hE₁
  obtain ⟨hEl, hEh⟩ := abs_le.1 hE
  have hmono := (hD.strictMonoOn_time (k, j)).monotoneOn
  have hlo := hmono (left_mem_Icc.2 hd₀.le) hs hs.1
  have hhi := hmono hs (right_mem_Icc.2 hd₀.le) hs.2
  have hzero : τ (k, j) (0, 0, 0) = L (k, j) := hD.time_zero (k, j)
  simp only [hzero] at hlo hhi
  have hlev := hD.level_mem (k, j)
  have hF : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  rcases eq_lowerFace_or_eq_upperFace l[(idx k).1].order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [sense_lowerFace, one_mul, one_mul] at hlo hhi
    rw [sense_lowerFace, if_pos rfl] at hlev
    obtain ⟨p, hp, hspan, htab, -⟩ := exists_table_lower hD.level_mem hD.level_next hvalid k b hlo
      (by linarith [mul_le_mul_of_nonneg_left hhi hF])
    exact ⟨p, l[(idx k).1].pair b, hp.trans (idx k).isLt.le, hspan, ⟨hlev.1.trans hlo, hhi.trans hE₁.le⟩, by
      rw [htab]; rfl⟩
  · rw [sense_upperFace, neg_one_mul, neg_one_mul, neg_le_neg_iff] at hlo hhi
    rw [sense_upperFace, if_neg (by norm_num)] at hlev
    obtain ⟨p, -, hp, hspan, htab, -⟩ :=
      exists_table_upper hD.level_mem hD.level_next hvalid k b hlo
      (by linarith [mul_le_mul_of_nonneg_left hhi hF])
    exact ⟨p, l[(idx k).1].pair b, hp, hspan, ⟨hE₀.le.trans hhi, hlo.trans hlev.2⟩, by
      rw [htab]; rfl⟩

section Book

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {g : C(V.carrier, X)}
  {w W : List (Fin (n - 1) × Bool)} {f : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  (B : Presentation φ w f d V.orientation g) (hW : ∀ z, monodromy W z = monodromy w z)
  (hr : Schedule W T l)

include hW

/-- **A system drawn by the straight coordinates of an open book is regular.** -/
theorem IsDrawn.isRegular_bookChart
    (hD : IsDrawn 𝒯 (bookChart B.quot W hr.time) (centres W ∘ hr.time) l S idx τ L dr)
    (hS : ∀ k, IsStraightening (e k) (δ k) (S k)) (hfree : ∀ a, 𝒯.mate a ≠ none) :
    𝒯.IsRegular := by
  refine hD.isRegular hfree (fun k p hp =>
    (isLocalDiffeomorphAt_bookChart_spider B hW hr hS (idx k)
      (piece_subset_openTetrahedron hp)).1) (fun a s hs => ?_) fun k =>
    (isLocalDiffeomorphAt_bookChart_spider B hW hr hS (idx k)
      (DualModel.square_mem_openTetrahedron
        ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩)).2
  obtain ⟨p, i, hp, hspan, ht, hcorners⟩ :=
    hD.exists_table hS (fun m => hr.valid m.isLt) a hs
  rw [← hcorners]
  exact (isLocalDiffeomorphAt_bookChart_lane B hW hr hp i ht hspan).2

end Book

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
