import Canon.CobordismProgram.Noncompact.Proofs.Components
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Surfaces without maxima meet their upper cuts

A component of a cell which stays below the upper interval stays away from the sides, so its
last time attains a maximum above a level of the lower interval, where the member does not rise.

## Main results

* `CobordismProgram.Noncompact.not_isLocalMax_of_iteratedDeriv_pos`: the second derivative test.
* `CobordismProgram.Noncompact.IsRising.isUpper`, `risingSub_le_upperSub`
-/

open Set Filter Canon Canon.Bordism CobordismLow
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Noncompact

/-- A twice differentiable function of positive second derivative at a point has no local maximum
there. -/
theorem not_isLocalMax_of_iteratedDeriv_pos {f : ℝ → ℝ} {x : ℝ} (hf : ContinuousAt f x)
    (h : 0 < iteratedDeriv 2 f x) : ¬ IsLocalMax f x := by
  intro hmax
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h
  have hmin := isLocalMin_of_deriv_deriv_pos h hmax.deriv_eq_zero hf
  have heq : f =ᶠ[𝓝 x] fun _ ↦ f x := hmax.mp (hmin.mono fun y h₁ h₂ ↦ le_antisymm h₂ h₁)
  rw [heq.deriv.deriv_eq, deriv_const', deriv_const] at h
  exact lt_irrefl 0 h

variable {m l : ℕ} {k : Fin 2 → ℕ} {σ : BordismFamily 2 m k l} {β : Fin m}
  {s : TopologicalSimplex l}

/-- Near a point of one part of a family the member consists of that part. -/
theorem eventually_mem_part {p : Point 2 l} (hp : p ∈ σ.part β) :
    ∀ᶠ q in 𝓝 p, q ∈ σ.total → q ∈ σ.part β := by
  have h : ∀ γ, ∀ᶠ q in 𝓝 p, q ∈ σ.part γ → γ = β := fun γ ↦ by
    rcases eq_or_ne γ β with rfl | hne
    · exact Eventually.of_forall fun _ _ ↦ rfl
    · have hnot : p ∉ closure (σ.part γ) := fun hcl ↦ disjoint_left.1 (σ.disjoint hne)
        ((σ.isBordismFamily γ).isClosed p hcl ((σ.isBordismFamily β).mem_box p hp)) hp
      filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hnot] with q hq hqγ
      exact absurd (subset_closure hqγ) hq
  filter_upwards [eventually_all.2 h] with q hq hqt
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 hqt
  exact hq γ hγ ▸ hγ

/-- **Rising families meet their upper cuts.** -/
theorem IsRising.isUpper (h : IsRising σ) : IsUpper σ := by
  intro β s lo hi hle x hx
  rcases le_or_gt ((σ.intervals 1).lo (hi 1) s) ((σ.intervals 1).hi (lo 1) s) with hLH | hHL
  · rcases le_or_gt ((σ.intervals 1).lo (hi 1) s) (x.2 1) with hxL | hxL
    · exact ⟨x, mem_connectedComponentIn hx, hxL⟩
    · exact exists_raise hx (r := lo 1) (hx.2 1).1.le hLH ((σ.intervals 1).lo_lt_hi _ _)
  by_contra hno
  simp only [not_exists, not_and, not_le] at hno
  set C := cell σ β s lo hi
  set Q := connectedComponentIn C x
  have hside : ∀ y ∈ Q,
      (σ.intervals 0).hi (lo 0) s < y.2 0 ∧ y.2 0 < (σ.intervals 0).lo (hi 0) s := by
    intro y hy
    by_contra hy'
    rw [not_and_or, not_lt, not_lt] at hy'
    obtain ⟨w, hw, hwL⟩ := exists_above_of_collar (connectedComponentIn_subset _ _ hy) hy'
      ((σ.intervals 1).lo_lt_hi (hi 1) s)
    rw [← connectedComponentIn_eq hy] at hw
    exact (hno w hw).not_ge hwL
  obtain ⟨c₀, hc₀, hc₀'⟩ := exists_between ((σ.intervals 0).lo_lt_hi (lo 0) s)
  obtain ⟨c₁, hc₁', hc₁⟩ := exists_between ((σ.intervals 0).lo_lt_hi (hi 0) s)
  obtain ⟨a, ha, ha'⟩ := exists_between ((σ.intervals 1).lo_lt_hi (lo 1) s)
  obtain ⟨a', haa', ha'H⟩ := exists_between ha'
  have hB := (σ.intervals 1).lo_lt_hi (hi 1) s
  obtain ⟨z, hz, hza⟩ : ∃ z ∈ Q, a < z.2 1 := by
    rcases lt_or_ge a (x.2 1) with hlt | hge
    · exact ⟨x, mem_connectedComponentIn hx, hlt⟩
    · obtain ⟨z, hz, hza⟩ := exists_raise hx (r := lo 1) (hx.2 1).1.le ha'H.le
        ((ha'H.trans hHL).trans hB)
      exact ⟨z, hz, haa'.trans_le hza⟩
  set W := C ∩ {w | w.2 0 ∈ Icc c₀ c₁ ∧ w.2 1 ∈ Icc a ((σ.intervals 1).lo (hi 1) s)}
  have hW : IsCompact W := isCompact_cell_inter hc₀ hc₁ ha hB
  have hQW : ∀ y ∈ Q, a ≤ y.2 1 → y ∈ W := fun y hy hay ↦
    ⟨connectedComponentIn_subset _ _ hy,
      ⟨(hc₀'.trans (hside y hy).1).le, ((hside y hy).2.trans hc₁').le⟩, hay, (hno y hy).le⟩
  have hclosed : ∀ w ∈ closure Q ∩ W, w ∈ Q := by
    rintro w ⟨hwcl, hwW⟩
    obtain ⟨W', hW', -, hjoin, -⟩ := exists_nhds_joinedIn (σ.isBordismFamily β)
      (isOpen_slabBox σ lo hi) hwW.1.1 hwW.1.2
    obtain ⟨y, hyW', hyQ⟩ := mem_closure_iff_nhds.1 hwcl _
      ((Continuous.prodMk_left s).continuousAt.preimage_mem_nhds hW')
    have hj := mem_component_of_joinedIn (hjoin (y, s)
      ⟨(connectedComponentIn_subset _ _ hyQ).1, hyW'⟩ (w, s)
        ⟨hwW.1.1, mem_of_mem_nhds hW'⟩ rfl)
    rwa [← connectedComponentIn_eq hyQ] at hj
  obtain ⟨w, hw, hwmax⟩ := (hW.inter_left isClosed_closure).exists_isMaxOn
    ⟨z, subset_closure hz, hQW z hz hza.le⟩
    ((continuous_apply (1 : Fin 2)).comp continuous_snd).continuousOn
  have hwQ : w ∈ Q := hclosed w hw
  have haw : a < w.2 1 := hza.trans_le (hwmax ⟨subset_closure hz, hQW z hz hza.le⟩)
  obtain ⟨γ, (hγ₀ : γ 0 = w), hγS, hγ₁, hγ₂, hpos⟩ :=
    h (w, s) (mem_iUnion.2 ⟨β, (connectedComponentIn_subset C x hwQ).1⟩)
  have hγc : ContinuousAt γ 0 :=
    (continuousAt_pi.2 fun j ↦ (hγ₁ j).continuousAt).prodMk hγ₂.continuousAt
  obtain ⟨W', hW', hW'O, hjoin, -⟩ := exists_nhds_joinedIn (σ.isBordismFamily β)
    (isOpen_slabBox σ lo hi) (connectedComponentIn_subset C x hwQ).1
    (connectedComponentIn_subset C x hwQ).2
  have hnear : ∀ᶠ y in 𝓝 w, y ∈ fibre σ.total s → y ∈ Q := by
    filter_upwards [(Continuous.prodMk_left s).continuousAt.eventually
        (eventually_mem_part (connectedComponentIn_subset C x hwQ).1),
      (Continuous.prodMk_left s).continuousAt.preimage_mem_nhds hW'] with y hy hy' hyt
    have hj := mem_component_of_joinedIn (hjoin (w, s)
      ⟨(connectedComponentIn_subset C x hwQ).1, mem_of_mem_nhds hW'⟩ (y, s) ⟨hy hyt, hy'⟩ rfl)
    rwa [← connectedComponentIn_eq hwQ] at hj
  refine not_isLocalMax_of_iteratedDeriv_pos
    ((continuousAt_pi.1 hγ₂.continuousAt) 1) hpos ?_
  have htime : ∀ᶠ r in 𝓝 (0 : ℝ), a < (γ r).2 1 :=
    ((continuousAt_pi.1 hγ₂.continuousAt) 1).eventually
      (eventually_gt_nhds (show a < (γ 0).2 1 by rwa [hγ₀]))
  rw [← hγ₀] at hnear
  filter_upwards [hγS, htime, hγc.eventually hnear] with r hr hra hrQ
  rw [hγ₀]
  exact hwmax ⟨subset_closure (hrQ hr), hQW _ (hrQ hr) hra.le⟩

/-- The rising class lies in that of the upper cuts. -/
theorem risingSub_le_upperSub (D : FieldType 2) : risingSub D ≤ upperSub D :=
  fun _ _ _ h ↦ IsRising.isUpper h

end CobordismProgram.Noncompact
