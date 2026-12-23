import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.MovingGrid
import Canon.Lemmas.CobordismLow.Sites.BirthLevels
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus

/-!
# Star folds

A fold with critical values `μ` in a grid of moving intervals, given by the open set `I` of its
first times inside the box, is a star when it takes each level inside an interval of the last
time exactly once, rising.  Then at each parameter it is one interval of first times, between the
intervals of the first time, from the lower end of the box to the upper one, and the point at
which it takes such a level moves continuously.

## Main definitions

* `CobordismLow.Sites.IsStarFold`: star folds; `spanFold`: the whole fold over the box.
* `CobordismLow.Sites.levelPoint`: the point at which a fold takes a level.
* `CobordismLow.Sites.lowerLevel`, `upperLevel`: levels in the outer intervals.
* `CobordismLow.Sites.IsLevel`: a level inside some interval at each parameter.

## Main results

* `CobordismLow.Sites.IsStarFold.exists_eq_Ioo`: the fold is one interval between the intervals
  of the first time.
* `CobordismLow.Sites.IsStarFold.lt_levelPoint_iff`, `continuous_levelPoint`.
-/

open Set Filter Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

variable {P : Type*} [TopologicalSpace P] {k : Fin 2 → ℕ}

/-- The first times of the fold over the box. -/
def spanFold (D : MovingGrid P k) (μ : ℝ × P → ℝ) (s : P) : Set ℝ :=
  {x | ![x, μ (x, s)] ∈ D.span s}

/-- The fold over `I` lies in the box, is closed in it, misses the intervals of the first time and
takes each level inside an interval of the last time exactly once, rising. -/
structure IsStarFold (D : MovingGrid P k) (μ : ℝ × P → ℝ) (I : P → Set ℝ) : Prop where
  /-- The fold is open in first times and parameters. -/
  isOpen : IsOpen {z : ℝ × P | z.1 ∈ I z.2}
  /-- It lies in the box. -/
  subset : ∀ s, I s ⊆ spanFold D μ s
  /-- It is closed in the box. -/
  closed : ∀ s, closure (I s) ∩ spanFold D μ s ⊆ I s
  /-- It misses the intervals of the first time. -/
  avoid : ∀ s, ∀ x ∈ I s, ∀ j, x ∉ Icc (D.lo 0 j s) (D.hi 0 j s)
  /-- Each level inside an interval of the last time is taken. -/
  exists_level : ∀ s j, ∀ v ∈ Ioo (D.lo 1 j s) (D.hi 1 j s), ∃ x ∈ I s, μ (x, s) = v
  /-- It is taken only once. -/
  unique : ∀ s j, ∀ v ∈ Ioo (D.lo 1 j s) (D.hi 1 j s), ∀ x ∈ I s, ∀ y ∈ I s,
    μ (x, s) = v → μ (y, s) = v → x = y
  /-- It rises there. -/
  rise : ∀ s j, ∀ v ∈ Ioo (D.lo 1 j s) (D.hi 1 j s), ∀ x ∈ I s, μ (x, s) = v →
    0 < deriv (fun x ↦ μ (x, s)) x

/-- At each parameter the level lies inside some interval of the last time. -/
def IsLevel (D : MovingGrid P k) (v : P → ℝ) : Prop :=
  ∀ s, ∃ j, v s ∈ Ioo (D.lo 1 j s) (D.hi 1 j s)

/-- The first time at which a fold takes a level. -/
def levelPoint (μ : ℝ × P → ℝ) (I : P → Set ℝ) (v : P → ℝ) (s : P) : ℝ :=
  sSup {x ∈ I s | μ (x, s) = v s}

/-- The level at the fraction `θ` of the first interval of the last time. -/
def lowerLevel (D : MovingGrid P k) (θ : ℝ) : C(P, ℝ) :=
  ⟨fun s ↦ D.lo 1 0 s + θ * (D.hi 1 0 s - D.lo 1 0 s), by fun_prop⟩

/-- The level at the fraction `θ`, from above, of the last interval of the last time. -/
def upperLevel (D : MovingGrid P k) (θ : ℝ) : C(P, ℝ) :=
  ⟨fun s ↦ D.hi 1 (Fin.last _) s - θ * (D.hi 1 (Fin.last _) s - D.lo 1 (Fin.last _) s),
    by fun_prop⟩

variable {D : MovingGrid P k} {μ : ℝ × P → ℝ} {I : P → Set ℝ} {θ : ℝ}

/-- A fraction of the first interval is a level. -/
theorem isLevel_lowerLevel (h₀ : 0 < θ) (h₁ : θ < 1) : IsLevel D (lowerLevel D θ) := fun s ↦ by
  have := D.lo_lt_hi 1 0 s
  refine ⟨0, ?_, ?_⟩ <;> simp only [lowerLevel, ContinuousMap.coe_mk] <;> nlinarith

/-- A fraction of the last interval is a level. -/
theorem isLevel_upperLevel (h₀ : 0 < θ) (h₁ : θ < 1) : IsLevel D (upperLevel D θ) := fun s ↦ by
  have := D.lo_lt_hi 1 (Fin.last _) s
  refine ⟨Fin.last _, ?_, ?_⟩ <;> simp only [upperLevel, ContinuousMap.coe_mk] <;> nlinarith

namespace IsStarFold

variable (h : IsStarFold D μ I) (hμ : IsSmoothAlongFibres μ univ)
include h

/-- The fold is open at each parameter. -/
theorem isOpen_at (s : P) : IsOpen (I s) :=
  h.isOpen.preimage (Continuous.prodMk_left s)

include hμ

omit h in
/-- The critical values are continuous in the first time. -/
theorem continuous_at (s : P) : Continuous fun x ↦ μ (x, s) :=
  (continuousOn_univ.1 hμ.continuousOn).comp (Continuous.prodMk_left s)

/-- **A star fold is one interval**, from the lower end of the box to the upper one, between the
intervals of the first time. -/
theorem exists_eq_Ioo (s : P) : ∃ p q, p < q ∧ I s = Ioo p q ∧ μ (p, s) = D.lo 1 0 s ∧
    μ (q, s) = D.hi 1 (Fin.last _) s ∧ ∀ j, D.hi 0 j s ≤ p ∨ q ≤ D.lo 0 j s := by
  set a₀ := D.lo 0 0 s
  set a₁ := D.hi 0 (Fin.last _) s
  set b₀ := D.lo 1 0 s
  set b₁ := D.hi 1 (Fin.last _) s
  have hc : Continuous fun x ↦ μ (x, s) := IsStarFold.continuous_at hμ s
  have hsub : I s ⊆ Ioo a₀ a₁ := fun x hx ↦ by simpa using h.subset s hx 0
  have hmap : MapsTo (fun x ↦ μ (x, s)) (I s) (Ioo b₀ b₁) :=
    fun x hx ↦ by simpa using h.subset s hx 1
  have hedge : ∀ x ∈ closure (I s), x ∉ I s → μ (x, s) = b₀ ∨ μ (x, s) = b₁ := by
    intro x hx hxI
    have hx₀ : x ∈ Icc a₀ a₁ := (closure_minimal (hsub.trans Ioo_subset_Icc_self) isClosed_Icc) hx
    have hx₁ : μ (x, s) ∈ Icc b₀ b₁ :=
      closure_minimal (s := I s) (t := (fun x ↦ μ (x, s)) ⁻¹' Icc b₀ b₁)
        (fun y hy ↦ Ioo_subset_Icc_self (hmap hy))
        (isClosed_Icc.preimage hc) hx
    by_contra! hne
    have hb : μ (x, s) ∈ Ioo b₀ b₁ := ⟨hx₁.1.lt_of_ne' hne.1, hx₁.2.lt_of_ne hne.2⟩
    have hend : ∀ j, x ∈ Icc (D.lo 0 j s) (D.hi 0 j s) → ∀ U ∈ 𝓝 x,
        U ∩ Ioo a₀ a₁ ⊆ Icc (D.lo 0 j s) (D.hi 0 j s) → False := fun j _ U hU hUj ↦ by
      obtain ⟨y, hyU, hyI⟩ := mem_closure_iff_nhds.1 hx U hU
      exact h.avoid s y hyI j (hUj ⟨hyU, hsub hyI⟩)
    rcases hx₀.1.eq_or_lt with e | hlt
    · refine hend 0 ⟨e.le, e ▸ (D.lo_lt_hi 0 0 s).le⟩ (Iio (D.hi 0 0 s))
        (Iio_mem_nhds (e ▸ D.lo_lt_hi 0 0 s)) fun y hy ↦ ⟨hy.2.1.le, hy.1.le⟩
    rcases hx₀.2.eq_or_lt with e | hgt
    · refine hend (Fin.last _) ⟨e ▸ (D.lo_lt_hi 0 _ s).le, e.le⟩ (Ioi (D.lo 0 (Fin.last _) s))
        (Ioi_mem_nhds (e ▸ D.lo_lt_hi 0 _ s)) fun y hy ↦ ⟨hy.1.le, hy.2.2.le⟩
    exact hxI (h.closed s ⟨hx, fun r ↦ by fin_cases r; exacts [⟨hlt, hgt⟩, hb]⟩)
  have hL : ∀ w ∈ ⋃ j, Ioo (D.lo 1 j s) (D.hi 1 j s),
      ∃ j, w ∈ Ioo (D.lo 1 j s) (D.hi 1 j s) := fun w hw ↦ mem_iUnion.1 hw
  obtain ⟨p, q, hpq, hI, hp, hq⟩ := exists_eq_Ioo_of_levels (f := fun x ↦ μ (x, s))
    (L := ⋃ j, Ioo (D.lo 1 j s) (D.hi 1 j s)) (h₀ := D.hi 1 0 s)
    (h₁ := D.lo 1 (Fin.last _) s) (h.isOpen_at s) ((Metric.isBounded_Ioo a₀ a₁).subset hsub)
    hc.continuousOn hmap hedge (D.lo_lt_hi 1 0 s) (D.lo_lt_hi 1 (Fin.last _) s)
    (subset_iUnion (fun j ↦ Ioo (D.lo 1 j s) (D.hi 1 j s)) 0)
    (subset_iUnion (fun j ↦ Ioo (D.lo 1 j s) (D.hi 1 j s)) (Fin.last _))
    (fun w hw x hx y hy ex ey ↦
      let ⟨j, hj⟩ := hL w hw
      h.unique s j w hj x hx y hy ex ey)
    (fun w hw x hx ex ↦
      let ⟨j, hj⟩ := hL w hw
      h.rise s j w hj x hx ex)
    (by
      obtain ⟨w, hw⟩ := nonempty_Ioo.2 (D.lo_lt_hi 1 0 s)
      exact (h.exists_level s 0 w hw).imp fun x hx ↦ hx.1)
  refine ⟨p, q, hpq, hI, hp, hq, fun j ↦ ?_⟩
  by_contra! hj
  obtain ⟨x, hx₁, hx₂⟩ := exists_between (max_lt (lt_min hpq hj.1)
    (lt_min hj.2 (D.lo_lt_hi 0 j s)))
  rw [max_lt_iff] at hx₁
  rw [lt_min_iff] at hx₂
  exact h.avoid s x (hI ▸ ⟨hx₁.1, hx₂.1⟩) j ⟨hx₁.2.le, hx₂.2.le⟩

variable {v : P → ℝ} (hv : IsLevel D v)
include hv

omit hμ in
/-- The point at which the fold takes a level lies on it. -/
theorem levelPoint_spec (s : P) : levelPoint μ I v s ∈ I s ∧ μ (levelPoint μ I v s, s) = v s := by
  obtain ⟨j, hj⟩ := hv s
  obtain ⟨x, hx, ex⟩ := h.exists_level s j _ hj
  have e : {y ∈ I s | μ (y, s) = v s} = {x} :=
    eq_singleton_iff_unique_mem.2 ⟨⟨hx, ex⟩, fun y hy ↦ h.unique s j _ hj y hy.1 x hx hy.2 ex⟩
  rw [levelPoint, e, csSup_singleton]
  exact ⟨hx, ex⟩

omit hμ in
/-- The point at which the fold takes a level is the only one. -/
theorem eq_levelPoint {s : P} {x : ℝ} (hx : x ∈ I s) (ex : μ (x, s) = v s) :
    x = levelPoint μ I v s :=
  let ⟨j, hj⟩ := hv s
  h.unique s j _ hj x hx _ (h.levelPoint_spec hv s).1 ex (h.levelPoint_spec hv s).2

/-- The fold is below a level exactly before the point at which it takes it. -/
theorem lt_levelPoint_iff {s : P} {x : ℝ} (hx : x ∈ I s) :
    μ (x, s) < v s ↔ x < levelPoint μ I v s := by
  obtain ⟨p, q, hpq, hI, hp, hq, -⟩ := h.exists_eq_Ioo hμ s
  obtain ⟨hc, ec⟩ := h.levelPoint_spec hv s
  obtain ⟨j, hj⟩ := hv s
  have hlo : μ (p, s) < v s := hp.trans_lt ((D.monotone_lo 1 s (Fin.zero_le j)).trans_lt hj.1)
  have hhi : v s < μ (q, s) := hq ▸ hj.2.trans_le (D.monotone_hi 1 s (Fin.le_last j))
  rw [hI] at hx hc
  constructor
  · intro hlt
    by_contra! hle
    obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo hx.2.le
      (IsStarFold.continuous_at hμ s).continuousOn
      ⟨hlt, hhi⟩
    exact (hle.trans_lt hy.1).ne'
      (h.eq_levelPoint hv (hI ▸ ⟨hx.1.trans hy.1, hy.2⟩) ey)
  · intro hlt
    by_contra! hle
    rcases hle.eq_or_lt with e | hle
    · exact hlt.ne (h.eq_levelPoint hv (hI ▸ hx) e.symm)
    obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo hx.1.le
      (IsStarFold.continuous_at hμ s).continuousOn
      ⟨hlo, hle⟩
    exact (hy.2.trans hlt).ne (h.eq_levelPoint hv (hI ▸ ⟨hy.1, hy.2.trans hx.2⟩) ey)

/-- The point at which the fold takes a continuous level moves continuously. -/
theorem continuous_levelPoint (hc : Continuous v) : Continuous (levelPoint μ I v) := by
  have hμc : Continuous μ := continuousOn_univ.1 hμ.continuousOn
  refine continuous_iff_continuousAt.2 fun s₀ ↦ tendsto_order.2 ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  all_goals
    obtain ⟨hmem, -⟩ := h.levelPoint_spec hv s₀
  · obtain ⟨y, hy, hyI⟩ : ∃ y ∈ Ioo l (levelPoint μ I v s₀), y ∈ I s₀ := by
      obtain ⟨δ, hδ, hsub⟩ := exists_Ioc_subset_of_mem_nhds
        ((h.isOpen_at s₀).mem_nhds hmem) ⟨l, hl⟩
      obtain ⟨y, hy₁, hy₂⟩ := exists_between (max_lt hδ hl)
      rw [max_lt_iff] at hy₁
      exact ⟨y, ⟨hy₁.2, hy₂⟩, hsub ⟨hy₁.1, hy₂.le⟩⟩
    filter_upwards [(h.isOpen.preimage (Continuous.prodMk_right y)).mem_nhds hyI,
      (hμc.comp (Continuous.prodMk_right y)).continuousAt.eventually_lt hc.continuousAt
        ((h.lt_levelPoint_iff hμ hv hyI).2 hy.2)] with s hs hlt
    exact hy.1.trans ((h.lt_levelPoint_iff hμ hv hs).1 hlt)
  · obtain ⟨y, hy, hyI⟩ : ∃ y ∈ Ioo (levelPoint μ I v s₀) u, y ∈ I s₀ := by
      obtain ⟨δ, hδ, hsub⟩ := exists_Ico_subset_of_mem_nhds
        ((h.isOpen_at s₀).mem_nhds hmem) ⟨u, hu⟩
      obtain ⟨y, hy₁, hy₂⟩ := exists_between (lt_min hδ hu)
      rw [lt_min_iff] at hy₂
      exact ⟨y, ⟨hy₁, hy₂.2⟩, hsub ⟨hy₁.le, hy₂.1⟩⟩
    have hgt : v s₀ < μ (y, s₀) :=
      (not_lt.1 fun e ↦ hy.1.not_gt ((h.lt_levelPoint_iff hμ hv hyI).1 e)).lt_of_ne
        fun e ↦ hy.1.ne' (h.eq_levelPoint hv hyI e.symm)
    filter_upwards [(h.isOpen.preimage (Continuous.prodMk_right y)).mem_nhds hyI,
      hc.continuousAt.eventually_lt (hμc.comp (Continuous.prodMk_right y)).continuousAt hgt]
      with s hs hlt
    refine lt_of_le_of_lt (not_lt.1 fun e ↦ ?_) hy.2
    exact hlt.not_gt ((h.lt_levelPoint_iff hμ hv hs).2 e)

end IsStarFold

end CobordismLow.Sites
