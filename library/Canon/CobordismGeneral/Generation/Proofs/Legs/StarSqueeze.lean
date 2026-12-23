import Canon.CobordismGeneral.Generation.Proofs.Legs.StarProfile
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightRetarget
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Squeeze

/-!
# Squeezing the grid of a star family

Given a star profile in the last two directions, the intervals of the last time lose a third at
each end; then those of the direction before it move linearly to the intervals between the points
at one sixth and one third, on the side of the fold on which they are.  All the way the fold over
the moving window misses them, the fold keeps its levels and its points without rise, and at the
end the extension of the profile is straight between the points at one third.  The lower
directions are untouched, whatever the index.

## Main definitions

* `CobordismGeneral.Generation.StarProfile.squeezeGrid`: the moving intervals in two directions.
* `CobordismGeneral.Generation.starSqueezeGrid`: those in all directions.

## Main results

* `CobordismGeneral.Generation.StarProfile.notMem_Icc_squeezeGrid`: the fold misses them.
* `CobordismGeneral.Generation.StarProfile.squeezeGrid_keep`: they keep the fold where it matters.
* `CobordismGeneral.Generation.StarProfile.isStraightFold_squeeze`: the straight end.
* `CobordismGeneral.Generation.starSqueezeGrid_span`, `starSqueezeGrid_eq`: inside the old spans,
  natural in the parameters.
-/

open Set Filter Function Canon.Bordism CobordismLow CobordismLow.Sites
open scoped Topology unitInterval

noncomputable section

namespace CobordismGeneral.Generation

namespace StarProfile

variable {P : Type} [TopologicalSpace P] {k : Fin 2 → ℕ} {D : MovingGrid P k}
  (C : StarProfile D)

/-- An interval of the first time is wholly before the fold or wholly after it. -/
theorem first_lt_or_gt (s : P) (j : Fin (k 0 + 1)) :
    (D.hi 0 j s ≤ C.centre s → ∀ x ∈ C.foldSet s, D.hi 0 j s < x) ∧
      (¬ D.hi 0 j s ≤ C.centre s → ∀ x ∈ C.foldSet s, x < D.lo 0 j s) := by
  obtain ⟨p, q, -, hI, -, -, hside⟩ := C.star.exists_eq_Ioo C.smooth s
  have hc : C.centre s ∈ Ioo p q := hI ▸ (C.lowerPoint_spec _ _ s).1
  have := D.lo_lt_hi 0 j s
  constructor <;> intro hj x hx <;> rw [hI] at hx <;> rcases hside j with h | h <;>
    first
      | exact h.trans_lt hx.1
      | exact hx.2.trans_le h
      | exact absurd hj (by linarith [hc.1, hc.2])

/-- The first interval of the first time is before the fold, the last after it. -/
theorem first_zero_last (s : P) :
    D.hi 0 0 s ≤ C.centre s ∧ ¬ D.hi 0 (Fin.last _) s ≤ C.centre s := by
  have hc : C.centre s ∈ C.foldSet s := (C.lowerPoint_spec _ _ s).1
  have h₀ := C.star.subset s hc 0
  have hlo : D.lo 0 0 s < C.centre s := by simpa using h₀.1
  have hhi : C.centre s < D.hi 0 (Fin.last _) s := by simpa using h₀.2
  refine ⟨?_, hhi.not_ge⟩
  by_contra! h
  exact C.star.avoid s _ hc 0 ⟨hlo.le, h.le⟩

/-- A time for the intervals before the fold and one for those after it. -/
def sideTime (l u : C(P, ℝ)) (j : Fin (k 0 + 1)) : C(P, ℝ) :=
  ⟨fun s ↦ if D.hi 0 j s ≤ C.centre s then l s else u s, by
    refine continuous_if (fun s hs ↦ ?_) l.continuous.continuousOn u.continuous.continuousOn
    have hcl : IsClopen {s | D.hi 0 j s ≤ C.centre s} := by
      refine ⟨isClosed_le (D.hi 0 j).continuous C.centre.continuous, ?_⟩
      have e : {s | D.hi 0 j s ≤ C.centre s} = {s | D.hi 0 j s < C.centre s} :=
        Set.ext fun s ↦ ⟨fun h ↦ (C.first_lt_or_gt s j).1 h _ (C.lowerPoint_spec _ _ s).1,
          fun h ↦ le_of_lt (show D.hi 0 j s < C.centre s from h)⟩
      rw [e]
      exact isOpen_lt (D.hi 0 j).continuous C.centre.continuous
    simp [hcl.frontier_eq] at hs⟩

/-- The times of the sides are in order. -/
theorem monotone_sideTime {l u : C(P, ℝ)} (s : P) (h : l s ≤ u s) :
    Monotone fun j ↦ C.sideTime l u j s := fun i j hij ↦ by
  have := D.monotone_hi 0 s hij
  simp only [sideTime, ContinuousMap.coe_mk]
  by_cases hi : D.hi 0 i s ≤ C.centre s
  · rw [if_pos hi]
    split_ifs
    exacts [le_rfl, h]
  · rw [if_neg hi, if_neg fun hj ↦ hi (this.trans hj)]

/-- The left end of the span at the end of the squeeze. -/
def spanStart : C(P, ℝ) := C.lowerPoint (1 / 6) (by norm_num) (by norm_num)

/-- The right end of the span at the end of the squeeze. -/
def spanEnd : C(P, ℝ) := C.upperPoint (1 / 6) (by norm_num) (by norm_num)

/-- The point at which the straight part starts. -/
def straightStart : C(P, ℝ) := C.lowerPoint (1 / 3) (by norm_num) (by norm_num)

/-- The point at which the straight part ends. -/
def straightEnd : C(P, ℝ) := C.upperPoint (1 / 3) (by norm_num) (by norm_num)

/-- The four points come in their order. -/
theorem points_lt (s : P) : C.spanStart s < C.straightStart s ∧
    C.straightStart s < C.straightEnd s ∧ C.straightEnd s < C.spanEnd s :=
  ⟨C.lowerPoint_lt (by norm_num) s, C.lowerPoint_lt_upperPoint (by norm_num) s,
    C.upperPoint_lt (by norm_num) s⟩

/-- The left ends at the end of the squeeze. -/
def squeezedLo (r : Fin 2) : Fin (k r + 1) → C(P, ℝ) :=
  match r with
  | 0 => C.sideTime C.spanStart C.straightEnd
  | 1 => fun j ↦ ⟨fun s ↦ D.lo 1 j s + (1 / 3) * (D.hi 1 j s - D.lo 1 j s), by fun_prop⟩

/-- The right ends at the end of the squeeze. -/
def squeezedHi (r : Fin 2) : Fin (k r + 1) → C(P, ℝ) :=
  match r with
  | 0 => C.sideTime C.straightStart C.spanEnd
  | 1 => fun j ↦ ⟨fun s ↦ D.hi 1 j s - (1 / 3) * (D.hi 1 j s - D.lo 1 j s), by fun_prop⟩

/-- The intervals at the end of the squeeze. -/
def squeezedGrid : MovingGrid P k where
  lo := C.squeezedLo
  hi := C.squeezedHi
  lo_lt_hi := Fin.forall_fin_two.2
    ⟨fun j s ↦ by
      change C.sideTime _ _ j s < C.sideTime _ _ j s
      simp only [sideTime, ContinuousMap.coe_mk]
      split_ifs
      exacts [(C.points_lt s).1, (C.points_lt s).2.2],
    fun j s ↦ by
      have := D.lo_lt_hi 1 j s
      change D.lo 1 j s + (1 / 3) * (D.hi 1 j s - D.lo 1 j s) <
        D.hi 1 j s - (1 / 3) * (D.hi 1 j s - D.lo 1 j s)
      linarith⟩
  monotone_lo := Fin.forall_fin_two.2
    ⟨fun s ↦ C.monotone_sideTime s ((C.points_lt s).1.trans (C.points_lt s).2.1).le,
    fun s i j h ↦ by
      have := D.monotone_lo 1 s h
      have := D.monotone_hi 1 s h
      change D.lo 1 i s + (1 / 3) * (D.hi 1 i s - D.lo 1 i s) ≤
        D.lo 1 j s + (1 / 3) * (D.hi 1 j s - D.lo 1 j s)
      linarith⟩
  monotone_hi := Fin.forall_fin_two.2
    ⟨fun s ↦ C.monotone_sideTime s ((C.points_lt s).2.1.trans (C.points_lt s).2.2).le,
    fun s i j h ↦ by
      have := D.monotone_lo 1 s h
      have := D.monotone_hi 1 s h
      change D.hi 1 i s - (1 / 3) * (D.hi 1 i s - D.lo 1 i s) ≤
        D.hi 1 j s - (1 / 3) * (D.hi 1 j s - D.lo 1 j s)
      linarith⟩

/-- The moving intervals. -/
def squeezeGrid : MovingGrid (P × I) k where
  lo r j := ((D.mix C.squeezedGrid).lo r j).comp ((ContinuousMap.id _).prodMap (squeezeTime r))
  hi r j := ((D.mix C.squeezedGrid).hi r j).comp ((ContinuousMap.id _).prodMap (squeezeTime r))
  lo_lt_hi r j _ := (D.mix C.squeezedGrid).lo_lt_hi r j _
  monotone_lo r _ := (D.mix C.squeezedGrid).monotone_lo r _
  monotone_hi r _ := (D.mix C.squeezedGrid).monotone_hi r _

variable {C} {z : P × I}

/-- The moving left ends. -/
theorem squeezeGrid_lo (r : Fin 2) (j : Fin (k r + 1)) :
    C.squeezeGrid.lo r j z = (1 - (squeezeTime r z.2 : ℝ)) * D.lo r j z.1 +
      (squeezeTime r z.2 : ℝ) * C.squeezedGrid.lo r j z.1 :=
  rfl

/-- The moving right ends. -/
theorem squeezeGrid_hi (r : Fin 2) (j : Fin (k r + 1)) :
    C.squeezeGrid.hi r j z = (1 - (squeezeTime r z.2 : ℝ)) * D.hi r j z.1 +
      (squeezeTime r z.2 : ℝ) * C.squeezedGrid.hi r j z.1 :=
  rfl

/-- The squeeze starts at the given intervals. -/
theorem squeezeGrid_zero (r : Fin 2) (j : Fin (k r + 1)) (s : P) :
    C.squeezeGrid.lo r j (s, 0) = D.lo r j s ∧ C.squeezeGrid.hi r j (s, 0) = D.hi r j s := by
  rw [squeezeGrid_lo, squeezeGrid_hi, (squeezeTime_ends r).1]
  simp

/-- It ends at the squeezed intervals. -/
theorem squeezeGrid_one (r : Fin 2) (j : Fin (k r + 1)) (s : P) :
    C.squeezeGrid.lo r j (s, 1) = C.squeezedGrid.lo r j s ∧
      C.squeezeGrid.hi r j (s, 1) = C.squeezedGrid.hi r j s := by
  rw [squeezeGrid_lo, squeezeGrid_hi, (squeezeTime_ends r).2]
  simp

/-- The intervals of the last time stay inside the given ones. -/
theorem squeezeGrid_levels (j : Fin (k 1 + 1)) :
    D.lo 1 j z.1 ≤ C.squeezeGrid.lo 1 j z ∧ C.squeezeGrid.hi 1 j z ≤ D.hi 1 j z.1 := by
  have h := D.lo_lt_hi 1 j z.1
  have h₀ := (squeezeTime 1 z.2).2.1
  have e : C.squeezedGrid.lo 1 j z.1 =
      D.lo 1 j z.1 + (1 / 3) * (D.hi 1 j z.1 - D.lo 1 j z.1) := rfl
  have e' : C.squeezedGrid.hi 1 j z.1 =
      D.hi 1 j z.1 - (1 / 3) * (D.hi 1 j z.1 - D.lo 1 j z.1) := rfl
  rw [squeezeGrid_lo, squeezeGrid_hi, e, e']
  constructor <;> nlinarith

/-- When the first time moves, the intervals of the last time are at their end. -/
theorem squeezeGrid_last (h : squeezeTime 1 z.2 = 1) :
    C.squeezeGrid.lo 1 0 z = lowerLevel D (1 / 3) z.1 ∧
      C.squeezeGrid.hi 1 (Fin.last _) z = upperLevel D (1 / 3) z.1 := by
  rw [squeezeGrid_lo, squeezeGrid_hi, h]
  simp only [Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
  exact ⟨rfl, rfl⟩

/-- The ends of the span of the first time move inwards to the points at one sixth. -/
theorem squeezeGrid_first :
    C.squeezeGrid.lo 0 0 z = (1 - (squeezeTime 0 z.2 : ℝ)) * D.lo 0 0 z.1 +
        (squeezeTime 0 z.2 : ℝ) * C.spanStart z.1 ∧
      C.squeezeGrid.hi 0 (Fin.last _) z =
        (1 - (squeezeTime 0 z.2 : ℝ)) * D.hi 0 (Fin.last _) z.1 +
          (squeezeTime 0 z.2 : ℝ) * C.spanEnd z.1 := by
  obtain ⟨h₀, h₁⟩ := C.first_zero_last z.1
  rw [squeezeGrid_lo, squeezeGrid_hi]
  exact ⟨by rw [show C.squeezedGrid.lo 0 0 z.1 = _ from if_pos h₀],
    by rw [show C.squeezedGrid.hi 0 (Fin.last _) z.1 = _ from if_neg h₁]⟩

/-- The moving intervals lie in the spans. -/
theorem squeezeGrid_span (r : Fin 2) :
    D.lo r 0 z.1 ≤ C.squeezeGrid.lo r 0 z ∧
      C.squeezeGrid.hi r (Fin.last _) z ≤ D.hi r (Fin.last _) z.1 := by
  fin_cases r
  · obtain ⟨e, e'⟩ := squeezeGrid_first (C := C) (z := z)
    have b₀ : D.lo 0 0 z.1 < C.spanStart z.1 := by
      simpa [spanStart] using (C.star.subset z.1 (C.lowerPoint_spec _ _ z.1).1 0).1
    have b₁ : C.spanEnd z.1 < D.hi 0 (Fin.last _) z.1 := by
      simpa [spanEnd] using (C.star.subset z.1 (C.upperPoint_spec _ _ z.1).1 0).2
    have h₀ := (squeezeTime 0 z.2).2.1
    change D.lo 0 0 z.1 ≤ C.squeezeGrid.lo 0 0 z ∧
      C.squeezeGrid.hi 0 (Fin.last _) z ≤ D.hi 0 (Fin.last _) z.1
    rw [e, e']
    constructor <;> nlinarith
  · exact ⟨(squeezeGrid_levels 0).1, (squeezeGrid_levels (Fin.last _)).2⟩

/-- **The fold misses the moving intervals of the first time** over the moving window. -/
theorem notMem_Icc_squeezeGrid {x : ℝ} (hx : x ∈ C.foldSet z.1)
    (hμ : C.profile (x, z.1) ∈ Ioo (C.squeezeGrid.lo 1 0 z) (C.squeezeGrid.hi 1 (Fin.last _) z))
    (j : Fin (k 0 + 1)) : x ∉ Icc (C.squeezeGrid.lo 0 j z) (C.squeezeGrid.hi 0 j z) := by
  intro hj
  rw [squeezeGrid_lo, squeezeGrid_hi] at hj
  rcases squeezeTime_eq_zero_or z.2 with h | h
  · refine C.star.avoid z.1 x hx j ?_
    simpa [h] using hj
  obtain ⟨e, e'⟩ := squeezeGrid_last (C := C) h
  rw [e, e'] at hμ
  have hl : C.straightStart z.1 < x := C.lowerPoint_lt_of_lt hx hμ.1
  have hu : x < C.straightEnd z.1 := C.lt_upperPoint_of_lt hx hμ.2
  obtain ⟨hleft, hright⟩ := C.first_lt_or_gt z.1 j
  obtain ⟨t₀, t₁⟩ := (squeezeTime 0 z.2).2
  by_cases hs : D.hi 0 j z.1 ≤ C.centre z.1
  · have := hleft hs x hx
    rw [show C.squeezedGrid.hi 0 j z.1 = _ from if_pos hs] at hj
    rcases t₀.eq_or_lt with h₀ | h₀
    · rw [← h₀] at hj
      linarith [hj.2]
    · nlinarith [hj.2, mul_lt_mul_of_pos_left hl h₀,
        mul_le_mul_of_nonneg_left this.le (sub_nonneg.2 t₁)]
  · have := hright hs x hx
    rw [show C.squeezedGrid.lo 0 j z.1 = _ from if_neg hs] at hj
    rcases t₀.eq_or_lt with h₀ | h₀
    · rw [← h₀] at hj
      linarith [hj.1]
    · nlinarith [hj.1, mul_lt_mul_of_pos_left hu h₀,
        mul_le_mul_of_nonneg_left this.le (sub_nonneg.2 t₁)]

/-- The moving span keeps the points of the fold with values in the moving window. -/
theorem mem_span_squeezeGrid {x : ℝ} (hx : x ∈ C.foldSet z.1)
    (hμ : C.profile (x, z.1) ∈
      Ioo (C.squeezeGrid.lo 1 0 z) (C.squeezeGrid.hi 1 (Fin.last _) z)) :
    ![x, C.profile (x, z.1)] ∈ C.squeezeGrid.span z := by
  obtain ⟨e, e'⟩ := squeezeGrid_first (C := C) (z := z)
  have hbox : D.lo 0 0 z.1 < x ∧ x < D.hi 0 (Fin.last _) z.1 := by
    simpa [spanFold] using C.star.subset z.1 hx 0
  have hfirst : x ∈ Ioo (C.squeezeGrid.lo 0 0 z) (C.squeezeGrid.hi 0 (Fin.last _) z) := by
    rw [e, e']
    rcases squeezeTime_eq_zero_or z.2 with h₀ | h₁
    · simpa [h₀] using hbox
    obtain ⟨f, f'⟩ := squeezeGrid_last (C := C) h₁
    rw [f, f'] at hμ
    have hl : C.spanStart z.1 < x := (C.points_lt z.1).1.trans (C.lowerPoint_lt_of_lt hx hμ.1)
    have hu : x < C.spanEnd z.1 := (C.lt_upperPoint_of_lt hx hμ.2).trans (C.points_lt z.1).2.2
    obtain ⟨t₀, t₁⟩ := (squeezeTime 0 z.2).2
    exact ⟨(convex_Iio x) hbox.1 hl (sub_nonneg.2 t₁) t₀ (sub_add_cancel _ _),
      (convex_Ioi x) hbox.2 hu (sub_nonneg.2 t₁) t₀ (sub_add_cancel _ _)⟩
  exact Fin.forall_fin_two.2 ⟨hfirst, hμ⟩

/-- The moving span keeps the points of the fold at its levels and those without rise. -/
theorem squeezeGrid_keep {x : ℝ} (hx : x ∈ C.foldSet z.1)
    (h : deriv (fun y ↦ C.profile (y, z.1)) x ≤ 0 ∨
      ∃ j, C.profile (x, z.1) ∈ Ioo (C.squeezeGrid.lo 1 j z) (C.squeezeGrid.hi 1 j z)) :
    ![x, C.profile (x, z.1)] ∈ C.squeezeGrid.span z := by
  refine mem_span_squeezeGrid hx ?_
  rcases h with h | ⟨j, hj⟩
  · have hbox : D.lo 1 0 z.1 < C.profile (x, z.1) ∧
        C.profile (x, z.1) < D.hi 1 (Fin.last _) z.1 := by
      simpa [spanFold] using C.star.subset z.1 hx 1
    refine ⟨(C.squeezeGrid.lo_lt_hi 1 0 z).trans_le ?_,
      lt_of_le_of_lt ?_ (C.squeezeGrid.lo_lt_hi 1 (Fin.last _) z)⟩
    · by_contra! hlt
      exact h.not_gt (C.star.rise z.1 0 _
        ⟨hbox.1, hlt.trans_le (squeezeGrid_levels 0).2⟩ x hx rfl)
    · by_contra! hlt
      exact h.not_gt (C.star.rise z.1 (Fin.last _) _
        ⟨(squeezeGrid_levels (Fin.last _)).1.trans_lt hlt, hbox.2⟩ x hx rfl)
  · exact ⟨(C.squeezeGrid.monotone_lo 1 z (Fin.zero_le j)).trans_lt hj.1,
      hj.2.trans_le (C.squeezeGrid.monotone_hi 1 z (Fin.le_last j))⟩

variable (C)

/-- Left of the straight part the extension rises below the level at one third. -/
theorem extension_left {s : P} {X : ℝ} (h₀ : C.spanStart s < X) (h₁ : X ≤ C.straightStart s) :
    C.extension (X, s) ≤ lowerLevel D (1 / 3) s ∧ 0 < deriv (fun x ↦ C.extension (x, s)) X := by
  obtain ⟨hX, e, e'⟩ := C.extension_of_mem
    ⟨h₀.le, h₁.trans ((C.points_lt s).2.1.trans (C.points_lt s).2.2).le⟩
  rw [e, e']
  have hle : C.profile (X, s) ≤ lowerLevel D (1 / 3) s :=
    not_lt.1 fun h ↦ h₁.not_gt (C.lowerPoint_lt_of_lt hX h)
  have hlo : D.lo 1 0 s < C.profile (X, s) := by
    simpa [spanFold] using (C.star.subset s hX 1).1
  refine ⟨hle, C.star.rise s 0 _ ⟨hlo, hle.trans_lt ?_⟩ X hX rfl⟩
  have := D.lo_lt_hi 1 0 s
  simp only [lowerLevel, ContinuousMap.coe_mk]
  linarith

/-- Right of the straight part the extension rises above the level at one third from above. -/
theorem extension_right {s : P} {X : ℝ} (h₀ : C.straightEnd s ≤ X) (h₁ : X < C.spanEnd s) :
    upperLevel D (1 / 3) s ≤ C.extension (X, s) ∧
      0 < deriv (fun x ↦ C.extension (x, s)) X := by
  obtain ⟨hX, e, e'⟩ := C.extension_of_mem
    ⟨((C.points_lt s).1.trans (C.points_lt s).2.1).le.trans h₀, h₁.le⟩
  rw [e, e']
  have hle : upperLevel D (1 / 3) s ≤ C.profile (X, s) :=
    not_lt.1 fun h ↦ h₀.not_gt (C.lt_upperPoint_of_lt hX h)
  have hhi : C.profile (X, s) < D.hi 1 (Fin.last _) s := by
    simpa [spanFold] using (C.star.subset s hX 1).2
  refine ⟨hle, C.star.rise s (Fin.last _) _ ⟨lt_of_lt_of_le ?_ hle, hhi⟩ X hX rfl⟩
  have := D.lo_lt_hi 1 (Fin.last _) s
  simp only [upperLevel, ContinuousMap.coe_mk]
  linarith

/-- **At the end the fold is straight** between the points at one third. -/
theorem isStraightFold_squeeze :
    IsStraightFold C.squeezedGrid C.extension C.straightStart C.straightEnd := by
  have espan : ∀ s, C.squeezedGrid.lo 0 0 s = C.spanStart s ∧
      C.squeezedGrid.hi 0 (Fin.last _) s = C.spanEnd s :=
    fun s ↦ ⟨if_pos (C.first_zero_last s).1, if_neg (C.first_zero_last s).2⟩
  have hmem : ∀ {s X}, X ∈ Icc (C.straightStart s) (C.straightEnd s) →
      X ∈ C.foldSet s ∧ C.extension (X, s) = C.profile (X, s) ∧
        deriv (fun y ↦ C.extension (y, s)) X = deriv (fun y ↦ C.profile (y, s)) X :=
    fun {s X} hX ↦ C.extension_of_mem
      ⟨(C.points_lt s).1.le.trans hX.1, hX.2.trans (C.points_lt s).2.2.le⟩
  refine
    { smooth := C.isSmoothAlongFibres_extension
      third := C.hasPositiveThird_extension
      inside := fun s ↦ ?_
      first := fun s j ↦ ?_
      left := fun s X h₀ h₁ ↦ ?_
      right := fun s X h₀ h₁ ↦ ?_
      rise := fun s X hX j hj ↦ ?_
      window := fun s X hX h₀ ↦ ?_ }
  · rw [(espan s).1, (espan s).2]
    exact C.points_lt s
  · by_cases hs : D.hi 0 j s ≤ C.centre s
    · exact Or.inl (show C.sideTime _ _ j s ≤ _ from (if_pos hs).le)
    · exact Or.inr (show _ ≤ C.sideTime _ _ j s from (if_neg hs).ge)
  · exact C.extension_left ((espan s).1 ▸ h₀) h₁
  · exact C.extension_right h₀ ((espan s).2 ▸ h₁)
  · obtain ⟨hXf, e, e'⟩ := hmem hX
    rw [e] at hj
    rw [e']
    have := D.lo_lt_hi 1 j s
    obtain ⟨hj₁, hj₂⟩ : D.lo 1 j s + (1 / 3) * (D.hi 1 j s - D.lo 1 j s) ≤ C.profile (X, s) ∧
      C.profile (X, s) ≤ D.hi 1 j s - (1 / 3) * (D.hi 1 j s - D.lo 1 j s) := hj
    exact C.star.rise s j _ ⟨by linarith, by linarith⟩ X hXf rfl
  · obtain ⟨hXf, e, -⟩ := hmem hX
    have hne : C.straightStart s ≠ X := fun h ↦
      (C.extension_left (h ▸ (C.points_lt s).1) h.ge).2.ne' h₀
    have hne' : C.straightEnd s ≠ X := fun h ↦
      (C.extension_right h.le (h ▸ (C.points_lt s).2.2)).2.ne' h₀
    rw [e]
    change C.profile (X, s) ∈ Ioo (lowerLevel D (1 / 3) s) (upperLevel D (1 / 3) s)
    have hlev : IsLevel D (lowerLevel D (1 / 3)) :=
      isLevel_lowerLevel (by norm_num) (by norm_num)
    have hlev' : IsLevel D (upperLevel D (1 / 3)) :=
      isLevel_upperLevel (by norm_num) (by norm_num)
    constructor
    · refine lt_of_le_of_ne (not_lt.1 fun h ↦ hX.1.not_gt
        ((C.star.lt_levelPoint_iff C.smooth hlev hXf).1 h)) fun h ↦ ?_
      exact hne (C.star.eq_levelPoint hlev hXf h.symm).symm
    · exact (C.star.lt_levelPoint_iff C.smooth hlev' hXf).2 (hX.2.lt_of_ne hne'.symm)

/-- The squeeze depends only on the fold. -/
theorem squeezeGrid_eq {Q : Type} [TopologicalSpace Q] {E : MovingGrid Q k} (C' : StarProfile E)
    {s : P} {t : Q} (hset : C'.foldSet t = C.foldSet s)
    (hprofile : ∀ x ∈ C.foldSet s, C'.profile (x, t) = C.profile (x, s))
    (hgrid : ∀ r j, E.lo r j t = D.lo r j s ∧ E.hi r j t = D.hi r j s) (v : I) (r : Fin 2)
    (j : Fin (k r + 1)) :
    C'.squeezeGrid.lo r j (t, v) = C.squeezeGrid.lo r j (s, v) ∧
      C'.squeezeGrid.hi r j (t, v) = C.squeezeGrid.hi r j (s, v) := by
  have key : C'.squeezedGrid.lo r j t = C.squeezedGrid.lo r j s ∧
      C'.squeezedGrid.hi r j t = C.squeezedGrid.hi r j s := by
    fin_cases r
    · constructor <;>
      · change (if _ ≤ _ then _ else _) = (if _ ≤ _ then _ else _)
        simp only [centre, spanStart, spanEnd, straightStart, straightEnd, (hgrid 0 j).2,
          C.lowerPoint_eq C' hset hprofile (hgrid 1), C.upperPoint_eq C' hset hprofile (hgrid 1)]
        rfl
    · constructor
      · change E.lo 1 j t + _ * (E.hi 1 j t - E.lo 1 j t) = _
        rw [(hgrid 1 j).1, (hgrid 1 j).2]
        rfl
      · change E.hi 1 j t - _ * (E.hi 1 j t - E.lo 1 j t) = _
        rw [(hgrid 1 j).1, (hgrid 1 j).2]
        rfl
  rw [squeezeGrid_lo, squeezeGrid_hi, squeezeGrid_lo, squeezeGrid_hi]
  dsimp only
  rw [key.1, key.2, (hgrid r j).1, (hgrid r j).2]
  exact ⟨rfl, rfl⟩

end StarProfile

/-! ### All directions -/

variable {P : Type} [TopologicalSpace P] {j : ℕ} {k : Fin (j + 2) → ℕ}

/-- A direction is a lower one or one of the last two. -/
theorem direction_cases {motive : Fin (j + 2) → Prop} (h₀ : ∀ i : Fin j, motive i.castSucc.castSucc)
    (h₁ : motive (lastDirections j 0)) (h₂ : motive (lastDirections j 1)) (r : Fin (j + 2)) :
    motive r :=
  lastTwoCases (motive := motive) h₂ h₁ h₀ r

variable {D : MovingGrid P k}

variable (D) (C : StarProfile (lastTwoGrid D))

/-- The moving intervals squeezing a star in all directions. -/
def starSqueezeGrid : MovingGrid (P × I) k :=
  replaceLastTwo (D.comap ContinuousMap.fst) C.squeezeGrid

/-- The squeeze of the last two directions. -/
theorem lastTwoGrid_starSqueezeGrid :
    lastTwoGrid (starSqueezeGrid D C) = C.squeezeGrid :=
  lastTwoGrid_replaceLastTwo _ _

/-- The squeeze in the last two directions. -/
theorem starSqueezeGrid_lastTwo (r : Fin 2) (i : Fin (k (lastDirections j r) + 1)) :
    (starSqueezeGrid D C).lo (lastDirections j r) i = C.squeezeGrid.lo r i ∧
      (starSqueezeGrid D C).hi (lastDirections j r) i = C.squeezeGrid.hi r i := by
  rw [← lastTwoGrid_starSqueezeGrid D C]
  exact ⟨rfl, rfl⟩

/-- The squeeze keeps the lower directions. -/
theorem starSqueezeGrid_lower (r : Fin j) (i : Fin (k r.castSucc.castSucc + 1)) (z : P × I) :
    (starSqueezeGrid D C).lo r.castSucc.castSucc i z = D.lo r.castSucc.castSucc i z.1 ∧
      (starSqueezeGrid D C).hi r.castSucc.castSucc i z = D.hi r.castSucc.castSucc i z.1 := by
  obtain ⟨e, e'⟩ := replaceLastTwo_lower (D.comap ContinuousMap.fst) C.squeezeGrid
    (r := r.castSucc.castSucc) r.2
  exact ⟨DFunLike.congr_fun (congrFun e i) z, DFunLike.congr_fun (congrFun e' i) z⟩

/-- The moving spans lie in the given ones. -/
theorem starSqueezeGrid_span (r : Fin (j + 2)) (z : P × I) :
    D.lo r 0 z.1 ≤ (starSqueezeGrid D C).lo r 0 z ∧
      (starSqueezeGrid D C).hi r (Fin.last _) z ≤ D.hi r (Fin.last _) z.1 := by
  induction r using direction_cases with
  | h₀ i =>
    rw [(starSqueezeGrid_lower D C i 0 z).1, (starSqueezeGrid_lower D C i (Fin.last _) z).2]
    exact ⟨le_rfl, le_rfl⟩
  | h₁ =>
    rw [(starSqueezeGrid_lastTwo D C 0 0).1, (starSqueezeGrid_lastTwo D C 0 (Fin.last _)).2]
    exact StarProfile.squeezeGrid_span (C := C) (z := z) 0
  | h₂ =>
    rw [(starSqueezeGrid_lastTwo D C 1 0).1, (starSqueezeGrid_lastTwo D C 1 (Fin.last _)).2]
    exact StarProfile.squeezeGrid_span (C := C) (z := z) 1

/-- The squeeze starts at the given intervals. -/
theorem starSqueezeGrid_zero (r : Fin (j + 2)) (i : Fin (k r + 1)) (s : P) :
    (starSqueezeGrid D C).lo r i (s, 0) = D.lo r i s ∧
      (starSqueezeGrid D C).hi r i (s, 0) = D.hi r i s := by
  induction r using direction_cases with
  | h₀ a => exact starSqueezeGrid_lower D C a i (s, 0)
  | h₁ =>
    rw [(starSqueezeGrid_lastTwo D C 0 i).1, (starSqueezeGrid_lastTwo D C 0 i).2]
    exact StarProfile.squeezeGrid_zero (C := C) 0 i s
  | h₂ =>
    rw [(starSqueezeGrid_lastTwo D C 1 i).1, (starSqueezeGrid_lastTwo D C 1 i).2]
    exact StarProfile.squeezeGrid_zero (C := C) 1 i s

/-- The intervals at the end of the squeeze, in all directions. -/
def starSqueezedGrid : MovingGrid P k := replaceLastTwo D C.squeezedGrid

/-- At the end of the squeeze the last two directions cut a straight fold. -/
theorem isStraightFold_starSqueezedGrid :
    IsStraightFold (lastTwoGrid (starSqueezedGrid D C)) C.extension C.straightStart
      C.straightEnd := by
  rw [starSqueezedGrid, lastTwoGrid_replaceLastTwo]
  exact C.isStraightFold_squeeze

/-- The squeeze ends at these intervals. -/
theorem starSqueezeGrid_one (r : Fin (j + 2)) (i : Fin (k r + 1)) (s : P) :
    (starSqueezeGrid D C).lo r i (s, 1) = (starSqueezedGrid D C).lo r i s ∧
      (starSqueezeGrid D C).hi r i (s, 1) = (starSqueezedGrid D C).hi r i s := by
  induction r using direction_cases with
  | h₀ a =>
    obtain ⟨e, e'⟩ := replaceLastTwo_lower D C.squeezedGrid (r := a.castSucc.castSucc) a.2
    rw [(starSqueezeGrid_lower D C a i (s, 1)).1, (starSqueezeGrid_lower D C a i (s, 1)).2,
      starSqueezedGrid, e, e']
    exact ⟨rfl, rfl⟩
  | h₁ =>
    rw [(starSqueezeGrid_lastTwo D C 0 i).1, (starSqueezeGrid_lastTwo D C 0 i).2,
      (StarProfile.squeezeGrid_one (C := C) 0 i s).1,
      (StarProfile.squeezeGrid_one (C := C) 0 i s).2]
    rw [← lastTwoGrid_replaceLastTwo D C.squeezedGrid]
    exact ⟨rfl, rfl⟩
  | h₂ =>
    rw [(starSqueezeGrid_lastTwo D C 1 i).1, (starSqueezeGrid_lastTwo D C 1 i).2,
      (StarProfile.squeezeGrid_one (C := C) 1 i s).1,
      (StarProfile.squeezeGrid_one (C := C) 1 i s).2]
    rw [← lastTwoGrid_replaceLastTwo D C.squeezedGrid]
    exact ⟨rfl, rfl⟩

/-- **The squeeze is natural**: along a map of parameters over which the intervals, folds and
values on the folds agree, so do the moving intervals. -/
theorem starSqueezeGrid_eq {Q : Type} [TopologicalSpace Q] {D' : MovingGrid Q k}
    (C' : StarProfile (lastTwoGrid D')) (g : C(Q, P))
    (hgrid : ∀ r i t, D'.lo r i t = D.lo r i (g t) ∧ D'.hi r i t = D.hi r i (g t))
    (hset : ∀ t, C'.foldSet t = C.foldSet (g t))
    (hprofile : ∀ t, ∀ x ∈ C.foldSet (g t), C'.profile (x, t) = C.profile (x, g t)) :
    starSqueezeGrid D' C' = (starSqueezeGrid D C).comap (g.prodMap (ContinuousMap.id I)) := by
  have key : ∀ r i z,
      (starSqueezeGrid D' C').lo r i z = (starSqueezeGrid D C).lo r i (g z.1, z.2) ∧
        (starSqueezeGrid D' C').hi r i z = (starSqueezeGrid D C).hi r i (g z.1, z.2) := by
    intro r i z
    induction r using direction_cases with
    | h₀ a =>
      rw [(starSqueezeGrid_lower D' C' a i z).1, (starSqueezeGrid_lower D' C' a i z).2,
        (starSqueezeGrid_lower D C a i (g z.1, z.2)).1,
        (starSqueezeGrid_lower D C a i (g z.1, z.2)).2]
      exact hgrid _ i z.1
    | h₁ =>
      rw [(starSqueezeGrid_lastTwo D' C' 0 i).1, (starSqueezeGrid_lastTwo D' C' 0 i).2,
        (starSqueezeGrid_lastTwo D C 0 i).1, (starSqueezeGrid_lastTwo D C 0 i).2]
      exact C.squeezeGrid_eq C' (hset z.1) (hprofile z.1) (fun r i ↦ hgrid _ i z.1) z.2 0 i
    | h₂ =>
      rw [(starSqueezeGrid_lastTwo D' C' 1 i).1, (starSqueezeGrid_lastTwo D' C' 1 i).2,
        (starSqueezeGrid_lastTwo D C 1 i).1, (starSqueezeGrid_lastTwo D C 1 i).2]
      exact C.squeezeGrid_eq C' (hset z.1) (hprofile z.1) (fun r i ↦ hgrid _ i z.1) z.2 1 i
  generalize hG : starSqueezeGrid D' C' = G at key ⊢
  obtain ⟨lo, hi, h₁, h₂, h₃⟩ := G
  unfold MovingGrid.comap
  congr 1 <;> (funext r i; refine ContinuousMap.ext fun z ↦ ?_)
  exacts [(key r i z).1, (key r i z).2]

end CobordismGeneral.Generation
