import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Straightened

/-!
# Squeezing a star family to a straight grid

For a chart of a star family the intervals of the last time first lose a third at each end.  Then
the intervals of the first time before the fold move linearly to the interval between the points
at which it takes the levels at one sixth and at one third of the first of them, and those after
the fold to the interval between the points at one third and at one sixth, from above, of the last.
All the way the members submerse over the intervals, and at the end the fold is straight between
the two points at one third.

## Main definitions

* `CobordismLow.Sites.BirthChart.squeezeGrid`: the moving intervals.

## Main results

* `CobordismLow.Sites.isSqueezing`, `exists_isSqueezing`: they squeeze a map into families with
  charts to straight cuts, naturally in the simplices.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (fieldBord value)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

/-- The two halves of the time of the squeeze: direction one moves in the first, direction zero in
the second. -/
def squeezeTime : Fin 2 → C(unitInterval, unitInterval) :=
  ![⟨fun t ↦ projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1), by fun_prop⟩,
    ⟨fun t ↦ projIcc 0 1 zero_le_one (2 * (t : ℝ)), by fun_prop⟩]

/-- The ends of the two halves. -/
theorem squeezeTime_ends (r : Fin 2) : squeezeTime r 0 = 0 ∧ squeezeTime r 1 = 1 := by
  fin_cases r <;>
    constructor <;> refine Subtype.ext ?_ <;> norm_num [squeezeTime, coe_projIcc]

/-- The second half starts when the first is over. -/
theorem squeezeTime_eq_zero_or (t : unitInterval) :
    squeezeTime 0 t = 0 ∨ squeezeTime 1 t = 1 := by
  rcases le_or_gt (2 * (t : ℝ)) 1 with h | h
  · exact Or.inl (Subtype.ext (by simp [squeezeTime, coe_projIcc, h]))
  · exact Or.inr (Subtype.ext (by simp [squeezeTime, coe_projIcc, h.le]))

namespace BirthChart

variable {m : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory} {ε : ℝ}
  {σ : StructuredFamily (fieldStructure labelType) m k a} (C : BirthChart ε σ)

/-- An interval of the first time is wholly before the fold or wholly after it. -/
theorem first_lt_or_gt (s : Canon.TopologicalSimplex a.len) (j : Fin (k 0 + 1)) :
    (C.grid.hi 0 j s ≤ C.centre s → ∀ x ∈ C.foldSet s, C.grid.hi 0 j s < x) ∧
      (¬ C.grid.hi 0 j s ≤ C.centre s → ∀ x ∈ C.foldSet s, x < C.grid.lo 0 j s) := by
  obtain ⟨p, q, -, hI, -, -, hside⟩ := C.isStarFold.exists_eq_Ioo C.smooth s
  have hc : C.centre s ∈ Ioo p q := hI ▸ C.centre_mem s
  have := C.grid.lo_lt_hi 0 j s
  constructor <;> intro hj x hx <;> rw [hI] at hx <;> rcases hside j with h | h <;>
    first
      | exact h.trans_lt hx.1
      | exact hx.2.trans_le h
      | exact absurd hj (by linarith [hc.1, hc.2])

/-- The first interval of the first time is before the fold, the last after it. -/
theorem first_zero_last (s : Canon.TopologicalSimplex a.len) :
    C.grid.hi 0 0 s ≤ C.centre s ∧ ¬ C.grid.hi 0 (Fin.last _) s ≤ C.centre s := by
  have hc : C.centre s ∈ C.foldSet s := C.centre_mem s
  have h₀ := C.isStarFold.subset s hc 0
  have hlo : C.grid.lo 0 0 s < C.centre s := by simpa using h₀.1
  have hhi : C.centre s < C.grid.hi 0 (Fin.last _) s := by simpa using h₀.2
  refine ⟨?_, hhi.not_ge⟩
  by_contra! h
  exact C.isStarFold.avoid s _ hc 0 ⟨hlo.le, h.le⟩

/-- A time for the intervals before the fold and one for those after it. -/
def sideTime (l u : C(Canon.TopologicalSimplex a.len, ℝ)) (j : Fin (k 0 + 1)) :
    C(Canon.TopologicalSimplex a.len, ℝ) :=
  ⟨fun s ↦ if C.grid.hi 0 j s ≤ C.centre s then l s else u s, by
    refine continuous_if (fun s hs ↦ ?_) l.continuous.continuousOn u.continuous.continuousOn
    have hcl : IsClopen {s | C.grid.hi 0 j s ≤ C.centre s} := by
      refine ⟨isClosed_le (C.grid.hi 0 j).continuous C.continuous_centre, ?_⟩
      have e : {s | C.grid.hi 0 j s ≤ C.centre s} = {s | C.grid.hi 0 j s < C.centre s} :=
        Set.ext fun s ↦ ⟨fun h ↦ (C.first_lt_or_gt s j).1 h _ (C.centre_mem s),
          fun h ↦ le_of_lt (show C.grid.hi 0 j s < C.centre s from h)⟩
      rw [e]
      exact isOpen_lt (C.grid.hi 0 j).continuous C.continuous_centre
    simp [hcl.frontier_eq] at hs⟩

/-- The times of the sides are in order. -/
theorem monotone_sideTime {l u : C(Canon.TopologicalSimplex a.len, ℝ)}
    (s : Canon.TopologicalSimplex a.len) (h : l s ≤ u s) :
    Monotone fun j ↦ C.sideTime l u j s := fun i j hij ↦ by
  have := C.grid.monotone_hi 0 s hij
  simp only [sideTime, ContinuousMap.coe_mk]
  by_cases hi : C.grid.hi 0 i s ≤ C.centre s
  · rw [if_pos hi]
    split_ifs
    exacts [le_rfl, h]
  · rw [if_neg hi, if_neg fun hj ↦ hi (this.trans hj)]

/-- The left ends at the end of the squeeze. -/
def squeezedLo (r : Fin 2) : Fin (k r + 1) → C(Canon.TopologicalSimplex a.len, ℝ) :=
  match r with
  | 0 => C.sideTime (C.lowerPoint (1 / 6) (by norm_num) (by norm_num))
      (C.upperPoint (1 / 3) (by norm_num) (by norm_num))
  | 1 => fun j ↦
      ⟨fun s ↦ C.grid.lo 1 j s + (1 / 3) * (C.grid.hi 1 j s - C.grid.lo 1 j s), by fun_prop⟩

/-- The right ends at the end of the squeeze. -/
def squeezedHi (r : Fin 2) : Fin (k r + 1) → C(Canon.TopologicalSimplex a.len, ℝ) :=
  match r with
  | 0 => C.sideTime (C.lowerPoint (1 / 3) (by norm_num) (by norm_num))
      (C.upperPoint (1 / 6) (by norm_num) (by norm_num))
  | 1 => fun j ↦
      ⟨fun s ↦ C.grid.hi 1 j s - (1 / 3) * (C.grid.hi 1 j s - C.grid.lo 1 j s), by fun_prop⟩

/-- The intervals at the end of the squeeze. -/
def squeezedGrid : MovingGrid (Canon.TopologicalSimplex a.len) k where
  lo := C.squeezedLo
  hi := C.squeezedHi
  lo_lt_hi := Fin.forall_fin_two.2
    ⟨fun j s ↦ by
      show C.sideTime _ _ j s < C.sideTime _ _ j s
      simp only [sideTime, ContinuousMap.coe_mk]
      split_ifs
      · exact C.lowerPoint_lt (by norm_num) s
      · exact C.upperPoint_lt (by norm_num) s,
    fun j s ↦ by
      have := C.grid.lo_lt_hi 1 j s
      show C.grid.lo 1 j s + (1 / 3) * (C.grid.hi 1 j s - C.grid.lo 1 j s) <
        C.grid.hi 1 j s - (1 / 3) * (C.grid.hi 1 j s - C.grid.lo 1 j s)
      linarith⟩
  monotone_lo := Fin.forall_fin_two.2
    ⟨fun s ↦ by
      show Monotone fun j ↦ C.sideTime _ _ j s
      exact C.monotone_sideTime s (C.lowerPoint_lt_upperPoint (by norm_num) s).le,
    fun s i j h ↦ by
      have := C.grid.monotone_lo 1 s h
      have := C.grid.monotone_hi 1 s h
      show C.grid.lo 1 i s + (1 / 3) * (C.grid.hi 1 i s - C.grid.lo 1 i s) ≤
        C.grid.lo 1 j s + (1 / 3) * (C.grid.hi 1 j s - C.grid.lo 1 j s)
      linarith⟩
  monotone_hi := Fin.forall_fin_two.2
    ⟨fun s ↦ by
      show Monotone fun j ↦ C.sideTime _ _ j s
      exact C.monotone_sideTime s (C.lowerPoint_lt_upperPoint (by norm_num) s).le,
    fun s i j h ↦ by
      have := C.grid.monotone_lo 1 s h
      have := C.grid.monotone_hi 1 s h
      show C.grid.hi 1 i s - (1 / 3) * (C.grid.hi 1 i s - C.grid.lo 1 i s) ≤
        C.grid.hi 1 j s - (1 / 3) * (C.grid.hi 1 j s - C.grid.lo 1 j s)
      linarith⟩

/-- The moving intervals. -/
def squeezeGrid : MovingGrid (Canon.TopologicalSimplex a.len × unitInterval) k where
  lo r j := ((C.grid.mix C.squeezedGrid).lo r j).comp
    ((ContinuousMap.id _).prodMap (squeezeTime r))
  hi r j := ((C.grid.mix C.squeezedGrid).hi r j).comp
    ((ContinuousMap.id _).prodMap (squeezeTime r))
  lo_lt_hi r j _ := (C.grid.mix C.squeezedGrid).lo_lt_hi r j _
  monotone_lo r _ := (C.grid.mix C.squeezedGrid).monotone_lo r _
  monotone_hi r _ := (C.grid.mix C.squeezedGrid).monotone_hi r _

variable {C} {z : Canon.TopologicalSimplex a.len × unitInterval}

/-- The moving left ends. -/
theorem squeezeGrid_lo (r : Fin 2) (j : Fin (k r + 1)) :
    C.squeezeGrid.lo r j z = (1 - (squeezeTime r z.2 : ℝ)) * C.grid.lo r j z.1 +
      (squeezeTime r z.2 : ℝ) * C.squeezedGrid.lo r j z.1 :=
  rfl

/-- The moving right ends. -/
theorem squeezeGrid_hi (r : Fin 2) (j : Fin (k r + 1)) :
    C.squeezeGrid.hi r j z = (1 - (squeezeTime r z.2 : ℝ)) * C.grid.hi r j z.1 +
      (squeezeTime r z.2 : ℝ) * C.squeezedGrid.hi r j z.1 :=
  rfl

/-- The intervals of the last time stay inside those of the family. -/
theorem squeezeGrid_levels (j : Fin (k 1 + 1)) :
    C.grid.lo 1 j z.1 ≤ C.squeezeGrid.lo 1 j z ∧ C.squeezeGrid.hi 1 j z ≤ C.grid.hi 1 j z.1 := by
  have h := C.grid.lo_lt_hi 1 j z.1
  have h₀ := (squeezeTime 1 z.2).2.1
  have e : C.squeezedGrid.lo 1 j z.1 =
      C.grid.lo 1 j z.1 + (1 / 3) * (C.grid.hi 1 j z.1 - C.grid.lo 1 j z.1) := rfl
  have e' : C.squeezedGrid.hi 1 j z.1 =
      C.grid.hi 1 j z.1 - (1 / 3) * (C.grid.hi 1 j z.1 - C.grid.lo 1 j z.1) := rfl
  rw [squeezeGrid_lo, squeezeGrid_hi, e, e']
  constructor <;> nlinarith

/-- When the first time moves, the intervals of the last time are at their end. -/
theorem squeezeGrid_last (h : squeezeTime 1 z.2 = 1) :
    C.squeezeGrid.lo 1 0 z = lowerLevel C.grid (1 / 3) z.1 ∧
      C.squeezeGrid.hi 1 (Fin.last _) z = upperLevel C.grid (1 / 3) z.1 := by
  rw [squeezeGrid_lo, squeezeGrid_hi, h]
  simp only [Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
  exact ⟨rfl, rfl⟩

/-- A point of the fold above the level at a fraction comes after the point at it. -/
theorem lowerPoint_lt_of_lt {θ : ℝ} {h₀ : 0 < θ} {h₁ : θ < 1} {x : ℝ}
    {s : Canon.TopologicalSimplex a.len} (hx : x ∈ C.foldSet s)
    (h : lowerLevel C.grid θ s < C.profile (x, s)) : C.lowerPoint θ h₀ h₁ s < x := by
  have hl : IsLevel C.grid (lowerLevel C.grid θ) := isLevel_lowerLevel h₀ h₁
  refine lt_of_le_of_ne (not_lt.1 fun hlt ↦
    h.not_gt ((C.isStarFold.lt_levelPoint_iff C.smooth hl hx).2 hlt)) fun e ↦ ?_
  refine h.ne' ?_
  rw [← e]
  exact (C.isStarFold.levelPoint_spec hl s).2

/-- A point of the fold below the level at a fraction from above comes before the point at it. -/
theorem lt_upperPoint_of_lt {θ : ℝ} {h₀ : 0 < θ} {h₁ : θ < 1} {x : ℝ}
    {s : Canon.TopologicalSimplex a.len} (hx : x ∈ C.foldSet s)
    (h : C.profile (x, s) < upperLevel C.grid θ s) : x < C.upperPoint θ h₀ h₁ s :=
  (C.isStarFold.lt_levelPoint_iff C.smooth (isLevel_upperLevel h₀ h₁) hx).1 h

/-- The ends of the span of the first time move inwards to the points at one sixth. -/
theorem squeezeGrid_first :
    C.squeezeGrid.lo 0 0 z = (1 - (squeezeTime 0 z.2 : ℝ)) * C.grid.lo 0 0 z.1 +
        (squeezeTime 0 z.2 : ℝ) * C.lowerPoint (1 / 6) (by norm_num) (by norm_num) z.1 ∧
      C.squeezeGrid.hi 0 (Fin.last _) z =
        (1 - (squeezeTime 0 z.2 : ℝ)) * C.grid.hi 0 (Fin.last _) z.1 +
          (squeezeTime 0 z.2 : ℝ) * C.upperPoint (1 / 6) (by norm_num) (by norm_num) z.1 := by
  obtain ⟨h₀, h₁⟩ := C.first_zero_last z.1
  rw [squeezeGrid_lo, squeezeGrid_hi]
  exact ⟨by rw [show C.squeezedGrid.lo 0 0 z.1 = _ from if_pos h₀],
    by rw [show C.squeezedGrid.hi 0 (Fin.last _) z.1 = _ from if_neg h₁]⟩

/-- The moving intervals lie in the spans. -/
theorem squeezeGrid_span (r : Fin 2) :
    C.grid.lo r 0 z.1 ≤ C.squeezeGrid.lo r 0 z ∧
      C.squeezeGrid.hi r (Fin.last _) z ≤ C.grid.hi r (Fin.last _) z.1 := by
  fin_cases r
  · obtain ⟨e, e'⟩ := C.squeezeGrid_first (z := z)
    have hl : C.lowerPoint (1 / 6) (by norm_num) (by norm_num) z.1 ∈ C.foldSet z.1 :=
      (C.isStarFold.levelPoint_spec (isLevel_lowerLevel (by norm_num) (by norm_num)) z.1).1
    have hu : C.upperPoint (1 / 6) (by norm_num) (by norm_num) z.1 ∈ C.foldSet z.1 :=
      (C.isStarFold.levelPoint_spec (isLevel_upperLevel (by norm_num) (by norm_num)) z.1).1
    have b₀ : C.grid.lo 0 0 z.1 < C.lowerPoint (1 / 6) (by norm_num) (by norm_num) z.1 := by
      simpa using (C.isStarFold.subset z.1 hl 0).1
    have b₁ : C.upperPoint (1 / 6) (by norm_num) (by norm_num) z.1 <
        C.grid.hi 0 (Fin.last _) z.1 := by
      simpa using (C.isStarFold.subset z.1 hu 0).2
    have h₀ := (squeezeTime 0 z.2).2.1
    show C.grid.lo 0 0 z.1 ≤ C.squeezeGrid.lo 0 0 z ∧
      C.squeezeGrid.hi 0 (Fin.last _) z ≤ C.grid.hi 0 (Fin.last _) z.1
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
  · refine C.isStarFold.avoid z.1 x hx j ?_
    simpa [h] using hj
  obtain ⟨e, e'⟩ := C.squeezeGrid_last h
  rw [e, e'] at hμ
  have hl := lowerPoint_lt_of_lt (h₀ := show (0 : ℝ) < 1 / 3 by norm_num)
    (h₁ := show (1 / 3 : ℝ) < 1 by norm_num) hx hμ.1
  have hu := lt_upperPoint_of_lt (h₀ := show (0 : ℝ) < 1 / 3 by norm_num)
    (h₁ := show (1 / 3 : ℝ) < 1 by norm_num) hx hμ.2
  obtain ⟨hleft, hright⟩ := C.first_lt_or_gt z.1 j
  obtain ⟨t₀, t₁⟩ := (squeezeTime 0 z.2).2
  by_cases hs : C.grid.hi 0 j z.1 ≤ C.centre z.1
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

/-- **The members submerse over the moving intervals.** -/
theorem squeezeGrid_regular (y : Ambient 2) (hy : (y, z.1) ∈ σ.family.total)
    (hspan : y.2 ∈ C.squeezeGrid.span z) (r : Fin 2) (j : Fin (k r + 1))
    (hj : y.2 r ∈ Icc (C.squeezeGrid.lo r j z) (C.squeezeGrid.hi r j z)) :
    SurjectsOntoTimesFrom (verticalTangent σ.family.total (y, z.1)) r := by
  fin_cases r
  · by_contra hne
    obtain ⟨⟨u, s⟩, hu, he⟩ :
        ((y, z.1) : Point 2 a.len) ∈ (fun q ↦ inclPoint C.size (C.map q, q.2)) '' C.dom := by
      rw [C.isPatch.image_eq]
      exact ⟨trivial, hy⟩
    obtain rfl : s = z.1 := (C.point_snd (q := (u, s))).symm.trans (congrArg Prod.snd he)
    have h₀ : u 1 = 0 := (fold_not_surjects_iff C.ne_zero C.isPatch C.smooth C.times hu).1 <| by
      show ¬ SurjectsOntoTimesFrom
        (verticalTangent σ.family.total (inclPoint C.size (C.map (u, z.1), z.1))) 0
      rw [show inclPoint C.size (C.map (u, z.1), z.1) = (y, z.1) from he]
      exact hne
    have hy₂ : y.2 = (C.map (u, z.1)).2 := by
      rw [← C.point_time (q := (u, z.1))]
      exact (congrArg (fun p : Point 2 a.len ↦ p.1.2) he).symm
    rw [hy₂, C.times_eq hu] at hj hspan
    have hfold : u 0 ∈ C.foldSet z.1 := by
      show (![u 0, 0], z.1) ∈ C.dom
      rwa [show (![u 0, 0] : Fin 2 → ℝ) = u from funext (Fin.forall_fin_two.2 ⟨rfl, h₀.symm⟩)]
    exact notMem_Icc_squeezeGrid hfold (by simpa [h₀] using hspan 1) j (by simpa using hj)
  · obtain ⟨hlo, hhi⟩ := squeezeGrid_levels (C := C) (z := z) j
    exact σ.family.isBordismFamily_total.submersive (y, z.1) hy 1 j
      ⟨hlo.trans hj.1, hj.2.trans hhi⟩

/-- The moving span keeps the points of the fold at its levels and those without rise. -/
theorem squeezeGrid_keep {x : ℝ} (hx : x ∈ C.foldSet z.1)
    (h : deriv (fun y ↦ C.profile (y, z.1)) x ≤ 0 ∨
      ∃ j, C.profile (x, z.1) ∈ Ioo (C.squeezeGrid.lo 1 j z) (C.squeezeGrid.hi 1 j z)) :
    ![x, C.profile (x, z.1)] ∈ C.squeezeGrid.span z := by
  have hμ : C.profile (x, z.1) ∈
      Ioo (C.squeezeGrid.lo 1 0 z) (C.squeezeGrid.hi 1 (Fin.last _) z) := by
    rcases h with h | ⟨j, hj⟩
    · have hbox : C.grid.lo 1 0 z.1 < C.profile (x, z.1) ∧
          C.profile (x, z.1) < C.grid.hi 1 (Fin.last _) z.1 := by
        simpa [spanFold] using C.isStarFold.subset z.1 hx 1
      refine ⟨(C.squeezeGrid.lo_lt_hi 1 0 z).trans_le ?_,
        lt_of_le_of_lt ?_ (C.squeezeGrid.lo_lt_hi 1 (Fin.last _) z)⟩
      · by_contra! hlt
        exact h.not_gt (C.isStarFold.rise z.1 0 _
          ⟨hbox.1, hlt.trans_le (squeezeGrid_levels 0).2⟩ x hx rfl)
      · by_contra! hlt
        exact h.not_gt (C.isStarFold.rise z.1 (Fin.last _) _
          ⟨(squeezeGrid_levels (Fin.last _)).1.trans_lt hlt, hbox.2⟩ x hx rfl)
    · exact ⟨(C.squeezeGrid.monotone_lo 1 z (Fin.zero_le j)).trans_lt hj.1,
        hj.2.trans_le (C.squeezeGrid.monotone_hi 1 z (Fin.le_last j))⟩
  obtain ⟨e, e'⟩ := C.squeezeGrid_first (z := z)
  have hbox : C.grid.lo 0 0 z.1 < x ∧ x < C.grid.hi 0 (Fin.last _) z.1 := by
    simpa [spanFold] using C.isStarFold.subset z.1 hx 0
  have hfirst : x ∈ Ioo (C.squeezeGrid.lo 0 0 z) (C.squeezeGrid.hi 0 (Fin.last _) z) := by
    rw [e, e']
    rcases squeezeTime_eq_zero_or z.2 with h₀ | h₁
    · simpa [h₀] using hbox
    obtain ⟨f, f'⟩ := C.squeezeGrid_last h₁
    rw [f, f'] at hμ
    have g := C.grid.lo_lt_hi 1 0 z.1
    have g' := C.grid.lo_lt_hi 1 (Fin.last _) z.1
    have hl := lowerPoint_lt_of_lt (h₀ := show (0 : ℝ) < 1 / 6 by norm_num)
      (h₁ := show (1 / 6 : ℝ) < 1 by norm_num) hx
      ((by simp only [lowerLevel, ContinuousMap.coe_mk]; nlinarith :
        lowerLevel C.grid (1 / 6) z.1 ≤ lowerLevel C.grid (1 / 3) z.1).trans_lt hμ.1)
    have hu := lt_upperPoint_of_lt (h₀ := show (0 : ℝ) < 1 / 6 by norm_num)
      (h₁ := show (1 / 6 : ℝ) < 1 by norm_num) hx
      (hμ.2.trans_le (by simp only [upperLevel, ContinuousMap.coe_mk]; nlinarith :
        upperLevel C.grid (1 / 3) z.1 ≤ upperLevel C.grid (1 / 6) z.1))
    obtain ⟨t₀, t₁⟩ := (squeezeTime 0 z.2).2
    exact ⟨(convex_Iio x) hbox.1 hl (sub_nonneg.2 t₁) t₀ (sub_add_cancel _ _),
      (convex_Ioi x) hbox.2 hu (sub_nonneg.2 t₁) t₀ (sub_add_cancel _ _)⟩
  exact Fin.forall_fin_two.2 ⟨hfirst, hμ⟩

variable (C)

/-- Between the points at one sixth the fold is there and the extended profile is the profile. -/
theorem extendedProfile_of_mem {s : Canon.TopologicalSimplex a.len} {X : ℝ}
    (hX : X ∈ Icc (C.lowerPoint (1 / 6) (by norm_num) (by norm_num) s)
      (C.upperPoint (1 / 6) (by norm_num) (by norm_num) s)) :
    X ∈ C.foldSet s ∧ C.extendedProfile (X, s) = C.profile (X, s) ∧
      deriv (fun y ↦ C.extendedProfile (y, s)) X = deriv (fun y ↦ C.profile (y, s)) X := by
  refine ⟨?_, (C.extendedProfile_eventuallyEq hX).self_of_nhds,
    (C.extendedProfile_eventuallyEq hX).deriv_eq⟩
  obtain ⟨p, q, -, hI, -, -, -⟩ := C.isStarFold.exists_eq_Ioo C.smooth s
  have hl : C.lowerPoint (1 / 6) (by norm_num) (by norm_num) s ∈ C.foldSet s :=
    (C.isStarFold.levelPoint_spec (isLevel_lowerLevel (by norm_num) (by norm_num)) s).1
  have hu : C.upperPoint (1 / 6) (by norm_num) (by norm_num) s ∈ C.foldSet s :=
    (C.isStarFold.levelPoint_spec (isLevel_upperLevel (by norm_num) (by norm_num)) s).1
  rw [hI] at hl hu ⊢
  exact ⟨hl.1.trans_le hX.1, hX.2.trans_lt hu.2⟩

/-- Left of the window the extended profile rises below the level at one third. -/
theorem extendedProfile_left {s : Canon.TopologicalSimplex a.len} {X : ℝ}
    (h₀ : C.lowerPoint (1 / 6) (by norm_num) (by norm_num) s < X)
    (h₁ : X ≤ C.lowerPoint (1 / 3) (by norm_num) (by norm_num) s) :
    C.extendedProfile (X, s) ≤ lowerLevel C.grid (1 / 3) s ∧
      0 < deriv (fun x ↦ C.extendedProfile (x, s)) X := by
  obtain ⟨hX, e, e'⟩ := C.extendedProfile_of_mem
    ⟨h₀.le, h₁.trans (C.lowerPoint_lt_upperPoint (by norm_num) s).le⟩
  rw [e, e']
  have hle : C.profile (X, s) ≤ lowerLevel C.grid (1 / 3) s :=
    not_lt.1 fun h ↦ h₁.not_gt (lowerPoint_lt_of_lt hX h)
  have hlo : C.grid.lo 1 0 s < C.profile (X, s) := by
    simpa [spanFold] using (C.isStarFold.subset s hX 1).1
  refine ⟨hle, C.isStarFold.rise s 0 _ ⟨hlo, hle.trans_lt ?_⟩ X hX rfl⟩
  have := C.grid.lo_lt_hi 1 0 s
  simp only [lowerLevel, ContinuousMap.coe_mk]
  linarith

/-- Right of the window the extended profile rises above the level at one third from above. -/
theorem extendedProfile_right {s : Canon.TopologicalSimplex a.len} {X : ℝ}
    (h₀ : C.upperPoint (1 / 3) (by norm_num) (by norm_num) s ≤ X)
    (h₁ : X < C.upperPoint (1 / 6) (by norm_num) (by norm_num) s) :
    upperLevel C.grid (1 / 3) s ≤ C.extendedProfile (X, s) ∧
      0 < deriv (fun x ↦ C.extendedProfile (x, s)) X := by
  obtain ⟨hX, e, e'⟩ := C.extendedProfile_of_mem
    ⟨(C.lowerPoint_lt_upperPoint (by norm_num) s).le.trans h₀, h₁.le⟩
  rw [e, e']
  have hle : upperLevel C.grid (1 / 3) s ≤ C.profile (X, s) :=
    not_lt.1 fun h ↦ h₀.not_gt (lt_upperPoint_of_lt hX h)
  have hhi : C.profile (X, s) < C.grid.hi 1 (Fin.last _) s := by
    simpa [spanFold] using (C.isStarFold.subset s hX 1).2
  refine ⟨hle, C.isStarFold.rise s (Fin.last _) _ ⟨lt_of_lt_of_le ?_ hle, hhi⟩ X hX rfl⟩
  have := C.grid.lo_lt_hi 1 (Fin.last _) s
  simp only [upperLevel, ContinuousMap.coe_mk]
  linarith

/-- **At the end the fold is straight** between the points at one third. -/
theorem isStraightCut_squeezeGrid : C.IsStraightCut
    (C.squeezeGrid.comap ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)))
    C.extendedProfile (C.lowerPoint (1 / 3) (by norm_num) (by norm_num))
    (C.upperPoint (1 / 3) (by norm_num) (by norm_num)) := by
  set G := C.squeezeGrid.comap ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) with hG
  have elo : ∀ r j s, G.lo r j s = C.squeezedGrid.lo r j s := fun r j s ↦ by
    show C.squeezeGrid.lo r j (s, 1) = _
    rw [squeezeGrid_lo, (squeezeTime_ends r).2]
    simp
  have ehi : ∀ r j s, G.hi r j s = C.squeezedGrid.hi r j s := fun r j s ↦ by
    show C.squeezeGrid.hi r j (s, 1) = _
    rw [squeezeGrid_hi, (squeezeTime_ends r).2]
    simp
  have espan : ∀ s, G.lo 0 0 s = C.lowerPoint (1 / 6) (by norm_num) (by norm_num) s ∧
      G.hi 0 (Fin.last _) s = C.upperPoint (1 / 6) (by norm_num) (by norm_num) s := fun s ↦
    ⟨(elo _ _ _).trans (if_pos (C.first_zero_last s).1),
      (ehi _ _ _).trans (if_neg (C.first_zero_last s).2)⟩
  refine
    { straight :=
        { smooth := C.isSmoothAlongFibres_extendedProfile
          third := C.hasPositiveThird_extendedProfile
          inside := fun s ↦ ?_
          first := fun s j ↦ ?_
          left := fun s X h₀ h₁ ↦ ?_
          right := fun s X h₀ h₁ ↦ ?_
          rise := fun s X hX j hj ↦ ?_
          window := fun s X hX h₀ ↦ ?_ }
      regridding :=
        { span := fun r s ↦ C.squeezeGrid_span (z := (s, 1)) r
          regular := fun p hbox hp r j hj ↦ C.squeezeGrid_regular (z := (p.2, 1)) p.1 hp
            ((MovingGrid.mem_box_grid _ _).1 hbox) r j hj }
      subset := fun s X hX ↦
        (C.extendedProfile_of_mem ⟨((espan s).1 ▸ hX.1).le, ((espan s).2 ▸ hX.2).le⟩).1
      profile := fun s X hX ↦ C.extendedProfile_eventuallyEq
        ⟨((espan s).1 ▸ hX.1).le, ((espan s).2 ▸ hX.2).le⟩ }
  · rw [(espan s).1, (espan s).2]
    exact ⟨C.lowerPoint_lt (by norm_num) s, C.lowerPoint_lt_upperPoint (by norm_num) s,
      C.upperPoint_lt (by norm_num) s⟩
  · by_cases hs : C.grid.hi 0 j s ≤ C.centre s
    · exact Or.inl ((ehi _ _ _).trans (if_pos hs)).le
    · exact Or.inr ((elo _ _ _).trans (if_neg hs)).ge
  · rw [elo]
    exact C.extendedProfile_left ((espan s).1 ▸ h₀) h₁
  · rw [ehi]
    exact C.extendedProfile_right h₀ ((espan s).2 ▸ h₁)
  · obtain ⟨hXf, e, e'⟩ := C.extendedProfile_of_mem
      ⟨(C.lowerPoint_lt (by norm_num) s).le.trans hX.1,
        hX.2.trans (C.upperPoint_lt (by norm_num) s).le⟩
    rw [e, elo, ehi] at hj
    rw [e']
    have := C.grid.lo_lt_hi 1 j s
    have el : C.squeezedGrid.lo 1 j s =
      C.grid.lo 1 j s + (1 / 3) * (C.grid.hi 1 j s - C.grid.lo 1 j s) := rfl
    have eh : C.squeezedGrid.hi 1 j s =
      C.grid.hi 1 j s - (1 / 3) * (C.grid.hi 1 j s - C.grid.lo 1 j s) := rfl
    exact C.isStarFold.rise s j _ ⟨by linarith [hj.1], by linarith [hj.2]⟩ X hXf rfl
  · obtain ⟨hXf, e, -⟩ := C.extendedProfile_of_mem
      ⟨(C.lowerPoint_lt (by norm_num) s).le.trans hX.1,
        hX.2.trans (C.upperPoint_lt (by norm_num) s).le⟩
    have hne : C.lowerPoint (1 / 3) (by norm_num) (by norm_num) s ≠ X := fun h ↦
      (C.extendedProfile_left (h ▸ C.lowerPoint_lt (by norm_num) s) h.ge).2.ne' h₀
    have hne' : C.upperPoint (1 / 3) (by norm_num) (by norm_num) s ≠ X := fun h ↦
      (C.extendedProfile_right h.le (h ▸ C.upperPoint_lt (by norm_num) s)).2.ne' h₀
    rw [e, elo, ehi]
    have hlev : IsLevel C.grid (lowerLevel C.grid (1 / 3)) :=
      isLevel_lowerLevel (by norm_num) (by norm_num)
    have hlev' : IsLevel C.grid (upperLevel C.grid (1 / 3)) :=
      isLevel_upperLevel (by norm_num) (by norm_num)
    constructor
    · refine lt_of_le_of_ne (not_lt.1 fun h ↦ hX.1.not_gt
        ((C.isStarFold.lt_levelPoint_iff C.smooth hlev hXf).1 h)) fun h ↦ ?_
      exact hne (C.isStarFold.eq_levelPoint hlev hXf h.symm).symm
    · exact (C.isStarFold.lt_levelPoint_iff C.smooth hlev' hXf).2 (hX.2.lt_of_ne hne'.symm)

end BirthChart

section Map

variable {ε : ℝ} {d : Local.Index 2} {K : SSet.{0}} (τ : K ⟶ (fieldBord labelType).obj d)
  (C : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), BirthChart ε (familyOf τ x))

/-- The squeeze of the chart of a face is the squeeze of the chart. -/
theorem squeezeGrid_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : K.obj L) :
    (C (K.map f x)).squeezeGrid = (C x).squeezeGrid.comap
      ((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id unitInterval)) := by
  have hτ : familyOf τ (K.map f x) =
      (familyOf τ x).reindex some (fun _ ↦ OrderHom.id) f.unop :=
    NatTrans.naturality_apply τ f x
  have hI : gridOf (familyOf τ (K.map f x)).family.intervals =
      (gridOf (familyOf τ x).family.intervals).comap (Canon.TopologicalSimplex.map f.unop) := by
    rw [hτ]
    rfl
  have hlo : ∀ r j s, (C (K.map f x)).grid.lo r j s =
      (C x).grid.lo r j (Canon.TopologicalSimplex.map f.unop s) := fun r j s ↦
    congrArg (fun D : MovingGrid _ _ ↦ D.lo r j s) hI
  have hhi : ∀ r j s, (C (K.map f x)).grid.hi r j s =
      (C x).grid.hi r j (Canon.TopologicalSimplex.map f.unop s) := fun r j s ↦
    congrArg (fun D : MovingGrid _ _ ↦ D.hi r j s) hI
  have hc := fun s ↦ (C x).centre_eq_reindex f.unop hτ (C (K.map f x)) s
  have hp := fun (θ : ℝ) (h₀ : 0 < θ) (h₁ : θ < 1) s ↦
    (C x).point_levels_eq_reindex f.unop hτ (C (K.map f x)) h₀ h₁ s
  have key : ∀ r j s,
      (C (K.map f x)).squeezedGrid.lo r j s =
        (C x).squeezedGrid.lo r j (Canon.TopologicalSimplex.map f.unop s) ∧
      (C (K.map f x)).squeezedGrid.hi r j s =
        (C x).squeezedGrid.hi r j (Canon.TopologicalSimplex.map f.unop s) := by
    refine Fin.forall_fin_two.2 ⟨fun j s ↦ ?_, fun j s ↦ ?_⟩
    · constructor <;>
      · show (if _ ≤ _ then _ else _) = (if _ ≤ _ then _ else _)
        rw [hhi, hc, (hp _ _ _ _).1, (hp _ _ _ _).2]
    · constructor
      · show (C _).grid.lo 1 j s + (1 / 3) * ((C _).grid.hi 1 j s - (C _).grid.lo 1 j s) = _
        rw [hlo, hhi]
        rfl
      · show (C _).grid.hi 1 j s - (1 / 3) * ((C _).grid.hi 1 j s - (C _).grid.lo 1 j s) = _
        rw [hlo, hhi]
        rfl
  unfold BirthChart.squeezeGrid MovingGrid.comap
  congr 1 <;> (funext r j; refine ContinuousMap.ext fun z ↦ ?_)
  · show (1 - (squeezeTime r z.2 : ℝ)) * (C (K.map f x)).grid.lo r j z.1 +
      (squeezeTime r z.2 : ℝ) * (C (K.map f x)).squeezedGrid.lo r j z.1 = _
    rw [hlo, (key r j z.1).1]
    rfl
  · show (1 - (squeezeTime r z.2 : ℝ)) * (C (K.map f x)).grid.hi r j z.1 +
      (squeezeTime r z.2 : ℝ) * (C (K.map f x)).squeezedGrid.hi r j z.1 = _
    rw [hhi, (key r j z.1).2]
    rfl

/-- **The squeezes of positive charts squeeze a map to straight cuts.** -/
theorem isSqueezing (hC : ∀ ⦃L⦄ (x : K.obj L), (C x).IsPositive) :
    IsSqueezing τ C (fun _ x ↦ (C x).squeezeGrid)
      (fun _ x ↦ (C x).lowerPoint (1 / 3) (by norm_num) (by norm_num))
      (fun _ x ↦ (C x).upperPoint (1 / 3) (by norm_num) (by norm_num)) where
  positive := hC
  natural _ _ f x := squeezeGrid_map τ C f x
  span _ x z r := (C x).squeezeGrid_span r
  regular _ x z y hy hspan r j hj := (C x).squeezeGrid_regular y hy hspan r j hj
  start L x := by
    have h : ∀ r j (s : Canon.TopologicalSimplex L.unop.len),
        (C x).squeezeGrid.lo r j (s, 0) = (C x).grid.lo r j s ∧
          (C x).squeezeGrid.hi r j (s, 0) = (C x).grid.hi r j s := fun r j s ↦ by
      rw [BirthChart.squeezeGrid_lo, BirthChart.squeezeGrid_hi, (squeezeTime_ends r).1]
      simp
    exact funext fun r ↦ IntervalFamily.ext (funext fun j ↦ funext fun s ↦ (h r j s).1)
      (funext fun j ↦ funext fun s ↦ (h r j s).2)
  levels _ x z j :=
    have h := BirthChart.squeezeGrid_levels (C := C x) (z := z) j
    ⟨j, Ioo_subset_Ioo h.1 h.2⟩
  keep _ x z X hX h := BirthChart.squeezeGrid_keep hX h
  cut _ x := (C x).isStraightCut_squeezeGrid

omit C in
/-- **A map into families with charts squeezes to straight cuts** natural in the simplices. -/
theorem exists_isSqueezing
    (hτ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), Nonempty (BirthChart ε (familyOf τ x))) :
    ∃ (C : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), BirthChart ε (familyOf τ x))
      (G : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
        MovingGrid (Canon.TopologicalSimplex L.unop.len × unitInterval) fun i ↦ (d.2.unop i).len)
      (p q : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → C(Canon.TopologicalSimplex L.unop.len, ℝ)),
      IsSqueezing τ C G p q ∧
        (∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) s,
          p (K.map f x) s = p x (Canon.TopologicalSimplex.map f.unop s)) ∧
        ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) s,
          q (K.map f x) s = q x (Canon.TopologicalSimplex.map f.unop s) := by
  choose C hC using fun (L : SimplexCategoryᵒᵖ) (x : K.obj L) ↦ (hτ x).some.exists_isPositive
  refine ⟨fun L x ↦ C L x, _, _, _, isSqueezing τ (fun L x ↦ C L x) fun L x ↦ hC L x,
    fun L L' f x s ↦ ((C L x).point_levels_eq_reindex f.unop (NatTrans.naturality_apply τ f x)
      (C L' _) (θ := 1 / 3) (by norm_num) (by norm_num) s).1,
    fun L L' f x s ↦ ((C L x).point_levels_eq_reindex f.unop (NatTrans.naturality_apply τ f x)
      (C L' _) (θ := 1 / 3) (by norm_num) (by norm_num) s).2⟩

end Map

end CobordismLow.Sites
