import Canon.CobordismGeneral.Generation.Proofs.Legs.StarRegrid
import Canon.CobordismGeneral.Generation.Proofs.Star.Chart

/-!
# Squeezing families with charts

The chart of a star family gives its star profile, with the fold points of the members on its
graph, and the profiles agree on faces.  So the squeeze deforms maps into such families.  It
starts at the map, and all the way the families have charts whose fold is part of the fold of the
given one with all its points without rise.  A piece which has the points of the fold at the levels
of its intervals has a chart.

## Main definitions

* `CobordismGeneral.Generation.BirthChart.piece`: the chart of a piece.
* `CobordismGeneral.Generation.BirthChart.starProfile`: the profile of a chart.
* `CobordismGeneral.Generation.chartSqueezeSweep`, `chartSqueezeChart`: the deformation and its
  charts.

## Main results

* `CobordismGeneral.Generation.mem_foldSet_chartSqueezeChart`: the folds along the deformation.
* `CobordismGeneral.Generation.chartSqueezeSweep_start`: it starts at the map.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (IsStarFold IsStraightFold Sweep IsRegridding regrid regrid_self
  isPiece_regrid mem_total_regridFamily_iff)
open CobordismGeneral.Sites (IsPatchOf gridOf familyOf isRegridding_of_movingGrid)

noncomputable section

namespace CobordismGeneral.Generation

namespace BirthChart

variable {j m m' i : ℕ} {k k' : Fin (j + 2) → ℕ} {a b : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
  {τ : StructuredFamily (fieldStructure (labelType (j + 2))) m' k' b}
  {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
  (C : BirthChart p Q σ)

/-- The chart of a piece which has the points of the fold at the levels of its intervals of the
last time, these intervals lying in those of the family. -/
def piece (hτ : Stage.IsPiece i σ τ u)
    (hsub : ∀ s l, ∃ l', Ioo ((τ.family.intervals (Fin.last (j + 1))).lo l s)
        ((τ.family.intervals (Fin.last (j + 1))).hi l s) ⊆
      Ioo ((σ.family.intervals (Fin.last (j + 1))).lo l' (u s))
        ((σ.family.intervals (Fin.last (j + 1))).hi l' (u s)))
    (hmem : ∀ s, ∀ X ∈ C.foldSet (u s), ∀ l,
      C.profile (X, u s) ∈ Ioo ((τ.family.intervals (Fin.last (j + 1))).lo l s)
        ((τ.family.intervals (Fin.last (j + 1))).hi l s) →
      (C.axisPoint (X, u s), s) ∈ τ.family.total) :
    BirthChart p Q τ where
  size := C.size
  dom := _
  map := _
  func q := C.func (q.1, u q.2)
  shift z := C.shift (z.1, u z.2)
  form := C.form.piece hτ
  star := by
    have h := (C.isPatch.piece hτ).isFoldCurve_axisLine
      (F := fun q ↦ C.func (q.1, u q.2)) (p := p)
      ((C.smooth.pullback u.continuous).mono fun _ _ ↦ trivial) (fun s ↦ C.axis (u s))
      (fun _ hq ↦ C.time_axis _ hq.1) (fun _ hq ↦ C.time_last _ hq.1)
    refine
      { isOpen := h.isOpen
        subset := fun s X hX ↦ h.subset (X, s) hX
        closed := fun s X hX ↦ h.closed (X, s)
          (map_mem_closure (f := fun Y : ℝ ↦ ((Y, s) : ℝ × _)) (Continuous.prodMk_left s) hX.1
            fun _ hY ↦ hY) hX.2
        avoid := fun s X hX ↦ h.avoid (X, s) hX
        exists_level := fun s l v hv ↦ ?_
        unique := fun s l v hv X hX Y hY ↦ ?_
        rise := fun s l v hv X hX ↦ ?_ }
    all_goals obtain ⟨l', hl'⟩ := hsub s l
    · obtain ⟨X, hX, eX⟩ := C.star.exists_level (u s) l' v (hl' hv)
      refine ⟨X, ⟨hX, ?_⟩, eX⟩
      have := hmem s X hX l (by rw [show C.profile (X, u s) = v from eX]; exact hv)
      simpa [axisPoint, axisLine, inclPoint_eq] using this
    · exact C.star.unique (u s) l' v (hl' hv) X hX.1 Y hY.1
    · exact C.star.rise (u s) l' v (hl' hv) X hX.1

/-- The profile of a chart. -/
def starProfile : StarProfile (lastTwoGrid (gridOf σ.family.intervals)) where
  profile := C.profile
  foldSet := C.foldSet
  smooth := C.smooth_profile
  third s X := (C.axis s).third X
  star := C.star

/-- The fold points of the members are on the graph of the profile. -/
theorem isAxis_starProfile : IsAxis σ.family C.starProfile := fun z s hz hs ↦ by
  obtain ⟨X, hX, rfl⟩ := C.mem_foldPoints_iff.1 ⟨hz, hs⟩
  obtain ⟨e₀, e₁⟩ := C.time_axisPoint hX
  rw [e₀]
  exact ⟨hX, e₁⟩

/-- A chart of a pullback has the pulled back fold. -/
theorem foldSet_eq_reindex (f : b ⟶ a)
    {ρ : StructuredFamily (fieldStructure (labelType (j + 2))) m k b}
    (hρ : ρ = σ.reindex some (fun _ ↦ OrderHom.id) f) (C' : BirthChart p Q ρ)
    (s : Canon.TopologicalSimplex b.len) :
    C'.foldSet s = C.foldSet (Canon.TopologicalSimplex.map f s) := by
  subst hρ
  rw [(C.reindex f).foldSet_eq C' s, C.foldSet_reindex]

/-- A chart of a pullback has the pulled back values on the fold. -/
theorem profile_eq_reindex (f : b ⟶ a)
    {ρ : StructuredFamily (fieldStructure (labelType (j + 2))) m k b}
    (hρ : ρ = σ.reindex some (fun _ ↦ OrderHom.id) f) (C' : BirthChart p Q ρ)
    {s : Canon.TopologicalSimplex b.len} {X : ℝ}
    (hX : X ∈ C.foldSet (Canon.TopologicalSimplex.map f s)) :
    C'.profile (X, s) = C.profile (X, Canon.TopologicalSimplex.map f s) := by
  subst hρ
  rw [← C.foldSet_reindex f s] at hX
  exact ((C.reindex f).fold_congr C' hX).2.2

/-- A point of the fold without rise, or at a level inside a moving interval, stays in the box
during the squeeze. -/
theorem axisPoint_mem_span (q : Canon.TopologicalSimplex a.len × unitInterval) {X : ℝ}
    (hX : X ∈ C.foldSet q.1)
    (h : deriv (fun Y ↦ C.profile (Y, q.1)) X ≤ 0 ∨ ∃ l, C.profile (X, q.1) ∈
      Ioo (C.starProfile.squeezeGrid.lo 1 l q) (C.starProfile.squeezeGrid.hi 1 l q)) :
    (C.axisPoint (X, q.1)).2 ∈
      (starSqueezeGrid (gridOf σ.family.intervals) C.starProfile).span q := by
  have hkeep := C.starProfile.squeezeGrid_keep (z := q) hX h
  obtain ⟨hmem, -⟩ := C.mem_foldPoints_iff.2 ⟨X, hX, rfl⟩
  obtain ⟨e₀, e₁⟩ := C.time_axisPoint hX
  intro r
  induction r using direction_cases with
  | h₀ r =>
    rw [(starSqueezeGrid_lower _ C.starProfile r 0 q).1,
      (starSqueezeGrid_lower _ C.starProfile r (Fin.last _) q).2]
    exact σ.family.isBordismFamily_total.mem_box (C.axisPoint (X, q.1), q.1) hmem _
  | h₁ =>
    rw [(starSqueezeGrid_lastTwo _ C.starProfile 0 0).1,
      (starSqueezeGrid_lastTwo _ C.starProfile 0 (Fin.last _)).2]
    change (C.axisPoint (X, q.1)).2 (Fin.last j).castSucc ∈ _
    rw [e₀]
    exact hkeep 0
  | h₂ =>
    rw [(starSqueezeGrid_lastTwo _ C.starProfile 1 0).1,
      (starSqueezeGrid_lastTwo _ C.starProfile 1 (Fin.last _)).2]
    change (C.axisPoint (X, q.1)).2 (Fin.last (j + 1)) ∈ _
    rw [e₁]
    exact hkeep 1

end BirthChart

/-! ### Over the simplices of a map -/

variable {j : ℕ} {p : Fin (j + 2)} {Q : CriticalData (j + 2) → Prop}
  {d : Local.Index (j + 2)} {K : SSet.{0}} (τ : K ⟶ (fieldBord (labelType (j + 2))).obj d)
  (C : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), BirthChart p Q (familyOf τ x))

/-- **The squeeze of a map into families with charts.** -/
def chartSqueezeSweep : Sweep K ((fieldBord (labelType (j + 2))).obj d) :=
  starSqueezeSweep τ (fun _ x ↦ (C x).starProfile) (fun _ x ↦ (C x).isAxis_starProfile)
    (fun _ _ f x t ↦ (C x).foldSet_eq_reindex f.unop (NatTrans.naturality_apply τ f x) _ t)
    fun _ _ f x _ _ hX ↦
      (C x).profile_eq_reindex f.unop (NatTrans.naturality_apply τ f x) _ hX

variable {L : SimplexCategoryᵒᵖ} (x : K.obj L) {b : ℕ}
  (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval))

/-- The moving intervals regrid the family of a simplex. -/
theorem isRegridding_chartSqueeze :
    IsRegridding (a := ⦋b⦌) (familyOf τ x) ((ContinuousMap.fst).comp w)
      ((starSqueezeGrid (gridOf (familyOf τ x).family.intervals) (C x).starProfile).grid w) :=
  isRegridding_of_movingGrid τ
    (fun _ x ↦ starSqueezeGrid (gridOf (familyOf τ x).family.intervals) (C x).starProfile)
    (fun q r ↦ starSqueezeGrid_span _ (C x).starProfile r q)
    (fun _ _ hz hspan r i hi ↦
      surjects_starSqueezeGrid (C x).isAxis_starProfile hz hspan r i hi) (b := ⦋b⦌) w

/-- The families of the deformation are cuts along the moving intervals. -/
theorem chartSqueezeSweep_value :
    (chartSqueezeSweep τ C).value x w = regrid (isRegridding_chartSqueeze τ C x w) :=
  rfl

/-- A point of the fold without rise, or at a level inside a moving interval, is in the cut
family. -/
theorem axisPoint_mem_regrid (s : Canon.TopologicalSimplex b) {X : ℝ}
    (hX : X ∈ (C x).foldSet (w s).1)
    (h : deriv (fun Y ↦ (C x).profile (Y, (w s).1)) X ≤ 0 ∨ ∃ l, (C x).profile (X, (w s).1) ∈
      Ioo ((C x).starProfile.squeezeGrid.lo 1 l (w s))
        ((C x).starProfile.squeezeGrid.hi 1 l (w s))) :
    ((C x).axisPoint (X, (w s).1), s) ∈
      (regrid (isRegridding_chartSqueeze τ C x w)).family.total := by
  refine (mem_total_regridFamily_iff (isRegridding_chartSqueeze τ C x w)).2
    ⟨?_, ((C x).mem_foldPoints_iff.2 ⟨X, hX, rfl⟩).1⟩
  exact (MovingGrid.mem_box_grid _ _).2 ((C x).axisPoint_mem_span (w s) hX h)

/-- **The charts along the deformation.** -/
def chartSqueezeChart : BirthChart p Q (regrid (isRegridding_chartSqueeze τ C x w)) :=
  (C x).piece (isPiece_regrid _)
    (fun s l ↦ ⟨l, fun _ hv ↦
      have e := starSqueezeGrid_lastTwo (gridOf (familyOf τ x).family.intervals)
        (C x).starProfile 1 l
      have h := StarProfile.squeezeGrid_levels (C := (C x).starProfile) (z := w s) l
      ⟨(h.1.trans_eq (DFunLike.congr_fun e.1 (w s)).symm).trans_lt hv.1,
        hv.2.trans_le ((DFunLike.congr_fun e.2 (w s)).trans_le h.2)⟩⟩)
    fun s _ hX l hv ↦ axisPoint_mem_regrid τ C x w s hX (Or.inr ⟨l,
      have e := starSqueezeGrid_lastTwo (gridOf (familyOf τ x).family.intervals)
        (C x).starProfile 1 l
      ⟨(DFunLike.congr_fun e.1 (w s)).symm.trans_lt hv.1,
        hv.2.trans_eq (DFunLike.congr_fun e.2 (w s))⟩⟩)

/-- **The folds along the deformation** lie in the given ones and have all their points without
rise. -/
theorem mem_foldSet_chartSqueezeChart (s : Canon.TopologicalSimplex b) {X : ℝ} :
    (X ∈ (chartSqueezeChart τ C x w).foldSet s → X ∈ (C x).foldSet (w s).1) ∧
      (X ∈ (C x).foldSet (w s).1 → deriv (fun Y ↦ (C x).profile (Y, (w s).1)) X ≤ 0 →
        X ∈ (chartSqueezeChart τ C x w).foldSet s) := by
  refine ⟨fun hX ↦ hX.1, fun hX hd ↦ ⟨hX, ?_⟩⟩
  simpa [BirthChart.axisPoint, axisLine, inclPoint_eq] using
    axisPoint_mem_regrid τ C x w s hX (Or.inl hd)

/-- The deformation starts at the given map. -/
theorem chartSqueezeSweep_start :
    (chartSqueezeSweep τ C).value x (b := L.unop.len)
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = τ.app L x := by
  rw [chartSqueezeSweep_value]
  have key : ∀ (J : IntervalGrid (fun i ↦ (d.2.unop i).len) L.unop.len)
      (h : IsRegridding (familyOf τ x) ((ContinuousMap.fst).comp
        (((ContinuousMap.id _).prodMk (ContinuousMap.const _ (0 : unitInterval))) :
          C(Canon.TopologicalSimplex L.unop.len,
            Canon.TopologicalSimplex L.unop.len × unitInterval))) J),
      J = (familyOf τ x).family.intervals → regrid h = familyOf τ x := by
    rintro J h rfl
    exact regrid_self h
  refine key _ (isRegridding_chartSqueeze τ C x _)
    (funext fun r ↦ IntervalFamily.ext (funext fun i ↦ funext fun s ↦ ?_)
      (funext fun i ↦ funext fun s ↦ ?_))
  · exact (starSqueezeGrid_zero _ (C x).starProfile r i s).1
  · exact (starSqueezeGrid_zero _ (C x).starProfile r i s).2

end CobordismGeneral.Generation
