import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Extension
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Normal
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.StarStages
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.StraightChart

/-!
# Straightening star families

Let moving intervals over the simplices of a map into star families with positive charts squeeze
them to straight cuts.  Cutting along them and then moving to standard positions deforms the map,
naturally in the simplices, into the families of the straight data of the cuts.  All the way there
are charts whose fold is part of that of the given chart and keeps its points without rise, so
families without critical points stay so, and so do those with two in each member.

## Main definitions

* `CobordismLow.Sites.BirthChart.IsFoldPart`: a chart of part of a fold.
* `CobordismLow.Sites.IsSqueezing`: the moving intervals.
* `CobordismLow.Sites.IsSqueezing.squeezeSweep`, `straightenSweep`, `data`, `straightened`.
* `CobordismLow.Sites.IsSqueezing.centre`: a point of the fold at which frames are read.

## Main results

* `CobordismLow.Sites.IsSqueezing.exists_isFoldPart_squeeze`, `exists_isFoldPart_straighten`:
  the charts along the deformations.
* `CobordismLow.Sites.IsSqueezing.straightened_app`, `agrees_data`, `hasTwoCriticalPoints_data`.
* `CobordismLow.Sites.IsSqueezing.exists_isHomotopic`: straightening inside a subcomplex.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (fieldBord value)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

variable {m : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory} {ε : ℝ}
  {σ : StructuredFamily (fieldStructure labelType) m k a}

namespace BirthChart

variable {τ : StructuredFamily (fieldStructure labelType) m k b} (C : BirthChart ε σ)

/-- The fold of a chart over a map of parameters is part of that of the chart, with the same
slopes, and has all the points where the slope is not positive. -/
structure IsFoldPart (C' : BirthChart ε τ)
    (g : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) : Prop where
  /-- The first times of the fold are among those of the chart. -/
  subset : ∀ s, C'.foldSet s ⊆ C.foldSet (g s)
  /-- The slopes there are those of the chart. -/
  deriv_eq : ∀ s, ∀ x ∈ C'.foldSet s,
    deriv (fun y ↦ C'.profile (y, s)) x = deriv (fun y ↦ C.profile (y, g s)) x
  /-- The fold has the points where the slope is not positive. -/
  mem : ∀ s, ∀ x ∈ C.foldSet (g s), deriv (fun y ↦ C.profile (y, g s)) x ≤ 0 → x ∈ C'.foldSet s

variable {C}

/-- A part of a fold without critical point has none. -/
theorem IsFoldPart.deriv_ne_zero {C' : BirthChart ε τ}
    {g : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    (h : C.IsFoldPart C' g)
    (hno : ∀ s, ∀ x ∈ C.foldSet s, deriv (fun y ↦ C.profile (y, s)) x ≠ 0)
    (s : Canon.TopologicalSimplex b.len) {x : ℝ} (hx : x ∈ C'.foldSet s) :
    deriv (fun y ↦ C'.profile (y, s)) x ≠ 0 := by
  rw [h.deriv_eq s x hx]
  exact hno _ x (h.subset s hx)

/-- A part of a fold with descent in each member has descent in each member. -/
theorem IsFoldPart.exists_deriv_neg {C' : BirthChart ε τ}
    {g : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    (h : C.IsFoldPart C' g)
    (hdesc : ∀ s, ∃ x ∈ C.foldSet s, deriv (fun y ↦ C.profile (y, s)) x < 0)
    (s : Canon.TopologicalSimplex b.len) :
    ∃ x ∈ C'.foldSet s, deriv (fun y ↦ C'.profile (y, s)) x < 0 := by
  obtain ⟨x, hx, hd⟩ := hdesc (g s)
  exact ⟨x, h.mem s x hx hd.le, (h.deriv_eq s x (h.mem s x hx hd.le)).trans_lt hd⟩

/-- A family cut to intervals whose levels are among the old ones, and over which the points of
the fold at these levels and those without rise stay, has a chart of part of the fold. -/
theorem exists_isFoldPart_regrid (C : BirthChart ε σ)
    {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    {J : IntervalGrid k b.len} (h : IsRegridding σ c J)
    (hsub : ∀ s j, ∃ j', Ioo ((J 1).lo j s) ((J 1).hi j s) ⊆
      Ioo ((σ.family.intervals 1).lo j' (c s)) ((σ.family.intervals 1).hi j' (c s)))
    (hkeep : ∀ s, ∀ x ∈ C.foldSet (c s),
      (deriv (fun y ↦ C.profile (y, c s)) x ≤ 0 ∨
        ∃ j, C.profile (x, c s) ∈ Ioo ((J 1).lo j s) ((J 1).hi j s)) →
      (![x, C.profile (x, c s)], s) ∈ J.box) :
    ∃ C' : BirthChart ε (regrid h), C.IsFoldPart C' c := by
  have hpt : ∀ (x : ℝ) (s : Canon.TopologicalSimplex b.len), x ∈ C.foldSet (c s) →
      (![x, C.profile (x, c s)], s) ∈ J.box →
        inclPoint C.size (C.map (![x, 0], c s), s) ∈ (regrid h).family.total := fun x s hx hb ↦ by
    refine (mem_total_regridFamily_iff h).2 ⟨?_, ?_⟩
    · rw [timeParam, inclPoint_eq]
      show ((C.map (![x, 0], c s)).2, s) ∈ J.box
      rw [C.times_eq (q := (![x, 0], c s)) hx]
      simpa using hb
    · simpa [point, inclPoint_eq] using C.point_mem (q := (![x, 0], c s)) hx
  refine ⟨C.piece (isPiece_regrid h) hsub fun s j v hv x hx ex ↦
    hpt x s hx (hkeep s x hx (Or.inr ⟨j, ex ▸ hv⟩)), fun s x hx ↦ hx.1, fun s x _ ↦ rfl,
    fun s x hx hd ↦ ⟨hx, hpt x s hx (hkeep s x hx (Or.inl hd))⟩⟩

variable {G : MovingGrid (Canon.TopologicalSimplex a.len) k}
  {μ : ℝ × Canon.TopologicalSimplex a.len → ℝ} {p q : C(Canon.TopologicalSimplex a.len, ℝ)}

/-- Where the blend of a cut family is, its fold is part of that of the chart. -/
theorem IsStraightCut.isFoldPart_blendedChart (h : C.IsStraightCut G μ p q)
    (hkeep : ∀ s, ∀ x ∈ C.foldSet s, deriv (fun y ↦ C.profile (y, s)) x ≤ 0 →
      ![x, C.profile (x, s)] ∈ G.span s)
    (w : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len × unitInterval)) :
    C.IsFoldPart (h.isModelPatch.blendedChart w) (ContinuousMap.fst.comp w) := by
  have hd : ∀ {x : ℝ} {s : Canon.TopologicalSimplex a.len}, x ∈ spanFold G μ s →
      deriv (fun y ↦ μ (y, s)) x = deriv (fun y ↦ C.profile (y, s)) x :=
    fun {x s} hx ↦ (h.profile s x (hx 0)).deriv_eq
  refine ⟨fun s x hx ↦ ?_, fun s x hx ↦ ?_, fun s x hx hle ↦ ?_⟩
  · rw [IsModelPatch.foldSet_blendedChart] at hx
    exact h.subset _ (hx 0)
  · rw [IsModelPatch.foldSet_blendedChart] at hx
    exact hd hx
  · rw [IsModelPatch.foldSet_blendedChart]
    have hspan := hkeep _ x hx hle
    show ![x, μ (x, (w s).1)] ∈ G.span (w s).1
    have e : μ (x, (w s).1) = C.profile (x, (w s).1) :=
      h.profile_eq (show x ∈ Ioo _ _ from hspan 0)
    rw [e]
    exact hspan

/-- With descent in each member the data of the cut have two critical points in each member. -/
theorem IsStraightCut.hasTwoCriticalPoints (h : C.IsStraightCut G μ p q)
    (hkeep : ∀ s, ∀ x ∈ C.foldSet s, deriv (fun y ↦ C.profile (y, s)) x ≤ 0 →
      ![x, C.profile (x, s)] ∈ G.span s)
    (hdesc : ∀ s, ∃ x ∈ C.foldSet s, deriv (fun y ↦ C.profile (y, s)) x < 0) :
    HasTwoCriticalPoints μ p q := fun s ↦ by
  obtain ⟨x, hx, hd⟩ := hdesc s
  have hspan : x ∈ Ioo (G.lo 0 0 s) (G.hi 0 (Fin.last _) s) := hkeep s x hx hd.le 0
  rw [← (h.profile s x hspan).deriv_eq] at hd
  refine ⟨x, ⟨?_, ?_⟩, hd⟩
  · by_contra! hlt
    exact hd.not_gt (h.straight.left s x hspan.1 hlt.le).2
  · by_contra! hlt
    exact hd.not_gt (h.straight.right s x hlt.le hspan.2).2

/-- Charts of a family and of a reindexing have, along the map, the same points at the fractions
of the first and last intervals of the last time. -/
theorem point_levels_eq_reindex (C : BirthChart ε σ) (f : b ⟶ a)
    (hτ : τ = σ.reindex some (fun _ ↦ OrderHom.id) f) (C' : BirthChart ε τ)
    {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) (s : Canon.TopologicalSimplex b.len) :
    C'.lowerPoint θ h₀ h₁ s = C.lowerPoint θ h₀ h₁ (Canon.TopologicalSimplex.map f s) ∧
      C'.upperPoint θ h₀ h₁ s = C.upperPoint θ h₀ h₁ (Canon.TopologicalSimplex.map f s) := by
  have h := C.fold_eq_reindex f hτ C' s
  subst hτ
  have key : ∀ (v : Canon.TopologicalSimplex a.len → ℝ) (w : Canon.TopologicalSimplex b.len → ℝ),
      w s = v (Canon.TopologicalSimplex.map f s) →
        levelPoint C'.profile C'.foldSet w s =
          levelPoint C.profile C.foldSet v (Canon.TopologicalSimplex.map f s) := fun v w e ↦ by
    refine congrArg sSup (Set.ext fun x ↦ ?_)
    rw [mem_ofPred_eq, mem_ofPred_eq, e]
    refine ⟨fun hx ↦ ⟨h.1 ▸ hx.1, ?_⟩, fun hx ↦ ⟨h.1.symm ▸ hx.1, ?_⟩⟩
    · rw [← hx.2]
      simpa using (h.2 x hx.1 0).symm
    · rw [← hx.2]
      simpa using h.2 x (h.1.symm ▸ hx.1) 0
  exact ⟨key _ _ rfl, key _ _ rfl⟩

/-- Charts of a family and of a reindexing have, along the map, one extended profile. -/
theorem extendedProfile_eq_reindex (C : BirthChart ε σ) (f : b ⟶ a)
    (hτ : τ = σ.reindex some (fun _ ↦ OrderHom.id) f) (C' : BirthChart ε τ)
    (s : Canon.TopologicalSimplex b.len) (x : ℝ) :
    C'.extendedProfile (x, s) = C.extendedProfile (x, Canon.TopologicalSimplex.map f s) := by
  have h := C.fold_eq_reindex f hτ C' s
  subst hτ
  refine congrFun (C.extendedProfile_congr C' rfl rfl rfl rfl h.1 fun y hy ↦ ?_) x
  simpa using h.2 y (h.1.symm ▸ hy) 0

end BirthChart

/-! ### The deformations -/

section Deformations

variable {d : Local.Index 2} {K : SSet.{0}} {τ : K ⟶ (fieldBord labelType).obj d}
  {C : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), BirthChart ε (familyOf τ x)}
  {G : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    MovingGrid (Canon.TopologicalSimplex L.unop.len × unitInterval) fun i ↦ (d.2.unop i).len}
  {p q : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → C(Canon.TopologicalSimplex L.unop.len, ℝ)}

/-- Moving intervals over the simplices of a map into star families with positive charts squeeze
them to straight cuts. -/
structure IsSqueezing (τ : K ⟶ (fieldBord labelType).obj d)
    (C : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), BirthChart ε (familyOf τ x))
    (G : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
      MovingGrid (Canon.TopologicalSimplex L.unop.len × unitInterval) fun i ↦ (d.2.unop i).len)
    (p q : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → C(Canon.TopologicalSimplex L.unop.len, ℝ)) :
    Prop where
  /-- The charts are oriented by the frames. -/
  positive : ∀ ⦃L⦄ (x : K.obj L), (C x).IsPositive
  /-- The intervals agree on faces. -/
  natural : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L), G (K.map f x) =
    (G x).comap ((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id unitInterval))
  /-- They lie in the spans. -/
  span : ∀ ⦃L⦄ (x : K.obj L) z r,
    ((familyOf τ x).family.intervals r).lo 0 z.1 ≤ (G x).lo r 0 z ∧
      (G x).hi r (Fin.last _) z ≤ ((familyOf τ x).family.intervals r).hi (Fin.last _) z.1
  /-- The members are regular over them. -/
  regular : ∀ ⦃L⦄ (x : K.obj L) z (y : Ambient 2), (y, z.1) ∈ (familyOf τ x).family.total →
    y.2 ∈ (G x).span z → ∀ r j, y.2 r ∈ Icc ((G x).lo r j z) ((G x).hi r j z) →
      SurjectsOntoTimesFrom (verticalTangent (familyOf τ x).family.total (y, z.1)) r
  /-- They start at the intervals of the family. -/
  start : ∀ ⦃L⦄ (x : K.obj L),
    (G x).grid ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      (familyOf τ x).family.intervals
  /-- The intervals of the last time lie in intervals of the family. -/
  levels : ∀ ⦃L⦄ (x : K.obj L) z j, ∃ j', Ioo ((G x).lo 1 j z) ((G x).hi 1 j z) ⊆
    Ioo (((familyOf τ x).family.intervals 1).lo j' z.1)
      (((familyOf τ x).family.intervals 1).hi j' z.1)
  /-- They keep the points of the fold at their levels and those without rise. -/
  keep : ∀ ⦃L⦄ (x : K.obj L) z, ∀ X ∈ (C x).foldSet z.1,
    (deriv (fun Y ↦ (C x).profile (Y, z.1)) X ≤ 0 ∨
      ∃ j, (C x).profile (X, z.1) ∈ Ioo ((G x).lo 1 j z) ((G x).hi 1 j z)) →
    ![X, (C x).profile (X, z.1)] ∈ (G x).span z
  /-- They end at straight cuts. -/
  cut : ∀ ⦃L⦄ (x : K.obj L), (C x).IsStraightCut
    ((G x).comap ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)))
    (C x).extendedProfile (p x) (q x)

namespace IsSqueezing

variable (h : IsSqueezing τ C G p q)
include h

/-- The deformation to the cut families. -/
def squeezeSweep : Sweep K ((fieldBord labelType).obj d) :=
  Sweep.ofGrid τ G h.natural h.span h.regular

/-- It starts at the map. -/
theorem squeezeSweep_zero {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    h.squeezeSweep.value x (b := L.unop.len)
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = τ.app L x := by
  have key : ∀ (J : IntervalGrid (fun i ↦ (d.2.unop i).len) L.unop.len)
      (hJ : IsRegridding (familyOf τ x) (ContinuousMap.id _) J),
      J = (familyOf τ x).family.intervals → regrid hJ = familyOf τ x := by
    rintro J hJ rfl
    exact regrid_self hJ
  exact key _ _ (h.start x)

/-- **Along the squeeze the families have charts of parts of the folds.** -/
theorem exists_isFoldPart_squeeze {L : SimplexCategoryᵒᵖ} (x : K.obj L) (n : ℕ)
    (w : C(Canon.TopologicalSimplex n, Canon.TopologicalSimplex L.unop.len × unitInterval)) :
    ∃ C' : BirthChart ε (a := ⦋n⦌) (h.squeezeSweep.value x w :
      StructuredFamily (fieldStructure labelType) _ _ ⦋n⦌),
      (C x).IsFoldPart C' (ContinuousMap.fst.comp w) :=
  (C x).exists_isFoldPart_regrid
    (isRegridding_of_movingGrid τ G (h.span x) (h.regular x) (b := ⦋n⦌) w)
    (fun s j ↦ h.levels x (w s) j) fun s X hX hor ↦
      (MovingGrid.mem_box_grid _ _).2 (h.keep x (w s) X hX hor)

/-- The data of the straightened families. -/
def data {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    BirthData (Canon.TopologicalSimplex L.unop.len) (fun i ↦ (d.2.unop i).len)
      (Bridge.toCanonGamma.obj d.1).card ε :=
  (h.cut x).data

/-- The data agree on faces. -/
theorem agrees_data {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : K.obj L) :
    (h.data (K.map f x)).Agrees ((h.data x).comap (Canon.TopologicalSimplex.map f.unop)) :=
  (h.cut x).agrees_data (h.cut _) (NatTrans.naturality_apply τ f x) (h.positive x)
    (h.positive _) (by rw [h.natural f x]; rfl) fun X s ↦
      (C x).extendedProfile_eq_reindex f.unop (NatTrans.naturality_apply τ f x) (C _) s X

/-- A point of the fold of the data at which their frames are read. -/
def centre {L : SimplexCategoryᵒᵖ} (x : K.obj L) : C(Canon.TopologicalSimplex L.unop.len, ℝ) :=
  ⟨levelPoint (h.data x).profile (spanFold (h.data x).grid (h.data x).profile)
    (lowerLevel (h.data x).grid (1 / 2)),
    (h.cut x).straight.isStarFold.continuous_levelPoint (h.cut x).straight.smooth
      (isLevel_lowerLevel (by norm_num) (by norm_num)) (lowerLevel _ (1 / 2)).continuous⟩

/-- It is on the fold over the box. -/
theorem centre_mem {L : SimplexCategoryᵒᵖ} (x : K.obj L)
    (s : Canon.TopologicalSimplex L.unop.len) :
    h.centre x s ∈ spanFold (h.data x).grid (h.data x).profile s :=
  ((h.cut x).straight.isStarFold.levelPoint_spec
    (isLevel_lowerLevel (by norm_num) (by norm_num)) s).1

/-- It agrees on faces. -/
theorem centre_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : K.obj L)
    (s : Canon.TopologicalSimplex L'.unop.len) :
    h.centre (K.map f x) s = h.centre x (Canon.TopologicalSimplex.map f.unop s) := by
  have hX := h.agrees_data f x
  simp only [centre, ContinuousMap.coe_mk, levelPoint, spanFold, lowerLevel, ← hX.grid,
    ← hX.profile]
  rfl

/-- The frames of the data are oriented over the box. -/
theorem orientation_pos {L : SimplexCategoryᵒᵖ} (x : K.obj L)
    {u : (Fin 2 → ℝ) × Canon.TopologicalSimplex L.unop.len}
    (hu : foldTimes ε (h.data x).profile u ∈ (h.data x).grid.span u.2) :
    0 < orientation ε ((h.data x).frame u) :=
  (h.positive x).orientation_pos ((h.cut x).mem_dom hu) ((h.cut x).subset _ (hu 0))

/-- The deformation to standard positions. -/
def straightenSweep : Sweep K ((fieldBord labelType).obj d) :=
  blendSweep (τ := h.squeezeSweep.finish) (φ := fun _ x ↦ (C x).map) (X := fun _ x ↦ h.data x)
    (fun _ x ↦ (h.cut x).isModelPatch) (fun _ _ f x ↦ h.agrees_data f x)
    fun _ _ f x u s hu ↦ (h.cut (K.map f x)).point_data (NatTrans.naturality_apply τ f x)
      (h.positive x) (h.positive _) u s hu

/-- It starts at the end of the squeeze. -/
theorem straightenSweep_zero {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    h.straightenSweep.value x (b := L.unop.len)
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = h.squeezeSweep.finish.app L x :=
  (h.cut x).isModelPatch.blended_zero

/-- It ends at the families of the data. -/
theorem straightenSweep_one {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    h.straightenSweep.value x (b := L.unop.len)
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) =
        (h.data x).family (a := L.unop) (ContinuousMap.id _) :=
  (h.cut x).isModelPatch.blended_one

/-- **Along the blend the families have charts of parts of the folds.** -/
theorem exists_isFoldPart_straighten {L : SimplexCategoryᵒᵖ} (x : K.obj L) (n : ℕ)
    (w : C(Canon.TopologicalSimplex n, Canon.TopologicalSimplex L.unop.len × unitInterval)) :
    ∃ C' : BirthChart ε (a := ⦋n⦌) (h.straightenSweep.value x w :
      StructuredFamily (fieldStructure labelType) _ _ ⦋n⦌),
      (C x).IsFoldPart C' (ContinuousMap.fst.comp w) :=
  ⟨(h.cut x).isModelPatch.blendedChart (b := ⦋n⦌) w,
    (h.cut x).isFoldPart_blendedChart (fun s X hX hle ↦ h.keep x (s, 1) X hX (Or.inl hle)) w⟩

/-- The families of the data, as a map. -/
def straightened : K ⟶ (fieldBord labelType).obj d :=
  h.straightenSweep.finish

/-- Its values are the families of the data. -/
theorem straightened_app {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    h.straightened.app L x = (h.data x).family (a := L.unop) (ContinuousMap.id _) :=
  h.straightenSweep_one x

/-- With descent in each member the data have two critical points in each member. -/
theorem hasTwoCriticalPoints_data {L : SimplexCategoryᵒᵖ} (x : K.obj L)
    (hdesc : ∀ s, ∃ X ∈ (C x).foldSet s, deriv (fun Y ↦ (C x).profile (Y, s)) X < 0) :
    HasTwoCriticalPoints (h.data x).profile (p x) (q x) :=
  (h.cut x).hasTwoCriticalPoints (fun s X hX hle ↦ h.keep x (s, 1) X hX (Or.inl hle)) hdesc

/-- **Straightening inside a subcomplex** which has all the families with charts of parts of the
folds: a map into it is homotopic there to the families of the data. -/
theorem exists_isHomotopic {S : ((fieldBord labelType).obj d).Subcomplex}
    (hS : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) (n : ℕ)
      (z : ((fieldBord labelType).obj d).obj (op ⦋n⦌))
      (C' : BirthChart ε (a := ⦋n⦌) (z : StructuredFamily (fieldStructure labelType) _ _ ⦋n⦌))
      (g : C(Canon.TopologicalSimplex n, Canon.TopologicalSimplex L.unop.len)),
      (C x).IsFoldPart C' g → z ∈ S.obj _)
    {u : K ⟶ (S : SSet.{0})} (hu : u ≫ S.ι = τ) :
    ∃ v : K ⟶ (S : SSet.{0}), v ≫ S.ι = h.straightened ∧ Canon.IsHomotopic u v := by
  let H₁ := h.squeezeSweep.lift S fun L x n w ↦
    let ⟨C', hC'⟩ := h.exists_isFoldPart_squeeze x n w
    hS x n _ C' _ hC'
  let H₂ := h.straightenSweep.lift S fun L x n w ↦
    let ⟨C', hC'⟩ := h.exists_isFoldPart_straighten x n w
    hS x n _ C' _ hC'
  refine ⟨H₂.finish, rfl, ?_⟩
  exact (H₁.isHomotopic_finish fun L x ↦ Subtype.ext ((h.squeezeSweep_zero x).trans
    (congrArg (fun g : K ⟶ _ ↦ g.app L x) hu).symm)).trans
      (H₂.isHomotopic_finish fun L x ↦ Subtype.ext (h.straightenSweep_zero x))

end IsSqueezing

end Deformations

end CobordismLow.Sites
