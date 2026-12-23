import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Part
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Coordinates
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.GridZoom
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Regrid

/-!
# Squeezing the intervals about the centre of an extremum

For a family with an extremum form and a rate in `(0, 1]` at each parameter, the ends of the
intervals of the last time move to `v + δ (end - v)`, with `v` the last time of the centre, and
those of the first time stay.  The family cut to these intervals has the same centres, slots and
labels.  The rates moving from one to the given ones deform the extremum families, natural in the
simplices, into the cut ones.

## Main definitions

* `CobordismLow.Sites.IsExtremum.squeezeGrid`: the moving intervals.
* `CobordismLow.Sites.squeezeMap`: cutting the simplices of a map by natural rates.

## Main results

* `CobordismLow.Sites.IsExtremumAt.isRegridding_squeeze`, `regrid_squeeze`: the cut family, its
  slot, class of labels and centres.
* `CobordismLow.Sites.isHomotopic_squeezeMap`: the cut map is homotopic to the map.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (fieldBord)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

variable {m : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory} {ε : ℝ} {C : Set (ℝ × ℝ)} {β : Fin m}
  {θ : ∀ i, Fin (k i + 1) →o Fin 2} {σ : StructuredFamily (fieldStructure labelType) m k a}

namespace IsExtremum

variable (hσ : IsExtremum σ ε)

/-- A time of the centre. -/
def centreTime (i : Fin 2) : C(Canon.TopologicalSimplex a.len, ℝ) :=
  ⟨fun s ↦ (centre σ s).2 i, (continuous_apply i).comp hσ.continuous_centre.snd⟩

include hσ

/-- The times of the centre lie in the box. -/
theorem centreTime_mem (i : Fin 2) (s : Canon.TopologicalSimplex a.len) :
    hσ.centreTime i s ∈ Ioo ((σ.family.intervals i).lo 0 s)
      ((σ.family.intervals i).hi (Fin.last _) s) :=
  σ.family.isBordismFamily_total.mem_box _ (hσ.isCentre_centre s).1 i

/-- The times of the centre lie in no interval. -/
theorem isBetween_centreTime (i : Fin 2) (s : Canon.TopologicalSimplex a.len) :
    IsBetween (σ.family.intervals i) (hσ.centreTime i s) s :=
  isBetween_of_not_surjects (hσ.isCentre_centre s).1 (Fin.le_last i) (hσ.isCentre_centre s).2

omit hσ in
/-- The factors of the two times, moving from one to one and the rate. -/
def squeezeFactor (r : C(Canon.TopologicalSimplex a.len, ℝ)) :
    Fin 2 → C(Canon.TopologicalSimplex a.len × unitInterval, ℝ) :=
  ![1, ⟨fun q ↦ 1 + (q.2 : ℝ) * (r q.1 - 1), by fun_prop⟩]

omit hσ in
/-- They are positive and at most one. -/
theorem squeezeFactor_mem {r : C(Canon.TopologicalSimplex a.len, ℝ)}
    (hr : ∀ s, r s ∈ Ioc (0 : ℝ) 1) (i : Fin 2)
    (q : Canon.TopologicalSimplex a.len × unitInterval) :
    squeezeFactor r i q ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := hr q.1
  obtain ⟨t₀, t₁⟩ := q.2.2
  fin_cases i
  · simp [squeezeFactor]
  · show 1 + (q.2 : ℝ) * (r q.1 - 1) ∈ Ioc (0 : ℝ) 1
    exact ⟨by nlinarith, by nlinarith⟩

/-- The intervals squeezed about the centre by moving rates, those of the first time fixed. -/
def squeezeGrid (r : C(Canon.TopologicalSimplex a.len, ℝ))
    (hr : ∀ s, r s ∈ Ioc (0 : ℝ) 1) :
    MovingGrid (Canon.TopologicalSimplex a.len × unitInterval) k :=
  (gridOf σ.family.intervals).zoom ContinuousMap.fst
    (fun i ↦ (hσ.centreTime i).comp ContinuousMap.fst) (squeezeFactor r)
    fun i q ↦ (squeezeFactor_mem hr i q).1

variable {r : C(Canon.TopologicalSimplex a.len, ℝ)} {hr : ∀ s, r s ∈ Ioc (0 : ℝ) 1}

/-- The squeezed intervals lie in the spans. -/
theorem squeezeGrid_span (q : Canon.TopologicalSimplex a.len × unitInterval) (i : Fin 2) :
    (σ.family.intervals i).lo 0 q.1 ≤ (hσ.squeezeGrid r hr).lo i 0 q ∧
      (hσ.squeezeGrid r hr).hi i (Fin.last _) q ≤ (σ.family.intervals i).hi (Fin.last _) q.1 :=
  MovingGrid.zoom_span_bounds (D := gridOf σ.family.intervals) (π := ContinuousMap.fst)
    (c := fun i ↦ (hσ.centreTime i).comp ContinuousMap.fst) (Λ := squeezeFactor r)
    (hΛ := fun i q ↦ (squeezeFactor_mem hr i q).1)
    (Ioo_subset_Icc_self (hσ.centreTime_mem i q.1)) (squeezeFactor_mem hr i q).2

/-- The members submerse onto the times over the squeezed intervals. -/
theorem squeezeGrid_regular (q : Canon.TopologicalSimplex a.len × unitInterval) (e : Ambient 2)
    (he : (e, q.1) ∈ σ.family.total) (i : Fin 2) (j : Fin (k i + 1))
    (hj : e.2 i ∈ Icc ((hσ.squeezeGrid r hr).lo i j q) ((hσ.squeezeGrid r hr).hi i j q)) :
    SurjectsOntoTimesFrom (verticalTangent σ.family.total (e, q.1)) i := by
  fin_cases i
  · exact σ.family.isBordismFamily_total.submersive (e, q.1) he 0 j
      (by simpa [squeezeGrid, MovingGrid.zoom, gridOf, squeezeFactor] using hj)
  · refine by_contra fun h ↦ hσ.isBetween_centreTime 1 q.1 j ?_
    have hv : e.2 1 = hσ.centreTime 1 q.1 :=
      congrArg (fun c : Ambient 2 ↦ c.2 1) (hσ.eq_centre ⟨he, h⟩)
    have := MovingGrid.mem_Icc_zoom_iff.1 hj
    simpa [gridOf, hv] using this

end IsExtremum

/-- Cutting to squeezed intervals is a regridding. -/
theorem IsExtremumAt.isRegridding_squeeze (h : IsExtremumAt ε C β θ σ)
    (r : C(Canon.TopologicalSimplex a.len, ℝ)) (hr : ∀ s, r s ∈ Ioc (0 : ℝ) 1)
    (w : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len × unitInterval)) :
    IsRegridding σ (ContinuousMap.fst.comp w) ((h.isExtremum.squeezeGrid r hr).grid w) where
  span i s := h.isExtremum.squeezeGrid_span (w s) i
  regular p _ hp i j hij := h.isExtremum.squeezeGrid_regular (w p.2) p.1 hp i j hij

/-- The cut family has the same centres, slots and class of labels. -/
theorem IsExtremumAt.regrid_squeeze (h : IsExtremumAt ε C β θ σ)
    {r : C(Canon.TopologicalSimplex a.len, ℝ)} {hr : ∀ s, r s ∈ Ioc (0 : ℝ) 1}
    {w : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len × unitInterval)}
    (hw : IsRegridding σ (ContinuousMap.fst.comp w) ((h.isExtremum.squeezeGrid r hr).grid w)) :
    IsExtremumAt ε C β θ (regrid hw) ∧ ∀ s, centre (regrid hw) s = centre σ (w s).1 := by
  have hbox : ∀ s, ((centre σ (w s).1).2, s) ∈
      ((h.isExtremum.squeezeGrid r hr).grid w).box := fun s i ↦ by
    obtain ⟨hv₀, hv₁⟩ := h.isExtremum.centreTime_mem i (w s).1
    have hpos := (IsExtremum.squeezeFactor_mem hr i (w s)).1
    simp [IsExtremum.squeezeGrid, MovingGrid.zoom, gridOf, IsExtremum.centreTime] at hv₀ hv₁ ⊢
    constructor <;> nlinarith [mul_pos hpos (sub_pos.2 hv₀), mul_pos hpos (sub_pos.2 hv₁)]
  obtain ⟨hex, hc⟩ := h.isExtremum.piece (isPiece_regrid hw) fun s ↦
    (mem_total_regridFamily_iff hw).2 ⟨hbox s, σ.family.mem_total_of_mem_part (h.mem_part _)⟩
  refine ⟨⟨hex, h.label_mem.piece (isPiece_regrid hw), fun s ↦ ?_, fun s i ↦ ?_⟩, hc⟩
  · rw [hc]
    exact ⟨hbox s, h.mem_part _⟩
  · rw [hc, ← h.slot_eq (w s).1 i]
    refine OrderHom.ext _ _ (funext fun j ↦ ?_)
    show (if _ < _ then (1 : Fin 2) else 0) = if _ < _ then (1 : Fin 2) else 0
    refine if_congr ?_ rfl rfl
    simp [IsExtremum.squeezeGrid, MovingGrid.zoom, gridOf, IsExtremum.centreTime, regrid,
      regridFamily, (IsExtremum.squeezeFactor_mem hr i (w s)).1]

section Map

variable {d : Local.Index 2} {K : SSet.{0}} {γ : Fin (Bridge.toCanonGamma.obj d.1).card}
  {η : ∀ i, Fin ((d.2.unop i).len + 1) →o Fin 2}
  (π : K ⟶ (extremumPart ε C d γ η : SSet.{0}))
  (δ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → C(Canon.TopologicalSimplex L.unop.len, ℝ))
  (hδ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) s, δ x s ∈ Ioc (0 : ℝ) 1)
  (hnat : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L),
    δ (K.map f x) = (δ x).comp (Canon.TopologicalSimplex.map f.unop))

/-- The moving intervals of each simplex. -/
abbrev squeezeGrids ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) :
    MovingGrid (Canon.TopologicalSimplex L.unop.len × unitInterval) fun i ↦ (d.2.unop i).len :=
  (π.app L x).2.isExtremum.squeezeGrid (δ x) (hδ x)

/-- The deformation of a map into the cut one. -/
def squeezeSweep : Sweep K (extremumPart ε C d γ η : SSet.{0}) :=
  (Sweep.ofGrid (π ≫ (extremumPart ε C d γ η).ι) (squeezeGrids π δ hδ)
    (fun L L' f x ↦ by
      have hfam := congrArg Subtype.val (NatTrans.naturality_apply π f x)
      have hv : ∀ i s, (π.app L' (K.map f x)).2.isExtremum.centreTime i s =
          (π.app L x).2.isExtremum.centreTime i (Canon.TopologicalSimplex.map f.unop s) :=
        fun i s ↦ congrArg (fun c : Ambient 2 ↦ c.2 i) <|
          (congrArg (fun τ ↦ centre τ s) hfam).trans (((π.app L x).2.map f.unop).2 s)
      have hI : ∀ i, (familyOf (π ≫ (extremumPart ε C d γ η).ι) (K.map f x)).family.intervals i =
          ((familyOf (π ≫ (extremumPart ε C d γ η).ι) x).family.intervals i).reindex
            OrderHom.id f.unop := fun i ↦
        congrArg (fun τ : StructuredFamily (fieldStructure labelType) _ _ L'.unop ↦
          τ.family.intervals i) hfam
      have hΛ : ∀ i q, IsExtremum.squeezeFactor (δ (K.map f x)) i q =
          IsExtremum.squeezeFactor (δ x) i
            (Canon.TopologicalSimplex.map f.unop q.1, q.2) := fun i q ↦ by
        rw [hnat f x]
        fin_cases i <;> rfl
      dsimp only [squeezeGrids, IsExtremum.squeezeGrid, MovingGrid.zoom, MovingGrid.comap, gridOf]
      congr 1 <;> (funext i j; refine ContinuousMap.ext fun q ↦ ?_)
      all_goals
        simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, ContinuousMap.prodMap_apply,
          Prod.map_fst, ContinuousMap.fst_apply, hv, hΛ]
        erw [hI i]
        rfl)
    (fun L x q i ↦ (π.app L x).2.isExtremum.squeezeGrid_span q i)
    (fun L x q z hz _ i j hj ↦ (π.app L x).2.isExtremum.squeezeGrid_regular q z hz i j hj)).lift
  _ fun L x b w ↦ ((π.app L x).2.regrid_squeeze
    ((π.app L x).2.isRegridding_squeeze (δ x) (hδ x) (b := ⦋b⦌) w)).1

/-- The simplices of a map cut by natural rates. -/
def squeezeMap : K ⟶ (extremumPart ε C d γ η : SSet.{0}) :=
  (squeezeSweep π δ hδ hnat).finish

/-- **The cut map is homotopic to the map.** -/
theorem isHomotopic_squeezeMap : Canon.IsHomotopic (squeezeMap π δ hδ hnat) π :=
  ((squeezeSweep π δ hδ hnat).isHomotopic (fun L x ↦ Subtype.ext <| by
    show regrid _ = (π.app L x).1
    have hJ : (squeezeGrids π δ hδ x).grid
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
          (familyOf (π ≫ (extremumPart ε C d γ η).ι) x).family.intervals := by
      funext i
      refine IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_)
        (funext fun j ↦ funext fun s ↦ ?_) <;>
      · fin_cases i <;>
          simp [squeezeGrids, IsExtremum.squeezeGrid, MovingGrid.zoom, gridOf,
            IsExtremum.squeezeFactor] <;> rfl
    refine StructuredFamily.eq_of_value_eq
      (BordismFamily.ext hJ (funext fun β ↦ Set.ext fun p ↦ ?_)) fun _ _ _ ↦ rfl
    refine ⟨fun hp ↦ hp.2, fun hp ↦ ⟨?_, hp⟩⟩
    rw [hJ]
    exact (BordismFamily.isBordismFamily _ β).mem_box _ hp)
    fun L x ↦ rfl).symm

end Map

end CobordismLow.Sites
