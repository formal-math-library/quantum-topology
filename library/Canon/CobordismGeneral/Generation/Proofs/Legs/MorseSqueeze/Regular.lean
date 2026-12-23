import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseSqueeze.Grid
import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseSqueeze.Member
import Canon.CobordismGeneral.Sites.Proofs.Patches.Coordinates
import Canon.CobordismGeneral.Sites.Proofs.Patches.Sweep

/-!
# The squeeze about a centre is regular

Let each member of a family have one centre and a narrow fold about it: the fold points in the
window zoomed by `b` keep their timed rows off the cuts zoomed by factors down to `a`.  Then the
intervals squeezed about the centre, the window to `b` and then the rows to `a`, are regular all
the way and keep the centre between them, in its slot.  So the squeeze deforms a map of simplicial
sets, naturally, into the cut one.

## Main definitions

* `CobordismGeneral.Generation.HasNarrowFold`: the fold of a thin window misses the moved cuts.
* `CobordismGeneral.Generation.morseSqueezeSweep`: the deformation of a map of simplicial sets.

## Main results

* `CobordismGeneral.Generation.surjects_morseSqueezeGrid`: the moving intervals are regular.
* `CobordismGeneral.Generation.mem_span_morseSqueezeGrid`, `slot_morseSqueezeGrid`: the centre
  stays, in the same slot.
* `CobordismGeneral.Generation.morseSqueezeSweep_finish`: the intervals and points of the cut map.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat CobordismLow
open CobordismGeneral.Sites (gridOf familyOf sweepOfGrid isRegridding_of_movingGrid)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep IsBetween)

noncomputable section

namespace CobordismGeneral.Generation

variable {n m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory} {D : FieldType (n + 1)}
  (σ : StructuredFamily (fieldStructure D) m k a)

/-- The times of a continuous choice of points. -/
def pointTimes {l : ℕ} (c : C(Canon.TopologicalSimplex l, Ambient (n + 1))) :
    C(Canon.TopologicalSimplex l, Fin (n + 1) → ℝ) :=
  ⟨fun s ↦ (c s).2, c.continuous.snd⟩

/-- The fold points in the window zoomed by `b` about the last time of `x` keep their timed rows
off the cuts for all zooms of these about `x` by factors from `a₀` to one. -/
def HasNarrowFold (s : Canon.TopologicalSimplex a.len) (p : ℕ) (x : Coord (n + 1)) (a₀ b : ℝ) :
    Prop :=
  ∀ e, IsFoldPoint σ s p e →
    signedLast n p x + b * (lowerLevel σ s p - signedLast n p x) ≤ signedLast n p e.2 →
      ∀ i, foldDir n p ≤ i → i < Fin.last n → ∀ r ∈ Icc a₀ 1,
        IsBetween (σ.family.intervals i) (x i + (e.2 i - x i) / r) s

variable {σ} {p : ℕ} {a' b' : C(Canon.TopologicalSimplex a.len, ℝ)}
  {hb : ∀ s, b' s ∈ Ioc (0 : ℝ) 1} {ha : ∀ s, a' s ∈ Ioc (0 : ℝ) 1}
  {c : C(Canon.TopologicalSimplex a.len, Ambient (n + 1))}
  (hc : ∀ q : Point (n + 1) a.len, IsCentre σ q.1 q.2 ↔ q.1 = c q.2)
include hc

/-- The times of the centre lie in the spans, between the intervals. -/
theorem centre_mem_span_and_isBetween (r : Fin (n + 1)) (s : Canon.TopologicalSimplex a.len) :
    pointTimes c s r ∈ Ioo ((σ.family.intervals r).lo 0 s)
        ((σ.family.intervals r).hi (Fin.last _) s) ∧
      IsBetween (σ.family.intervals r) (pointTimes c s r) s :=
  have h : IsCentre σ (c s) s := (hc (c s, s)).2 rfl
  ⟨σ.family.isBordismFamily_total.mem_box _ h.1 r, h.isBetween r⟩

/-- **The centre stays** in the moving span. -/
theorem mem_span_morseSqueezeGrid (q : Canon.TopologicalSimplex a.len × unitInterval) :
    pointTimes c q.1 ∈
      (morseSqueezeGrid (foldDir n p) hb ha (gridOf σ.family.intervals) (pointTimes c)).span q :=
  fun r ↦ by
  obtain ⟨h₁, h₂⟩ := (centre_mem_span_and_isBetween hc r q.1).1
  have hpos := (squeezeFactor_mem (i₀ := foldDir n p) hb ha r q).1
  rw [morseSqueezeGrid_lo, morseSqueezeGrid_hi]
  constructor
  · nlinarith [mul_pos hpos (sub_pos.2 h₁),
      show (gridOf σ.family.intervals).lo r 0 q.1 = (σ.family.intervals r).lo 0 q.1 from rfl]
  · nlinarith [mul_pos hpos (sub_pos.2 h₂),
      show (gridOf σ.family.intervals).hi r (Fin.last _) q.1 =
        (σ.family.intervals r).hi (Fin.last _) q.1 from rfl]

/-- The moving spans lie in the given ones. -/
theorem morseSqueezeGrid_span_of_centre (q : Canon.TopologicalSimplex a.len × unitInterval)
    (r : Fin (n + 1)) :
    (σ.family.intervals r).lo 0 q.1 ≤
        (morseSqueezeGrid (foldDir n p) hb ha (gridOf σ.family.intervals) (pointTimes c)).lo r 0 q ∧
      (morseSqueezeGrid (foldDir n p) hb ha (gridOf σ.family.intervals) (pointTimes c)).hi r
          (Fin.last _) q ≤
        (σ.family.intervals r).hi (Fin.last _) q.1 :=
  morseSqueezeGrid_span (D := gridOf σ.family.intervals) hb ha
    (Ioo_subset_Icc_self (centre_mem_span_and_isBetween hc r q.1).1)

omit hc in
/-- **The centre keeps its slot.** -/
theorem slot_morseSqueezeGrid {b : ℕ}
    (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex a.len × unitInterval))
    (r : Fin (n + 1)) (t : Canon.TopologicalSimplex b) :
    Sites.slot
        ((morseSqueezeGrid (foldDir n p) hb ha (gridOf σ.family.intervals) (pointTimes c)).grid w r)
        (pointTimes c (w t).1 r) t =
      Sites.slot (σ.family.intervals r) (pointTimes c (w t).1 r) (w t).1 := by
  refine OrderHom.ext _ _ (funext fun j ↦ ?_)
  change (if _ < _ then (1 : Fin 2) else 0) = if _ < _ then (1 : Fin 2) else 0
  refine if_congr ?_ rfl rfl
  rw [MovingGrid.grid_lo, morseSqueezeGrid_lo]
  have hpos := (squeezeFactor_mem (i₀ := foldDir n p) hb ha r (w t)).1
  rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_left hpos, sub_pos]
  rfl

/-- **The squeeze is regular**: over each moving interval the members submerse onto the times
from its direction. -/
theorem surjects_morseSqueezeGrid
    (hfold : ∀ s, HasNarrowFold σ s p (pointTimes c s) (a' s) (b' s))
    {q : Canon.TopologicalSimplex a.len × unitInterval} {e : Ambient (n + 1)}
    (he : (e, q.1) ∈ σ.family.total)
    (hspan : e.2 ∈
      (morseSqueezeGrid (foldDir n p) hb ha (gridOf σ.family.intervals) (pointTimes c)).span q)
    (r : Fin (n + 1)) (j : Fin (k r + 1))
    (hj : e.2 r ∈ Icc
      ((morseSqueezeGrid (foldDir n p) hb ha (gridOf σ.family.intervals) (pointTimes c)).lo r j q)
      ((morseSqueezeGrid (foldDir n p) hb ha (gridOf σ.family.intervals) (pointTimes c)).hi r j
        q)) :
    SurjectsOntoTimesFrom (verticalTangent σ.family.total (e, q.1)) r := by
  have hback : pointTimes c q.1 r +
      (e.2 r - pointTimes c q.1 r) / squeezeFactor (foldDir n p) b' a' r q ∈
        Icc ((σ.family.intervals r).lo j q.1) ((σ.family.intervals r).hi j q.1) :=
    (MovingGrid.mem_Icc_zoom_iff (D := gridOf σ.family.intervals)).1 hj
  have hΛ := squeezeFactor_mem (i₀ := foldDir n p) hb ha r q
  by_contra hs
  have hne : squeezeFactor (foldDir n p) b' a' r q ≠ 1 := fun h ↦
    hs (σ.family.isBordismFamily_total.submersive (e, q.1) he r j (by simpa [h] using hback))
  rcases (Fin.le_last r).eq_or_lt with rfl | hr
  · have hv : e = c q.1 := (hc (e, q.1)).1 ⟨he, hs⟩
    have hv' : e.2 (Fin.last n) = pointTimes c q.1 (Fin.last n) := by rw [hv]; rfl
    refine (centre_mem_span_and_isBetween hc (Fin.last n) q.1).2 j ?_
    simpa [hv'] using hback
  have hir : foldDir n p ≤ r := not_lt.1 fun h ↦ hne (squeezeFactor_of_lt h q)
  have hlast := (squeezeFactor_eq_one_or (i₀ := foldDir n p) (δ := b') (L := a') hr q).resolve_left
    hne
  have hwin := hspan (Fin.last n)
  rw [morseSqueezeGrid_lo, morseSqueezeGrid_hi, hlast] at hwin
  have hfp : IsFoldPoint σ q.1 p e := ⟨he, fun h ↦
    hs fun w ↦ (h w).imp fun v hv ↦ ⟨hv.1, fun d hd ↦ hv.2 d (hir.trans hd)⟩⟩
  refine hfold q.1 e hfp ?_ r hir hr _ ⟨le_squeezeFactor ha hr q, hΛ.2⟩ j hback
  obtain ⟨hlo, hhi⟩ : pointTimes c q.1 (Fin.last n) + b' q.1 *
        ((σ.family.intervals (Fin.last n)).lo 0 q.1 - pointTimes c q.1 (Fin.last n)) <
          e.2 (Fin.last n) ∧
      e.2 (Fin.last n) < pointTimes c q.1 (Fin.last n) + b' q.1 *
        ((σ.family.intervals (Fin.last n)).hi (Fin.last _) q.1 - pointTimes c q.1 (Fin.last n)) :=
    hwin
  simp only [signedLast, lowerLevel, kernelSign]
  split_ifs
  · simp only [one_mul]
    exact hlo.le
  · linear_combination hhi.le

omit hc

/-! ### The deformation of a map -/

section Map

variable {F : FieldType (n + 1)} {d : Local.Index (n + 1)} {K : SSet.{0}}
  (τ : K ⟶ (fieldBord F).obj d) (p : ℕ)
  (c : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    C(Canon.TopologicalSimplex L.unop.len, Ambient (n + 1)))
  (β α : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → C(Canon.TopologicalSimplex L.unop.len, ℝ))
  (hβ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) s, β x s ∈ Ioc (0 : ℝ) 1)
  (hα : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) s, α x s ∈ Ioc (0 : ℝ) 1)
  (hc : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) (q : Point (n + 1) L.unop.len),
    IsCentre (familyOf τ x) q.1 q.2 ↔ q.1 = c x q.2)
  (hcnat : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) t,
    c (K.map f x) t = c x (Canon.TopologicalSimplex.map f.unop t))
  (hβnat : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) t,
    β (K.map f x) t = β x (Canon.TopologicalSimplex.map f.unop t))
  (hαnat : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) t,
    α (K.map f x) t = α x (Canon.TopologicalSimplex.map f.unop t))
  (hfold : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) s,
    HasNarrowFold (familyOf τ x) s p (pointTimes (c x) s) (α x s) (β x s))

/-- The moving intervals of each simplex. -/
abbrev morseSqueezeGrids ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) :
    MovingGrid (Canon.TopologicalSimplex L.unop.len × unitInterval) fun i ↦ (d.2.unop i).len :=
  morseSqueezeGrid (foldDir n p) (hβ x) (hα x) (gridOf (familyOf τ x).family.intervals)
    (pointTimes (c x))

/-- **The squeeze of a map** into the bordisms about natural centres by natural allowed
factors `β` of the window and `α` of the rows. -/
def morseSqueezeSweep : Sweep K ((fieldBord F).obj d) :=
  sweepOfGrid τ (morseSqueezeGrids τ p c β α hβ hα)
    (fun L L' f x ↦ morseSqueezeGrid_eq (hβ x) (hα x) (hβ (K.map f x)) (hα (K.map f x))
      (Canon.TopologicalSimplex.map f.unop)
      (fun r i t ↦ by
        have hτ : familyOf τ (K.map f x) =
            (familyOf τ x).reindex some (fun _ ↦ OrderHom.id) f.unop :=
          NatTrans.naturality_apply τ f x
        exact ⟨by rw [hτ]; rfl, by rw [hτ]; rfl⟩)
      (fun t ↦ congrArg Prod.snd (hcnat f x t)) (hβnat f x) (hαnat f x))
    (fun L x q r ↦ morseSqueezeGrid_span_of_centre (hc x) q r)
    (fun L x q e he hspan r j hj ↦ surjects_morseSqueezeGrid (hc x) (hfold x) he hspan r j hj)

/-- **The cut map**: its intervals are those at the end of the squeeze and its points the points
of the map over their spans. -/
theorem morseSqueezeSweep_finish {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    (familyOf (morseSqueezeSweep τ p c β α hβ hα hc hcnat hβnat hαnat hfold).finish
        x).family.intervals =
        (morseSqueezeGrids τ p c β α hβ hα x).grid
          ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) ∧
      ∀ (e : Ambient (n + 1)) (s : Canon.TopologicalSimplex L.unop.len),
        (e, s) ∈
            (familyOf (morseSqueezeSweep τ p c β α hβ hα hc hcnat hβnat hαnat hfold).finish
              x).family.total ↔
          e.2 ∈ (morseSqueezeGrids τ p c β α hβ hα x).span (s, 1) ∧
            (e, s) ∈ (familyOf τ x).family.total :=
  ⟨rfl, fun _ _ ↦ (Sites.mem_total_regridFamily_iff
      (isRegridding_of_movingGrid τ (morseSqueezeGrids τ p c β α hβ hα)
        (fun q r ↦ morseSqueezeGrid_span_of_centre (hc x) q r)
        (fun _ _ he hspan r j hj ↦ surjects_morseSqueezeGrid (hc x) (hfold x) he hspan r j hj)
        (b := L.unop) ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)))).trans
    (and_congr (MovingGrid.mem_box_grid _ _) Iff.rfl)⟩

/-- The squeeze starts at the map. -/
theorem morseSqueezeSweep_zero {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    (morseSqueezeSweep τ p c β α hβ hα hc hcnat hβnat hαnat hfold).value x (b := L.unop.len)
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = τ.app L x := by
  change Sites.regrid _ = (familyOf τ x)
  have hJ : (morseSqueezeGrids τ p c β α hβ hα x).grid
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
        (familyOf τ x).family.intervals := by
    funext r
    have h := morseSqueezeGrid_zero (i₀ := foldDir n p) (hβ x) (hα x)
      (D := gridOf (familyOf τ x).family.intervals) (v := pointTimes (c x)) r
    exact IntervalFamily.ext (funext fun j ↦ funext fun s ↦ (h j s).1)
      (funext fun j ↦ funext fun s ↦ (h j s).2)
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext hJ (funext fun γ ↦ Set.ext fun z ↦ ?_)) fun _ _ _ ↦ rfl
  refine ⟨fun hz ↦ hz.2, fun hz ↦ ⟨?_, hz⟩⟩
  rw [hJ]
  exact (BordismFamily.isBordismFamily _ γ).mem_box _ hz

end Map

end CobordismGeneral.Generation
