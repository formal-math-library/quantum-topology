import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkChart
import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkChartStages
import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkFamilyNatural
import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkStart
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarChain

/-!
# The shrink of families with charts

With factors for the last time which agree on faces and are large, the stages of the shrink in
charts deform a map into families with charts.  The deformation starts where the squeeze ends.
With the marks of the star part as factors it is a link of a straightening: it keeps the classes.

## Main definitions

* `CobordismGeneral.Generation.chartShrinkSweep`: the deformation.
* `CobordismGeneral.Generation.starShrinkSweep`: that of the star part.

## Main results

* `CobordismGeneral.Generation.chartShrinkSweep_start`: it starts at the end of the squeeze.
* `CobordismGeneral.Generation.starShrinkSweep_start`, `keepsStarClasses_starShrinkSweep`: the
  star part.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep IsRegridding regrid)
open CobordismGeneral.Sites (gridOf familyOf labelled_comp_map)

noncomputable section

-- The jets hold iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {j : ℕ} {p : Fin (j + 2)} {Q : CriticalData (j + 2) → Prop}
  {d : Local.Index (j + 2)} {K : SSet.{0}} (τ : K ⟶ (fieldBord (labelType (j + 2))).obj d)
  (C : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), BirthChart p Q (familyOf τ x))
  (M : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → C(Canon.TopologicalSimplex L.unop.len, ℝ))
  (hM : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) s, 1 ≤ M x s)
  (hMmap : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) s,
    M (K.map f x) s = M x (Canon.TopologicalSimplex.map f.unop s))
  (hfac : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) s,
    IsScaleFactor p (C x).starGrid (fun q ↦ ((C x).map q).2) (C x).func (M x s) s)

/-- **The shrink of a map into families with charts**: over each simplex the families of the
stages in its chart. -/
def chartShrinkSweep : Sweep K ((fieldBord (labelType (j + 2))).obj d) where
  value _ x b w :=
    (C x).shrinkFamily ((C x).isPlaced_shrinkStage (M x) (hM x) (hfac x)) (b := ⦋b⦌) w
  map_value _ x b c α w :=
    (labelled_comp_map ((C x).isPlaced_shrinkStage (M x) (hM x) (hfac x))
      ((C x).continuousOn_shrinkTag _ _) (a := ⦋b⦌) (b := ⦋c⦌) w α).symm
  value_map L L' f x b w :=
    (C x).shrinkFamily_eq_reindex (C (K.map f x)) f.unop (NatTrans.naturality_apply τ f x)
      ((C x).isPlaced_shrinkStage (M x) (hM x) (hfac x))
      ((C (K.map f x)).isPlaced_shrinkStage _ (hM _) (hfac _))
      ((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id unitInterval))
      ((C x).starGrid_eq_reindex f.unop (NatTrans.naturality_apply τ f x) _)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun v ↦ by
        change 1 + _ * (M (K.map f x) v.1 - 1) = _
        rw [hMmap f x v.1]
        rfl)
      (b := ⦋b⦌) w

/-- **The shrink starts at the end of the squeeze.** -/
theorem chartShrinkSweep_start {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    (chartShrinkSweep τ C M hM hMmap hfac).value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      (chartSqueezeSweep τ C).value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) := by
  rw [chartSqueezeSweep_value]
  refine (C x).shrinkFamily_eq_regrid ((C x).isPlaced_shrinkStage (M x) (hM x) (hfac x))
    (b := L.unop) _ (C x).isAxisSqueeze (fun s ↦ (shrinkStage_start _ _ s).1)
    (fun s ↦ (shrinkStage_start _ _ s).2.1) (fun s ↦ (shrinkStage_start _ _ s).2.2) _
    (funext fun r ↦ IntervalFamily.ext (funext fun i ↦ funext fun s ↦ ?_)
      (funext fun i ↦ funext fun s ↦ ?_))
  · exact (starSqueezeGrid_one _ (C x).starProfile r i s).1
  · exact (starSqueezeGrid_one _ (C x).starProfile r i s).2

variable (hQo : IsOpen {z | Q (ofJet (z : SymmetricJet (j + 2)).1)})

variable (p d) in
/-- **The shrink of the star part**, along the chosen charts with the marks as factors. -/
def starShrinkSweep : Sweep (starPart p Q d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d) :=
  chartShrinkSweep (starPart p Q d).ι (fun _ x ↦ starChart x) (fun _ x ↦ starMark hQo x)
    (fun _ x s ↦ (one_lt_starMark hQo x s).le) (fun _ _ f x s ↦ starMark_map hQo x f s)
    fun _ x s ↦ isScaleFactor_starMark hQo x (starChart x) s

/-- The shrink of the star part starts where its squeeze ends. -/
theorem starShrinkSweep_start {L : SimplexCategoryᵒᵖ} (x : (starPart p Q d : SSet.{0}).obj L) :
    (starShrinkSweep p d hQo).value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      (starPartSqueeze p Q d).value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) :=
  chartShrinkSweep_start _ _ _ _ _ _ x

/-- **The shrink of the star part keeps the classes**, when the condition passes to positive
multiples of the Hessian across the axis. -/
theorem keepsStarClasses_starShrinkSweep (hQ : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1))
    (hQc : ∀ ⦃J J' : CriticalData (j + 1 + 1)⦄ ⦃c : ℝ⦄, 0 < c →
      (∀ u v, J'.hessian u v = c * J.hessian u v) → J'.label = J.label → J'.cubic = J.cubic →
        (∀ u (i : Fin ((p : ℕ) + 1)), J'.slope u (rowDir i) = J.slope u (rowDir i)) →
          Q J → Q J') :
    KeepsStarClasses (starShrinkSweep p d hQo) :=
  keepsStarClasses_of_charts hQ fun L x C b w ↦
    ⟨(starChart x).hasCriticalPointsIn_shrinkChart (b := ⦋b⦌) _ w hQc
        (starChart x).isStarFold_squeezed hQ x.2.2,
      (starChart x).shrinkChart (b := ⦋b⦌)
        ((starChart x).isPlaced_shrinkStage _ (fun s ↦ (one_lt_starMark hQo x s).le)
          fun s ↦ isScaleFactor_starMark hQo x (starChart x) s) w
        hQc (starChart x).isStarFold_squeezed,
      fun s ↦ by
        simp only [BirthChart.profile_shrinkChart]
        refine ⟨fun hno X hX ↦ ?_, fun ⟨X, hX, hd⟩ ↦ ?_⟩
        · have hX' := ((starChart x).fold_congr C
            (((starChart x).mem_shrink_axis_iff (b := ⦋b⦌) w s X).1 hX).1).1
          exact (C.deriv_profile_eq (starChart x) hX').trans_ne (hno X hX')
        · have hX' := (C.fold_congr (starChart x) hX).1
          have hd' := (C.deriv_profile_eq (starChart x) hX).trans_lt hd
          exact ⟨X, ((starChart x).mem_shrink_axis_iff (b := ⦋b⦌) w s X).2
            ⟨hX', (starChart x).map_mem_span_squeezed hX' (Or.inl hd'.le)⟩, hd'⟩⟩

end CobordismGeneral.Generation
