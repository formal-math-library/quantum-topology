import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.CollagePart
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.CollageStage

/-!
# Stages over the collage and the interval

Two maps out of the collage which agree on partial grids are joined by a map out of its product
with the interval, built by the number of discs at the end of a simplex. A stage takes at a
simplex all of whose discs sit at one time the value of the map at that time, and lies over the
pointed sets.

## Main definitions

* `Canon.PartialGrid.TimedStage`
* `Canon.PartialGrid.IsTimedStage`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon.PartialGrid

open RelativeExtension RelativeJoin

variable (n : ℕ) (S : SymmetricMonoidalQuasicategory.{u})

/-- The collage over the interval. -/
noncomputable abbrev timedCollage : SSet.{u} := upCollage.{u} n ⊗ Δ[1]

/-- The vertices over partial grids. -/
noncomputable abbrev IsTimedGrid : (timedCollage.{u} n) _⦋0⦌ → Prop := fun v ↦ IsUpGrid.{u} n v.1

/-- The map of the collage over the interval to a point. -/
noncomputable abbrev timedPoint :
    timedCollage.{u} n ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve (Discrete PUnit.{1})) :=
  fst _ _ ≫ toPoint n

/-- A section on the simplices over the interval with at most `k` discs at the end. -/
abbrev TimedStage (k : ℕ) := PartialSection (timedPoint.{u} n) (valueDiagram S)
  fun {m} σ ↦ Short (IsTimedGrid.{u} n) k (m := m) σ

variable {n S} {k : ℕ} {m m' : SimplexCategoryᵒᵖ}

/-- A simplex over the interval as one over the point. -/
noncomputable def overTimed (σ : (timedCollage.{u} n).obj m) :
    (over (timedPoint.{u} n) ⟨PUnit.unit⟩ : SSet.{u}).obj m :=
  RelativeExtension.mk (timedPoint n) σ (eqToHom (Subsingleton.elim _ _))

theorem eq_overTimed (x : (over (timedPoint.{u} n) ⟨PUnit.unit⟩ : SSet.{u}).obj m) :
    x = overTimed (under x) :=
  (eq_mk x).trans (congrArg (RelativeExtension.mk _ _) (Subsingleton.elim _ _))

namespace TimedStage

/-- The value of a stage at a simplex. -/
noncomputable def valAt (Φ : TimedStage n S k) (σ : (timedCollage.{u} n).obj m)
    (h : Short (IsTimedGrid.{u} n) k σ) : (valueSpace S).obj m :=
  Φ.val ⟨PUnit.unit⟩ (overTimed σ) h

theorem val_eq_valAt (Φ : TimedStage n S k)
    (x : (over (timedPoint.{u} n) ⟨PUnit.unit⟩ : SSet.{u}).obj m)
    (h : Short (IsTimedGrid.{u} n) k (under x)) :
    Φ.val ⟨PUnit.unit⟩ x h = Φ.valAt (under x) h :=
  Φ.val_congr (eq_overTimed x) _ _

theorem valAt_map (Φ : TimedStage n S k) (g : m ⟶ m') (σ : (timedCollage.{u} n).obj m)
    (h : Short (IsTimedGrid.{u} n) k σ)
    (h' : Short (IsTimedGrid.{u} n) k ((timedCollage.{u} n).map g σ)) :
    Φ.valAt ((timedCollage.{u} n).map g σ) h' = (valueSpace S).map g (Φ.valAt σ h) :=
  (Φ.val_eq_valAt ((over (timedPoint.{u} n) ⟨PUnit.unit⟩ : SSet.{u}).map g (overTimed σ))
    h').symm.trans (Φ.val_map g (overTimed σ) h h')

end TimedStage

/-- The time of a vertex of a simplex over the interval. -/
noncomputable def timeAt (σ : (timedCollage.{u} n).obj m) (l : Fin (m.unop.len + 1)) : Fin 2 :=
  (SSet.stdSimplex.objEquiv σ.2).toOrderHom l

theorem timeAt_mono (σ : (timedCollage.{u} n).obj m) {l l' : Fin (m.unop.len + 1)} (h : l ≤ l') :
    timeAt σ l ≤ timeAt σ l' :=
  (SSet.stdSimplex.objEquiv σ.2).toOrderHom.monotone h

theorem isTimedGrid_map_iff {a b : SimplexCategory} (g : b ⟶ a)
    (σ : (timedCollage.{u} n).obj (op a)) (l : Fin (b.len + 1)) :
    IsTimedGrid.{u} n ((timedCollage.{u} n).map (SimplexCategory.const ⦋0⦌ b l).op
        ((timedCollage.{u} n).map g.op σ)) ↔
      IsTimedGrid.{u} n ((timedCollage.{u} n).map
        (SimplexCategory.const ⦋0⦌ a (g.toOrderHom l)).op σ) := by
  rw [map_op_map_op, SimplexCategory.const_comp]

/-- All vertices over discs sit at the time `t`. -/
def AtTime (t : Fin 2) (σ : (timedCollage.{u} n).obj m) : Prop :=
  ∀ l : Fin (m.unop.len + 1),
    ¬ IsTimedGrid.{u} n ((timedCollage.{u} n).map (SimplexCategory.const ⦋0⦌ m.unop l).op σ) →
      timeAt σ l = t

theorem AtTime.map {t : Fin 2} {a b : SimplexCategory} {σ : (timedCollage.{u} n).obj (op a)}
    (h : AtTime t σ) (g : b ⟶ a) : AtTime t ((timedCollage.{u} n).map g.op σ) := fun l hl ↦
  h (g.toOrderHom l) fun hg ↦ hl ((isTimedGrid_map_iff g σ l).2 hg)

theorem AtTime.of_map {t : Fin 2} {a b : SimplexCategory} {σ : (timedCollage.{u} n).obj (op a)}
    {g : b ⟶ a} (hg : Function.Surjective g.toOrderHom)
    (h : AtTime t ((timedCollage.{u} n).map g.op σ)) : AtTime t σ := fun l hl ↦ by
  obtain ⟨l', rfl⟩ := hg l
  exact h l' fun h' ↦ hl ((isTimedGrid_map_iff g σ l').1 h')

/-- A stage takes the values of the given maps at simplices whose discs sit at one time, and lies
over the pointed sets. -/
structure IsTimedStage (Φs : Fin 2 → (upCollage.{u} n ⟶ valueSpace S))
    (Φ : TimedStage n S k) : Prop where
  keep : ∀ {t : Fin 2} {m : SimplexCategoryᵒᵖ} (σ : (timedCollage.{u} n).obj m) (h),
    AtTime t σ → Φ.valAt σ h = (Φs t).app m σ.1
  base : ∀ {m : SimplexCategoryᵒᵖ} (σ : (timedCollage.{u} n).obj m) (h),
    (RelativeNerve.reversedBase S.diagram).app m (Φ.valAt σ h) =
      ⟨(collageBase n).app m σ.1.down⟩

variable {Φs : Fin 2 → (upCollage.{u} n ⟶ valueSpace S)} {Φ : TimedStage n S k}

/-- At a face whose discs sit at one time the value is that of the map at that time. -/
theorem IsTimedStage.missValue_eq (hΦ : IsTimedStage Φs Φ) {a b : SimplexCategory}
    (x : (over (timedPoint.{u} n) ⟨PUnit.unit⟩ : SSet.{u}).obj (op a))
    (hx : Short (IsTimedGrid.{u} n) (k + 1) (under x)) (y : b ⟶ a) (hy : Missed k y) {t : Fin 2}
    (ht : AtTime t ((timedCollage.{u} n).map y.op (under x))) :
    missValue Φ x hx y hy = (Φs t).app (op b) ((timedCollage.{u} n).map y.op (under x)).1 := by
  let z := (over (timedPoint.{u} n) ⟨PUnit.unit⟩ : SSet.{u}).map (Limits.image.ι y).op x
  have hs := short_map_of_injective hx (injective_imageι y) hy.imageι
  have hfac : (timedCollage.{u} n).map (Limits.factorThruImage y).op (under z) =
      (timedCollage.{u} n).map y.op (under x) := by
    refine (map_op_map_op (X := timedCollage.{u} n) (Limits.factorThruImage y)
      (Limits.image.ι y) (under x)).trans ?_
    rw [Limits.image.fac]
  have hz : AtTime t (under z) := AtTime.of_map (surjective_factorThruImage y) (by
    rw [hfac]
    exact ht)
  show (valueSpace S).map (Limits.factorThruImage y).op (Φ.val ⟨PUnit.unit⟩ z hs) = _
  rw [Φ.val_eq_valAt z hs, hΦ.keep (under z) hs hz, ← NatTrans.naturality_apply]
  exact congrArg (fun w ↦ (Φs t).app (op b) w.1) hfac

/-- The values at faces lie over the pointed sets. -/
theorem IsTimedStage.base_missValue (hΦ : IsTimedStage Φs Φ) {a b : SimplexCategory}
    (x : (over (timedPoint.{u} n) ⟨PUnit.unit⟩ : SSet.{u}).obj (op a))
    (hx : Short (IsTimedGrid.{u} n) (k + 1) (under x)) (y : b ⟶ a) (hy : Missed k y) :
    (RelativeNerve.reversedBase S.diagram).app (op b) (missValue Φ x hx y hy) =
      ⟨(collageBase n).app (op b) ((upCollage.{u} n).map y.op (under x).1).down⟩ := by
  let z := (over (timedPoint.{u} n) ⟨PUnit.unit⟩ : SSet.{u}).map (Limits.image.ι y).op x
  have hs := short_map_of_injective hx (injective_imageι y) hy.imageι
  show (RelativeNerve.reversedBase S.diagram).app (op b)
    ((valueSpace S).map (Limits.factorThruImage y).op (Φ.val ⟨PUnit.unit⟩ z hs)) = _
  rw [Φ.val_eq_valAt z hs]
  refine (NatTrans.naturality_apply (RelativeNerve.reversedBase S.diagram)
    (Limits.factorThruImage y).op _).trans ?_
  rw [hΦ.base (under z) hs]
  refine congrArg ULift.up
    ((NatTrans.naturality_apply (collageBase n) (Limits.factorThruImage y).op
      (under z).1.down).symm.trans ?_)
  refine congrArg (fun w : (upCollage.{u} n).obj (op b) ↦ (collageBase n).app (op b) w.down) ?_
  refine (map_op_map_op (X := upCollage.{u} n) (Limits.factorThruImage y)
    (Limits.image.ι y) (under x).1).trans ?_
  rw [Limits.image.fac]

end Canon.PartialGrid
