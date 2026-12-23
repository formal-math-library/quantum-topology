import Canon.CobordismGeneral.Generation.Proofs.Analysis.InclDeriv
import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisModel
import Canon.CobordismGeneral.Sites.Proofs.Patches.Labelled

/-!
# Families of models with data along the axis

A model gives labelled families, natural in the simplices of parameters.  A change between two
models takes points to points with the same positions, times, frames and labels; the families of
two models with a change are equal.

## Main definitions

* `CobordismGeneral.Generation.IsAxisModel.family`: the families.
* `CobordismGeneral.Generation.IsAxisChange p A A' Ψ`: changes between models.

## Main results

* `CobordismGeneral.Generation.IsAxisChange.family_eq`: models with a change have equal families.
* `CobordismGeneral.Generation.IsAxisModel.family_comp_map`: naturality.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherCat CobordismLow
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {j m : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

/-- A change between two models with the same grid, profile, shift and labels: it takes points to
points with the same times, positions and frames. -/
structure IsAxisChange (p : Fin (j + 2)) (A A' : AxisModel P k m)
    (Ψ : Coord (j + 2) × P → Coord (j + 2)) : Prop where
  /-- The change is smooth along fibres. -/
  smooth : IsSmoothAlongFibres Ψ univ
  /-- Every point is reached. -/
  surjective : ∀ s, Surjective fun u ↦ Ψ (u, s)
  /-- The grids agree. -/
  grid_eq : A'.grid = A.grid
  /-- The colours agree. -/
  colour_eq : A'.colour = A.colour
  /-- The profiles agree. -/
  profile_eq : A'.profile = A.profile
  /-- The shifts agree. -/
  shift_eq : A'.shift = A.shift
  /-- The labels agree. -/
  label_eq : A'.label = A.label
  /-- The time before the last is kept. -/
  time_eq : ∀ q, A'.axisTime p (Ψ q, q.2) = A.axisTime p q
  /-- The rows are kept. -/
  row_eq : ∀ q : Coord (j + 2) × P, ∀ r : Fin (j + 1), r ≠ Fin.last j →
    axisRows p (A'.coords q.2 (Ψ q)) r = axisRows p (A.coords q.2 q.1) r
  /-- The values of the forms are kept. -/
  form_eq : ∀ q, A'.form (A.axisTime p q, q.2) (Ψ q) (Ψ q) =
    A.form (A.axisTime p q, q.2) q.1 q.1
  /-- The positions are kept. -/
  place_eq : ∀ q t, inclLinear (j + 2) A'.size (A'.place (Ψ q, q.2), t) =
    inclLinear (j + 2) A.size (A.place q, t)
  /-- The frames are kept. -/
  frame_eq : ∀ q i, fibreDeriv Ψ q (A.tiltedFrame p q i) = A'.tiltedFrame p (Ψ q, q.2) i

namespace IsAxisChange

variable {A A' : AxisModel P k m} {Ψ : Coord (j + 2) × P → Coord (j + 2)}
  (hΨ : IsAxisChange p A A' Ψ)
include hΨ

/-- A change keeps the times. -/
theorem axisTimes_eq (q : Coord (j + 2) × P) :
    A'.axisTimes p (Ψ q, q.2) = A.axisTimes p q := by
  funext r
  cases r using Fin.lastCases with
  | last =>
    simp only [AxisModel.axisTimes_last, hΨ.time_eq, hΨ.profile_eq]
    rw [hΨ.form_eq q]
  | cast r =>
    rcases eq_or_ne r (Fin.last j) with rfl | hr
    · rw [AxisModel.axisTimes_penult, AxisModel.axisTimes_penult, hΨ.time_eq]
    · simp only [AxisModel.axisTimes_castSucc, AxisModel.axisBase, if_neg hr, hΨ.time_eq,
        hΨ.shift_eq, hΨ.row_eq q r hr]

end IsAxisChange

namespace IsAxisModel

variable [CompactSpace P] [T2Space P] {A A' : AxisModel P k m} {a b : SimplexCategory}

/-- The families of a model. -/
def family (h : IsAxisModel p A) (g : C(Canon.TopologicalSimplex a.len, P)) :
    StructuredFamily (fieldStructure (labelType (j + 2))) m k a :=
  Sites.labelled h.isPlaced (tag := fun _ q ↦ A.label (A.axisTime p q, q.2))
    (fun _ ↦ (h.continuous_label.comp
      ((continuousOn_univ.1 (A.isSmoothAlongFibres_axisTime p).continuousOn).prodMk
        continuous_snd)).continuousOn) g

/-- The families are natural in the simplices of parameters. -/
theorem family_comp_map (h : IsAxisModel p A) (g : C(Canon.TopologicalSimplex a.len, P))
    (f : b ⟶ a) :
    h.family (g.comp (Canon.TopologicalSimplex.map f)) =
      (h.family g).reindex some (fun _ ↦ OrderHom.id) f :=
  Sites.labelled_comp_map h.isPlaced _ g f

/-- **Models with a change have equal families.** -/
theorem _root_.CobordismGeneral.Generation.IsAxisChange.family_eq
    {Ψ : Coord (j + 2) × P → Coord (j + 2)} (hΨ : IsAxisChange p A A' Ψ)
    (h : IsAxisModel p A) (h' : IsAxisModel p A') (g : C(Canon.TopologicalSimplex a.len, P)) :
    h'.family g = h.family g := by
  have hpoint : ∀ q : Coord (j + 2) × P, (axisPatches p A').point 0 (Ψ q, q.2) =
      (axisPatches p A).point 0 q := fun q ↦ by
    change inclLinear (j + 2) A'.size (A'.place (Ψ q, q.2), A'.axisTimes p (Ψ q, q.2)) = _
    rw [hΨ.axisTimes_eq, hΨ.place_eq]
    rfl
  have hdom : ∀ q : Coord (j + 2) × P, (Ψ q, q.2) ∈ (axisPatches p A').dom 0 ↔
      q ∈ (axisPatches p A).dom 0 := fun q ↦ by
    change A'.axisTimes p (Ψ q, q.2) ∈ A'.grid.span q.2 ↔ _
    rw [hΨ.axisTimes_eq, hΨ.grid_eq]
    rfl
  refine Sites.eq_labelled h.isPlaced _ g (congrArg (fun D ↦ D.grid g) hΨ.grid_eq)
    (fun β ↦ Set.ext fun x ↦ ?_) fun i u x hu he ↦ ?_
  · change (x ∈ (axisPatches p A').piece g fun _ ↦ A'.colour = β) ↔ _
    refine ((axisPatches p A').mem_piece_iff g _ x).trans
      (Iff.trans ?_ ((axisPatches p A).mem_piece_iff g _ x).symm)
    constructor
    · rintro ⟨i, u', hi, hu', he⟩
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      obtain ⟨u, rfl⟩ := hΨ.surjective (g x.2) u'
      exact ⟨0, u, hΨ.colour_eq.symm.trans hi, (hdom (u, g x.2)).1 hu',
        (hpoint (u, g x.2)).symm.trans he⟩
    · rintro ⟨i, u, hi, hu, he⟩
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      exact ⟨0, Ψ (u, g x.2), hΨ.colour_eq.trans hi, (hdom (u, g x.2)).2 hu,
        (hpoint (u, g x.2)).trans he⟩
  · obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    set q : Coord (j + 2) × P := (u, g x.1.2) with hq
    have key : ∀ v, inclLinear (j + 2) A'.size
        ((axisPatches p A').deriv 0 (Ψ q, q.2) (fibreDeriv Ψ q v)) =
        inclLinear (j + 2) A.size ((axisPatches p A).deriv 0 q v) := fun v ↦ by
      rw [h.deriv_axisPatches, h'.deriv_axisPatches]
      exact inclLinear_congr_of_hasFDerivAt
        (f := fun y ↦ (A'.place (Ψ (y, q.2), q.2), A'.axisTimes p (Ψ (y, q.2), q.2)))
        (((h'.smooth_place.hasFDerivAt (q := (Ψ q, q.2)) trivial).prodMk
          (h'.isSmoothAlongFibres_axisTimes.hasFDerivAt (q := (Ψ q, q.2)) trivial)).comp u
            (hΨ.smooth.hasFDerivAt (q := q) trivial))
        ((h.smooth_place.hasFDerivAt (q := q) trivial).prodMk
          (h.isSmoothAlongFibres_axisTimes.hasFDerivAt (q := q) trivial))
        (Eventually.of_forall fun y ↦ hpoint (y, q.2)) v
    refine (Sites.value_labelled h'.isPlaced _ g x (i := 0) ((hdom q).2 hu)
      ((hpoint q).trans he)).trans (Prod.ext (funext fun l ↦ ?_) ?_)
    · change inclLinear (j + 2) A'.size ((axisPatches p A').deriv 0 (Ψ q, q.2)
        (A'.tiltedFrame p (Ψ q, q.2) l)) = _
      rw [← hΨ.frame_eq, key]
    · change A'.label (A'.axisTime p (Ψ q, q.2), q.2) = A.label (A.axisTime p q, q.2)
      rw [hΨ.time_eq, hΨ.label_eq]

end IsAxisModel

end CobordismGeneral.Generation
