/-
A single sheet over a surface, as planar surfaces cut along lines and at levels.
-/
import Canon.Lemmas.CircleCore.Geometry.PlanarCells
import Canon.Lemmas.CircleCore.Labels.Surfaces

/-!
# Single sheets over a surface

A sheet over a surface, cut along lines and at levels, is a planar cell. So is its lower part: the
plain sheet beside the surface.

## Main results

* `AdditionalLemmas.CircleCore.Stack.sheet_cell_eq`: the sheet.
* `AdditionalLemmas.CircleCore.Stack.floor_cell_eq`: its lower part.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion Set

noncomputable section

namespace AdditionalLemmas.CircleCore

theorem mix_single {k : Fin 3 → ℕ} (S : PlanarSpace k) (u : S.carrier) (s : ExtSimplex 0) :
    S.mix (fun _ => u) s = u :=
  Subtype.ext (by
    change ∑ i, ExtSimplex.mixWeight i s.1 • u.1 = u.1
    rw [← Finset.sum_smul, ExtSimplex.sum_mixWeight, one_smul])

namespace Stack

variable {a b : ℕ} {Z : Stack b} {X : Site a} (hZ : Z.IsInside X.pit) {G : CutGrid a (b + 1)}
  {u : (Z.over X).space.carrier} (hu : u.1.1 = CircleCore.cuts G.line G.level)

include hu

theorem cuts_eq (i j s) : ((Z.over X).space.mix (fun _ : Fin 1 => u) s).1.1 i j =
    ((G.cuts i).a j s, (G.cuts i).b j s) := by
  rw [mix_single, hu]
  fin_cases i <;> rfl

/-- **A single sheet over a surface** as a planar cell. -/
theorem sheet_cell_eq (H : IsPlanar G u.1.2) :
    (cell hZ fun _ : Fin 1 => u).sheet = H.arePlanar.cell := by
  have hI : ((Z.over X).space.simplex fun _ : Fin 1 => u).I = G.cuts := funext fun i =>
    IntSimplex.ext (funext fun j => funext fun s => congrArg Prod.fst (cuts_eq hu i j s))
      (funext fun j => funext fun s => congrArg Prod.snd (cuts_eq hu i j s))
  refine PlanarFamily.toTuple_eq hI fun β => Set.ext fun x => ?_
  refine and_congr (Eq.congr_left ?_) (by rw [hI]; rfl)
  obtain rfl := Fin.fin_one_eq_zero β
  refine ((Z.over X).space.mix_apply (fun _ => u) x.2.2 (x.1 0, x.2.1 0)).symm.trans ?_
  rw [mix_single]
  rfl

/-- The lower part of a single sheet over a surface as a planar cell. -/
theorem floor_cell_eq {f : ℝ × ℝ → ℝ}
    (hf : ∀ q, f q = (Z.over X).position u.1.2 - (Z.over X).slope u.1.2 * q.1)
    (H : ArePlanar (G.select .id (SimplexCategory.δ (Fin.last (b + 1))).toOrderHom) ![f, Z.M]) :
    (cell hZ fun _ : Fin 1 => u).floor = H.cell := by
  refine ext_of_members fun i => ?_
  refine (Pits.gamma_floor_sheetCell (Z.isWell_over X) (fun _ => u) (isOver_over hZ) i).trans
    ((H.gamma_segalMorphism i).trans ?_).symm
  let g := levelMap a (SimplexCategory.δ (Fin.last (b + 1)))
  have hI : (Pits.line fun _ : Fin 1 => u).I = (H.isPlanar i).arePlanar.family.I := by
    funext i
    refine Eq.trans (b := (G.cuts i).reindex (g i)) ?_ (by fin_cases i <;> rfl)
    exact IntSimplex.ext
      (funext fun j => funext fun s => congrArg Prod.fst (cuts_eq hu i (g i j) s))
      (funext fun j => funext fun s => congrArg Prod.snd (cuts_eq hu i (g i j) s))
  fin_cases i
  · refine (PlanarFamily.toTuple_eq hI fun β => Set.ext fun x => ?_).symm
    obtain rfl := Fin.fin_one_eq_zero β
    refine (Sheet.mem_graph _ x).trans (and_congr (Eq.congr_left ?_) (by rw [hI]))
    change (Z.over X).position ((Z.over X).space.mix _ _).1.2 -
      (Z.over X).slope ((Z.over X).space.mix _ _).1.2 * x.1 0 = f (x.1 0, x.2.1 0)
    rw [mix_single, hf]
  · refine (PlanarFamily.toTuple_eq hI fun β => Set.ext fun x => ?_).symm
    obtain rfl := Fin.fin_one_eq_zero β
    exact and_congr Iff.rfl (by rw [← hI]; rfl)

end Stack

end AdditionalLemmas.CircleCore

end
