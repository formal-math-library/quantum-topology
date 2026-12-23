import Canon.Lemmas.Skein.GraphResolution.BasedGraph
import Canon.Skein.SLnWeb.Trace

/-!
# The labels of a graph for all choices of the paths

Paths from the base point put an element of the fundamental group on every edge and every circle of
a graph in a space.  Other paths give the labels that arise by moving the vertices round loops at
the base point and by conjugating the labels of the circles, and all labels of this kind occur.

## Main results

* `Checks.WebTraces.exists_basePaths_iff`: all labels of a graph in `X`, from those for one choice
  of the paths.
-/

universe u

open FundamentalGroup Skein

namespace Checks.WebTraces

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}

/-- The element of a path for changed paths from the base point. -/
private theorem concatMk_change {x y : X} (a b : Path x₀ x) (c d : Path x₀ y) (E : Path x y) :
    Concat.mk ((b.trans E).trans d.symm) =
      .mk (b.trans a.symm) * .mk ((a.trans E).trans c.symm) * (.mk (d.trans c.symm))⁻¹ := by
  rw [Concat.mk_mul_mk, Concat.inv_mk, Concat.mk_mul_mk]
  refine congrArg (fun z ↦ MulOpposite.op (fromPath z)) ?_
  simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm (.mk a)),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm (.mk c)),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- The element of a path from the base point that begins with a loop. -/
private theorem concatMk_loop_trans {x : X} (p : Path x₀ x₀) (a : Path x₀ x) :
    Concat.mk ((p.trans a).trans a.symm) = .mk p := by
  refine congrArg (fun z ↦ MulOpposite.op (fromPath z)) ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

/-- **All labels of a graph in `X`**: the elements of the edges and of the circles for other paths
from the base point are those that arise by moving every vertex round a loop at the base point,
which multiplies the element of an edge by those of the loops at its ends, and by conjugating the
elements of the circles. -/
theorem exists_basePaths_iff (D : GraphRep X n) (α : D.BasePaths x₀) (g : D.graph.E → Concat X x₀)
    (k : D.graph.L → Concat X x₀) :
    (∃ β : D.BasePaths x₀, D.edgeClass β = g ∧ D.circleClass β = k) ↔
      ∃ (h : D.graph.V → Concat X x₀) (c : D.graph.L → Concat X x₀),
        (∀ e, g e = h (D.graph.src e) * D.edgeClass α e * (h (D.graph.tgt e))⁻¹) ∧
          ∀ l, k l = c l * D.circleClass α l * (c l)⁻¹ := by
  constructor
  · rintro ⟨β, rfl, rfl⟩
    exact ⟨fun v ↦ .mk ((β.vertex v).trans (α.vertex v).symm),
      fun l ↦ .mk ((β.circle l).trans (α.circle l).symm), fun e ↦ concatMk_change _ _ _ _ _,
        fun l ↦ concatMk_change _ _ _ _ _⟩
  · rintro ⟨h, c, hg, hk⟩
    refine ⟨⟨fun v ↦ (loopRep (h v)).trans (α.vertex v), fun l ↦ (loopRep (c l)).trans
      (α.circle l)⟩, funext fun e ↦ ?_, funext fun l ↦ ?_⟩
    · refine (concatMk_change (α.vertex _) _ (α.vertex _) _ _).trans ?_
      rw [concatMk_loop_trans, concatMk_loop_trans, concatMk_loopRep, concatMk_loopRep, hg]
      rfl
    · refine (concatMk_change (α.circle _) _ (α.circle _) _ _).trans ?_
      rw [concatMk_loop_trans, concatMk_loopRep, hk]
      rfl

end Checks.WebTraces
