/-
The loops in the base traced by the arcs of a string link.
-/
import Canon.Clasper.StringLink
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Clasper.Interval
import Canon.Lemmas.Clasper.VerticalStringLinkLink
import Mathlib.Topology.Homotopy.Path

/-!
# The loops of the arcs of a string link

The `i`-th arc of a string link over the points `x` in the thickened manifold `S × [0, 1]` runs
from `(x i, 0)` to `(x i, 1)`; pushed down to `S` it is a loop at the point `x i`.  An ambient
isotopy of the thickened manifold that fixes the end points moves this loop by a homotopy of
loops, so that the homotopy class of the loop is an invariant of equivalence of string links.

## Main definitions and results

* `Clasper.StringLink.arcLoop`: the loop at `x i` traced in `S` by the `i`-th arc.
* `Clasper.StringLink.arcLoop_homotopic_of_equivalent`: equivalent string links have homotopic
  loops.
* `Clasper.VerticalStringLink.arcLoop_toStringLink_apply`: the loop of an arc of the link of a
  string link in vertical position is the horizontal part of the strand.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- The loop at the point `x i` traced in `S` by the `i`-th arc of a string link over the points
`x`: the arc followed by the projection of the thickened manifold `S × [0, 1]` to `S`. -/
def StringLink.arcLoop {x : Fin n → S} (γ : StringLink I x) (i : Fin n) : Path (x i) (x i) where
  toFun t := (γ.arc i t).1
  continuous_toFun := continuous_fst.comp (γ.continuous_arc i)
  source' := congrArg Prod.fst (γ.arc_zero i)
  target' := congrArg Prod.fst (γ.arc_one i)

theorem StringLink.arcLoop_apply {x : Fin n → S} (γ : StringLink I x) (i : Fin n) (t : unitInterval) :
    StringLink.arcLoop γ i t = (γ.arc i t).1 := rfl

/-- Equivalent string links have homotopic loops: the ambient isotopy, which fixes the end
points, followed by the projection to `S` moves the loop of each arc by a homotopy of loops, and
the change of parameter of the arc is a reparametrisation of the loop. -/
theorem StringLink.arcLoop_homotopic_of_equivalent {x : Fin n → S} {γ γ' : StringLink I x}
    (h : γ.Equivalent γ') (i : Fin n) :
    (StringLink.arcLoop γ i).Homotopic (StringLink.arcLoop γ' i) := by
  obtain ⟨ψ, hsm, hψ0, hfix, harc, -⟩ := h
  obtain ⟨φ, hφ0, hφ⟩ := harc i
  have hφ1 := diffeomorph_Icc_apply_one hφ0
  have hcont : Continuous fun p : unitInterval × unitInterval => (ψ p.1 (γ.arc i (φ p.2))).1 :=
    continuous_fst.comp (hsm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      ((γ.continuous_arc i).comp (φ.continuous.comp continuous_snd))))
  have hrep : (StringLink.arcLoop γ i).Homotopic
      ((StringLink.arcLoop γ i).reparam φ φ.continuous hφ0 hφ1) :=
    ⟨Path.Homotopy.reparam _ φ φ.continuous hφ0 hφ1⟩
  refine hrep.trans ⟨{ toFun := fun p => (ψ p.1 (γ.arc i (φ p.2))).1
                       continuous_toFun := hcont
                       map_zero_left := fun t => ?_
                       map_one_left := fun t => ?_
                       prop' := fun s t ht => ?_ }⟩
  · show (ψ ((0 : unitInterval) : ℝ) (γ.arc i (φ t))).1 = (γ.arc i (φ t)).1
    rw [Set.Icc.coe_zero, hψ0]
    rfl
  · show (ψ ((1 : unitInterval) : ℝ) (γ.arc i (φ t))).1 = (γ'.arc i t).1
    rw [Set.Icc.coe_one, hφ]
  · rcases ht with rfl | rfl
    · show (ψ (s : ℝ) (γ.arc i (φ 0))).1 = (γ.arc i (φ 0)).1
      rw [hφ0, γ.arc_zero]
      exact congrArg Prod.fst (hfix s (i, false))
    · show (ψ (s : ℝ) (γ.arc i (φ 1))).1 = (γ.arc i (φ 1)).1
      rw [hφ1, γ.arc_one]
      exact congrArg Prod.fst (hfix s (i, true))

/-- The loop of the `i`-th arc of the link of a string link in vertical position is the
horizontal part of its `i`-th strand. -/
theorem VerticalStringLink.arcLoop_toStringLink_apply [FiniteDimensional ℝ E] [T2Space S]
    [IsManifold I ∞ S] {x : Fin n ↪ I.interior S} (γ : VerticalStringLink I x) (i : Fin n)
    (t : unitInterval) : StringLink.arcLoop γ.toStringLink i t = γ.strand i t := rfl

end Clasper
