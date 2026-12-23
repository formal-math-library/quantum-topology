import Canon.CategoryTheory.Groupoid.Covering.Translation
import Canon.CategoryTheory.Groupoid.Covering.Sanity
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.ZMultiples

open Topology Set CategoryTheory

noncomputable section

namespace CategoryTheory.Groupoid.Covering.Translation.Sanity

/-- May's `p : ℝ → S¹`, as the quotient map onto `ℝ / ℤ`. -/
abbrev circleCover : ℝ → AddCircle (1 : ℝ) := (↑)

/-- `ℝ → S¹` is a covering map. -/
theorem isCoveringMap_circleCover : IsCoveringMap circleCover :=
  AddCircle.isCoveringMap_coe 1

/-- The loop of winding number `n` in `S¹ = ℝ / ℤ` at `0`, `t ↦ [n t]`. -/
def windingLoop (n : ℤ) : Path (0 : AddCircle (1 : ℝ)) 0 where
  toFun t := (((n : ℝ) * t : ℝ) : AddCircle (1 : ℝ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    show (((n : ℝ) * ((1 : unitInterval) : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨n, by simp⟩

/-- Test (May, `ℝ → S¹`): the fibre translation functor sends the loop of winding number `n`
at `0` to the translation `e ↦ e + n` of the fibre `ℤ ⊂ ℝ`. Catches transport to the start of the
lift or along the reversed loop (`e ↦ e - n`), and a functor that forgets the winding number
(`e ↦ e`, or `e ↦ e + 1` for every nontrivial loop).
Catalogue: ht-con-monodromy-action-2. -/
theorem monodromyFunctor_windingLoop (n : ℤ) (e : circleCover ⁻¹' {0}) :
    (show circleCover ⁻¹' {0} from isCoveringMap_circleCover.monodromyFunctor.map
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (windingLoop n))) e).1 =
      (e : ℝ) + n := by
  show isCoveringMap_circleCover.liftPath (windingLoop n).toContinuousMap e.1 _ 1 = e.1 + n
  rw [← (isCoveringMap_circleCover.eq_liftPath_iff' (Γ := ⟨fun t => e.1 + n * t, by fun_prop⟩)
    ((windingLoop n).source.trans e.2.symm)).mpr ⟨?_, ?_⟩]
  · simp
  · funext t
    have h : ((e.1 : ℝ) : AddCircle (1 : ℝ)) = 0 := e.2
    show ((e.1 + n * t : ℝ) : AddCircle (1 : ℝ)) = (((n : ℝ) * t : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add, h, zero_add]
  · simp

/-- Degenerate case (May, §3): for the identity covering of a connected groupoid `B`, every fibre
`T(b)` is a point, namely `b` itself. Catches an empty fibre, a fibre taken as a set of stars or of
morphisms rather than of objects, and a fibre over the wrong functor.
Catalogue: ht-con-monodromy-action-2. -/
theorem nonempty_unique_monodromy_obj_id (B : Type*) [Groupoid B] [IsConnected B] (b : B) :
    Nonempty (Unique ((Groupoid.Covering.Sanity.isCovering_id B).monodromy.obj b)) :=
  ⟨{ default := ⟨b, rfl⟩, uniq := fun e => Subtype.ext e.2 }⟩

end CategoryTheory.Groupoid.Covering.Translation.Sanity

end
