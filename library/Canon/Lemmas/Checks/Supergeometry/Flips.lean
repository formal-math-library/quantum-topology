/-
The flip of a bordism of dimension 0|1.
-/
import Canon.Lemmas.Supergeometry.ConnectedBordisms
import Canon.Lemmas.Supergeometry.Germs
import Canon.Lemmas.Supergeometry.OddBordisms

/-!
# Flips of bordisms of dimension `0|1`

The flip of the total space is an automorphism of a bordism over the flip of the parameters.

## Main definitions

* `Supermanifold.EuclideanBordism.flip`: the flip of a bordism.
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (OddIsometry ThetaPair)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {M S : Supermanifold.{u}}

/-- A chart is isometric to its composite with the flip, by reflections. -/
theorem OddChart.IsometricAt.flip {p : Hom M S} {c c' : OddChart M} {y : M.space}
    (h : c.IsometricAt p c' y) : c.IsometricAt p (c'.pullback (parityHom M)) y := by
  obtain ⟨V, g, W, hc, hc', hV, hy, e⟩ := h
  refine ⟨V, .reflection _ * g, W, hc, hc', hV, hy, ?_⟩
  have hn {A B : SuperCommAlgebra.{u}} (f : SuperCommAlgebra.Hom A B) (a : A) : f (-a) = -f a :=
    map_neg f.toAlgHom a
  have ht : (OddIsometry.reflection (S.functions V) * g).translation = -g.translation :=
    (zero_add _).trans (neg_one_mul _)
  have hs : (OddIsometry.reflection (S.functions V) * g).sign = -g.sign := neg_one_mul _
  rw [ht, hs, hn, hn, hn, hn, neg_mul, ← neg_add, ← e, ← hn]
  exact congrArg (M.restrict hc') c'.2.2

namespace EuclideanBordism

/-- The flip of a bordism, over the flip of the parameters. -/
def flip (B : EuclideanBordism I X S) : Hom (parityHom S) B B where
  map := parityHom B.total
  proj_comp := comp_parityHom B.proj
  isometricAt c' hc' c hc y hy hy' := (B.isometricAt c' hc' c hc y hy hy').flip
  existsUnique _ y h := ⟨y, ⟨h, rfl⟩, fun _ h => h.2⟩
  toTarget_comp := SheafMap.ext_of_pullback rfl fun V f =>
    (B.toTarget.parity_pullback V f).trans (B.total.restrict_refl _ _).symm

end EuclideanBordism

end Supermanifold
