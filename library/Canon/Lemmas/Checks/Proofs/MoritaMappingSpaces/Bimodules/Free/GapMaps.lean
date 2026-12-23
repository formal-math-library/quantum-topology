import Canon.InfinityCat.NDelta
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# The maps over the interval that keep the gap

A map from `[n]` to the interval `[1]` that takes both values has a gap: the place between the last
point over `0` and the first point over `1`.  A map over the interval keeps the gap when it sends
these two neighbours to neighbours.  The free bimodule on an object is a left Kan extension from the
maps that keep the gap.

## Main definitions

* `Checks.MoritaMapping.gapMaps`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace Checks.MoritaMapping

/-- The maps over the interval that send the neighbours on both sides of the gap to neighbours,
as a property of the morphisms of the opposite category. -/
def gapMaps : MorphismProperty (Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌))ᵒᵖ := fun _ y f =>
  ∀ i : Fin (y.unop.left.shape 0).len, (y.unop.hom 0).toOrderHom i.castSucc = (0 : Fin 2) →
    (y.unop.hom 0).toOrderHom i.succ = (1 : Fin 2) →
      ((f.unop.left 0).toOrderHom i.succ : ℕ) = (f.unop.left 0).toOrderHom i.castSucc + 1

instance : gapMaps.{u}.IsMultiplicative where
  id_mem _ _ _ _ := rfl
  comp_mem {x y z} f g hf hg i h₀ h₁ := by
    have hy : ∀ j, (y.unop.hom 0).toOrderHom ((g.unop.left 0).toOrderHom j) =
        (z.unop.hom 0).toOrderHom j := fun j =>
      congrArg (fun φ => (φ 0).toOrderHom j) (Over.w g.unop)
    let j : Fin (y.unop.left.shape 0).len := ⟨(g.unop.left 0).toOrderHom i.castSucc,
      Nat.succ_lt_succ_iff.1 ((hg i h₀ h₁).symm.trans_lt ((g.unop.left 0).toOrderHom i.succ).isLt)⟩
    have hj₀ : j.castSucc = (g.unop.left 0).toOrderHom i.castSucc := rfl
    have hj₁ : j.succ = (g.unop.left 0).toOrderHom i.succ := Fin.ext (hg i h₀ h₁).symm
    have h := hf j (by rw [hj₀, hy, h₀]) (by rw [hj₁, hy, h₁])
    rw [hj₀, hj₁] at h
    exact h

end Checks.MoritaMapping
