import Canon.AlgebraicGeometry.Perverse.CotangentVector
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Lifts of rational points

Over an algebraically closed field, rational points lift along maps locally of finite type as soon
as the points at which they lie do.

## Main results

* `ComplementaryLemmas.RationalPoint.exists_lift`
-/

universe u

open AlgebraicGeometry CategoryTheory Limits IsLocalRing

namespace ComplementaryLemmas.RationalPoint

variable {k : Type u} [Field k] [IsAlgClosed k] {S T : Over (Spec (.of k))}

/-- **A rational point lifts along a map** locally of finite type if the point at which it lies
is in the image. -/
theorem exists_lift (f : T ⟶ S) [LocallyOfFiniteType f.left] (y : RationalPoint S)
    (hy : y.image ∈ Set.range f.left) : ∃ t : RationalPoint T, t ≫ f = y := by
  obtain ⟨x, hx⟩ := hy
  let y' : Spec (.of k) ⟶ S.left := y.left
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f.left) (g := y') x _ hx
  have := LocallyOfFiniteType.jacobsonSpace (pullback.snd f.left y')
  obtain ⟨c, -, hc⟩ := nonempty_inter_closedPoints (Z := Set.univ) ⟨z, trivial⟩
    isOpen_univ.isLocallyClosed
  let t := pointOfClosedPoint (pullback.snd f.left y') c hc ≫ pullback.fst f.left y'
  have ht : t ≫ f.left = y' := by
    rw [Category.assoc, pullback.condition]
    exact pointOfClosedPoint_comp_assoc _ c hc y'
  refine ⟨Over.homMk t ?_, Over.OverMorphism.ext ht⟩
  rw [← Over.w f, reassoc_of% ht]
  exact Over.w y

end ComplementaryLemmas.RationalPoint
