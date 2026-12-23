import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.EquivalenceLifting
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Pairs
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LeftTensored
import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows

/-!
# The ends of a bar construction over `[0]`

Over `[0]` a two-sided bar construction `M ×_A N` is the fibre product of the underlying
infinity-categories over the fibre of `A`, which is contractible; if `N` lies over `A` by an
isofibration, the projections exhibit it as equivalent to their product (Lurie, *Higher algebra*,
Section 4.4.1).

## Main results

* `InfinityCat.isEquivalence_barEnds`: the projections form an equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- **Over `[0]` the bar construction is the product of the two underlying infinity-categories.** -/
theorem isEquivalence_barEnds (hp : IsDeltaMonoidal 1 p) [InnerFibration (r ≫ p)]
    [InnerFibration (l ≫ p)] (hl : IsIsofibration l) : IsEquivalence (barEnds p r l) := by
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋0⦌
  have : Quasicategory (fibre p s : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p l : SSet.{u}) := quasicategory_fibre _ _
  let l₀ : (tensoredUnderlying p l : SSet.{u}) ⟶ fibre p s := fibreMap l rfl s
  have hl₀ : IsIsofibration l₀ := isIsofibration_fibreMap p l hl s
  have hu : IsCategoricalEquivalence_o (lift l₀ (𝟙 (tensoredUnderlying p l : SSet.{u}))) :=
    (hp.isCategoricalEquivalence_snd_pt_zero _).of_comp (by
      rw [lift_snd]
      exact SSet.isCategoricalEquivalence_of_isIso _)
  have sq := isPullback_fibreMap (IsPullback.of_hasPullback r l)
    (qP := barToBase p r l) (qX := r ≫ p) (qY := l ≫ p) (qZ := p) rfl
    (by rw [barToBase, ← Category.assoc, ← Category.assoc, pullback.condition]) rfl rfl s
  have : Quasicategory (fibre (barToBase p r l) s : SSet.{u}) := (hl₀.of_isPullback sq.flip).1
  have h := hl₀.isCategoricalEquivalence_lift_of_isPullback hu sq
  rw [Category.comp_id] at h
  exact (isEquivalence_iff_isCategoricalEquivalence _).2 h

end InfinityCat
