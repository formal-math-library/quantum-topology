/-
Tangles with the same components are related by the moves.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.TangleMove
import Canon.Lemmas.Tangle.Family
import Canon.Lemmas.Tangle.FramedIsotopy

/-!
# Tangles with the same components

Two framed tangles with the same arcs whose closed components are, up to renumbering and
reversal, the same curves with framings joined by a deformation through framings differ by an
isotopy move.

## Main results

* `FiniteTypeFoundations.RelativeKirby.tangleMove_of_components`
-/

open Set
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {a k k' : ℕ}

/-- **Tangles with the same components up to renumbering, reversal and deformation of the framings
differ by an isotopy move.** -/
theorem tangleMove_of_components {S : FramedTangleB a k} {S' : FramedTangleB a k'}
    (e : Fin k ≃ Fin k') (r : Fin k → Bool) (hw : S'.width = S.width) (hh : S'.height = S.height)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, S'.arc i t = S.arc i t ∧ S'.arcFrame i t = S.arcFrame i t)
    (hcirc : ∀ j t, S'.circle (e j) t = S.circle j (TangleB.negParam (r j) t))
    (hframe : ∀ j, ∃ F : ℝ → ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ (Function.uncurry F) ∧
      (∀ s, Function.Periodic (F s) 1) ∧
      (∀ s t, ∀ c : ℝ, F s t ≠ c • deriv (fun t => S.circle j (TangleB.negParam (r j) t)) t) ∧
      (∀ t, F 0 t = S.circleFrame j (TangleB.negParam (r j) t)) ∧
      ∀ t, F 1 t = S'.circleFrame (e j) t) :
    TangleMove ⟨k, S⟩ ⟨k', S'⟩ := by
  obtain rfl : k = k' := by simpa using Fintype.card_congr e
  choose F hFs hFp hFt hF0 hF1 using hframe
  have hs : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => F j (Real.smoothTransition p.1) p.2 := fun j =>
    (hFs j).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  let R := S.reverse (fun _ => false) r
  let K : ℝ → FramedTangleB a k := fun s =>
    { toTangleB := R.toTangleB
      arcFrame := R.arcFrame
      circleFrame := fun j => F j (Real.smoothTransition s)
      arcFrame_not_tangent := R.arcFrame_not_tangent
      arcFrame_zero := R.arcFrame_zero
      arcFrame_one := R.arcFrame_one
      arcFrame_contDiff := R.arcFrame_contDiff
      circleFrame_not_tangent := fun j t c => hFt j _ t c
      circleFrame_periodic := fun j => hFp j _
      circleFrame_contDiff := fun j => (hs j).comp (contDiff_const (c := s).prodMk contDiff_id) }
  have harcK : ∀ i t, R.arc i t = S.arc i t ∧ R.arcFrame i t = S.arcFrame i t :=
    fun i t => ⟨rfl, rfl⟩
  refine .isotopy r ⟨K, ⟨TangleB.IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl)
      (fun i => (R.arc_contDiff i).comp contDiff_snd)
      (fun j => (R.circle_contDiff j).comp contDiff_snd),
      fun i => (R.arcFrame_contDiff i).comp contDiff_snd, hs⟩,
    TangleB.HasFixedEnds.of_forall (fun _ _ => rfl) (fun _ _ => rfl), ?_, ?_⟩
  · refine ⟨Equiv.refl _, Equiv.refl _, fun _ t => t, fun _ t => t, TangleB.IsReparamVia.of_forall
      rfl rfl (fun i => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun _ _ => rfl⟩)
      (fun j => ⟨TangleB.isIncrDiffeo_id, fun _ => rfl, fun _ => rfl⟩), fun _ _ _ => rfl,
      fun j t => ?_⟩
    show F j (Real.smoothTransition 0) t = _
    rw [Real.smoothTransition.zero, hF0]
    rfl
  · refine ⟨Equiv.refl _, e, fun _ t => t, fun _ t => t, TangleB.IsReparamVia.of_forall
      hw.symm hh.symm (fun i => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun t ht => (harc i t ht).1⟩)
      (fun j => ⟨TangleB.isIncrDiffeo_id, fun _ => rfl, fun t => hcirc j t⟩),
      fun i t ht => (harc i t ht).2, fun j t => ?_⟩
    show _ = F j (Real.smoothTransition 1) t
    rw [Real.smoothTransition.one, hF1]

/-- Tangles with the same components up to renumbering differ by an isotopy move. -/
theorem tangleMove_of_eq {S : FramedTangleB a k} {S' : FramedTangleB a k'}
    (e : Fin k ≃ Fin k') (hw : S'.width = S.width) (hh : S'.height = S.height)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, S'.arc i t = S.arc i t ∧ S'.arcFrame i t = S.arcFrame i t)
    (hcirc : ∀ j t, S'.circle (e j) t = S.circle j t ∧
      S'.circleFrame (e j) t = S.circleFrame j t) :
    TangleMove ⟨k, S⟩ ⟨k', S'⟩ :=
  tangleMove_of_components e (fun _ => false) hw hh harc (fun j t => (hcirc j t).1) fun j =>
    ⟨fun _ => S.circleFrame j, (S.circleFrame_contDiff j).comp contDiff_snd,
      fun _ => S.circleFrame_periodic j, fun _ t c => S.circleFrame_not_tangent j t c,
      fun _ => rfl, fun t => (hcirc j t).2.symm⟩

end FiniteTypeFoundations.RelativeKirby

end
