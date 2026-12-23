/-
Interactions made by a classical one that does not change under translations.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalFlow.Interactions
import Canon.Lemmas.FieldTheory.BV.Quantum.Translation.FirstDerivative
import Canon.Lemmas.FieldTheory.BV.Quantum.Translation.Parametrix
import Canon.Lemmas.FurtherNotions.ClassicalObservables.Interaction

/-!
# Translation invariant interactions

If the classical interaction and the members of a sequence of parametrices do not change under
translations, neither do the interactions that the classical one makes at them.

## Main results

* `BVTheory.LInfinityTheory.IsTranslationInvariant.translateFunctional_interaction`: the classical
  interaction of a translation invariant theory.
* `BVTheory.IsScaleLimit.translateSeries_eq`: the interactions made by it.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace BVTheory

variable {n : ℕ}

open FurtherNotions.ClassicalObservables in
/-- **The interaction of a translation invariant theory** does not change under translations. -/
theorem LInfinityTheory.IsTranslationInvariant.translateFunctional_interaction
    {T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))} (hT : T.IsTranslationInvariant)
    (hp : ∀ x y, T.pairing x = T.pairing y) [T.density.IsAddRightInvariant]
    (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    translateFunctional x (interaction T k) = interaction T k := by
  refine ((isDistribution_interaction T k).translateFunctional hT.proj_eq x).ext_of_testKernel
    (isDistribution_interaction T k) fun s hs => ?_
  rcases lt_or_ge k 3 with hk | hk
  · rw [interaction_eq_zero T hk]
    rfl
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine (interaction_apply T (by omega) (hs.shiftKernel x)).trans
    (Eq.trans (congrArg Neg.neg ?_) (interaction_apply T (by omega) hs).symm)
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_))
    (integral_add_right_eq_self (fun y => ∑ a, ∑ b, T.pairing y a b *
      applyFirst (T.bracket k) s (fun _ => y) (Fin.append ![a] ![b])) x)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [applyFirst_shiftKernel (hT.bracket_shiftKernel _) x hs.1, hp y (y + x)]
  rfl

variable {T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))} {G : GaugeFixing T}

/-- The propagator between two invariant parametrices is invariant. -/
theorem IsPropagatorDifference.shiftKernel_eq (hG : G.IsTranslationInvariant)
    {x : EuclideanSpace ℝ (Fin n)} {Φ Ψ : Parametrix G} (hΦ : hG.translate x Φ = Φ)
    (hΨ : hG.translate x Ψ = Ψ) {P : Kernel T.bundle 2} (hP : IsPropagatorDifference Φ Ψ P) :
    shiftKernel x P = P := by
  have h := hG.isPropagatorDifference_translate (x := x) (P := shiftKernel (-x) P)
    (by rwa [shiftKernel_self_neg])
  rw [hΦ, hΨ] at h
  conv_lhs => rw [hP.eq h]
  exact shiftKernel_self_neg x P

/-- The flow of an invariant interaction with an invariant kernel is invariant. -/
theorem IsRGFlow.translateSeries_eq {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}
    (hE : ∀ x y, E.proj x = E.proj y) {x : EuclideanSpace ℝ (Fin n)} {P : Kernel E 2}
    (hP : shiftKernel x P = P) {A B : Series E} (hA : BVTheory.translateSeries x A = A)
    (h : IsRGFlow P A B) : BVTheory.translateSeries x B = B := by
  have h' := IsRGFlow.translateSeries (x := x) hE (hP.symm ▸ h)
  rw [hA] at h'
  exact h'.unique h

/-- **The interactions do not change under translations.** -/
theorem IsScaleLimit.translateSeries_eq {Φ : ℕ → Parametrix G} {B : ℕ → ℕ → Series T.bundle}
    {J : ℕ → Series T.bundle} (hJ : IsScaleLimit Φ B J) (hG : G.IsTranslationInvariant)
    {x : EuclideanSpace ℝ (Fin n)} (hΦ : ∀ j, hG.translate x (Φ j) = Φ j)
    (hI : ∀ k, translateFunctional x (T.interaction k) = T.interaction k) (j : ℕ) :
    translateSeries x (J j) = J j := by
  have hs : ∀ {X : Jet T.bundle}, (∀ k, translateFunctional x (X k) = X k) →
      translateSeries x (Pi.single 0 X) = Pi.single 0 X := fun {X} hX => by
    funext i k
    rcases i with _ | i
    · exact hX k
    · rfl
  obtain ⟨P, hP⟩ := exists_isPropagatorDifference (Φ 0) (Φ j)
  refine (hJ.isRGFlow j P hP).translateSeries_eq hG.proj_eq (hP.shiftKernel_eq hG (hΦ 0) (hΦ j)) ?_
  have hd : ∀ k, IsDistribution (J 0 0 k) := fun k =>
    have ⟨γ, h0, _, hγ, _⟩ := hJ.isRGFlow j P hP
    h0 ▸ (hγ 0).isDistribution 0 k
  rw [hJ.eq_single]
  refine hs fun k => ((hd k).translateFunctional hG.proj_eq x).ext_of_testKernel (hd k)
    fun w hw => tendsto_nhds_unique (hJ.tendsto 0 k _ (hw.shiftKernel x))
      ((hJ.tendsto 0 k w hw).congr fun i => ?_)
  obtain ⟨Q, hQ⟩ := exists_isPropagatorDifference (Φ i) (Φ 0)
  exact (congrFun (congrFun (congrFun ((hJ.isRGFlow_pair i 0 Q hQ).translateSeries_eq hG.proj_eq
    (hQ.shiftKernel_eq hG (hΦ i) (hΦ 0)) (hs hI)) 0) k) w).symm

end BVTheory
