import Canon.CobordismSingularities.Collar.Proofs.EmptyLinkConfig
import Canon.CobordismSingularities.Collar.Proofs.WallSquare
import Canon.CobordismSingularities.Proofs.Assembly.FromExcision
import Canon.CobordismSingularities.Proofs.Excision.EncodeBelow

/-!
# Functors are pairs, from a presentation of the encoding

A presentation of the encoded bordisms by smooth configurations that keeps the labels makes the
encodings of the bordisms of the datum and of the shorter one equivalences, given smoothing, and
gives a model at every label with empty link.  So functors out of the bordisms of the datum are
pairs as soon as the collar parts and the configurations without top stratum are an equivalence
into all configurations and the labels with links that are not empty have models.

## Main results

* `CobordismSingularities.isWeakEquivalence_evalPairs_of_presentation`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)
open CobordismSingularities.Excision (SmoothPresentation HasLabelsIn HasConfigSmoothing lowerSub
  collarPartSub configSub encode encodeConfig topEmptySub belowToConfig)

noncomputable section

namespace CobordismSingularities

variable {n k : ℕ} {X : SingularityDatum n (k + 1)}
  {H : SmoothPresentation (Set.univ : Set (Σ j, X.toShape.Label j))
    (encode X.toShape X.length_le)}

/-- The bordisms all whose labels have codimension at most `k` are those with empty top
stratum. -/
theorem forall_hasLabelsIn_iff_topEmpty (hH : Collar.KeepsLabels H) {d : Index n}
    {L : SimplexCategoryᵒᵖ} (z : ((Functor.uncurry.obj X.bord).obj d).obj L) :
    (∀ s, HasLabelsIn ({x | (x.1 : ℕ) ≤ k} : Set (Σ j, X.toShape.Label j)) (H.members z s)) ↔
      (topEmptySub X).Mem z := by
  rw [hH]
  constructor
  · intro h β
    refine Set.eq_empty_of_forall_notMem fun w hw => ?_
    have : ((Fin.last (k + 1) : Fin (k + 2)) : ℕ) ≤ k := h (Fin.last (k + 1)) β w hw
    simp at this
  · intro h j β w hw
    show (j : ℕ) ≤ k
    by_contra hj
    obtain rfl : j = Fin.last (k + 1) :=
      Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    exact (h β).subset hw

/-- **Functors are pairs, from a presentation.** -/
theorem isWeakEquivalence_evalPairs_of_presentation
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) (hH : Collar.KeepsLabels H)
    (hs : ∀ m K, HasConfigSmoothing X.toShape m K)
    (he : IsEquivFor C (Sub.homOfLE (Excision.attached_le_configSub X.toShape)))
    (h : ∀ x, ¬ Collar.IsEmptyLink X x → Collar.IsLabelModel C
      (belowToConfig H fun z => forall_hasLabelsIn_iff_topEmpty hH z)
      (encodeConfig X.toShape X.length_le X.isLink)
      ((Collar.part_le_attached (lowerSub X.toShape) (collarPartSub X.toShape) x).trans
        (Excision.attached_le_configSub X.toShape))
      (Collar.phiBelow (Collar.isProductLabel X x)) (Collar.sourcePhi (Collar.isProductLabel X x))
      (Collar.toSource (n - (k + 1)) n)) :
    IsWeakEquivalence (X.evalPairs C) := by
  have hT : IsTarget C := isTarget_of_isSymmetricMonoidalComplete hC
  refine isWeakEquivalence_evalPairs_of_excision X hC hD
    (Excision.isEquivFor_belowToConfig H (fun z => forall_hasLabelsIn_iff_topEmpty hH z) hT hs)
    (H.isEquivFor hT hs Excision.isConfigPartOf_configSub) rfl he fun x => ?_
  by_cases hE : Collar.IsEmptyLink X x
  · exact Collar.isLabelModel_collarPartSub hT hH hs hE _
      (Collar.isCocartesianFor_wallMap_source X.length_le hC hD) rfl rfl
  · exact h x hE

end CobordismSingularities

end
