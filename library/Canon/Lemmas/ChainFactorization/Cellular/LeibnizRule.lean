/-
The boundary of a composite of cells.
-/
import Canon.ChainFactorization.CellularGluing.ChainMaps
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelationRight
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.LowerValue
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Step
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Units

/-!
# The Leibniz rule for composites of cells

The boundary of a composite is the sum of the composites with the boundary of the second cell and,
with the sign of the degree of the second, of the first.  It may be assumed that the second cell
is reduced; then splitting passes through the gluings of the closed boundaries one by one.

* `ChainFactorization.CellList.signedSum_boundarySum_glueTerms`: the rule.
-/

universe w u

namespace ChainFactorization.CellList

open CellItem

variable (K : Type w) [CommRing K] {L : Type u} (d : ℤ) {α β γ : OpenClosedBoundary L}

/-- **The boundary of a composite.** -/
theorem signedSum_boundarySum_glueTerms {l : CellList α β} {r : CellList β γ}
    (hl : l.IsNodal) (hr : r.IsNodal) :
    signedSum K (boundarySum K d) (glueTerms d l r) =
      signedSum K (glueSum K d l) (r.boundaryTerms d) +
        (((r.degree d).negOnePow : ℤ) : K) •
          signedSum K (fun t => glueSum K d t r) (l.boundaryTerms d) := by
  refine signedSum_boundarySum_glueTerms_of_reduced
    (fun l' hl' => respects_glueSum_right K d hl') hl hr fun r' hr' hred => ?_
  have hF := isGlueInvariant_lowerValue (K := K) (d := d) (α := α) (β := β) (γ := γ)
  rw [signedSum_boundarySum_glueTerms_eq hl hr', glueValue_splitList hl hr' hred hF
      (fun c cs G first rest s R C h hcs hp hsg => ?_) _ _ (List.nodup_finRange _)
      (isGlueState_joinOpen hl hr') (keepsNarrow_joinOpen _) (keepsComponents_joinOpen hl hr'),
    signedSum_splitList_joinOpen (hF.glueValue _)]
  · refine congrArg₂ (· + ·) (signedSum_congr fun t ht => ?_)
      (congrArg _ (signedSum_congr fun t ht => ?_))
    · exact glueValue_lowerValue_joinOpen hl (isNodal_boundaryTerms d hr' ht).1
    · exact glueValue_lowerValue_joinOpen (isNodal_boundaryTerms d hl ht).1 hr'
  · have he : ((G.map (mapSlots (· + 2))).flatMap CellItem.ends).Nodup :=
      ((hp.flatMap_right _).nodup_iff).2 hsg.wellFormed.nodup_ends
    have hfr := (h.isFrozen hr').perm hp he
    exact ⟨fun x hx hxs ⟨lb, hb⟩ =>
      fillSum_pairTerm_unit hsg hfr (List.nodup_cons.1 hcs).1 hx hxs hb,
      fun ⟨lb, hb⟩ => cutSum_wrap_unit hsg hfr (List.nodup_cons.1 hcs).1 hb⟩

end ChainFactorization.CellList
