import Canon.CobordismSingularities.Collar.Proofs.HalfCell
import Canon.CobordismSingularities.Collar.Proofs.Phi
import Canon.CobordismSingularities.Collar.Proofs.StandardEnd

/-!
# The link is the product with the standard end

The product of the standard end with the link at a label of the greatest codimension, placed in
the coordinates of the shorter datum, is the link object at that label.

## Main results

* `CobordismSingularities.Collar.linkProduct_standardEnd_link`: the equation, stratum by stratum.
* `CobordismSingularities.Collar.phiBelow_standardEnd`: the product takes a framed bordism whose
  graph is the standard end to the link object.
* `CobordismSingularities.Collar.phiBelow_endCell`: the end of the half cell goes to it.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat CobordismLow CobordismLow.Local

noncomputable section

namespace CobordismSingularities.Collar

variable {n k m : ℕ}

/-- Moving the coordinates of the link at a label gives its product with the standard end. -/
theorem linkProduct_standardEnd_link (X : SingularityDatum n (k + 1)) (ι : ℕ → ℕ)
    (x : X.Label (Fin.last (k + 1))) (hnm : k + (m + 1) = n) (j : Fin (k + 1)) :
    linkProduct ι (linkCoord k k) k (standardEnd (boxFamily (linkIntervals n k)) k m)
        (X.link (Fin.last k) x j) =
      linkGraph k k '' X.link (Fin.last k) x j := by
  obtain ⟨⟨hstrata, -, -⟩, hcyl⟩ := X.isLink (Fin.last k) x
  refine linkProduct_standardEnd ι (linkCoord k k) hnm (fun z hz => (hstrata j).subset_box 0 hz)
    (fun z hz => (hcyl j z hz).1) fun z hz t ht hbox => ?_
  exact (hcyl j z hz).2 t (fun a ha => (ht a ha).trans ((hcyl j z hz).1 a ha).1.symm) hbox

/-- The product with the link takes a framed bordism over the intervals of a link whose graph is
the standard end to the link object. -/
theorem phiBelow_standardEnd (X : SingularityDatum n (k + 1)) (x : X.Label (Fin.last (k + 1)))
    (h : IsProductLabel X x)
    (p : (((PBordFrGamma (n - (k + 1) + 1) n).obj (1 : ℕ)).obj (op (morphismIndex n k))) _⦋0⦌)
    (hI : p.1.1 = linkIntervals n k)
    (hG : p.1.2 0 = standardEnd (boxFamily (linkIntervals n k)) k (n - (k + 1))) :
    ((phiBelow h).app (Index.mk 1 (morphismIndex n k))).app (op ⦋0⦌) p = X.linkObject x := by
  have hn := X.length_le
  refine Subtype.ext (Prod.ext hI (funext fun j => funext fun β => ?_))
  obtain rfl := Subsingleton.elim (0 : Fin 1) β
  show phiBelowGraphs X x (p.1.2 0) j = _
  rw [hG]
  exact linkProduct_standardEnd_link X (bodyCoord k) x (by omega) j

/-- **The product with the link takes the end of the standard half cell to the link object.** -/
theorem phiBelow_endCell (X : SingularityDatum n (k + 1)) (x : X.Label (Fin.last (k + 1)))
    (h : IsProductLabel X x) (hd : k + (n - (k + 1) + 1) = n) :
    ((phiBelow h).app (Index.mk 1 (morphismIndex n k))).app (op ⦋0⦌) (endCell hd) =
      X.linkObject x :=
  phiBelow_standardEnd X x h (endCell hd) (endCell_intervals hd) (endCell_graph hd 0)

end CobordismSingularities.Collar
