import Canon.CobordismSingularities.Collar.Proofs.PointDatum
import Canon.CobordismSingularities.Collar.Proofs.StratumMap
import Canon.CobordismSingularities.Structured.Proofs.Collar.TopStratum

/-!
# The datum of a point with empty link

Forgetting the link of the point of codimension `k + 1` leaves the datum with the same labels and
empty links: its bordisms over the greatest codimension are the walls of the bordisms of the
point datum.

## Main definitions

* `CobordismSingularities.Collar.emptyLinkDatum n k hk`: the labels of the point with empty links.
* `CobordismSingularities.Collar.wallLabel n k`: its label of codimension `k + 1`.

## Main results

* `CobordismSingularities.Collar.isEmptyLink_emptyLinkDatum`.
-/

open HigherBord

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ}

/-- Empty links are links. -/
theorem isLink_unlinkedShape (X : SingularityShape n k) (i : Fin k) (x : X.Label i.succ) :
    (unlinkedShape X).IsLink i x :=
  ⟨⟨fun _ => isStratum_empty _, fun _ _ _ hz => hz.elim, fun _ _ _ =>
    ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, fun _ _ => iff_of_false id
      fun ⟨_, h, _⟩ => h⟩⟩, fun _ _ hz => hz.elim⟩

variable (n k)

/-- The datum with the labels of the point of codimension `k + 1` and empty links. -/
def emptyLinkDatum (hk : k + 1 ≤ n) : SingularityDatum n (k + 1) where
  length_le := hk
  Label := (unlinkedShape (pointShape n k)).Label
  link := (unlinkedShape (pointShape n k)).link
  isLink := isLink_unlinkedShape _

/-- The label of codimension `k + 1` of the wall. -/
abbrev wallLabel : (unlinkedShape (pointShape n k)).Label (Fin.last k).succ :=
  ⟨Nat.le_succ k⟩

variable {n k}

/-- The link at it is empty. -/
theorem isEmptyLink_emptyLinkDatum (hk : k + 1 ≤ n) :
    IsEmptyLink (emptyLinkDatum n k hk) (wallLabel n k) :=
  fun _ => rfl

end CobordismSingularities.Collar
