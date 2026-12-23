import Canon.CobordismSingularities.Proofs.Excision.BandedClass
import Canon.CobordismSingularities.Proofs.Excision.Restrictions

/-!
# Members of restrictions

A restriction of a family restricts each of its members.

## Main results

* `CobordismSingularities.Excision.IsPartRestriction.atParam`: restrictions of members.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow.Generic (atParam)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}
  {σ : StructuredFamily (fieldStructure D) m k a}
  {τ : StructuredFamily (fieldStructure D) m' k' b}
  {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
  {φ : Fin m → Option (Fin m')}

/-- The member of a restriction is a restriction of the member at the image of the parameter. -/
theorem IsPartRestriction.atParam (h : IsPartRestriction σ τ c φ)
    (s : Canon.TopologicalSimplex b.len) :
    IsPartRestriction (Generic.atParam σ (c s)) (Generic.atParam τ s) (ContinuousMap.id _) φ where
  box q hq := h.box (q.1, s) hq
  part β' p := h.part β' (p.1, s)
  value_eq p hp hp' :=
    h.value_eq (p.1, s) (DimensionOne.pullPoint (ContinuousMap.const _ s) τ.1 ⟨p, hp⟩).2
      (DimensionOne.pullPoint (ContinuousMap.const _ (c s)) σ.1 ⟨(p.1, p.2), hp'⟩).2

end CobordismSingularities.Excision
