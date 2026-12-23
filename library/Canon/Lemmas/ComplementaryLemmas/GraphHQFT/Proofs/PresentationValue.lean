/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Closed
import Canon.Lemmas.ComplementaryLemmas.GraphHQFT.Proofs.QuotientTheory

/-!
# The surgery formula is an invariant of coloured graphs

A coloured graph in a closed manifold has many surgery presentations.  Over an anomaly free category
the surgery formula gives the same number for all of them, the number of the vector of the graph in
the surgery HQFT.

## Main results

* `ComplementaryLemmas.SurgeryQuotient.value_eq_value`: the value does not depend on the presentation.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT
open FurtherTheory FurtherTheory.GraphHQFT

universe w' v' v

namespace ComplementaryLemmas.SurgeryQuotient

/-- **The value of the surgery formula** is the same for all surgery presentations of an upright
coloured graph, all drawings of them and all representative sets of simple objects. -/
theorem value_eq_value {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {X : Type v'}
    [TopologicalSpace X] {x : X} (T : PointedEilenbergMacLaneOne G X x) {C : Type (v + 1)}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}
    (hC : S.IsGModular) (hS : IsAnomalyFree S)
    {P : ColouredXGraph S T.fundamentalGroupEquiv} (hP : P.graph.IsUpright)
    {Q Q' : SurgeryPresentation P.toXGraph} (D : Q.Drawing T.fundamentalGroupEquiv)
    (D' : Q'.Drawing T.fundamentalGroupEquiv) {n n' : G → ℕ} {J : ∀ a, Fin (n a) → C}
    {J' : ∀ a, Fin (n' a) → C} (hJ : S.grading.IsRepresentativeSet k n J)
    (hJ' : S.grading.IsRepresentativeSet k n' J') : Q.value D hS hJ = Q'.value D' hS hJ' := by
  obtain ⟨τ, -, h⟩ := exists_isSurgeryHQFT_iff_nonempty_iso T hC hS
  obtain ⟨-, _, -, v, -, -, -, hv⟩ := (h τ).2 ⟨.refl τ⟩
  let R := P.toCobordism (boundary_eq_empty_of_isSurgeryMap Q.isSurgeryMap)
  exact (hv R hP Q D n J hJ).symm.trans (hv R hP Q' D' n' J' hJ')

end ComplementaryLemmas.SurgeryQuotient
