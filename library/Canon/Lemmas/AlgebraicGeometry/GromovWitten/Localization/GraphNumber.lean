/-
The numbers of localisation graphs.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.VertexNumber
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.ToricInvariant
import Canon.Lemmas.Combinatorics.GraphSum.Connected

/-!
# The numbers of localisation graphs

The invariants of a toric threefold are sums over decorated graphs, whose vertices are Hodge
integrals.  Here are the same sums over the numbers of the recursions.  Both are equal up to every
genus up to which the Hodge integrals are these numbers.

## Main definitions

* `GromovWitten.ToricTriangulation.LocalizationGraph.number`: the term of a graph over the numbers.
* `GromovWitten.ToricTriangulation.graphNumber`: the sum over the graphs of a genus and a class.

## Main results

* `GromovWitten.ToricTriangulation.gwInvariant_eq_graphNumber`: the invariants are these sums.
-/

noncomputable section

open Finset

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

namespace LocalizationGraph

variable (Γ : X.LocalizationGraph)

/-- The number of one vertex. -/
def vertexNumber (v : Fin Γ.numVertices) : EquivariantField :=
  flagNumber (Γ.genus v) (X.tangentWeight (Γ.place v)) fun j : Fin (Γ.flags v).length =>
    X.tangentWeight (Γ.place v) (Γ.endAxis ((Γ.flags v).get j).1 ((Γ.flags v).get j).2) /
      (Γ.degree ((Γ.flags v).get j).1 : EquivariantField)

/-- **The number of a graph**: its term with the numbers of its vertices. -/
def number : EquivariantField :=
  (∏ e, Γ.edgeFactor e) * (∏ v, Γ.vertexNumber v) /
    ((Γ.numVertices.factorial * Γ.numEdges.factorial * 2 ^ Γ.numEdges : ℕ) : EquivariantField)

/-- A vertex has at most the genus of the graph. -/
theorem genus_le_totalGenus (v : Fin Γ.numVertices) : Γ.genus v ≤ Γ.totalGenus := by
  have hV : Γ.numVertices ≤ Γ.numEdges + 1 := by
    simpa using ((GraphSum.isConnectedFrom_iff Γ.endVertex ⟨0, Γ.numEdges_pos⟩).2
      ⟨Γ.connected, Γ.exists_edge⟩).card_le_succ
  have := single_le_sum (fun v _ => Nat.zero_le (Γ.genus v)) (mem_univ v)
  rw [totalGenus]
  omega

/-- **The term of a graph is its number** if the Hodge integrals are. -/
theorem term_eq_number (H : HasHodgeNumbers Γ.totalGenus) : Γ.term = Γ.number := by
  rw [term, number]
  refine congrArg (fun x => _ * x / _) (prod_congr rfl fun v _ => ?_)
  exact H.markedVertexContribution_eq (Γ.genus_le_totalGenus v) _ _

end LocalizationGraph

variable (X) in
/-- The sum of the numbers of the graphs of genus `g` and class `β`. -/
def graphNumber (g : ℕ) (β : ℤ × ℤ →₀ ℤ) : EquivariantField :=
  ∑ᶠ Γ : {Γ : X.LocalizationGraph // Γ.totalGenus = g ∧ Γ.curveClass = β}, Γ.1.number

/-- **An invariant is the sum of the numbers of its graphs** if the Hodge integrals are the numbers
of the recursions up to its genus. -/
theorem gwInvariant_eq_graphNumber {g : ℕ} (H : HasHodgeNumbers g) {β : ℤ × ℤ →₀ ℤ} (hβ : β ≠ 0) :
    X.gwInvariant g β = X.graphNumber g β := by
  rw [gwInvariant_of_ne_zero _ _ hβ, graphNumber]
  exact finsum_congr fun Γ => Γ.1.term_eq_number (by rwa [Γ.2.1])

end GromovWitten.ToricTriangulation
