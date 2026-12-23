/-
The integral over the locus of a localisation graph as a product over its edges and vertices.
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricInvariant
import Canon.Lemmas.FurtherNotions.FixedLocus.Cover
import Canon.Lemmas.FurtherNotions.FixedLocus.Vertex

/-!
# The term of a localisation graph

The fixed maps with a localisation graph form a product of moduli spaces of curves.  The integral
over it is a product of contributions of the edges and vertices of the graph, a rational function of
the weights of the torus.

## Main definitions

* `GromovWitten.ToricTriangulation.LocalizationGraph.graphTerm`: this product.

## Main results

* `GromovWitten.ToricTriangulation.LocalizationGraph.fixedIntegral_eq_graphTerm`: the integral.
-/

noncomputable section

open Finset FurtherNotions

namespace GromovWitten.ToricTriangulation.LocalizationGraph

variable {X : ToricTriangulation} (Γ : X.LocalizationGraph)

/-- The ends of edges at a vertex, in the order of the edges. -/
def flags (v : Fin Γ.numVertices) : List (Fin Γ.numEdges × Bool) :=
  ((List.finRange Γ.numEdges).flatMap fun e => [(e, false), (e, true)]).filter
    fun h => Γ.endVertex h.1 h.2 = v

/-- The term of a numbered graph, where the torus acts on the tangent spaces with the weights `w`
and the marked points on the vertices have the exponents `a`: the contributions of its edges and
vertices over the number of its numberings. -/
def graphTerm {K : Type*} [Field K] [Algebra ℚ K] (w : Fin X.numTriangles → Fin 3 → K)
    (a : Fin Γ.numVertices → Multiset ℕ := fun _ => 0) : K :=
  (∏ e, edgeContribution (w (Γ.side e).source.1 (Γ.side e).source.2)
      (w (Γ.side e).source.1 ((Γ.side e).source.2 + 1))
      (w (Γ.side e).source.1 ((Γ.side e).source.2 + 2))
      (Γ.side e).normalDegree.1 (Γ.side e).normalDegree.2 (Γ.degree e)) *
    (∏ v, markedVertexContribution (Γ.genus v) (w (Γ.place v))
      (fun j : Fin (Γ.flags v).length =>
        w (Γ.place v) (Γ.endAxis ((Γ.flags v).get j).1 ((Γ.flags v).get j).2) /
          (Γ.degree ((Γ.flags v).get j).1 : K)) (a v)) /
    ((Γ.numVertices.factorial * Γ.numEdges.factorial * 2 ^ Γ.numEdges : ℕ) : K)

/-- **The integral over the locus of a graph** is its term, where no weight on an edge and on the
sections of its normal bundle is zero. -/
theorem fixedIntegral_eq_graphTerm {w : Fin X.numTriangles → Fin 3 → ℂ}
    (hw : ∀ e b, w (Γ.place (Γ.endVertex e b)) (Γ.endAxis e b) ≠ 0)
    (hn : ∀ e, ∀ i ≠ 0, ∀ k ∈ Icc 0
      (![2, (Γ.side e).normalDegree.1, (Γ.side e).normalDegree.2] i * (Γ.degree e : ℤ)),
        w (Γ.side e).source.1 ((Γ.side e).source.2 + i) -
          k * (w (Γ.side e).source.1 (Γ.side e).source.2 / Γ.degree e) ≠ 0)
    (a : Fin Γ.numVertices → List ℕ) :
    Γ.fixedIntegral w a = Γ.graphTerm w fun v => a v := by
  have hd : ∀ e, (Γ.degree e : ℂ) ≠ 0 := fun e => Nat.cast_ne_zero.2 (Γ.degree_pos e).ne'
  have hc : ∀ e, coverClass (w (Γ.place (Γ.endVertex e false)) (Γ.endAxis e false))
      (w (Γ.place (Γ.endVertex e false))) (fun i =>
        ![2, (Γ.side e).normalDegree.1, (Γ.side e).normalDegree.2] (i - Γ.endAxis e false))
          (Γ.degree e) =
      Γ.degree e * edgeContribution (w (Γ.side e).source.1 (Γ.side e).source.2)
        (w (Γ.side e).source.1 ((Γ.side e).source.2 + 1))
        (w (Γ.side e).source.1 ((Γ.side e).source.2 + 2))
        (Γ.side e).normalDegree.1 (Γ.side e).normalDegree.2 (Γ.degree e) := fun e => by
    have := coverClass_eq_edgeContribution
      (a := fun i => w (Γ.side e).source.1 ((Γ.side e).source.2 + i))
      (l := ![2, (Γ.side e).normalDegree.1, (Γ.side e).normalDegree.2]) (d := Γ.degree e)
      (by rw [add_zero]; exact hw e false) rfl (Γ.degree_pos e).ne'
      (by simpa only [add_zero] using hn e)
    simp only [add_zero] at this
    exact (coverClass_sub _ _ _ _ _).trans this
  have hv : ∀ v, markedVertexContribution (Γ.genus v) (w (Γ.place v))
      (fun j : Fin ((Γ.flags v).map fun h =>
        w (Γ.place v) (Γ.endAxis h.1 h.2) / (Γ.degree h.1 : ℂ)).length =>
          ((Γ.flags v).map fun h => w (Γ.place v) (Γ.endAxis h.1 h.2) / (Γ.degree h.1 : ℂ))[j])
        (a v) =
      markedVertexContribution (Γ.genus v) (w (Γ.place v))
        (fun j : Fin (Γ.flags v).length =>
          w (Γ.place v) (Γ.endAxis ((Γ.flags v).get j).1 ((Γ.flags v).get j).2) /
            (Γ.degree ((Γ.flags v).get j).1 : ℂ)) (a v) := fun v => by
    have key : ∀ {m n : ℕ} (h : m = n) (z : Fin n → ℂ),
        markedVertexContribution (Γ.genus v) (w (Γ.place v)) (fun j : Fin m => z (j.cast h)) (a v) =
          markedVertexContribution (Γ.genus v) (w (Γ.place v)) z (a v) := by
      rintro m _ rfl z
      rfl
    refine (congrArg (fun z => markedVertexContribution (Γ.genus v) (w (Γ.place v)) z (a v))
      (funext fun j => ?_)).trans (key (List.length_map _) _)
    simp
  have hz : ∀ v, ∀ x ∈ (Γ.flags v).map fun h =>
      w (Γ.place v) (Γ.endAxis h.1 h.2) / (Γ.degree h.1 : ℂ), x ≠ 0 := fun v x hx => by
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
    have he : Γ.endVertex h.1 h.2 = v := by simpa using (List.mem_filter.1 hh).2
    exact div_ne_zero (he ▸ hw h.1 h.2) (hd h.1)
  rw [fixedIntegral, FixedLocus.integral_eq_prod _ _ _ (fun _ => rfl) hz, graphTerm,
    prod_congr rfl fun e _ => hc e, prod_mul_distrib, mul_assoc,
    mul_div_cancel_left₀ _ (prod_ne_zero_iff.2 fun e _ => hd e)]
  exact congrArg (fun y => _ * y / _) (prod_congr rfl fun v _ => hv v)

end GromovWitten.ToricTriangulation.LocalizationGraph
