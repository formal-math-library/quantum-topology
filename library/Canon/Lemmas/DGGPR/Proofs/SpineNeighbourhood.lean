/-
A ribbon graph is a spine of a manifold exactly when the manifold is a regular neighbourhood of it.
-/
import Canon.DGGPR.SpineHandlebody
import Canon.Lemmas.DGGPR.LawsHold.GraphCollar
import Canon.Lemmas.DGGPR.LawsHold.SupportClosed
import Canon.Lemmas.DGGPR.Proofs.SpineFunction
import Canon.Lemmas.Manifold.CapFunction
import Canon.Lemmas.Manifold.ProductComplement

/-!
# Spines and regular neighbourhoods

A graph in a handlebody is a spine if its vertices are at most trivalent and the handlebody is a
regular neighbourhood of it.  The definition `DGGPR.CobordismGraph.IsSpine` states the second
condition through the complement of the graph, as a product with the boundary.  Here it is stated
through the graph: the manifold is the set `{r ≤ 1}` of a smooth function `r ≥ 0` that vanishes on
the graph alone and has no other critical point.

## Main results

* `DGGPR.CobordismGraph.isSpine_iff_regularNeighbourhood`.
-/

open Set Function Manifold CategoryTheory
open scoped ContDiff

universe v u

namespace DGGPR

namespace CobordismGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C} {W : BordismB (DecoratedSurface.empty (C := C)).surface S.surface}
  (G : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W)

/-- **Spines and regular neighbourhoods.**  The graph `G` in the 3-manifold `W` is a spine of `W`
if and only if its vertices are at most trivalent and `W` is a smooth regular neighbourhood of `G`:
there is a smooth function `r` from `W` to `[0, 1]` that vanishes on `G` alone, has no critical
point outside `G`, and on the boundary of `W` has no critical value but `0` and `1`.  Without marked
points `r` is then `1` on the boundary; with them it is less than `1` on caps about these points
alone. -/
theorem isSpine_iff_regularNeighbourhood :
    G.IsSpine ↔
      (∀ c, G.diagram.graph.legs c false = [] ∧ (G.diagram.graph.legs c true).length ≤ 3) ∧
      ∃ r : W.carrier → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ r ∧ (∀ x, r x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, r x = 0 ↔ x ∈ G.support) ∧
        (∀ x ∉ G.support, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) r x ≠ 0) ∧
        ∀ p, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun p => r (W.outEnd p)) p = 0 →
          r (W.outEnd p) = 0 ∨ r (W.outEnd p) = 1 := by
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ W.outCollar :=
    W.isLocalDiffeomorph_outCollar
  have hbd : (𝓡∂ 3).boundary W.carrier = W.outCollar '' {q | halfLineCoord q.1 = 0} :=
    W.boundary_eq.trans (union_eq_right.2 fun _ ⟨q, _⟩ => isEmptyElim q.2)
  obtain ⟨ε, hε, hG, -, -⟩ := G.exists_isStraightBelow_outCollar
  refine and_congr_right fun _ => ⟨fun ⟨h, h0⟩ => ?_, fun ⟨r, hr, h01, hrG, hrd, hrb⟩ => ?_⟩
  · obtain ⟨d, hd, hd01, hdz, hdr⟩ := exists_capFunction (n := 2)
      (S.finite_marks.image MarkedPoint.pt)
    exact exists_function_of_homeomorph_compl hc W.injective_outCollar hbd G.isClosed_support hε hG
      h h0 hd hd01 hdz hdr
  · obtain ⟨h, h0⟩ := exists_homeomorph_compl_of_function hc W.injective_outCollar hbd hr
      (fun x => (h01 x).1) (fun x => (h01 x).2) hrG hrd hrb
    have hmark (p : S.surface.carrier) :
        W.outCollar (halfLineMk 0, p) ∉ G.support ↔ p ∉ MarkedPoint.pt '' S.marks :=
      not_congr (hG (halfLineMk 0, p) (by simpa using hε))
    refine ⟨h.trans ((Homeomorph.subtype (Homeomorph.refl _) hmark).prodCongr (Homeomorph.refl _)),
      fun x p hx => ?_⟩
    rw [Homeomorph.trans_apply, h0 x ⟨p.1, (hmark _).2 p.2⟩ hx]
    rfl

end CobordismGraph

end DGGPR
