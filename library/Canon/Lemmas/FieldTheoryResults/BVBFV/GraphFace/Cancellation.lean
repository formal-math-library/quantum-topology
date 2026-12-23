/-
The faces of all Feynman graphs cancel.
-/
import Canon.Lemmas.FieldTheory.BVBFV.LawfulInteraction
import Canon.Lemmas.FieldTheory.BVBFV.StateRing
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Totals
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.TwoVertexTotal
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.SameDiagram
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.Totals

/-!
# The faces of all Feynman graphs cancel

The power of `ħ` of a graph determines its number of edges.  So the faces that cancel in the master
equation cancel for each number of edges.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.FacesVanish.facesCancel`: faces that vanish for every graph cancel.
* `FieldTheoryResults.BVBFV.ResidualSpace.facesCancel_two`: **the faces of two vertices cancel** if they do at
  every point of the bulk.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {K : ℕ} {l : List (G.variables ι).Point}

/-- The constant of a boundary vertex is not zero. -/
theorem blockConstant_ne_zero (n : ℕ) (b : Bool) (p : ℕ) : blockConstant n b p ≠ 0 := by
  unfold blockConstant
  cases b <;> simp

open Classical in
/-- A sum over graphs with their constants and powers of `ħ` vanishes only if the sums without them
over the graphs with each number of edges do. -/
theorem sum_eq_zero_of_sum_hbarMonomial
    (F : ∀ τ : Fin K → V.Monomial, (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) → ℂ)
    (h : ∑ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ * F τ Γ)
        (graphExponent Γ + 1) = 0) (e : ℕ) :
    ∑ τ : Fin K → V.Monomial, ∑ Γ with IsGraph V G τ l Γ ∧ edgeCount V G τ l Γ = e, F τ Γ = 0 := by
  set c : ℂ := (-1) ^ (n + 1) * Complex.I *
    (Complex.I ^ K * (∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length) *
      ((-1) ^ (n + 1) * Complex.I) ^ e) with hc
  have hc0 : c ≠ 0 := by
    simp [hc, Finset.prod_ne_zero_iff, blockConstant_ne_zero]
  refine (mul_eq_zero.1 (Eq.trans ?_ (congrArg (fun z : LaurentPolynomial ℂ =>
    z.coeff ((e : ℤ) - K - ∑ b, ((blockAt G l b).2.length : ℤ) + 1)) h))).resolve_left hc0
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    QuantisationTheory.BVBFV.coeff_hbarMonomial_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.filter_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  have he : graphExponent Γ + 1 = (e : ℤ) - K - ∑ b, ((blockAt G l b).2.length : ℤ) + 1 ↔
      edgeCount V G τ l Γ = e := by
    rw [graphExponent]
    omega
  simp only [he]
  split_ifs with h1
  · rw [hc, graphConstant, h1]
  · rfl

end BVBFV

namespace FieldTheoryResults.BVBFV.ResidualSpace

open _root_.BVBFV _root_.BVBFV.FeynmanGraph

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) {ι : Type}
  {V : BFLikeTheory n P.M (1 : ι → ℤ)}

/-- **Faces that vanish for every Feynman graph cancel**, for any numbers of vertices. -/
theorem FacesVanish.facesCancel {W : ResidualSpace P} {p : ℕ → Prop} [DecidablePred p]
    (h : W.FacesVanish V p) : W.FacesCancel V p := fun k e l =>
  sum_eq_zero_of_sameDiagram (h k l) e

open Classical in
/-- **The faces of two vertices cancel** if they do at every point of the bulk. -/
theorem facesCancel_two [Fintype ι] [DecidableEq ι]
    (h : TwoVertexFacesVanish V.toInteraction W.gaugeData) : W.FacesCancel V (· = 2) := by
  intro k e l
  have hG := QuantisationTheory.BVBFV.isStokesGaugeData W
  have hcme := V.satisfiesCME_toInteraction
  rw [W.sum_bulkFaces (fun _ h => h.ge)]
  refine mul_eq_zero_of_right _ ?_
  rw [Finset.sum_congr rfl fun τ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_eq_zero fun T hT => sum_eq_zero_of_sum_hbarMonomial
    (fun _ Γ => graphFaceValue Γ (Sum.inr T))
      (_root_.BVBFV.sum_graphFaceValue_eq_zero hG hcme l T ?_) e
  rw [(Finset.mem_filter.1 hT).2]
  exact (QuantisationTheory.BVBFV.twoVertexFacesVanish_iff hG.smooth_eta hcme).1 h

end FieldTheoryResults.BVBFV.ResidualSpace

end
