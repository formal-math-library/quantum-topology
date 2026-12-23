/-
The Euler characteristic of the link homology as a sum over the resolutions of the diagram.
-/
import Canon.Lemmas.Checks.KhovanovRozansky.LinkEuler
import Canon.Lemmas.Checks.KhovanovRozansky.SingleParity
import Canon.Lemmas.Homology.EulerCharModuleCat
import Canon.Lemmas.KhovanovRozansky.ComplexFinite
import Mathlib.LinearAlgebra.Trace

/-!
# The graded dimensions of the cohomology of closed graphs

The Euler characteristic of the link homology of a diagram is the alternating sum of the shifted
graded dimensions of `H(Γ)` over the closed graphs `Γ` at the vertices of the cube of resolutions.
So the graded dimensions satisfy the equations between the HOMFLY-PT polynomial of a link and its
values on planar graphs.  Every closed graph without arcs is the graph at the vertex with most wide
edges of the cube of a link diagram, hence these equations determine all graded dimensions.

## Main results

* `Checks.KhovanovRozansky.finsum_negOnePow_finrank_linkHomology`: the Euler characteristic in
  each degree.
* `Checks.KhovanovRozansky.exists_stateSum_eq_homflyPT`: the equations.
-/

open CategoryTheory Module Diagram KhovanovRozansky MatrixFactorization LaurentPolynomial

namespace Checks.KhovanovRozansky

/-- The dimension of a term of a split complex is the sum of the dimensions of its summands. -/
theorem finrank_X_eq_sum {X : CochainComplex (ModuleCat ℚ) ℤ} {T : Type} [Fintype T]
    (S : Splitting X T) (k : ℤ) [Module.Finite ℚ (X.X k)] :
    finrank ℚ (X.X k) = ∑ t with S.deg t = k, finrank ℚ (S.obj t) := by
  have h : ∑ t, (S.ι k t).hom ∘ₗ (S.π k t).hom = LinearMap.id := by
    simpa using congrArg ModuleCat.Hom.hom (S.sum_π_ι k)
  refine Nat.cast_injective (R := ℚ) ?_
  rw [← LinearMap.trace_id, ← h, map_sum, Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with ht
  · subst ht
    have h1 : (S.π (S.deg t) t).hom ∘ₗ (S.ι (S.deg t) t).hom = LinearMap.id :=
      congrArg ModuleCat.Hom.hom (S.ι_π_self t)
    have := Module.Finite.of_injective _ (LinearMap.injective_of_comp_eq_id _ _ h1)
    rw [LinearMap.trace_comp_comm', h1, LinearMap.trace_id]
  · rw [S.ι_eq_zero k t (Ne.symm ht)]
    simp

variable (n : ℕ) (D : PD) (o : D.Orientation)

/-- The cohomological degree of the vertex `t` of the cube of resolutions: the number of crossings
with the second resolution, minus the number of negative crossings. -/
def vertexDegree (t : Fin D.numCrossings → Bool) : ℤ :=
  ∑ c, ((if t c then 1 else 0) -
    if complex.isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c then 0 else 1)

/-- **The state sum.**  In every degree the Euler characteristic of the link homology is the
alternating sum, over the vertices of the cube of resolutions, of the dimensions of the cohomology
of the closed graphs there, with the grading shifts of the vertices. -/
theorem finsum_negOnePow_finrank_linkHomology (j : ℤ) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (finrank ℚ (linkHomology n D o i j) : ℤ) =
      ∑ t : Fin D.numCrossings → Bool, ((vertexDegree D o t).negOnePow : ℤ) *
        (finrank ℚ ((vertexClosedGraph D o t).cohomology n (j - vertexShift n D o t)) : ℤ) := by
  obtain ⟨S, hdeg, hS⟩ := exists_splitting_vertexClosedGraph n D o
  let p := (D.numSeifertCircles o : ZMod 2)
  have hf : ∀ i, Module.Finite ℚ ((linkComplex n D o p j).X i) := fun i =>
    complex.finite_cohomologyFunctor_obj_complex_X n (TangleB.PD.ofLinkCode D)
      (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
      (fun p => p.elim (fun i => i.elim0) fun i => i.elim0) i p j
  let S' := linkSplitting n D o p j S
  have h1 : ∀ i, finrank ℚ (linkHomology n D o i j) =
      finrank ℚ ((linkComplex n D o p j).homology i) := fun i => by
    obtain ⟨e⟩ := nonempty_linkHomology_linearEquiv n D o i j
    exact e.finrank_eq
  have h2 : ∀ t, finrank ℚ (S'.obj t) =
      finrank ℚ ((vertexClosedGraph D o t).cohomology n (j - vertexShift n D o t)) := fun t => by
    obtain ⟨e⟩ := hS p j t
    rw [ClosedGraph.cohomology, parity_vertexClosedGraph]
    exact e.finrank_eq
  have hfin : {i : ℤ | Nontrivial ((linkComplex n D o p j).X i)}.Finite := by
    refine (Set.finite_range S'.deg).subset fun i hi => ?_
    by_contra hne
    exact not_subsingleton_iff_nontrivial.2 hi
      (S'.subsingleton_X i fun t ht => (hne ⟨t, ht⟩).elim)
  have h3 : ∀ i : ℤ, (i.negOnePow : ℤ) * (finrank ℚ ((linkComplex n D o p j).X i) : ℤ) =
      ∑ t with S'.deg t = i, ((S'.deg t).negOnePow : ℤ) * (finrank ℚ (S'.obj t) : ℤ) := fun i => by
    rw [finrank_X_eq_sum S', Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2]
  rw [finsum_congr fun i => by rw [h1],
    CochainComplex.finsum_negOnePow_finrank_homology _ hfin, finsum_congr h3,
    finsum_eq_sum_of_support_subset (s := Finset.univ.image S'.deg),
    Finset.sum_fiberwise_of_maps_to fun t _ => Finset.mem_image_of_mem _ (Finset.mem_univ t)]
  · exact Finset.sum_congr rfl fun t _ => by rw [h2, vertexDegree, ← hdeg]; rfl
  · intro i hi
    obtain ⟨t, ht, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨t, Finset.mem_univ t, (Finset.mem_filter.1 ht).2⟩)

/-- **The graded dimensions and the HOMFLY-PT polynomial.**  For an oriented link diagram `D` with
`c ≥ 1` components let `χ` be the alternating sum of the graded dimensions of `H(Γ)` over the closed
graphs `Γ` at the vertices of its cube of resolutions, with the grading shifts of the vertices.
Then `(q - q⁻¹) χ = (-1)^(c+1) (qⁿ - q⁻ⁿ) P(q⁻ⁿ, q - q⁻¹)`, where `P(a, z)` is the HOMFLY-PT
polynomial of `D`. -/
theorem exists_stateSum_eq_homflyPT (hD : 0 < D.numComponentsB) :
    ∃ (u v : (LaurentSeries ℤ)ˣ) (χ : LaurentSeries ℤ),
      (u : LaurentSeries ℤ) = HahnSeries.single 1 1 - HahnSeries.single (-1) 1 ∧
      (v : LaurentSeries ℤ) = HahnSeries.single (-(n : ℤ)) 1 ∧
      (∀ j : ℤ, χ.coeff j = ∑ t : Fin D.numCrossings → Bool, ((vertexDegree D o t).negOnePow : ℤ) *
        (finrank ℚ ((vertexClosedGraph D o t).cohomology n (j - vertexShift n D o t)) : ℤ)) ∧
      (u : LaurentSeries ℤ) * χ = (-1) ^ (D.numComponentsB + 1) *
        ((HahnSeries.single (n : ℤ) 1 - HahnSeries.single (-(n : ℤ)) 1) *
          eval₂ (eval₂ HahnSeries.C v) u (LinkPoly.homflyPT D o)) := by
  obtain ⟨u, v, χ, hu, hv, hχ, h⟩ := exists_eulerCharacteristic_linkHomology n D o hD
  exact ⟨u, v, χ, hu, hv, fun j => (hχ j).trans (finsum_negOnePow_finrank_linkHomology n D o j), h⟩

end Checks.KhovanovRozansky
