/-
Proofs about the Kauffman-state complex.
-/
import Canon.BorderedKnot.Statements
import Canon.Lemmas.BorderedKnot.Assembly.Defined
import Canon.Lemmas.BorderedKnot.Euler.Knot
import Canon.Lemmas.BorderedKnot.MinimumProduct

/-!
# The Kauffman-state complex: proofs

The complex assembled from the local bimodules, and its Euler characteristic.
-/

open scoped Manifold LaurentPolynomial

namespace BorderedKnot

open DAOperations SliceAlgebra

set_option maxSynthPendingDepth 3

/-- A pure element in the differential of a pure element has Maslov degree one less. -/
theorem maslov_differential {m k : ℕ} {S : Finset ℕ} {p q : PureElement m k S}
    (h : (show PureElement m k S →₀ ZMod 2 from differential (basisElem p)) q ≠ 0) :
    q.maslov = p.maslov - 1 := by
  rw [differential_basisElem] at h
  obtain ⟨j, hj, hjq⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ j ∈ p.gens, coeff (ofOption (PureElement.deriv j p)) q) ≠ 0 from fun h0 => h
      ((Finsupp.finsetSum_apply p.gens
        (fun j => (show PureElement m k S →₀ ZMod 2 from ofOption (PureElement.deriv j p)))
        q).trans h0))
  have hd : PureElement.deriv j p = some q := by
    rcases e : PureElement.deriv j p with _ | r <;> rw [e] at hjq
    · exact absurd rfl hjq
    · exact congrArg some (by_contra fun hne => hjq (Finsupp.single_eq_of_ne (Ne.symm hne)))
  have hcard := Finset.card_erase_add_one hj
  unfold PureElement.deriv PureElement.ofData at hd
  split_ifs at hd with hv
  cases hd
  have htw : ∀ t, SlicePure.raise j p.weight t + (if t ∈ p.gens.erase j then 2 else 0) =
      p.weight t + if t ∈ p.gens then 2 else 0 := fun t => by
    by_cases ht : t = j <;> simp [SlicePure.raise, ht, hj]
  simp only [PureElement.maslov, PureElement.totalWeight, htw]
  omega

/-- A pure element in the product of two pure elements has the sum of their Maslov degrees. -/
theorem maslov_product {m k : ℕ} {S : Finset ℕ} {p q r : PureElement m k S}
    (h : (show PureElement m k S →₀ ZMod 2 from
      mulHom (basisElem p) (basisElem q)) r ≠ 0) : r.maslov = p.maslov + q.maslov := by
  rw [mulHom_basisElem] at h
  rcases e : PureElement.mul p q with _ | u <;> rw [e] at h
  · exact absurd rfl h
  · have hu : u = r := by_contra fun hne => h (Finsupp.single_eq_of_ne (Ne.symm hne))
    exact hu ▸ PureElement.maslov_mul e

/-- The differential of a differential module is a derivation of the action of the algebra. -/
theorem DifferentialModule.actOn_leibniz {m k : ℕ} {S : Finset ℕ} (T : DifferentialModule m k S)
    (x : T.Gen) (u : SliceAlgebra m k S) :
    ((T.diff x).sum fun y r => r • T.actOn y u) + T.actOn x (differential u) =
      (T.actOn x u).sum fun y r => r • T.diff y := by
  induction u using induction_linear with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, smul_add, Finsupp.sum_add]
    rw [Finsupp.sum_add_index' (h := fun y r => r • T.diff y) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _), ← hu, ← hv]
    abel
  | single p r =>
    rcases (by decide +revert : r = 0 ∨ r = 1) with rfl | rfl
    · simp
    · have h := T.leibniz x p
      simp only [← actOn_basisElem] at h
      rwa [one_smul]

/-- The Kauffman-state complex assembled from local bimodules.

Route: the degrees of the differential and of the product of the algebras are read off pure
elements (`BorderedKnot.maslov_differential`, `maslov_product`).  For Proposition
prop:CrossingGeneral the bimodule of a crossing satisfies its structure equation by a check on the
windows at the crossing (`positiveCrossing_structure_eq`), and the negative one is turned round
(`negativeCrossing_isDABimodule`); Theorem thm:MaxDA is checked directly (`maximum_isDABimodule`).
Departures: for Proposition prop:ConstructMinimum the leftmost minimum is transferred from the
quotient module by homological perturbation (`minimum_one_isDABimodule`) and the others follow by
cancelling pairs in the product with two crossings (`minimum_isDABimodule`), both in place of
computing the printed graphs; the laws of the iterated product follow by boxing with the crossings
one step at a time (`minimum_laws_of_product`).  Proposition prop:AdaptedTensorProducts, that
products of adapted bimodules are defined and adapted, is shown for a row below a type D structure
(`positiveCrossing_box`, `maximum_box`, `minimum_box` and, for the numbers of occupied intervals,
`IsGradedBy.isAdapted_pairs`), so the products need no associativity.  The laws of the
terminal module are checked on pure elements and extended linearly
(`DifferentialModule.actOn_leibniz`), and it is adapted because its generators have degree zero and
an element acts by the power of `v` of its weight at the downward end (`terminalModule_isAdapted`).
The product with it is a complex (`vComplex_isComplex_and_expand`), whose basis is read off the
generators (`bijOn_stateOfGen`). -/
theorem kauffmanStateComplex_assembled_proved :
    (∀ (m k : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 m →
      let d : SliceAlgebra m k S →ₗ[ZMod 2] SliceAlgebra m k S := differential
      let pure : PureElement m k S → SliceAlgebra m k S :=
        fun p => (Finsupp.single p 1 : PureElement m k S →₀ ZMod 2)
      ((∀ a, d (d a) = 0) ∧
        ∀ p q, (show PureElement m k S →₀ ZMod 2 from d (pure p)) q ≠ 0 →
          q.maslov = p.maslov - 1) ∧
      ((∀ a b, d (a * b) = d a * b + a * d b) ∧
        ∀ p q r, (show PureElement m k S →₀ ZMod 2 from pure p * pure q) r ≠ 0 →
          r.maslov = p.maslov + q.maslov) ∧
      (∀ j ∈ S, (genC j : SliceAlgebra m k S) * genC j = 0 ∧ d (genC j) = varU j) ∧
      (∀ i ∈ Finset.Icc 1 m, ∀ a : SliceAlgebra m k S, varU i * a = a * varU i) ∧
      Subring.closure
        (Set.range (fun x : IdemState m k => (idempotent x : SliceAlgebra m k S))
          ∪ varU '' (Finset.Icc 1 m : Set ℕ) ∪ rightShift '' (Finset.Icc 1 m : Set ℕ)
          ∪ leftShift '' (Finset.Icc 1 m : Set ℕ) ∪ genC '' (S : Set ℕ)) = ⊤) ∧
    (∀ (m k : ℕ) (S : Finset ℕ) (i : ℕ), S ⊆ Finset.Icc 1 m → 1 ≤ i → i + 1 ≤ m →
      ((positiveCrossing m k S i).IsDABimodule ∧
        (positiveCrossing m k S i).IsAdapted (crossingArcs i)) ∧
      ((negativeCrossing m k S i).IsDABimodule ∧
        (negativeCrossing m k S i).IsAdapted (crossingArcs i))) ∧
    (∀ (m k : ℕ) (S : Finset ℕ) (c : ℕ) (leftUp : Bool),
      S ⊆ Finset.Icc 1 m → 1 ≤ c → c ≤ m + 1 →
      (maximum m k S c leftUp).IsDABimodule ∧
        (maximum m k S c leftUp).IsAdapted (maximumArcs c)) ∧
    Nat.card (PureElement 0 0 ∅) = 1 ∧
    (∀ (m k : ℕ) (S : Finset ℕ) (c : ℕ),
      S ⊆ Finset.Icc 1 m → 1 ≤ c → c + 1 ≤ m → (c ∈ S ↔ c + 1 ∉ S) →
      ((minimum m k c S).IsDABimodule ∧ (minimum m k c S).IsAdapted (minimumArcs c)) ∧
      ((reducedMinimum m k c S).IsDABimodule ∧
        (reducedMinimum m k c S).IsAdapted (minimumArcs c))) ∧
    (∀ (S : Finset ℕ) (hS : S = {1} ∨ S = {2}),
      let d : SliceAlgebra 2 1 S →ₗ[ZMod 2] SliceAlgebra 2 1 S := differential
      let T : DifferentialModule 2 1 S := terminalModule S hS
      let act : T.Gen → SliceAlgebra 2 1 S → T.Gen →₀ Polynomial (ZMod 2) := fun x a =>
        Finsupp.linearCombination (ZMod 2) (T.act x) (show PureElement 2 1 S →₀ ZMod 2 from a)
      ((∀ x, ((T.diff x).sum fun y r => r • T.diff y) = 0) ∧
        (∀ x a, ((T.diff x).sum fun y r => r • act y a) + act x (d a) =
          (act x a).sum fun y r => r • T.diff y) ∧
        ∀ x a b, ((act x a).sum fun y r => r • act y b) = act x (a * b)) ∧
      T.IsAdapted) ∧
    ∀ D : MarkedSlicedDiagram,
      D.partialProduct.defined ∧
      (D.partialProduct.points = 2 ∧ D.partialProduct.occupied = 1 ∧
        (D.partialProduct.upward = {1} ∨ D.partialProduct.upward = {2})) ∧
      D.vComplex.IsComplex ∧
      Nat.card D.Region = D.numCrossings + 2 ∧ D.markedRegions.ncard = 2 ∧
      Set.BijOn D.stateOfGen Set.univ {q | D.IsKauffmanState q} ∧
      ∀ g, D.vComplex.maslov g = D.stateMaslov (D.stateOfGen g) ∧
        D.vComplex.alexander g = D.stateAlexander (D.stateOfGen g) := by
  have hcross : ∀ (m k : ℕ) (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule := fun _ _ _ _ _ _ =>
    positiveCrossing_isDABimodule
  refine ⟨fun m k S hS => ⟨⟨differential_differential, fun p q h => maslov_differential h⟩,
      ⟨differential_mul, fun p q r h => maslov_product h⟩, fun j hj =>
      ⟨genC_mul_self j, differential_genC j hj (hS hj)⟩, fun i hi a => varU_mul_comm i hi a,
      closure_generators_eq_top⟩,
    fun m k S i _ hi him => ⟨⟨positiveCrossing_isDABimodule, positiveCrossing_isAdapted hi him⟩,
      negativeCrossing_isDABimodule,
      negativeCrossing_isAdapted hi him⟩,
    fun m k S c up hS hc hcm => ⟨maximum_isDABimodule hS hc hcm, maximum_isAdapted hS hc hcm⟩,
    natCard_pureElement_zero,
    fun m k S c hS hc hcm hone => ⟨⟨(minimum_laws_of_product hc hcm hS hone).1,
        (minimum_laws_of_product hc hcm hS hone).2.1⟩,
      minimum_isDABimodule (hcross m k) hc hcm hS hone,
      minimum_isAdapted (hcross m k) hc hcm hS hone⟩,
    fun S hS => ⟨⟨(terminalModule S hS).diff_sq, (terminalModule S hS).actOn_leibniz,
      (terminalModule S hS).actOn_mul⟩, terminalModule_isAdapted hS⟩,
    fun D => ⟨D.defined_partialProduct hcross, D.partialProduct_eq_productUpTo ▸
        ⟨D.productUpTo_last.1, D.productUpTo_last.2, D.upward_productUpTo_last⟩,
      (D.vComplex_isComplex_and_expand hcross).1, D.nat_card_region, D.ncard_markedRegions,
      D.bijOn_stateOfGen, D.maslov_alexander_stateOfGen⟩⟩

/-- The Euler characteristic of the Kauffman-state homology is the normalised Alexander
polynomial.

Route: the graded Euler characteristic of the homology of the hat complex is the signed count of its
generators (`BigradedUVComplex.IsComplex.gradedEulerChar_hatHomology`).  Departure: the published
proof reads this count as a sum over Kauffman states, by the correspondence of the generators with
them and the local gradings, and cites from Kauffman that the sum is the Alexander polynomial.  None
of this is used: the count is made row by row (`MarkedSlicedDiagram.sum_signedMonomial_eq_value`),
and that it is the Alexander polynomial is proved by the skein relation (`StateSum.value_skein`,
`StateSum.IsRowDiagram.value_eq_symmetrizedAlexander`) and a comparison with the complement
(`MarkedSlicedDiagram.sum_signedMonomial_eq_alexander`), whose normalised polynomial exists by
`Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement`. -/
theorem gradedEulerChar_hatHomology_eq_alexander_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : MarkedSlicedDiagram) (hD : D.IsDiagramOf K) :
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
      ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
        Module.gradedEulerChar (ZMod 2)
            (fun (d : ℤ) (s : ℚ) => D.complex.extendScalars.hatHomology d s) =
          AddMonoidAlgebra.mapDomain (fun z : ℤ => (z : ℚ)) Δ :=
  D.gradedEulerChar_hatHomology_of_isComplex K hD
    (BigradedVComplex.extendScalars_isComplex
      (D.isComplex_complex_of_crossing fun _ _ _ _ _ _ => positiveCrossing_isDABimodule))

end BorderedKnot
