/-
The boundary face of a glued graph as an integrand of outer graphs.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.Vanishing

/-!
# The face as an integrand of outer graphs

At every point of collapse the face of a glued graph is, for each part of the boundary, the sign
of the term of the boundary operator times the signed product of the outer factors and the form
of the face at one new boundary vertex.

## Main definitions

* `BVBFV.outerFaceIntegrand`: outer factors and a form at the first boundary point, signed.
* `BVBFV.ListSplit.collapseSign`: the sign of a term of the boundary operator.

## Main results

* `BVBFV.internalParity_eq_dataSign`, `BVBFV.degreeSum_collapsedProduct`
* `BVBFV.ListSplit.graphSign_mul_boundaryClusterFace_glue`: **the signed face.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Integrand

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

/-- The signed product of the factors of an outer graph and a form at the first boundary point,
where the numbered insertions are. -/
def outerFaceIntegrand {o r : ℕ} {τ' : Fin o → V.Monomial} {R : List (G.variables ι).Point}
    (w : Fin r → ι ⊕ ι)
    (P : Fin r ⊕ HalfEdge V G τ' R → (Fin r ⊕ HalfEdge V G τ' R) ⊕ Fin R.length) {q : ℕ}
    (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) (x : Fin o → M)
    (y : Fin (boundaryCount G R + 1) → N)
    (v : Fin (o * (n + 1) + (boundaryCount G R + 1) * n) →
      ConfigurationVector n o (boundaryCount G R + 1)) : ℝ :=
  signValue (outerProductSign w P q) *
    wedgeValue ((outerFactorSlots w P).map (collapsedForm P x y) ++
      [⟨q, (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from σ (y 0)).compContinuousLinearMap
        (boundaryProjection n 0)⟩]) v

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degree of the factor of an outer slot. -/
theorem fst_collapsedForm {o r : ℕ} {τ' : Fin o → V.Monomial} {R : List (G.variables ι).Point}
    (P : Fin r ⊕ HalfEdge V G τ' R → (Fin r ⊕ HalfEdge V G τ' R) ⊕ Fin R.length)
    (x : Fin o → M) (y : Fin (boundaryCount G R + 1) → N) (z : OuterSlot V G r τ' R) :
    (collapsedForm P x y z).1 = outerDegree P z := by
  rcases z with (i | b) | c
  · rfl
  · rfl
  · show (collapsedJoinForm x y c (P c)).1 = (P c).elim (fun _ => n)
      fun d => variableFormDegree G (R.get d).1
    cases P c <;> rfl

/-- The degree of a product is the sum of the degrees. -/
theorem natCast_degreeSum {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (l : List (HomForm W)) : ((degreeSum l : ℕ) : ℤ) = (l.map fun f => (f.1 : ℤ)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [degreeSum, ih]

variable {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial} {S : List (G.variables ι).Point}
  {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The data of a factor of a collapsing subgraph. -/
theorem factorData_subgraphFactor {x : Fin (k' + 1) → M} {y : Fin (boundaryCount G S) → N}
    (z : GraphSlot V G τ S) :
    factorData (subgraphFactor Q x y z) = subgraphData z := by
  rcases z with (v | b) | g
  · rfl
  · show (((boundaryForm ((boundaryPositions G S).get b) (y b)).1 : ℤ),
      (some ((boundaryPositions G S).get b)).map fun a => (parameterDegree S (some a), a.1)) = _
    rw [boundaryForm_degree (isSome_block_boundaryPositions b)]
    rfl
  · rfl

/-- The sign of the internal parameters by their data. -/
theorem internalParity_eq_dataSign (y : N) :
    internalParity V G S τ Q y = dataSign 0 ((subgraphFactorSlots Q).map subgraphData) := by
  rw [internalParity, parameterSign_eq_dataSign, internalFactors_eq_map, List.map_map]
  simp only [Nat.cast_zero]
  exact congrArg (dataSign 0) (List.map_congr_left fun z _ => factorData_subgraphFactor z)

end Integrand

namespace ListSplit

variable {n : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι} {S R l : List (G.variables ι).Point}
  (L : ListSplit S R l) {k' o K : ℕ} (e : Fin (k' + 1) ⊕ Fin o ≃ Fin K)
  {τ : Fin K → V.Monomial} {Q : L.InnerEdge e τ → Option (L.InnerEdge e τ)}
  (P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
    (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length)

/-- The sign of the term of the boundary operator at a collapsing subgraph. -/
def collapseSign {τi : Fin (k' + 1) → V.Monomial}
    (Q : HalfEdge V G τi S → Option (HalfEdge V G τi S)) : ℤˣ :=
  (((k' : ℤ) + 1) * ((n : ℤ) + 1) + (boundaryCount G S : ℤ) * n +
      ((k' : ℤ) * ((n : ℤ) + 1) + (boundaryCount G S : ℤ) * n) *
        (externalTotal Q + 1)).negOnePow * L.orderSign

/-- The degree of the outer factors. -/
theorem degreeSum_collapsedProduct (x' : Fin o → P.M) (y' : Fin (boundaryCount G R + 1) → P.N) :
    ((degreeSum (L.collapsedProduct e P' x' y') : ℕ) : ℤ) = L.outerTotal e P' := by
  simp only [collapsedProduct, outerTotal, natCast_degreeSum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun z _ =>
    congrArg Nat.cast (fst_collapsedForm P' x' y' z))

variable (Q) in
/-- The degree of the internal factors. -/
theorem internalDegree_eq_innerTotal (hQ : IsJoining V G _ S Q) (x : P.M) (y : P.N) :
    ((internalDegree V G (fun i => τ ((e ∘ Sum.inl) i)) S Q : ℕ) : ℤ) = L.innerTotal e Q := by
  rw [← degreeSum_internalFactors hQ (fun _ => x) fun _ => y]
  simp only [innerTotal, internalFactors_eq_map, natCast_degreeSum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun z _ =>
    congrArg Prod.fst (factorData_subgraphFactor (Q := Q) (x := fun _ => x) (y := fun _ => y) z))

open Classical in
/-- **The signed face of a glued graph** as integrands of outer graphs. -/
theorem graphSign_mul_boundaryClusterFace_glue (hG : IsStokesGaugeData P G)
    (hB : IsBoundaryAdapted P G) (oN : Manifold.Orientation (𝓡 n) P.N)
    (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome) (hQ : IsJoining V G _ S Q)
    (hP' : IsOuterGraph (externalFields Q) P') (x' : Fin o → P.M)
    (y' : Fin (boundaryCount G R + 1) → P.N)
    (hinj : Injective (configurationPoint G.incl x' y'))
    (w : Fin (o * (n + 1) + (boundaryCount G R + 1) * n) →
      ConfigurationVector n o (boundaryCount G R + 1)) :
    signValue (graphSign (L.glue e Q P')) * boundaryClusterFace G e L.vertexEquiv oN
        (fun x y => (graphFactors V G τ l (L.glue e Q P') x y).map Prod.fst) x' y' w =
      signValue (((configurationDimension n K (boundaryCount G l) : ℤ) + n + 1).negOnePow *
          L.collapseSign Q) *
        ∑ inA : Bool,
          if (∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)) ∧
              IsCollapsedGraph V G _ S inA Q then
            outerFaceIntegrand (externalFields Q) P'
              (boundaryFaceForm V G S (fun i => τ ((e ∘ Sum.inl) i)) Q oN inA) x' y' w
          else 0 := by
  rw [L.boundaryClusterFace_glue_eq_sum e P' hG hB oN hS hQ hP' x' y' hinj w, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun inA _ => ?_
  split_ifs with hc
  swap
  · simp
  set τi : Fin (k' + 1) → V.Monomial := fun i => τ ((e ∘ Sum.inl) i)
  set q := boundaryFaceDegree V G S τi Q with hq
  set σ := boundaryFaceForm V G S τi Q oN inA
  set B := L.collapsedProduct e P' x' y'
  set f := k' * (n + 1) + boundaryCount G S * n
  show signValue _ * wedgeValue (B ++ _) w =
    signValue _ * (signValue (outerProductSign (externalFields Q) P' q) * wedgeValue (B ++ _) w)
  by_cases hdg : f ≤ internalDegree V G τi S Q ∧
      degreeSum B + q = o * (n + 1) + (boundaryCount G R + 1) * n
  · obtain ⟨hle, hd⟩ := hdg
    have hin : L.innerTotal e Q =
        q + ((k' : ℤ) * ((n : ℤ) + 1) + (boundaryCount G S : ℤ) * n) := by
      rw [← L.internalDegree_eq_innerTotal e Q hQ (G.incl (y' 0)) (y' 0)]
      have h : q + f = internalDegree V G τi S Q := by
        rw [hq, boundaryFaceDegree]; exact Nat.sub_add_cancel hle
      exact_mod_cast h.symm
    have hout : L.outerTotal e P' + q =
        (o : ℤ) * ((n : ℤ) + 1) + ((boundaryCount G R : ℤ) + 1) * n := by
      rw [← L.degreeSum_collapsedProduct e P' x' y']
      exact_mod_cast hd
    have key := L.glueSign_mul_clusterOrder e P' hS hQ hP' hG.deg_le
      (fun _ => G.incl (y' 0)) (fun _ => y' 0) hin hout
    rw [← internalParity_eq_dataSign (Q := Q) (y' 0)] at key
    simp only [signValue_mul, ← mul_assoc]
    simp only [← signValue_mul]
    congr 2
    show L.glueSign e P' * _ * _ * _ = _
    rw [glueSign, key, collapseSign]
    exact (by
      intro a c b d u
      rcases Int.units_eq_one_or b with rfl | rfl <;> rcases Int.units_eq_one_or d with rfl | rfl <;>
        simp : ∀ a c b d u : ℤˣ, a * c * (b * d) * u * b * d = a * c * u) _ _ _ _ _
  · have h0 : wedgeValue (B ++
        [(⟨q, (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from σ (y' 0)).compContinuousLinearMap
          (boundaryProjection n 0)⟩ :
            HomForm (ConfigurationVector n o (boundaryCount G R + 1)))]) w = 0 := by
      by_cases hle : f ≤ internalDegree V G τi S Q
      · refine wedgeValue_of_degreeSum_ne ?_ _
        rw [degreeSum_append]
        simpa [degreeSum] using fun h => hdg ⟨hle, h⟩
      · refine wedgeValue_eq_zero_of_mem (q := q) ?_ _
        rw [show σ (y' 0) = 0 from if_neg fun h => hle h.2]
        exact List.mem_append_right _ (List.mem_singleton.2 (congrArg (Sigma.mk q)
          (ContinuousAlternatingMap.ext fun v => rfl)))
    rw [h0, mul_zero, mul_zero, mul_zero]

end ListSplit

end BVBFV
