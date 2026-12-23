/-
The complex of a drawn diagram as a formal tensor product of the complexes of its crossings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CancellationDiagram
import Canon.LinkPoly.FoamEvaluation.Homology
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Diagrams with several crossings

The formal complex of a crossing is free on the resolutions of the crossing, and its differential
sends a resolution to the one of the next degree.  The tensor product of these complexes over all
crossings, in their order, has the choices of resolutions of the diagram as a basis.  The complex of
the diagram is made from it by taking the state space of the web of a choice in place of the basis
vector, and the map of the elementary foam between two webs in place of a unit of the matrix.

## Main definitions

* `Checks.TensorComplex.crossingMap`: the differential of the formal complex of a crossing.
* `Checks.TensorComplex.tensorMap`: the differential of the tensor product.
* `Checks.TensorComplex.foamPart`: the map of the elementary foam between two resolutions.

## Main results

* `Checks.TensorComplex.stateDegree_eq_sum`: the degree of a choice is that of the tensor product.
* `Checks.TensorComplex.complex_d_apply`: the differential of the complex of a diagram.
-/

open GlFoam Module TensorProduct

namespace Checks.TensorComplex

set_option maxSynthPendingDepth 3

variable (D : DrawnDiagram)

/-- The resolutions of a crossing. -/
abbrev Choice (c : Fin D.numCrossings) : Type := Fin (min (D.leftColour c) (D.rightColour c) + 1)

variable {D}

/-- The homological degree of a resolution of a crossing: for colour one it is `0` for the smoothing
and, for the web with a thick edge, `-1` at a positive and `1` at a negative crossing. -/
noncomputable def choiceDegree {c : Fin D.numCrossings} (j : Choice D c) : ℤ :=
  -(D.crossingSign c * (j : ℕ))

/-- The degree of a choice of resolutions is the sum of the degrees at the crossings. -/
theorem stateDegree_eq_sum (r : D.State) : D.stateDegree r = ∑ c, choiceDegree (r c) := by
  simp [DrawnDiagram.stateDegree, choiceDegree]

/-- One choice is a step after another if the degree at one crossing grows by one and the others
stay. -/
theorem isStepAt_iff {c : Fin D.numCrossings} {r r' : D.State} :
    D.IsStepAt c r r' ↔
      (∀ d, d ≠ c → r' d = r d) ∧ choiceDegree (r' c) = choiceDegree (r c) + 1 := by
  refine and_congr_right fun _ => ?_
  by_cases h : D.IsPositive c <;> simp only [h, choiceDegree, DrawnDiagram.crossingSign, if_true,
    if_false] <;> omega

variable (D) in
/-- The differential of the formal complex of a crossing: it sends a resolution to the one of the
next degree. -/
noncomputable def crossingMap (c : Fin D.numCrossings) : (Choice D c → ℤ) →ₗ[ℤ] Choice D c → ℤ :=
  Matrix.toLin' (.of fun j' j => if choiceDegree j' = choiceDegree j + 1 then 1 else 0)

variable (D) in
/-- The sign of the parity of the degree on the formal complex of a crossing. -/
noncomputable def paritySign (c : Fin D.numCrossings) : (Choice D c → ℤ) →ₗ[ℤ] Choice D c → ℤ :=
  Matrix.toLin' (.diagonal fun j => ((choiceDegree j).negOnePow : ℤˣ))

variable (D) in
/-- The differential of the tensor product of the complexes of the crossings: the sum over the
crossings of the differential there, with the signs of the degrees at the crossings before. -/
noncomputable def tensorMap : (⨂[ℤ] c, (Choice D c → ℤ)) →ₗ[ℤ] ⨂[ℤ] c, (Choice D c → ℤ) :=
  ∑ c, PiTensorProduct.map fun d =>
    if d < c then paritySign D d else if d = c then crossingMap D d else LinearMap.id

variable (D) in
/-- The basis of the tensor product by the choices of resolutions. -/
noncomputable def stateBasis : Basis D.State ℤ (⨂[ℤ] c, (Choice D c → ℤ)) :=
  Basis.piTensorProduct fun c => Pi.basisFun ℤ (Choice D c)

/-- The sign of a step is the parity of the degrees at the crossings before. -/
theorem stepSign_eq_prod (c : Fin D.numCrossings) (r : D.State) :
    D.stepSign c r = ∏ d, if d < c then (((choiceDegree (r d)).negOnePow : ℤˣ) : ℤ) else 1 := by
  have h : ∀ s : Finset (Fin D.numCrossings), (((∑ d ∈ s, ((r d : ℕ) : ℤ)).negOnePow : ℤˣ) : ℤ) =
      ∏ d ∈ s, (((choiceDegree (r d)).negOnePow : ℤˣ) : ℤ) := fun s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.prod_cons, Int.negOnePow_add, Units.val_mul, ih]
      congr 2
      by_cases hp : D.IsPositive a <;>
        simp [choiceDegree, DrawnDiagram.crossingSign, hp, Int.negOnePow_neg]
  rw [DrawnDiagram.stepSign, h, Finset.prod_filter]

open Classical in
/-- **The matrix of the differential of the tensor product** in the basis of choices: the signs of
the steps. -/
theorem repr_tensorMap (r r' : D.State) :
    (stateBasis D).repr (tensorMap D (stateBasis D r)) r' =
      ∑ c, if D.IsStepAt c r r' then D.stepSign c r else 0 := by
  rw [tensorMap, LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [stateBasis, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply, stepSign_eq_prod]
  have key : ∀ d, (Pi.basisFun ℤ (Choice D d)).repr ((if d < c then paritySign D d
      else if d = c then crossingMap D d else LinearMap.id) (Pi.basisFun ℤ (Choice D d) (r d)))
        (r' d) = if (d = c ∧ choiceDegree (r' d) = choiceDegree (r d) + 1) ∨ (d ≠ c ∧ r' d = r d)
      then (if d < c then (((choiceDegree (r d)).negOnePow : ℤˣ) : ℤ) else 1) else 0 := fun d => by
    rw [Pi.basisFun_repr, Pi.basisFun_apply]
    rcases lt_trichotomy d c with h | rfl | h
    · simp only [h, h.ne, paritySign, if_true, false_and, false_or, ne_eq, not_false_eq_true,
        true_and, Matrix.toLin'_apply]
      rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.diagonal_apply]
      split_ifs with e
      exacts [by rw [e], rfl]
    · simp [crossingMap]
    · simp [h.ne', h.not_gt, Pi.single_apply]
  simp only [key]
  by_cases h : D.IsStepAt c r r'
  · obtain ⟨h1, h2⟩ := isStepAt_iff.1 h
    rw [if_pos h]
    exact Finset.prod_congr rfl fun d _ => if_pos (by grind)
  · rw [if_neg h]
    obtain ⟨d, hd⟩ : ∃ d, ¬((d = c ∧ choiceDegree (r' d) = choiceDegree (r d) + 1) ∨
        (d ≠ c ∧ r' d = r d)) := by
      by_contra hall
      push Not at hall
      exact h (isStepAt_iff.2 ⟨fun d hd => by grind, by grind⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ d) (if_neg hd)

variable (N : ℕ) (k : Type) [CommRing k]

open Classical in
/-- The map of the elementary foam between the webs of two choices that differ by a step, and zero
for other choices. -/
noncomputable def foamPart (r r' : D.State) :
    StateSpace N k (D.resolution r) →ₗ[SymPoly N k] StateSpace N k (D.resolution r') :=
  if h : ∃ c, D.IsStepAt c r r' then StateSpace.foamMap N k (D.stepFoam h.choose_spec) else 0

/-- A step changes the choice at one crossing only. -/
theorem eq_of_isStepAt {c d : Fin D.numCrossings} {r r' : D.State} (h : D.IsStepAt c r r')
    (h' : D.IsStepAt d r r') : c = d := by
  by_contra hcd
  have h1 := (isStepAt_iff.1 h).2
  rw [(isStepAt_iff.1 h').1 c hcd] at h1
  omega

/-- The part of the differential between two resolutions is the entry of the matrix of the tensor
product with the map of the elementary foam in place of the unit. -/
theorem transition_eq (r r' : D.State) :
    D.transition N k r r' =
      (stateBasis D).repr (tensorMap D (stateBasis D r)) r' • foamPart N k r r' := by
  classical
  rw [repr_tensorMap]
  by_cases h : ∃ c, D.IsStepAt c r r'
  · have hs := h.choose_spec
    rw [foamPart, dif_pos h, DrawnDiagram.transition_of_step N k hs,
      Finset.sum_eq_single h.choose (fun d _ hd => if_neg fun h' => hd (eq_of_isStepAt h' hs))
        (fun hc => absurd (Finset.mem_univ _) hc), if_pos hs]
  · rw [DrawnDiagram.transition_eq_zero N k (not_exists.1 h), foamPart, dif_neg h, smul_zero]

variable {N k}

/-- The differential has the matrix of the tensor product, each entry standing for that multiple of
the map of the elementary foam. -/
theorem differential_apply (i i' : ℤ) (x : D.Chain N k i)
    (r' : {r : D.State // D.stateDegree r = i'}) :
    D.differential N k i i' x r' = ∑ r : {r : D.State // D.stateDegree r = i},
      (stateBasis D).repr (tensorMap D (stateBasis D r.1)) r'.1 • foamPart N k r.1 r'.1 (x r) := by
  simp only [DrawnDiagram.differential, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, transition_eq, LinearMap.smul_apply]

/-- **The complex of a diagram is the formal tensor product of the complexes of its crossings**,
with the resolutions glued into the diagram: a choice of resolutions stands for the state space of
its web, and an entry of the matrix for that multiple of the map of the elementary foam. -/
theorem complex_d_apply (i : ℤ) (x : D.Chain N k i)
    (r' : {r : D.State // D.stateDegree r = i + 1}) :
    ((D.complex N k).1.d i (i + 1)).hom x r' = ∑ r : {r : D.State // D.stateDegree r = i},
      (stateBasis D).repr (tensorMap D (stateBasis D r.1)) r'.1 • foamPart N k r.1 r'.1 (x r) := by
  have h : ((D.complex N k).1.d i (i + 1)).hom = D.differential N k i (i + 1) := by
    simp [DrawnDiagram.complex]
    rfl
  exact (congrFun (LinearMap.congr_fun h x) r').trans (differential_apply i (i + 1) x r')

end Checks.TensorComplex
