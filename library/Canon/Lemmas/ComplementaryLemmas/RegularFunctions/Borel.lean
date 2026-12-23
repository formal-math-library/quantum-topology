import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.GeneralLinear
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Subgroup
import Canon.NumberTheory.Automorphic.FunctionField.GLn
import Mathlib.LinearAlgebra.Trace

/-!
# The Lie algebra of the upper triangular matrices

The Lie algebra of the group of invertible upper triangular matrices consists of the upper
triangular matrices. The trace of the adjoint action of such a matrix is the sum of the positive
roots.

## Main results

All names are in `ComplementaryLemmas.RegularFunctions`.

* `borelLieEquiv`: the Lie algebra.
* `trace_ad_borel`: the trace of the adjoint action.
-/

noncomputable section

open HopfAlgebra Matrix Matrix.GeneralLinearGroup

namespace ComplementaryLemmas.RegularFunctions

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The differential of a homomorphism to a subgroup has its values in the Lie algebra of the
subgroup. -/
theorem differential_mem_range {k K K' : Type*} [Field k] [Group K] [Group K']
    {S : RegularFunctions k K} {S' : RegularFunctions k K'} (φ : K →* K')
    (hφ : ∀ f ∈ S'.toSubalgebra, (fun x ↦ f (φ x)) ∈ S.toSubalgebra) {H : Subgroup K'}
    (h : ∀ x, φ x ∈ H) (ξ : PointDerivation k S.Ring) :
    differential φ hφ ξ ∈ (subgroupDifferential S' H).range :=
  mem_range_subgroupDifferential.2 fun f hf ↦ by
    have h0 : comap φ hφ f = 0 := Ring.ext fun x ↦ by
      rw [eval_comap, map_zero]
      exact hf _ (h x)
    rw [toForm_differential, h0, map_zero]

variable {k n : Type*} [Field k] [Infinite k] [Fintype n] [LinearOrder n]

variable (k n) in
/-- The matrix of an element of the Lie algebra of the group of upper triangular matrices. -/
def borelMatrix : PointDerivation k ((generalLinear k n).restrict (borel n k)).Ring →ₗ⁅k⁆
    Matrix n n k :=
  (generalLinearLieEquiv k n).toLieHom.comp (subgroupDifferential (generalLinear k n) (borel n k))

theorem borelMatrix_injective : Function.Injective (borelMatrix k n) :=
  (generalLinearLieEquiv k n).injective.comp (subgroupDifferential_injective _ _)

/-- The Lie algebra of the group of upper triangular matrices consists of upper triangular
matrices. -/
theorem borelMatrix_apply_eq_zero
    (η : PointDerivation k ((generalLinear k n).restrict (borel n k)).Ring) {i j : n} (h : j < i) :
    borelMatrix k n η i j = 0 :=
  mem_range_subgroupDifferential.1 ⟨η, rfl⟩ (generalLinearEntries k n i j) fun _ hx ↦ hx h

theorem exists_borelMatrix_eq_single {i j : n} (h : i ≤ j) :
    ∃ η, borelMatrix k n η = single i j 1 := by
  have h0 (i' j' : n) (hij : j' < i') : (1 : Matrix n n k) i' j' = 0 := one_apply_ne hij.ne'
  have h1 (i' j' : n) (hij : j' < i') : single i j (1 : k) i' j' = 0 :=
    single_apply_of_ne _ _ _ _ _ fun h' ↦ (h.trans_lt (h'.2 ▸ hij)).ne h'.1
  obtain rfl | hij := eq_or_ne i j
  · obtain ⟨η, hη⟩ := differential_mem_range (diagonalHom i) (diagonalHom_mem i) (H := borel n k)
      (fun u i' j' hij ↦ by
        rw [diagonalHom_apply, h0 i' j' hij, h1 i' j' hij, mul_zero, add_zero])
      ((unitsLieEquiv k).symm 1)
    exact ⟨η, (congrArg (generalLinearLieEquiv k n) hη).trans (matrixDifferential_diagonalHom i)⟩
  · obtain ⟨η, hη⟩ := differential_mem_range (transvectionHom hij) (transvectionHom_mem hij)
      (H := borel n k) (fun t i' j' hij' ↦ by
        rw [transvectionHom_apply, h0 i' j' hij', h1 i' j' hij', mul_zero, add_zero])
      ((additiveLieEquiv k).symm 1)
    exact ⟨η, (congrArg (generalLinearLieEquiv k n) hη).trans
      (matrixDifferential_transvectionHom hij)⟩

variable (k n) in
/-- The coordinates of the Lie algebra of the group of upper triangular matrices: the entries on and
above the diagonal. -/
def borelEquivFun : PointDerivation k ((generalLinear k n).restrict (borel n k)).Ring ≃ₗ[k]
    ({p : n × n // p.1 ≤ p.2} → k) :=
  .ofBijective
    { toFun η p := borelMatrix k n η p.1.1 p.1.2
      map_add' η η' := by
        ext p
        rw [map_add]
        rfl
      map_smul' c η := by
        ext p
        rw [map_smul]
        rfl }
    ⟨fun η η' h ↦ borelMatrix_injective <| Matrix.ext fun i j ↦ by
      obtain hij | hij := le_or_gt i j
      · exact congrFun h ⟨(i, j), hij⟩
      · rw [borelMatrix_apply_eq_zero η hij, borelMatrix_apply_eq_zero η' hij], fun a ↦ by
      choose ξ hξ using fun p : {p : n × n // p.1 ≤ p.2} ↦ exists_borelMatrix_eq_single (k := k) p.2
      refine ⟨∑ p, a p • ξ p, funext fun p ↦ ?_⟩
      change borelMatrix k n (∑ p, a p • ξ p) p.1.1 p.1.2 = a p
      rw [map_sum, Matrix.sum_apply, Finset.sum_eq_single p]
      · rw [map_smul, hξ, Matrix.smul_apply, single_apply_same, smul_eq_mul, mul_one]
      · intro q _ hq
        rw [map_smul, hξ, Matrix.smul_apply, single_apply_of_ne, smul_zero]
        exact fun h ↦ hq (Subtype.ext (Prod.ext h.1 h.2))
      · exact fun h ↦ (h (Finset.mem_univ p)).elim⟩

/-- The trace of the adjoint action of an upper triangular matrix on the upper triangular matrices
is the sum of the positive roots. -/
theorem trace_ad_borel (η : PointDerivation k ((generalLinear k n).restrict (borel n k)).Ring) :
    LinearMap.trace k _ (LieAlgebra.ad k _ η) = ∑ p : n × n with p.1 < p.2,
      (borelMatrix k n η p.1 p.1 - borelMatrix k n η p.2 p.2) := by
  classical
  let b := Module.Basis.ofEquivFun (borelEquivFun k n)
  have hb (p : {p : n × n // p.1 ≤ p.2}) : borelMatrix k n (b p) = single p.1.1 p.1.2 1 := by
    obtain ⟨ξ, hξ⟩ := exists_borelMatrix_eq_single (k := k) p.2
    refine (congrArg _ ((borelEquivFun k n).injective (funext fun q ↦ ?_))).trans hξ
    have h : borelEquivFun k n (b p) q = if p = q then 1 else 0 := b.equivFun_self p q
    have h' : borelEquivFun k n ξ q = single p.1.1 p.1.2 1 q.1.1 q.1.2 :=
      congrFun (congrFun hξ q.1.1) q.1.2
    rw [h, h', single_apply]
    simp only [Subtype.ext_iff, Prod.ext_iff]
  have h (p : {p : n × n // p.1 ≤ p.2}) : LinearMap.toMatrix b b (LieAlgebra.ad k _ η) p p =
      borelMatrix k n η p.1.1 p.1.1 - borelMatrix k n η p.1.2 p.1.2 := by
    rw [LinearMap.toMatrix_apply]
    change borelMatrix k n ⁅η, b p⁆ p.1.1 p.1.2 = _
    rw [LieHom.map_lie, hb, Ring.lie_def, Matrix.sub_apply]
    simp
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  simp only [Matrix.diag_apply, h]
  refine (Finset.sum_subtype (Finset.univ.filter fun p : n × n ↦ p.1 ≤ p.2) (by simp) fun p ↦
    borelMatrix k n η p.1 p.1 - borelMatrix k n η p.2 p.2).symm.trans ?_
  refine (Finset.sum_subset (fun p hp ↦ ?_) fun p hp hp' ↦ ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.le
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp hp'
    rw [le_antisymm hp hp', sub_self]

end ComplementaryLemmas.RegularFunctions
