/-
The derivation and two flow operators on series of observables with compact supports.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Identities

/-!
# Flow operators of kernels of any degree on series

For series of observables with compact supports the derivation of an operator passes the operator
of the linearised flow up to the terms with the derivatives of the interaction and of the kernel,
and two flow operators, of kernels of any degrees, commute up to sign and the brackets with the
right hand sides of the flows of the interaction.

## Main results

* `BVTheory.observableDerivation_flowOperator`: the derivation and a flow operator.
* `BVTheory.flowOperator_flowOperator_comm`: two flow operators.
-/

open scoped Manifold ContDiff
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {U : Set M} {a b g p : ℤ}
  {P K : Kernel E 2} {Q : FieldOp E} {A O : Series E}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The contraction of a finite sum. -/
theorem observableContract_finsetSum {ι : Type*} (P : Kernel E 2) (t : Finset ι) (X : ι → Jet E) :
    observableContract P (∑ x ∈ t, X x) = ∑ x ∈ t, observableContract P (X x) :=
  map_sum (AddMonoidHom.mk' (observableContract P) (observableContract_add P)) X t

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The cross terms of a finite sum in the first factor. -/
theorem observableCross_finsetSum_left {ι : Type*} (P : Kernel E 2) (t : Finset ι) (X : ι → Jet E)
    (Y : Jet E) : observableCross P (∑ x ∈ t, X x) Y = ∑ x ∈ t, observableCross P (X x) Y :=
  map_sum (AddMonoidHom.mk' (fun Z => observableCross P Z Y)
    fun Z Z' => observableCross_add_left P Z Z' Y) X t

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The cross terms with zero in the first factor. -/
theorem observableCross_zero_left (P : Kernel E 2) (Y : Jet E) :
    observableCross P 0 Y = 0 := by
  simpa using observableCross_finsetSum_left P (∅ : Finset ℕ) (fun _ => 0) Y

/-- Cross terms with a factor of degree zero do not see the order of the factors. -/
theorem observableCross_comm_of_zero (hP : IsSmoothKernel P) {X Y : Jet E}
    (hX : IsClassicalObservable U 0 X) (hY : IsClassicalObservable U g Y) :
    observableCross P X Y = observableCross P Y X := by
  rw [observableCross_comm hP hY hX, mul_zero, zpow_zero, one_smul]

/-- The cross terms with a factor of degree zero are additive in the other. -/
theorem observableCross_finsetSum_right (hP : IsSmoothKernel P) {ι : Type*} {t : Finset ι}
    {X : Jet E} {Y : ι → Jet E} (hX : IsClassicalObservable U 0 X)
    (hY : ∀ x ∈ t, IsClassicalObservable U g (Y x)) :
    observableCross P X (∑ x ∈ t, Y x) = ∑ x ∈ t, observableCross P X (Y x) := by
  rw [observableCross_comm_of_zero hP hX (isClassicalObservable_of_coeff fun k => by
      rw [Finset.sum_apply]
      exact Submodule.sum_mem _ fun x hx => (hY x hx).coeff k),
    observableCross_finsetSum_left]
  exact Finset.sum_congr rfl fun x hx => (observableCross_comm_of_zero hP hX (hY x hx)).symm

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- A contracted shift in the first factor of cross terms. -/
theorem sum_observableCross_shiftSeq_left (P : Kernel E 2) (f : Jet E → Jet E)
    (A O : Series E) (i : ℕ) :
    ∑ q ∈ antidiagonal i, observableCross P (shiftSeq f A q.1) (O q.2) =
      shiftSeq id (fun j => ∑ q ∈ antidiagonal j, observableCross P (f (A q.1)) (O q.2)) i := by
  rcases i with _ | j
  · simp [shiftSeq, observableCross_zero_left]
  · rw [Finset.Nat.sum_antidiagonal_succ]
    simp [shiftSeq, observableCross_zero_left]

/-- A contracted shift in the second factor of cross terms. -/
theorem sum_observableCross_shiftSeq_right (hP : IsSmoothKernel P) (f : Jet E → Jet E)
    (hA : ∀ j, IsClassicalObservable U 0 (A j)) (O : Series E) (i : ℕ) :
    ∑ q ∈ antidiagonal i, observableCross P (A q.1) (shiftSeq f O q.2) =
      shiftSeq id (fun j => ∑ q ∈ antidiagonal j, observableCross P (A q.1) (f (O q.2))) i := by
  have h0 : ∀ j, observableCross P (A j) 0 = 0 := fun j => by
    simpa using observableCross_finsetSum_right (g := 0) (ι := ℕ) (t := ∅) (Y := fun _ => 0) hP
      (hA j) (fun _ h => absurd h (Finset.notMem_empty _))
  rcases i with _ | j
  · simp [shiftSeq, h0]
  · rw [Finset.Nat.sum_antidiagonal_succ']
    simp [shiftSeq, h0]

/-- The members of the linearised flow are observables. -/
theorem isClassicalObservable_flowOperator (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ b → K x α = 0) (hA : ∀ j, IsClassicalObservable U 0 (A j))
    (hO : ∀ j, IsClassicalObservable U p (O j)) (i : ℕ) :
    IsClassicalObservable U (p + b) (flowOperator K A O i) :=
  isClassicalObservable_of_coeff fun m => by
    rw [flowOperator_eq_jets]
    refine Submodule.add_mem _ ?_ ?_
    · rcases i with _ | j
      · exact Submodule.zero_mem _
      · exact ((hO j).observableContract hK hKe).coeff m
    · rw [Finset.sum_apply]
      exact Submodule.sum_mem _ fun q _ => by
        simpa using (((hA q.1).observableCross_self hK hKe (hO q.2)).coeff m)

/-- **The derivation passes the operator of the linearised flow** up to the bracket with the
derivative of the interaction and the operator of the derivative of the kernel. -/
theorem observableDerivation_flowOperator (hQ : IsFieldOperator 1 Q) (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ b → K x α = 0) (hA : ∀ j, IsClassicalObservable U 0 (A j))
    (hO : ∀ j, IsClassicalObservable U p (O j)) (i : ℕ) :
    observableDerivation Q (flowOperator K A O i) =
      flowOperator K A (fun j => observableDerivation Q (O j)) i +
        (-1 : ℝ) ^ p • flowOperator (∑ j, applyAt 1 Q j K) A O i +
        ∑ q ∈ antidiagonal i, observableCross K (observableDerivation Q (A q.1)) (O q.2) := by
  have hsum : observableDerivation Q (∑ q ∈ antidiagonal i, observableCross K (A q.1) (O q.2)) =
      ∑ q ∈ antidiagonal i, observableDerivation Q (observableCross K (A q.1) (O q.2)) :=
    map_sum (AddMonoidHom.mk' (observableDerivation Q) (observableDerivation_add Q)) _ _
  have hshift : observableDerivation Q (shiftSeq (observableContract K) O i) =
      shiftSeq (observableContract K) (fun j => observableDerivation Q (O j)) i +
        (-1 : ℝ) ^ p • shiftSeq (observableContract (∑ j, applyAt 1 Q j K)) O i := by
    rcases i with _ | j
    · funext m
      simp [observableDerivation, shiftSeq]
    · show observableDerivation Q (observableContract K (O j)) = observableContract K _ + _ • _
      rw [observableContract_observableDerivation hQ hK hKe (hO j)]
      simp only [shiftSeq]
      funext m w
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
      ring
  simp only [flowOperator_eq_jets, observableDerivation_add, hsum, hshift,
    observableDerivation_observableCross hQ hK hKe (hA _) (hO _), zero_add, zpow_zero, one_smul,
    Finset.sum_add_distrib, smul_add, Finset.smul_sum]
  abel

/-- The two sided expansion of a composite of flow operators and a bracket with a flow field. -/
theorem flowOperator_flowOperator_add_eq (hP : IsSmoothKernel P) (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ b → K x α = 0) (hA : ∀ j, IsClassicalObservable U 0 (A j))
    (hO : ∀ j, IsClassicalObservable U p (O j)) (σ : ℝ) (i : ℕ) :
    flowOperator P A (flowOperator K A O) i +
        σ • ∑ q ∈ antidiagonal i, observableCross P (flowField K A q.1) (O q.2) =
      shiftSeq (observableContract P) (shiftSeq (observableContract K) O) i +
        shiftSeq id (fun j => ∑ q ∈ antidiagonal j,
          (observableContract P (observableCross K (A q.1) (O q.2)) +
            σ • observableCross P (observableContract K (A q.1)) (O q.2) +
            observableCross P (A q.1) (observableContract K (O q.2)))) i +
        ∑ c ∈ antidiagonal i, ∑ r ∈ antidiagonal c.1,
          (observableCross P (A r.1) (observableCross K (A r.2) (O c.2)) +
            (σ / 2) • observableCross P (observableCross K (A r.1) (A r.2)) (O c.2)) := by
  have hshiftK : ∀ j, IsClassicalObservable U (p + b) (shiftSeq (observableContract K) O j) :=
    fun j => by
      rcases j with _ | j
      · exact isClassicalObservable_of_coeff fun k => Submodule.zero_mem _
      · exact (hO j).observableContract hK hKe
  have hKAO : ∀ r s, IsClassicalObservable U (p + b) (observableCross K (A r) (O s)) := fun r s =>
    by simpa using (hA r).observableCross_self hK hKe (hO s)
  have hright : ∀ q : ℕ × ℕ, observableCross P (A q.1) (flowOperator K A O q.2) =
      observableCross P (A q.1) (shiftSeq (observableContract K) O q.2) +
        ∑ r ∈ antidiagonal q.2, observableCross P (A q.1) (observableCross K (A r.1) (O r.2)) := by
    intro q
    have hs : IsClassicalObservable U (p + b)
        (∑ r ∈ antidiagonal q.2, observableCross K (A r.1) (O r.2)) :=
      isClassicalObservable_of_coeff fun k => by
        rw [Finset.sum_apply]
        exact Submodule.sum_mem _ fun r _ => (hKAO r.1 r.2).coeff k
    rw [observableCross_comm_of_zero hP (hA _)
        (isClassicalObservable_flowOperator hK hKe hA hO _),
      flowOperator_eq_jets, observableCross_add_left,
      ← observableCross_comm_of_zero hP (hA _) (hshiftK _),
      ← observableCross_comm_of_zero hP (hA _) hs,
      observableCross_finsetSum_right hP (hA _) fun r _ => hKAO r.1 r.2]
  have hleft : ∀ q : ℕ × ℕ, observableCross P (flowField K A q.1) (O q.2) =
      observableCross P (shiftSeq (observableContract K) A q.1) (O q.2) + (1 / 2 : ℝ) •
        ∑ r ∈ antidiagonal q.1, observableCross P (observableCross K (A r.1) (A r.2)) (O q.2) := by
    intro q
    rw [flowField_eq_jets, observableCross_add_left, observableCross_smul_left,
      observableCross_finsetSum_left]
  have hlow : shiftSeq (observableContract P) (flowOperator K A O) i =
      shiftSeq (observableContract P) (shiftSeq (observableContract K) O) i +
        shiftSeq id (fun j => ∑ q ∈ antidiagonal j,
          observableContract P (observableCross K (A q.1) (O q.2))) i := by
    rcases i with _ | j
    · simp [shiftSeq]
    · show observableContract P (flowOperator K A O j) = _
      rw [flowOperator_eq_jets, observableContract_add, observableContract_finsetSum]
      rfl
  have hnested : ∑ q ∈ antidiagonal i, ∑ r ∈ antidiagonal q.2,
        observableCross P (A q.1) (observableCross K (A r.1) (O r.2)) =
      ∑ c ∈ antidiagonal i, ∑ r ∈ antidiagonal c.1,
        observableCross P (A r.1) (observableCross K (A r.2) (O c.2)) :=
    (sum_antidiagonal_triple i fun x y z =>
      observableCross P (A x) (observableCross K (A y) (O z))).symm
  rw [flowOperator_eq_jets, hlow]
  simp only [hright, hleft, Finset.sum_add_distrib, hnested,
    sum_observableCross_shiftSeq_left, sum_observableCross_shiftSeq_right hP _ hA,
    smul_add, Finset.smul_sum, smul_smul, mul_one_div]
  rcases i with _ | j
  · simp only [shiftSeq, smul_zero]
    abel
  · simp only [shiftSeq, id, Finset.smul_sum]
    abel

/-- **Two flow operators commute up to sign and brackets**: the composite of the operators of
`P` and `K` with the bracket of the right hand side of the flow of `K` is, up to the sign of
passing, that with the kernels exchanged. -/
theorem flowOperator_flowOperator_comm (hP : IsSmoothKernel P)
    (hPe : ∀ x α, E.wordDegree α ≠ a → P x α = 0) (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ b → K x α = 0) (hA : ∀ j, IsClassicalObservable U 0 (A j))
    (hO : ∀ j, IsClassicalObservable U p (O j)) (i : ℕ) :
    flowOperator P A (flowOperator K A O) i +
        (-1 : ℝ) ^ (b * p) • ∑ q ∈ antidiagonal i,
          observableCross P (flowField K A q.1) (O q.2) =
      (-1 : ℝ) ^ (a * b) • (flowOperator K A (flowOperator P A O) i +
        (-1 : ℝ) ^ (a * p) • ∑ q ∈ antidiagonal i,
          observableCross K (flowField P A q.1) (O q.2)) := by
  rw [flowOperator_flowOperator_add_eq hP hK hKe hA hO,
    flowOperator_flowOperator_add_eq hK hP hPe hA hO, smul_add, smul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rcases i with _ | _ | j
    · simp [shiftSeq]
    · funext m w
      simp [shiftSeq, observableContract, onSmooth, contract]
    · exact observableContract_comm hP hK hPe hKe (hO j)
  · rcases i with _ | j
    · simp [shiftSeq]
    · simp only [shiftSeq, id, Finset.smul_sum]
      exact Finset.sum_congr rfl fun q _ =>
        observableContract_observableCross_symm hP hPe hK hKe (hA _) (hO _)
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    -- the terms are symmetrised in the two interactions
    have half : ∀ {φ : ℕ × ℕ → Jet E}, ∑ r ∈ antidiagonal c.1, φ r =
        (1 / 2 : ℝ) • ∑ r ∈ antidiagonal c.1, (φ r + φ r.swap) := fun {φ} => by
      rw [Finset.sum_add_distrib,
        Finset.Nat.sum_antidiagonal_swap (f := φ), ← two_smul ℝ, smul_smul]
      norm_num
    rw [half, half (φ := fun r => observableCross K (A r.1) (observableCross P (A r.2) (O c.2)) + _),
      smul_comm ((-1 : ℝ) ^ (a * b)), Finset.smul_sum (r := (-1 : ℝ) ^ (a * b))]
    refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
    simp only [Prod.fst_swap, Prod.snd_swap]
    have e := observableCross_observableCross_symm hP hPe hK hKe (hA r.1) (hA r.2) (hO c.2)
    rw [observableCross_comm_of_zero hK (hA r.2) (hA r.1),
      observableCross_comm_of_zero hP (hA r.2) (hA r.1)]
    funext m w
    have ew := congrFun (congrFun e m) w
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ew ⊢
    linear_combination ew

end BVTheory
