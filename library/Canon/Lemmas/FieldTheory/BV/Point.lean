/-
Fields on a point: the finite-dimensional model of the BV formalism.
-/
import Canon.FieldTheory.BV.Functional
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Fields on a point

On the manifold `EuclideanSpace ℝ (Fin 0)` with its volume, the Dirac measure, all arrays are test
kernels, functionals are families of coefficients and operators are matrices.
-/

namespace BVTheory.PointModel

open scoped Manifold ContDiff Matrix
open MeasureTheory

noncomputable section

/-- The point. -/
abbrev Pt : Type := EuclideanSpace ℝ (Fin 0)

/-- The trivial bundle on the point with basis vectors of the given degrees. -/
abbrev bundle {N : ℕ} (deg : Fin N → ℤ) : FieldBundle 0 Pt where
  size := N
  degree := deg
  proj _ := 1
  contMDiff_proj _ _ := contMDiff_const
  proj_mul_proj _ := mul_one 1
  proj_transpose _ := Matrix.transpose_one
  proj_eq_zero _ a b h := Matrix.one_apply_ne fun hab => h (by rw [hab])

variable {N : ℕ} {deg : Fin N → ℤ}

/-- The only tuple of points. -/
def origin (k : ℕ) : Fin k → Pt := fun _ => 0

/-- Every map out of the powers of the point is smooth. -/
theorem contMDiff_pow {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : (Fin k → Pt) → V) : ContMDiff (powModel 0 k) 𝓘(ℝ, V) ∞ f := by
  rw [show f = fun _ => f (origin k) from funext fun x => congrArg f (Subsingleton.elim _ _)]
  exact contMDiff_const

/-- Every map out of the point is smooth. -/
theorem contMDiff_point {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Pt → V) : ContMDiff (𝓡 0) 𝓘(ℝ, V) ∞ f := by
  rw [show f = fun _ => f 0 from funext fun x => congrArg f (Subsingleton.elim _ _)]
  exact contMDiff_const

/-- Every array on a power of the point is a test kernel. -/
theorem isTestKernel {k : ℕ} (s : Kernel (bundle deg) k) : IsTestKernel s :=
  ⟨contMDiff_pow s, ((Set.toFinite (Set.univ : Set (Fin k → Pt))).isCompact).of_isClosed_subset
    (isClosed_tsupport _) (Set.subset_univ _)⟩

/-- Every set of tuples of points is compact. -/
theorem isCompact_pow {k : ℕ} (S : Set (Fin k → Pt)) : IsCompact S :=
  (Set.toFinite S).isCompact

/-- Every array is admissible for every functional. -/
theorem isAdmissible {k : ℕ} (F : Functional (bundle deg) k) (s : Kernel (bundle deg) k) :
    IsAdmissible F s :=
  ⟨(isTestKernel s).1, isCompact_pow _⟩

/-- The functional with the given values on the basis arrays. -/
def ofCoeff {k : ℕ} (c : (Fin k → Fin N) → ℝ) : Functional (bundle deg) k :=
  fun s => ∑ α, c α * s (origin k) α

/-- Projection does nothing on the point. -/
theorem projectKernel_eq {k : ℕ} (s : Kernel (bundle deg) k) :
    (bundle deg).projectKernel s = s := by
  funext x α
  show ∑ β : Fin k → Fin N, (∏ i, (1 : Matrix (Fin N) (Fin N) ℝ) (α i) (β i)) * s x β = s x α
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.one_apply, Ne.symm hi]), zero_mul]
  · simp

/-- A functional given by coefficients is a distribution. -/
theorem isDistribution_ofCoeff {k : ℕ} (c : (Fin k → Fin N) → ℝ) :
    IsDistribution (ofCoeff (deg := deg) c) where
  map_add s t _ _ := by
    simp only [ofCoeff, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul a s _ := by
    simp only [ofCoeff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by ring
  apply_of_not_isAdmissible s hs := absurd (isAdmissible _ s) hs
  apply_of_disjoint s _ hd := by
    by_cases h : s (origin k) = 0
    · simp [ofCoeff, h]
    · refine Finset.sum_eq_zero fun α _ => ?_
      by_contra hne
      refine Set.disjoint_left.mp hd (subset_tsupport _ (show origin k ∈ Function.support s from h))
        fun W _ hW => ?_
      refine ⟨fun _ β => if β = α then 1 else 0, isTestKernel _, fun x _ => ?_, ?_⟩
      · rwa [Subsingleton.elim x (origin k)]
      · rw [ofCoeff, Finset.sum_eq_single α]
        · simpa using left_ne_zero_of_mul hne
        · intro β _ hβ; simp [hβ]
        · simp
  apply_projectKernel s _ := by rw [projectKernel_eq]
  contDiff_family m σ hσ _ := by
    have ht : ContMDiff (𝓡 m) 𝓘(ℝ, (Fin k → Fin N) → ℝ) ∞ fun t => σ t (origin k) :=
      hσ.comp (contMDiff_id.prodMk contMDiff_const)
    exact ContDiff.sum fun α _ =>
      contDiff_const.mul (contDiff_pi.mp (contMDiff_iff_contDiff.mp ht) α)

/-- A functional given by coefficients has proper support. -/
theorem hasProperSupport_ofCoeff {k : ℕ} (F : Functional (bundle deg) k) :
    HasProperSupport F :=
  fun _ _ _ => isCompact_pow _

/-- Every functional has compact support in the whole point. -/
theorem hasCompactSupportIn_univ {k : ℕ} (F : Functional (bundle deg) k) :
    HasCompactSupportIn F Set.univ :=
  ⟨Set.univ, subset_rfl, (Set.toFinite _).isCompact, fun _ _ _ _ => trivial⟩

/-- An integral over the point is the value. -/
theorem integral_point {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (f : Pt → V) : ∫ x, f x = f 0 := by
  rw [volume_euclideanSpace_eq_dirac, integral_dirac]

/-- The volume of the point is a smooth positive density. -/
theorem isSmoothPositiveDensity_volume :
    IsSmoothPositiveDensity 0 (volume : Measure Pt) := by
  intro x
  refine ⟨fun _ => 1, contDiffOn_const, fun _ _ => one_pos, ?_⟩
  simp [chartAt_self_eq]

/-- The operator of a matrix. -/
def matOp (A : Matrix (Fin N) (Fin N) ℝ) : FieldOp (bundle deg) :=
  fun u x => A.mulVec (u x)

theorem iteratedCommutator_matOp (A : Matrix (Fin N) (Fin N) ℝ) (f : Pt → ℝ)
    (fs : List (Pt → ℝ)) (u : Pt → Fin N → ℝ) :
    iteratedCommutator (f :: fs) (matOp (deg := deg) A) u = 0 := by
  induction fs generalizing f u with
  | nil =>
    funext x
    simp [iteratedCommutator, commutator, matOp, Matrix.mulVec_smul]
  | cons g fs ih =>
    change commutator f (iteratedCommutator (g :: fs) _) u = 0
    simp [commutator, ih]

/-- A matrix is an operator of order zero. -/
theorem isDiffOpOfOrder_matOp (A : Matrix (Fin N) (Fin N) ℝ) (r : ℕ) :
    IsDiffOpOfOrder (𝓡 0) r (matOp (deg := deg) A) where
  contMDiff_apply u _ := contMDiff_point _
  map_add u v _ _ := funext fun x => Matrix.mulVec_add _ _ _
  map_smul c u _ := funext fun x => Matrix.mulVec_smul A c (u x)
  iteratedCommutator_eq_zero fs hl _ u _ := by
    obtain ⟨f, fs, rfl⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by omega : 0 < fs.length))
    exact iteratedCommutator_matOp A f fs u

/-- A matrix that shifts the degree by `d` is an operator of degree `d` on the fields. -/
theorem isFieldOperator_matOp (A : Matrix (Fin N) (Fin N) ℝ) (d : ℤ)
    (hA : ∀ a c, A a c ≠ 0 → deg c + d = deg a) :
    IsFieldOperator d (matOp (deg := deg) A) where
  isDiffOp := ⟨0, isDiffOpOfOrder_matOp A 0⟩
  apply_projectField u _ := by
    funext x
    simp [matOp, FieldBundle.projectField]
  projectField_apply u _ := by
    funext x
    simp [matOp, FieldBundle.projectField]
  apply_eq_zero u _ a x h := by
    change ∑ c, A a c * u x c = 0
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : A a c = 0
    · exact mul_eq_zero_of_left hc _
    · exact mul_eq_zero_of_right _ (h x c (hA a c hc))

/-- On the point every square-zero operator of degree one is an elliptic complex. -/
theorem isEllipticComplex_matOp (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : ∀ a c, A a c ≠ 0 → deg c + 1 = deg a) (h2 : A * A = 0) :
    IsEllipticComplex (matOp (deg := deg) A) where
  isFieldOperator := isFieldOperator_matOp A 1 hA
  apply_apply u _ := by
    funext x
    show A.mulVec (A.mulVec (u x)) = 0
    rw [Matrix.mulVec_mulVec, h2, Matrix.zero_mulVec]
  exists_orders := by
    refine ⟨fun _ => 0, fun p => ?_, fun x f _ hf => absurd ?_ hf⟩
    · have : (matOp (deg := deg) A).onDegree p = matOp (deg := deg)
          (Matrix.of fun a c => if deg c = p then A a c else 0) := by
        funext u x a
        change ∑ c, A a c * (if deg c = p then u x c else 0) =
          ∑ c, (if deg c = p then A a c else 0) * u x c
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : deg c = p <;> simp [hc]
      rw [this]
      exact isDiffOpOfOrder_matOp _ 0
    · refine ContinuousLinearMap.ext fun (y : Pt) => ?_
      rw [Subsingleton.elim y 0]
      exact ContinuousLinearMap.map_zero _

end

end BVTheory.PointModel
