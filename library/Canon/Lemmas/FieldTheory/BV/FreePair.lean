/-
The free theory without differential on two points.
-/
import Canon.FieldTheory.BV.Parametrix
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# A free theory on two points

A field and its antifield on a manifold with two points, with action zero and gauge fixing zero.
Zero is a parametrix, so there are parametrices within every neighbourhood of the diagonal, and
the product of the values of the field at the two points is a functional supported away from it.
-/

namespace BVTheory.FreePair

open scoped Manifold ContDiff
open MeasureTheory Finset

noncomputable section

/-- A space with two points. -/
inductive Pair : Type
  /-- The first point. -/
  | left
  /-- The second point. -/
  | right
  deriving DecidableEq

instance : Fintype Pair := ⟨{.left, .right}, fun x => by cases x <;> simp⟩

instance : TopologicalSpace Pair := ⊥

instance : DiscreteTopology Pair := ⟨rfl⟩

instance : MeasurableSpace Pair := ⊤

instance : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Pair := ChartedSpace.ofDiscreteTopology

instance : BorelSpace Pair := ⟨borel_eq_top_of_discrete.symm⟩

instance : IsManifold (𝓡 0) ∞ Pair :=
  isManifold_of_contDiffOn _ _ _ fun _ _ _ _ => contDiff_of_subsingleton.contDiffOn

/-- A field and an antifield at each point. -/
abbrev fields : FieldBundle 0 Pair where
  size := 2
  degree := ![0, 1]
  proj _ := 1
  contMDiff_proj _ _ := contMDiff_const
  proj_mul_proj _ := mul_one 1
  proj_transpose _ := Matrix.transpose_one
  proj_eq_zero _ a b h := Matrix.one_apply_ne fun hab => h (by rw [hab])

theorem contMDiff_of_pair {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Pair → V) :
    ContMDiff (𝓡 0) 𝓘(ℝ, V) ∞ f := contMDiff_of_discreteTopology

theorem contMDiff_of_power {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : (Fin k → Pair) → V) : ContMDiff (powModel 0 k) 𝓘(ℝ, V) ∞ f :=
  contMDiff_of_discreteTopology

theorem isTestKernel {k : ℕ} (s : Kernel fields k) : IsTestKernel s :=
  ⟨contMDiff_of_power s, (Set.toFinite _).isCompact⟩

theorem isAdmissible {k : ℕ} (F : Functional fields k) (s : Kernel fields k) : IsAdmissible F s :=
  ⟨(isTestKernel s).1, (Set.toFinite _).isCompact⟩

theorem hasProperSupport {k : ℕ} (F : Functional fields k) : HasProperSupport F :=
  fun _ _ _ => (Set.toFinite _).isCompact

theorem projectKernel_eq {k : ℕ} (s : Kernel fields k) : fields.projectKernel s = s := by
  funext x α
  show ∑ β : Fin k → Fin 2, (∏ i, (1 : Matrix (Fin 2) (Fin 2) ℝ) (α i) (β i)) * s x β = s x α
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi]), zero_mul]
  · simp

/-- The functional with the given values on the basis arrays. -/
def ofValues {k : ℕ} (c : (Fin k → Pair) → (Fin k → Fin 2) → ℝ) : Functional fields k :=
  fun s => ∑ x, ∑ α, c x α * s x α

theorem ofValues_zero {k : ℕ} : (ofValues 0 : Functional fields k) = 0 := by
  funext s
  simp [ofValues]

theorem isDistribution_ofValues {k : ℕ} (c : (Fin k → Pair) → (Fin k → Fin 2) → ℝ) :
    IsDistribution (ofValues c) where
  map_add s t _ _ := by simp only [ofValues, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul a s _ := by
    simp only [ofValues, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun α _ => by ring
  apply_of_not_isAdmissible s hs := absurd (isAdmissible _ s) hs
  apply_of_disjoint s _ hd := by
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun α _ => ?_
    by_contra hne
    have hs : s x ≠ 0 := fun h => right_ne_zero_of_mul hne (by rw [h]; rfl)
    refine Set.disjoint_left.mp hd (subset_tsupport _ hs) fun W _ hW => ?_
    refine ⟨fun y β => if y = x ∧ β = α then 1 else 0, isTestKernel _, ?_, ?_⟩
    · refine closure_minimal (fun y hy => ?_) (isClosed_discrete W) 
      by_contra hn
      exact hy (funext fun β => if_neg fun h : _ ∧ _ => hn (by rwa [h.1]))
    · rw [ofValues, Finset.sum_eq_single x, Finset.sum_eq_single α]
      · simpa using left_ne_zero_of_mul hne
      · intro β _ hβ; simp [hβ]
      · simp
      · intro y _ hy; simp [hy]
      · simp
  apply_projectKernel s _ := by rw [projectKernel_eq]
  contDiff_family m σ hσ _ := by
    refine ContDiff.sum fun x _ => ContDiff.sum fun α _ => contDiff_const.mul ?_
    have ht : ContMDiff (𝓡 m) 𝓘(ℝ, (Fin k → Fin 2) → ℝ) ∞ fun t => σ t x :=
      hσ.comp (contMDiff_id.prodMk contMDiff_const)
    exact contDiff_pi.mp (contMDiff_iff_contDiff.mp ht) α

theorem isDistribution_zero {k : ℕ} : IsDistribution (0 : Functional fields k) :=
  ofValues_zero ▸ isDistribution_ofValues 0

theorem isSmoothPositiveDensity_count :
    IsSmoothPositiveDensity 0 (Measure.count : Measure Pair) := by
  intro x
  refine ⟨fun _ => 1, contDiffOn_const, fun _ _ => one_pos, ?_⟩
  rw [extChartAt, chartedSpace_of_discreteTopology_chartAt]
  simp [volume_euclideanSpace_eq_dirac, Measure.restrict_singleton,
    eq_iff_true_of_subsingleton]
  rfl

theorem integral_count (f : Pair → ℝ) : ∫ x, f x ∂Measure.count = f .left + f .right := by
  rw [MeasureTheory.integral_count]
  exact Finset.sum_pair (by simp)

theorem isDiffOpOfOrder_zero {k : ℕ} :
    IsDiffOpOfOrder (powModel 0 k) 0 (fun (_ : Kernel fields k) (_ : Fin k → Pair) => (0 : ℝ)) where
  contMDiff_apply _ _ := contMDiff_const
  map_add _ _ _ _ := by funext; simp
  map_smul _ _ _ := by funext; simp
  iteratedCommutator_eq_zero fs hl _ u _ := by
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
    funext x
    simp [iteratedCommutator, commutator]

theorem isFieldOperator_zero (d : ℤ) : IsFieldOperator d (0 : FieldOp fields) where
  isDiffOp := ⟨0, fun _ _ => contMDiff_const, fun _ _ _ _ => by simp, fun _ _ _ => by simp,
    fun fs hl _ u _ => by
      obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
      funext x
      simp [iteratedCommutator, commutator]⟩
  apply_projectField _ _ := rfl
  projectField_apply _ _ := by
    funext x
    simp [FieldBundle.projectField]
  apply_eq_zero _ _ _ _ _ := rfl

theorem mfderiv_pair (f : Pair → ℝ) (x : Pair) : mfderiv (𝓡 0) 𝓘(ℝ, ℝ) f x = 0 := by
  refine ContinuousLinearMap.ext fun (y : EuclideanSpace ℝ (Fin 0)) => ?_
  rw [Subsingleton.elim y 0]
  exact map_zero _

/-- The field and antifield on two points, with action zero. -/
abbrev theory : ClassicalTheory 0 Pair where
  bundle := fields
  density := Measure.count
  isSmoothPositiveDensity := isSmoothPositiveDensity_count
  pairing _ := !![0, 1; -1, 0]
  coevaluation _ := !![0, -1; -1, 0]
  contMDiff_pairing _ _ := contMDiff_const
  contMDiff_coevaluation _ _ := contMDiff_const
  pairing_eq _ := by simp
  coevaluation_eq _ := by simp
  pairing_eq_zero _ a b h := by fin_cases a <;> fin_cases b <;> simp at h ⊢
  pairing_swap _ a b := by fin_cases a <;> fin_cases b <;> simp
  coevaluation_pairing _ a c := by fin_cases a <;> fin_cases c <;> simp [Fin.sum_univ_two]
  differential := 0
  isEllipticComplex :=
    ⟨isFieldOperator_zero 1, fun _ _ => rfl, ⟨fun _ => 0, fun _ => by
      obtain ⟨r, hr⟩ := (isFieldOperator_zero 0).isDiffOp
      exact ⟨fun _ _ => contMDiff_const, fun _ _ _ _ => by simp [FieldOp.onDegree],
        fun _ _ _ => by simp [FieldOp.onDegree], fun fs hl _ u _ => by
          obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
          funext x
          simp [iteratedCommutator, commutator, FieldOp.onDegree]⟩,
      fun x f _ hf => absurd (mfderiv_pair f x) hf⟩⟩
  pairing_differential p u v _ _ _ _ _ := by simp [pairingIntegral]
  interaction := 0
  interaction_eq_zero _ _ := rfl
  isDistribution_interaction _ := isDistribution_zero
  isSymmetric_interaction _ _ _ _ := rfl
  isOfDegree_interaction _ _ _ _ := rfl
  isLocalFunctional_interaction _ := ⟨fun _ _ => 0, ⟨0, isDiffOpOfOrder_zero⟩, fun _ _ => by simp⟩
  master_equation m w _ := by simp [opDerivation, bracketId, crossId, castFunctional]

/-- The gauge fixing zero. -/
abbrev gauge : GaugeFixing theory where
  op := 0
  isFieldOperator := isFieldOperator_zero (-1)
  op_op _ _ := rfl
  pairing_op _ _ _ _ _ _ _ _ := by simp [pairingIntegral]
  isGeneralisedLaplacian := by
    refine ⟨by convert isFieldOperator_zero 0; simp, ⟨fun _ _ => contMDiff_of_pair _, fun _ _ _ _ => by funext; simp, fun _ _ _ => by
      funext; simp, fun fs hl _ u _ => ?_⟩, fun x => ⟨0, fun φ hφ => absurd ?_ hφ, fun f _ v => ?_⟩⟩
    · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hl
      funext x
      simp [iteratedCommutator, commutator]
    · refine ContinuousLinearMap.ext fun (y : EuclideanSpace ℝ (Fin 0)) => ?_
      rw [Subsingleton.elim y 0]
      exact map_zero (φ : EuclideanSpace ℝ (Fin 0) →L[ℝ] ℝ)
    · simp [FieldOp.symbol, iteratedCommutator, commutator]
      exact Or.inl rfl

theorem transpose_zero (v : Pair → Fin 2 → ℝ) :
    transpose (E := fields) Measure.count (0 : FieldOp fields) v = 0 := by
  have hex : IsTranspose (E := fields) Measure.count (0 : FieldOp fields) (0 : FieldOp fields) :=
    ⟨(isFieldOperator_zero 0).isDiffOp, fun u v _ _ _ _ => by simp⟩
  have h := Classical.epsilon_spec (p := IsTranspose (E := fields) Measure.count (0 : FieldOp fields))
    ⟨_, hex⟩
  funext x a
  have := h.2 (fun y c => if y = x ∧ c = a then 1 else 0) v (contMDiff_of_pair _)
    (Set.toFinite _).isCompact (contMDiff_of_pair _) (Set.toFinite _).isCompact
  rw [integral_count, integral_count] at this
  cases x <;> simpa [transpose] using this.symm

/-- Zero is a parametrix. -/
theorem isParametrix_zero : IsParametrix gauge (0 : Functional fields 2) where
  isDistribution := isDistribution_zero
  isSymmetric _ _ _ := rfl
  isOfDegree _ _ _ := rfl
  hasProperSupport := hasProperSupport _
  closed _ _ := by simp
  exists_smooth := by
    refine ⟨fun x α => if x 0 = x 1 then -theory.coevaluation (x 0) (α 0) (α 1) else 0,
      contMDiff_of_power _, fun t _ => ?_⟩
    show 0 - diagonalIntegral Measure.count _ t = _
    rw [diagonalIntegral, kernelIntegral, integral_count, integral_count, integral_count,
      integral_count]
    simp [Fin.sum_univ_two, ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
    ring

/-- The parametrix zero. -/
def zeroParametrix : Parametrix gauge := ⟨0, isParametrix_zero⟩

/-- It lies within every set. -/
theorem isWithin_zeroParametrix (W : Set (Fin 2 → Pair)) :
    Parametrix.IsWithin zeroParametrix W := fun x hx => by
  obtain ⟨s, -, -, h⟩ := hx Set.univ isOpen_univ trivial
  exact absurd rfl h

/-- The value of the field at the one point times its value at the other. -/
def apart : Functional fields 2 :=
  ofValues fun x α => if x 0 ≠ x 1 ∧ α = (fun _ => 0) then 1 else 0

theorem apart_apply (s : Kernel fields 2) :
    apart s = s ![.left, .right] (fun _ => 0) + s ![.right, .left] (fun _ => 0) := by
  have h : (Finset.univ : Finset (Fin 2 → Pair)) =
      {![.left, .left], ![.left, .right], ![.right, .left], ![.right, .right]} := by decide
  simp [apart, ofValues, h]

/-- It is supported off the diagonal. -/
theorem mem_distSupport_apart : ![Pair.left, Pair.right] ∈ distSupport apart := fun W _ hW => by
  refine ⟨fun y α => if y = ![Pair.left, Pair.right] ∧ α = (fun _ => 0) then 1 else 0,
    isTestKernel _, closure_minimal (fun y hy => ?_) (isClosed_discrete W), ?_⟩
  · by_contra hn
    exact hy (funext fun β => if_neg fun h : _ ∧ _ => hn (by rwa [h.1]))
  · simp [apart_apply, funext_iff, Fin.forall_fin_two]

/-- That product in order one in `ħ`. -/
def apartSeries : Series fields
  | 1, 2 => apart
  | _, _ => 0

end

end BVTheory.FreePair
