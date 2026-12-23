/-
Doublets without differential at the natural numbers.
-/
import Canon.FieldTheory.BV.ClassicalTheory
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Doublets at the natural numbers

A field and its antifield at each point of the discrete manifold `ℕ`, with action zero.  The
functional `hop j` couples the points `0` and `j`; for large `j` it is far from the diagonal, and
outside every compact square.

## Main definitions

* `BVTheory.DoubletSequence.chartedSpace`: the natural numbers as a manifold.
* `BVTheory.DoubletSequence.theory`: the free theory.
* `BVTheory.DoubletSequence.lower`: the operator from the antifield to the field.
* `BVTheory.DoubletSequence.hop`: the functionals that couple `0` and `j`.
-/

namespace BVTheory.DoubletSequence

open scoped Manifold ContDiff
open MeasureTheory Finset

noncomputable section

/-- The natural numbers as a manifold of dimension zero. -/
abbrev chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ℕ := ChartedSpace.ofDiscreteTopology

attribute [local instance] chartedSpace

theorem isManifold : IsManifold (𝓡 0) ∞ ℕ :=
  isManifold_of_contDiffOn _ _ _ fun _ _ _ _ => contDiff_of_subsingleton.contDiffOn

attribute [local instance] isManifold

/-- A field and an antifield at each point. -/
abbrev fields : FieldBundle 0 ℕ where
  size := 2
  degree := ![0, 1]
  proj _ := 1
  contMDiff_proj _ _ := contMDiff_const
  proj_mul_proj _ := mul_one 1
  proj_transpose _ := Matrix.transpose_one
  proj_eq_zero _ a b h := Matrix.one_apply_ne fun hab => h (by rw [hab])

theorem isSmoothKernel {k : ℕ} (s : Kernel fields k) : IsSmoothKernel s :=
  contMDiff_of_discreteTopology

theorem projectField_eq (u : ℕ → Fin 2 → ℝ) : fields.projectField u = u :=
  funext fun _ => Matrix.one_mulVec _

theorem projectKernel_eq {k : ℕ} (s : Kernel fields k) : fields.projectKernel s = s := by
  funext x α
  show ∑ β : Fin k → Fin 2, (∏ i, (1 : Matrix (Fin 2) (Fin 2) ℝ) (α i) (β i)) * s x β = s x α
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi]), zero_mul]
  · simp

theorem isSmoothPositiveDensity_count :
    IsSmoothPositiveDensity 0 (Measure.count : Measure ℕ) := by
  intro x
  refine ⟨fun _ => 1, contDiffOn_const, fun _ _ => one_pos, ?_⟩
  rw [extChartAt, chartedSpace_of_discreteTopology_chartAt]
  simp [volume_euclideanSpace_eq_dirac, Measure.restrict_singleton,
    eq_iff_true_of_subsingleton]
  rfl

/-- The operator of a matrix on the fibres. -/
def matOp (A : Matrix (Fin 2) (Fin 2) ℝ) : FieldOp fields :=
  fun u x => A.mulVec (u x)

theorem isDiffOpOfOrder_matOp (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsDiffOpOfOrder (𝓡 0) 0 (matOp A) where
  contMDiff_apply _ _ := contMDiff_of_discreteTopology
  map_add _ _ _ _ := funext fun _ => Matrix.mulVec_add _ _ _
  map_smul c u _ := funext fun x => Matrix.mulVec_smul A c (u x)
  iteratedCommutator_eq_zero fs hl _ u _ := by
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
    funext x
    simp [iteratedCommutator, commutator, matOp, Matrix.mulVec_smul]

theorem isFieldOperator_matOp {A : Matrix (Fin 2) (Fin 2) ℝ} {d : ℤ}
    (hA : ∀ a c, A a c ≠ 0 → fields.degree c + d = fields.degree a) :
    IsFieldOperator d (matOp A) where
  isDiffOp := ⟨0, isDiffOpOfOrder_matOp A⟩
  apply_projectField u _ := by rw [projectField_eq]
  projectField_apply u _ := projectField_eq _
  apply_eq_zero u _ a x h := by
    show ∑ c, A a c * u x c = 0
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : A a c = 0
    · exact mul_eq_zero_of_left hc _
    · exact mul_eq_zero_of_right _ (h x c (hA a c hc))

theorem mfderiv_eq_zero (f : ℕ → ℝ) (x : ℕ) : mfderiv (𝓡 0) 𝓘(ℝ, ℝ) f x = 0 := by
  refine ContinuousLinearMap.ext fun (y : EuclideanSpace ℝ (Fin 0)) => ?_
  rw [Subsingleton.elim y 0]
  exact map_zero _

/-- The field and the antifield at each natural number, with action zero. -/
abbrev theory : ClassicalTheory 0 ℕ where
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
  differential := matOp 0
  isEllipticComplex := by
    refine ⟨isFieldOperator_matOp fun a c h => absurd rfl h, fun u _ => by funext; simp [matOp],
      fun _ => 0, fun p => ?_, fun x f _ hf => absurd (mfderiv_eq_zero f x) hf⟩
    convert isDiffOpOfOrder_matOp 0 using 1
    funext u x
    simp [FieldOp.onDegree, matOp]
  pairing_differential p u v _ _ _ _ _ := by simp [pairingIntegral, matOp]
  interaction := 0
  interaction_eq_zero _ _ := rfl
  isDistribution_interaction _ := ⟨fun _ _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => contDiff_const⟩
  isSymmetric_interaction _ _ _ _ := rfl
  isOfDegree_interaction _ _ _ _ := rfl
  isLocalFunctional_interaction _ := ⟨fun _ _ => 0, ⟨0, fun _ _ => contMDiff_const,
    fun _ _ _ _ => by funext; simp, fun _ _ _ => by funext; simp, fun fs hl _ u _ => by
      obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
      funext x
      simp [iteratedCommutator, commutator]⟩, fun _ _ => by simp⟩
  master_equation m w _ := by simp [opDerivation, bracketId, crossId, castFunctional]

/-- The matrix that takes the antifield to the field. -/
def lower : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

theorem isFieldOperator_lower : IsFieldOperator (-1) (matOp lower) :=
  isFieldOperator_matOp fun a c h => by fin_cases a <;> fin_cases c <;> simp [lower] at h ⊢

theorem lower_lower (u : ℕ → Fin 2 → ℝ) : matOp lower (matOp lower u) = 0 := by
  funext x a
  fin_cases a <;> simp [matOp, lower, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem pairing_lower (p : ℤ) (u v : ℕ → Fin 2 → ℝ)
    (hu : ∀ x a, theory.bundle.degree a ≠ p → u x a = 0) :
    pairingIntegral theory.density theory.pairing (matOp lower u) v =
      (-1 : ℝ) ^ p * pairingIntegral theory.density theory.pairing u (matOp lower v) := by
  rw [pairingIntegral, pairingIntegral, ← integral_const_mul]
  congr 1
  funext x
  rcases eq_or_ne 1 p with rfl | hp
  · simp [matOp, lower, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  · simp [matOp, lower, Fin.sum_univ_two, Matrix.mulVec, dotProduct, hu x 1 (by simpa using hp)]

theorem isGeneralisedLaplacian_lower : IsGeneralisedLaplacian fun u : ℕ → Fin 2 → ℝ =>
    theory.differential (matOp lower u) + matOp lower (theory.differential u) := by
  have h : (fun u : ℕ → Fin 2 → ℝ => theory.differential (matOp lower u) +
      matOp lower (theory.differential u)) = matOp 0 := by
    funext u x
    simp [matOp]
  rw [h]
  refine ⟨isFieldOperator_matOp fun a c h => absurd rfl h,
    ⟨fun _ _ => contMDiff_of_discreteTopology, (isDiffOpOfOrder_matOp 0).map_add,
      (isDiffOpOfOrder_matOp 0).map_smul, fun fs hl _ u _ => ?_⟩,
    fun x => ⟨0, fun φ hφ => absurd ?_ hφ, fun f _ v => ?_⟩⟩
  · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hl
    funext x
    simp [iteratedCommutator, commutator, matOp]
  · refine ContinuousLinearMap.ext fun (y : EuclideanSpace ℝ (Fin 0)) => ?_
    rw [Subsingleton.elim y 0]
    exact map_zero (φ : EuclideanSpace ℝ (Fin 0) →L[ℝ] ℝ)
  · simp [FieldOp.symbol, iteratedCommutator, commutator, matOp]
    exact Or.inl rfl

/-- The coefficient of an array in a field and an antifield, in both orders. -/
def coupling (t : Kernel fields 2) (x : Fin 2 → ℕ) : ℝ := t x ![0, 1] + t x ![1, 0]

/-- The functional that couples the field at one of the points `0` and `j` to the antifield at the
other. -/
def hop (j : ℕ) : Functional fields 2 := fun t => coupling t ![0, j] + coupling t ![j, 0]

theorem mem_distSupport_hop {j : ℕ} {x : Fin 2 → ℕ} (hx : x = ![0, j] ∨ x = ![j, 0]) :
    x ∈ distSupport (hop j) := fun W _ hW => by
  have hs : Function.support (fun y α => if y = x ∧ α = ![0, 1] then 1 else 0 : Kernel fields 2) ⊆
      {x} := fun y hy => by
    by_contra hn
    exact hy (funext fun α => if_neg fun h => hn h.1)
  refine ⟨fun y α => if y = x ∧ α = ![0, 1] then 1 else 0, ⟨isSmoothKernel _,
    HasCompactSupport.intro isCompact_singleton fun y hy => Function.notMem_support.1 fun h =>
      hy (hs h)⟩, closure_minimal (hs.trans (Set.singleton_subset_iff.2 hW))
        (isClosed_discrete W), ?_⟩
  have h01 : (![1, 0] : Fin 2 → Fin 2) ≠ ![0, 1] := by decide
  rcases hx with rfl | rfl <;> simp [hop, coupling, h01] <;> split_ifs <;> norm_num

theorem distSupport_hop (j : ℕ) : distSupport (hop j) = {![0, j], ![j, 0]} := by
  refine Set.Subset.antisymm (fun x h => ?_) fun x hx => mem_distSupport_hop hx
  by_contra hx
  obtain ⟨s, -, hs, hne⟩ := h {x} (isOpen_discrete _) rfl
  have h0 : ∀ y, y ≠ x → s y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hs h)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  exact hne (by simp [hop, coupling, h0 _ (Ne.symm hx.1), h0 _ (Ne.symm hx.2)])

theorem isDistribution_hop (j : ℕ) : IsDistribution (hop j) where
  map_add s t _ _ := by simp [hop, coupling]; ring
  map_smul c s _ := by simp [hop, coupling]; ring
  apply_of_not_isAdmissible s hs := absurd ⟨isSmoothKernel s, by
    rw [distSupport_hop]
    exact (Set.toFinite _).isCompact⟩ hs
  apply_of_disjoint s _ hd := by
    have h0 : ∀ x, x = ![0, j] ∨ x = ![j, 0] → s x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h =>
        Set.disjoint_left.1 hd h (mem_distSupport_hop hx)
    simp [hop, coupling, h0]
  apply_projectKernel s _ := by rw [projectKernel_eq]
  contDiff_family m σ hσ _ := by
    have ht : ∀ x α, ContDiff ℝ ∞ fun t => σ t x α := fun x α =>
      contDiff_pi.mp (contMDiff_iff_contDiff.mp
        (hσ.comp (contMDiff_id.prodMk contMDiff_const) :
          ContMDiff (𝓡 m) 𝓘(ℝ, (Fin 2 → Fin 2) → ℝ) ∞ fun t => σ t x)) α
    exact ((ht _ _).add (ht _ _)).add ((ht _ _).add (ht _ _))

theorem isSymmetric_hop (j : ℕ) : IsSymmetric (hop j) := fun π t _ => by
  have hc {A : Type} (a b : A) : ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a] :=
    funext fun i => by fin_cases i <;> simp
  rcases (show π = 1 ∨ π = Equiv.swap 0 1 by revert π; decide) with rfl | rfl
  · simp [hop, coupling, reindex, koszulSign, Fin.prod_univ_two]
  · simp [hop, coupling, reindex, koszulSign, Fin.prod_univ_two, hc]
    ring

theorem isOfDegree_hop (j : ℕ) : IsOfDegree (hop j) (-1) := fun t _ h => by
  have h' : ∀ x, t x ![0, 1] = 0 ∧ t x ![1, 0] = 0 := fun x =>
    ⟨h x _ (by simp [FieldBundle.wordDegree]), h x _ (by simp [FieldBundle.wordDegree])⟩
  simp [hop, coupling, h']

theorem hasProperSupport_hop (j : ℕ) : HasProperSupport (hop j) := fun _ _ _ => by
  rw [distSupport_hop]
  exact (Set.toFinite _).isCompact

end

end BVTheory.DoubletSequence
