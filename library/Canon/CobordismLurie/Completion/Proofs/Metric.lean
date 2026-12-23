import Canon.CobordismLurie.Completion.Proofs.Transport
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# Metrics on vector bundles over CW complexes

Every real vector bundle of finite rank on a CW complex has a continuous metric. It is built one
skeleton at a time: over a closed cell a metric given on the sphere is extended in finitely many
trivializations, made positive by convex interpolation with the standard one, and summed with a
partition of unity.

## Main results

* `CobordismLurie.Completion.exists_positive_extension`: extension of metrics over compact spaces.
* `CobordismLurie.Completion.exists_cellwise_metric`: a family of forms continuous on every cell.
* `CobordismLurie.Completion.nonempty_continuousRiemannianMetric_of_cwComplex`: a metric exists.
-/

open Set Bundle Topology Metric

noncomputable section

namespace CobordismLurie.Completion

/-- The standard model fibre of a bundle of rank `n`. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The quadratic form of a matrix is positive away from zero. -/
def PosMatrix (M : Fin n → Fin n → ℝ) : Prop :=
  ∀ u : Fin n → ℝ, u ≠ 0 → 0 < ∑ i, ∑ j, M i j * (u i * u j)

/-- Positivity of matrices is an open condition along a continuous family. -/
theorem isOpen_posMatrix {K : Type*} [TopologicalSpace K] {M : K → Fin n → Fin n → ℝ}
    (hM : Continuous M) : IsOpen {k | PosMatrix (M k)} := by
  have e : {k | PosMatrix (M k)} =
      {k | ∀ u ∈ sphere (0 : Fin n → ℝ) 1, 0 < ∑ i, ∑ j, M k i j * (u i * u j)} := by
    ext k
    refine ⟨fun h u hu => h u (ne_zero_of_mem_unit_sphere ⟨u, hu⟩), fun h u hu => ?_⟩
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    have := h (‖u‖⁻¹ • u) (by simp [norm_smul, hn.ne'])
    have e : ∑ i, ∑ j, M k i j * ((‖u‖⁻¹ • u) i * (‖u‖⁻¹ • u) j) =
        (‖u‖ ^ 2)⁻¹ * ∑ i, ∑ j, M k i j * (u i * u j) := by
      simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    exact (pos_iff_pos_of_mul_pos (e ▸ this)).1 (inv_pos.2 (pow_pos hn 2))
  rw [e, isOpen_iff_eventually]
  intro k hk
  refine (isCompact_sphere (0 : Fin n → ℝ) 1).eventually_forall_of_forall_eventually
    fun u hu => ?_
  exact (continuousAt_const.eventually_lt (by fun_prop) (hk u hu))

/-- The trivialization at a point, read as linear coordinates in the fibres. -/
def coordinate (a y : X) (i : Fin n) : E y →L[ℝ] ℝ :=
  (EuclideanSpace.proj i : (Euc n) →L[ℝ] ℝ).comp
    ((trivializationAt (Euc n) E a).continuousLinearMapAt ℝ y)

/-- The form that has a given matrix in the trivialization at a point. -/
def matrixForm (a y : X) (M : Fin n → Fin n → ℝ) : E y →L[ℝ] E y →L[ℝ] ℝ :=
  ∑ i, ∑ j, M i j • (coordinate a y i).smulRight (coordinate a y j)

/-- The value of the form of a matrix. -/
theorem matrixForm_apply (a y : X) (M : Fin n → Fin n → ℝ) (v w : E y) :
    matrixForm a y M v w = ∑ i, ∑ j, M i j * (coordinate a y i v * coordinate a y j w) := by
  simp [matrixForm, sum_apply]

/-- In a base set the coordinates determine the vector. -/
theorem sum_coordinate_smul {a y : X} (hy : y ∈ (trivializationAt (Euc n) E a).baseSet)
    (v : E y) :
    ∑ i, coordinate a y i v •
      (trivializationAt (Euc n) E a).symmL ℝ y (EuclideanSpace.basisFun (Fin n) ℝ i) = v := by
  simp only [← map_smul, ← map_sum]
  have := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr
    ((trivializationAt (Euc n) E a).continuousLinearMapAt ℝ y v)
  simp only [EuclideanSpace.basisFun_repr] at this
  change (trivializationAt (Euc n) E a).symmL ℝ y
    (∑ i, ((trivializationAt (Euc n) E a).continuousLinearMapAt ℝ y v) i •
      (EuclideanSpace.basisFun (Fin n) ℝ i)) = v
  rw [this]
  exact Trivialization.symmL_continuousLinearMapAt _ hy v

/-- A form is positive definite and symmetric. -/
def IsPositiveForm {y : X} (g : E y →L[ℝ] E y →L[ℝ] ℝ) : Prop :=
  (∀ v w, g v w = g w v) ∧ ∀ v, v ≠ 0 → 0 < g v v

/-- The matrix of a form in the trivialization at a point. -/
def formMatrix (a : X) {y : X} (g : E y →L[ℝ] E y →L[ℝ] ℝ) (i j : Fin n) : ℝ :=
  g ((trivializationAt (Euc n) E a).symmL ℝ y (EuclideanSpace.basisFun (Fin n) ℝ i))
    ((trivializationAt (Euc n) E a).symmL ℝ y (EuclideanSpace.basisFun (Fin n) ℝ j))

/-- In a base set a form is that of its matrix. -/
theorem matrixForm_formMatrix {a y : X} (hy : y ∈ (trivializationAt (Euc n) E a).baseSet)
    (g : E y →L[ℝ] E y →L[ℝ] ℝ) (v w : E y) :
    matrixForm a y (formMatrix (n := n) a g) v w = g v w := by
  conv_rhs => rw [← sum_coordinate_smul hy v, ← sum_coordinate_smul hy w]
  simp only [matrixForm_apply, map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [formMatrix]
  ring

/-- A form is continuous along a map on a set when so are its values on the local frames. -/
def IsContinuousFormOn {K : Type*} [TopologicalSpace K] (φ : K → X)
    (g : ∀ k, E (φ k) →L[ℝ] E (φ k) →L[ℝ] ℝ) (A : Set K) : Prop :=
  ∀ (a : X) (u v : Euc n), ContinuousOn
    (fun k => g k ((trivializationAt (Euc n) E a).symmL ℝ (φ k) u)
      ((trivializationAt (Euc n) E a).symmL ℝ (φ k) v))
    (A ∩ φ ⁻¹' (trivializationAt (Euc n) E a).baseSet)

/-- The coordinates in one trivialization of the local frames of another vary continuously. -/
theorem continuousOn_coordinate_symmL {K : Type*} [TopologicalSpace K] {φ : K → X}
    (hφ : Continuous φ) (a b : X) (u : Euc n) (i : Fin n) :
    ContinuousOn (fun k => coordinate b (φ k) i
        ((trivializationAt (Euc n) E a).symmL ℝ (φ k) u))
      (φ ⁻¹' ((trivializationAt (Euc n) E a).baseSet ∩
          (trivializationAt (Euc n) E b).baseSet)) := by
  have h1 : ContinuousOn
      (fun k => TotalSpace.mk' (Euc n) (φ k) ((trivializationAt (Euc n) E a).symm (φ k) u))
      (φ ⁻¹' ((trivializationAt (Euc n) E a).baseSet ∩
          (trivializationAt (Euc n) E b).baseSet)) :=
    (trivializationAt (Euc n) E a).continuousOn_symm.comp
      ((hφ.prodMk continuous_const).continuousOn) fun k hk => ⟨hk.1, mem_univ u⟩
  have h2 := ((trivializationAt (Euc n) E b).continuousOn.comp h1 fun k hk =>
    (trivializationAt (Euc n) E b).mem_source.2 hk.2).snd
  refine (((EuclideanSpace.proj i : (Euc n) →L[ℝ] ℝ).continuous.comp_continuousOn h2)).congr
    fun k hk => ?_
  simp only [coordinate, ContinuousLinearMap.comp_apply, Trivialization.symmL_apply _ hk.1,
    Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
    if_pos hk.2, Function.comp_apply]

/-- The matrix of a metric given on a closed set inside a base set extends to a continuous family
of symmetric positive matrices: extend it, symmetrise, and interpolate with the unit matrix. -/
theorem exists_posMatrix_extension {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {φ : K → X} {a : X} {C : Set K} (hC : IsClosed C)
    (ha : C ⊆ φ ⁻¹' (trivializationAt (Euc n) E a).baseSet)
    (g : ∀ k, E (φ k) →L[ℝ] E (φ k) →L[ℝ] ℝ) (hpos : ∀ k ∈ C, IsPositiveForm (g k))
    (hg : IsContinuousFormOn (n := n) φ g C) :
    ∃ M : C(K, Fin n → Fin n → ℝ), (∀ k, PosMatrix (M k) ∧ ∀ i j, M k i j = M k j i) ∧
      ∀ k ∈ C, M k = formMatrix a (g k) := by
  have hc : ContinuousOn (fun k => formMatrix a (g k)) C :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      (hg a _ _).mono fun k hk => ⟨hk, ha hk⟩
  obtain ⟨M₀, hM₀⟩ := ContinuousMap.exists_restrict_eq hC
    (⟨C.domRestrict fun k => formMatrix a (g k), hc.domRestrict⟩ :
      C(C, Fin n → Fin n → ℝ))
  have hM₀' : ∀ k ∈ C, M₀ k = formMatrix a (g k) := fun k hk =>
    DFunLike.congr_fun hM₀ ⟨k, hk⟩
  let S : K → Fin n → Fin n → ℝ := fun k i j => (M₀ k i j + M₀ k j i) / 2
  have hS : Continuous S := by fun_prop
  have hSC : ∀ k ∈ C, S k = formMatrix a (g k) := fun k hk => by
    ext i j
    have hsymm : formMatrix a (g k) i j = formMatrix a (g k) j i :=
      (hpos k hk).1 _ _
    simp only [S, hM₀' k hk, ← hsymm]
    ring
  have hpC : C ⊆ {k | PosMatrix (S k)} := fun k hk u hu => by
    have hy : φ k ∈ (trivializationAt (Euc n) E a).baseSet := ha hk
    let v : E (φ k) := (trivializationAt (Euc n) E a).symmL ℝ (φ k)
      ((EuclideanSpace.equiv (Fin n) ℝ).symm u)
    have hv : ∀ i, coordinate a (φ k) i v = u i := fun i => by
      simp [coordinate, v, Trivialization.continuousLinearMapAt_symmL _ hy]
    have hv0 : v ≠ 0 := fun h0 => hu (funext fun i => by rw [← hv i, h0, map_zero]; rfl)
    have := (hpos k hk).2 v hv0
    rw [← matrixForm_formMatrix hy, matrixForm_apply] at this
    simpa [hSC k hk, hv] using this
  obtain ⟨ψ, hψ0, hψ1, hψ⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_posMatrix hS).isClosed_compl hC (disjoint_compl_left_iff_subset.2 hpC)
  refine ⟨⟨fun k i j => ψ k * S k i j + (1 - ψ k) * if i = j then 1 else 0, by fun_prop⟩,
    fun k => ⟨fun u hu => ?_, fun i j => ?_⟩, fun k hk => ?_⟩
  · have hI : 0 < ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * (u i * u j) := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg (u j))
        ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
    simp only [ContinuousMap.coe_mk, add_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    by_cases hk : PosMatrix (S k)
    · rcases eq_or_lt_of_le (hψ k).1 with h0 | h0
      · rw [← h0]; simpa using hI
      · exact add_pos_of_pos_of_nonneg (mul_pos h0 (hk u hu))
          (mul_nonneg (sub_nonneg.2 (hψ k).2) hI.le)
    · rw [hψ0 hk]; simpa using hI
  · simp only [ContinuousMap.coe_mk, S, eq_comm (a := i)]
    ring
  · ext i j
    simp [hψ1 hk, hSC k hk]

/-- A metric along a map of a compact space, given on a closed set, extends to the whole
space. -/
theorem exists_positive_extension {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {φ : K → X} (hφ : Continuous φ) {A : Set K} (hA : IsClosed A)
    (g : ∀ k, E (φ k) →L[ℝ] E (φ k) →L[ℝ] ℝ)
    (hpos : ∀ k ∈ A, IsPositiveForm (g k))
    (hg : IsContinuousFormOn (n := n) φ g A) :
    ∃ G : ∀ k, E (φ k) →L[ℝ] E (φ k) →L[ℝ] ℝ, (∀ k ∈ A, G k = g k) ∧
      (∀ k, IsPositiveForm (G k)) ∧ IsContinuousFormOn (n := n) φ G univ := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun k : K => φ ⁻¹' (trivializationAt (Euc n) E (φ k)).baseSet)
    (fun k => (trivializationAt (Euc n) E (φ k)).open_baseSet.preimage hφ)
    (fun k _ => mem_iUnion.2 ⟨k, mem_baseSet_trivializationAt (Euc n) E (φ k)⟩)
  let U : s → Set K := fun b => φ ⁻¹' (trivializationAt (Euc n) E (φ b)).baseSet
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U
    (fun b => (trivializationAt (Euc n) E (φ b)).open_baseSet.preimage hφ) fun k hk => by
      obtain ⟨b, hb, hb'⟩ := mem_iUnion₂.1 (hs hk)
      exact mem_iUnion.2 ⟨⟨b, hb⟩, hb'⟩
  have step : ∀ b : s, ∃ M : C(K, Fin n → Fin n → ℝ),
      (∀ k, PosMatrix (M k) ∧ ∀ i j, M k i j = M k j i) ∧
        ∀ k ∈ A ∩ tsupport (ρ b), M k = formMatrix (φ b) (g k) := fun b =>
    exists_posMatrix_extension (hA.inter (isClosed_tsupport _)) (fun k hk => hρ b hk.2) g
      (fun k hk => hpos k hk.1) fun a u v => (hg a u v).mono fun k hk => ⟨hk.1.1, hk.2⟩
  choose M hM hMA using step
  have hsum : ∀ k, ∑ b, ρ b k = 1 := fun k =>
    (finsum_eq_sum_of_fintype _).symm.trans (ρ.sum_eq_one (mem_univ k))
  refine ⟨fun k => ∑ b, ρ b k • matrixForm (φ b) (φ k) (M b k), fun k hk => ?_,
    fun k => ?_, fun a u v => ?_⟩
  · ext v w
    have hb : ∀ b, ρ b k * matrixForm (φ b) (φ k) (M b k) v w = ρ b k * g k v w := fun b => by
      by_cases h0 : ρ b k = 0
      · simp [h0]
      · have hmem : k ∈ tsupport (ρ b) := subset_tsupport _ h0
        rw [hMA b k ⟨hk, hmem⟩, matrixForm_formMatrix (hρ b hmem)]
    simp only [sum_apply, smul_apply, smul_eq_mul, hb]
    rw [← Finset.sum_mul, hsum, one_mul]
  · refine ⟨fun v w => ?_, fun v hv => ?_⟩
    · simp only [sum_apply, smul_apply]
      refine Finset.sum_congr rfl fun b _ => congrArg _ ?_
      rw [matrixForm_apply, matrixForm_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [(hM b k).2 j i]
      ring
    · simp only [sum_apply, smul_apply, smul_eq_mul]
      have hterm : ∀ b, ρ b k ≠ 0 → 0 < matrixForm (φ b) (φ k) (M b k) v v :=
          fun b h0 => by
        have hy : φ k ∈ (trivializationAt (Euc n) E (φ b)).baseSet :=
          hρ b (subset_tsupport _ h0)
        rw [matrixForm_apply]
        refine (hM b k).1 (fun i => coordinate (φ b) (φ k) i v) fun h => hv ?_
        rw [← sum_coordinate_smul hy v]
        exact Finset.sum_eq_zero fun i _ => by rw [congrFun h i]; exact zero_smul _ _
      obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        ((hsum k).symm ▸ one_ne_zero : ∑ b, ρ b k ≠ 0)
      refine Finset.sum_pos' (fun c _ => ?_)
        ⟨b, Finset.mem_univ _, mul_pos ((ρ.nonneg b k).lt_of_ne' hb) (hterm b hb)⟩
      by_cases h0 : ρ c k = 0
      · simp [h0]
      · exact mul_nonneg (ρ.nonneg c k) (hterm c h0).le
  · simp only [sum_apply, smul_apply, smul_eq_mul,
      univ_inter]
    refine continuousOn_finsetSum _ fun b _ => fun k hk => ?_
    by_cases hb : k ∈ tsupport (ρ b)
    · have hV : φ ⁻¹' ((trivializationAt (Euc n) E a).baseSet ∩
          (trivializationAt (Euc n) E (φ b)).baseSet) ∈ 𝓝 k :=
        (((trivializationAt (Euc n) E a).open_baseSet.inter
          (trivializationAt (Euc n) E (φ b)).open_baseSet).preimage hφ).mem_nhds
            ⟨hk, hρ b hb⟩
      refine (ContinuousAt.mul (ρ b).continuous.continuousAt ?_).continuousWithinAt
      simp only [matrixForm_apply]
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((by fun_prop : Continuous fun k => M b k i j).continuousAt).mul
          (((continuousOn_coordinate_symmL hφ a _ u i).continuousAt hV).mul
            ((continuousOn_coordinate_symmL hφ a _ v j).continuousAt hV))
    · refine ((continuousAt_const (y := (0 : ℝ))).congr ?_).continuousWithinAt
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hb] with k' hk'
      simp [image_eq_zero_of_notMem_tsupport hk']

/-- A function on a compact image is continuous as soon as its pullback is. -/
theorem continuousOn_image_inter {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space X] {φ : Y → X} {s : Set Y} (hs : IsCompact s) (hφ : ContinuousOn φ s)
    {f : X → Z} {U : Set X} (hf : ContinuousOn (f ∘ φ) (s ∩ φ ⁻¹' U)) :
    ContinuousOn f (φ '' s ∩ U) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  obtain ⟨C', hC', he⟩ := continuousOn_iff_isClosed.1 hf C hC
  refine ⟨φ '' (s ∩ C'),
    ((hs.inter_right hC').image_of_continuousOn (hφ.mono inter_subset_left)).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, ⟨y, hy, rfl⟩, hxU⟩
    exact ⟨⟨y, ⟨hy, ((Set.ext_iff.1 he y).1 ⟨hx, hy, hxU⟩).1⟩, rfl⟩,
      ⟨y, hy, rfl⟩, hxU⟩
  · rintro ⟨⟨y, ⟨hy, hy'⟩, rfl⟩, -, hxU⟩
    exact ⟨((Set.ext_iff.1 he y).2 ⟨hy', hy, hxU⟩).1, ⟨y, hy, rfl⟩, hxU⟩

variable [T2Space X] [CWComplex (univ : Set X)]

/-- A closed cell lies in the skeleton below every larger dimension. -/
theorem mem_skeletonLT_of_lt {p m : ℕ} (h : p < m) {j : RelCWComplex.cell (univ : Set X) p}
    {x : X} (hx : x ∈ RelCWComplex.closedCell p j) :
    x ∈ (RelCWComplex.skeletonLT (univ : Set X) (m : ℕ∞) : Set X) :=
  RelCWComplex.skeletonLT_mono (m := ((p + 1 : ℕ) : ℕ∞)) (by exact_mod_cast h)
    (by simpa only [Nat.cast_add, Nat.cast_one] using
      RelCWComplex.closedCell_subset_skeletonLT p j hx)

open RelCWComplex in
/-- A metric along the cells of dimension less than `m` extends to those of dimension `m`. -/
theorem exists_skeleton_extension (m : ℕ) (g : ∀ x, E x →L[ℝ] E x →L[ℝ] ℝ)
    (hg : ∀ p < m, ∀ j : cell (univ : Set X) p, ∀ x ∈ closedCell p j, IsPositiveForm (g x))
    (hc : ∀ p < m, ∀ j : cell (univ : Set X) p, IsContinuousFormOn (n := n) (id : X → X) g
      (closedCell p j)) :
    ∃ g' : ∀ x, E x →L[ℝ] E x →L[ℝ] ℝ,
      (∀ x ∈ (skeletonLT (univ : Set X) (m : ℕ∞) : Set X), g' x = g x) ∧
      (∀ p < m + 1, ∀ j : cell (univ : Set X) p, ∀ x ∈ closedCell p j,
        IsPositiveForm (g' x)) ∧
      ∀ p < m + 1, ∀ j : cell (univ : Set X) p, IsContinuousFormOn (n := n) (id : X → X) g'
        (closedCell p j) := by
  classical
  let K := closedBall (0 : Fin m → ℝ) 1
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let φ : cell (univ : Set X) m → K → X := fun i k => map m i k.1
  have hφ : ∀ i, Continuous (φ i) := fun i => (RelCWComplex.continuousOn m i).domRestrict
  let A : Set K := Subtype.val ⁻¹' sphere 0 1
  have ext : ∀ i, ∃ G : ∀ k, E (φ i k) →L[ℝ] E (φ i k) →L[ℝ] ℝ,
      (∀ k ∈ A, G k = g (φ i k)) ∧ (∀ k, IsPositiveForm (G k)) ∧
        IsContinuousFormOn (n := n) (φ i) G univ := by
    intro i
    obtain ⟨I, hI⟩ := CWComplex.mapsTo m i
    refine exists_positive_extension (hφ i) (isClosed_sphere.preimage continuous_subtype_val)
      (fun k => g (φ i k)) (fun k hk => ?_) fun a u v => ?_
    · have := hI hk
      simp only [mem_iUnion] at this
      obtain ⟨p, hp, j, -, hx⟩ := this
      exact hg p hp j _ hx
    · have hY : ContinuousOn
          (fun y => g y ((trivializationAt (Euc n) E a).symmL ℝ y u)
            ((trivializationAt (Euc n) E a).symmL ℝ y v))
          ((⋃ p ∈ Finset.range m, ⋃ j ∈ I p, closedCell p j) ∩
            (trivializationAt (Euc n) E a).baseSet) := by
        intro x hx
        simp only [iUnion_inter, ContinuousWithinAt, nhdsWithin_biUnion (Finset.finite_toSet _),
          ← Finset.mem_coe, Filter.tendsto_iSup]
        intro p hp j _
        by_cases hxj : x ∈ closedCell p j
        · exact hc p (Finset.mem_range.1 hp) j a u v x ⟨hxj, hx.2⟩
        · exact continuousWithinAt_of_notMem_closure fun h =>
            hxj (isClosed_closedCell.closure_subset_iff.2 inter_subset_left h)
      refine hY.comp (hφ i).continuousOn fun k hk => ⟨?_, hk.2⟩
      have := hI hk.1
      simp only [mem_iUnion, exists_prop, Finset.mem_range] at this ⊢
      exact this
  choose G hGA hGpos hGc using ext
  have hoff : ∀ x ∈ (skeletonLT (univ : Set X) (m : ℕ∞) : Set X),
      ∀ i, x ∉ openCell m i := fun x hx i h =>
    Set.disjoint_left.1 (RelCWComplex.disjoint_skeletonLT_openCell le_rfl) hx h
  let g' : ∀ x, E x →L[ℝ] E x →L[ℝ] ℝ := fun x =>
    if h : ∃ i, x ∈ openCell m i then
      h.choose_spec.choose_spec.2 ▸
        G h.choose ⟨h.choose_spec.choose, ball_subset_closedBall h.choose_spec.choose_spec.1⟩
    else g x
  have hlow : ∀ x ∈ (skeletonLT (univ : Set X) (m : ℕ∞) : Set X), g' x = g x := fun x hx =>
    dif_neg fun ⟨i, hi⟩ => hoff x hx i hi
  have hcell : ∀ i k, g' (φ i k) = G i k := by
    intro i k
    rcases (mem_closedBall_zero_iff.1 k.2).lt_or_eq with hk | hk
    · have hmem : φ i k ∈ openCell m i := ⟨k.1, mem_ball_zero_iff.2 hk, rfl⟩
      have h : ∃ i', φ i k ∈ openCell m i' := ⟨i, hmem⟩
      have key : ∀ (i' : cell (univ : Set X) m) (v : Fin m → ℝ) (hv : v ∈ ball 0 1)
          (e : map m i' v = φ i k), i' = i →
            e ▸ G i' ⟨v, ball_subset_closedBall hv⟩ = G i k := by
        rintro i' v hv e rfl
        obtain rfl : v = k.1 := (map m i').injOn ((RelCWComplex.source_eq m i').symm ▸ hv)
          ((RelCWComplex.source_eq m i').symm ▸ mem_ball_zero_iff.2 hk) e
        rfl
      refine (dif_pos h).trans (key _ _ h.choose_spec.choose_spec.1
        h.choose_spec.choose_spec.2 ?_)
      by_contra hne
      exact Set.disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne (by simpa using hne))
        h.choose_spec hmem
    · have hA : k ∈ A := mem_sphere_zero_iff_norm.2 hk
      have hsk : φ i k ∈ (skeletonLT (univ : Set X) (m : ℕ∞) : Set X) :=
        RelCWComplex.cellFrontier_subset_skeletonLT m i ⟨k.1, hA, rfl⟩
      rw [hlow _ hsk, hGA i k hA]
  refine ⟨g', hlow, fun p hp j x hx => ?_, fun p hp j a u v => ?_⟩
  · rcases (Nat.lt_succ_iff.1 hp).lt_or_eq with hpm | rfl
    · rw [hlow x (mem_skeletonLT_of_lt hpm hx)]
      exact hg p hpm j x hx
    · obtain ⟨v, hv, rfl⟩ := hx
      exact (hcell j ⟨v, hv⟩).symm ▸ hGpos j ⟨v, hv⟩
  · rcases (Nat.lt_succ_iff.1 hp).lt_or_eq with hpm | rfl
    · exact (hc p hpm j a u v).congr fun x hx =>
        congrArg (fun T : E x →L[ℝ] E x →L[ℝ] ℝ =>
          T ((trivializationAt (Euc n) E a).symmL ℝ x u)
          ((trivializationAt (Euc n) E a).symmL ℝ x v)) (hlow x (mem_skeletonLT_of_lt hpm hx.1))
    · refine (continuousOn_image_inter (φ := map p j) (isCompact_closedBall 0 1)
        (RelCWComplex.continuousOn p j) ?_)
      rw [continuousOn_iff_continuous_domRestrict]
      have := (continuousOn_iff_continuous_domRestrict.1 (hGc j a u v))
      refine (this.comp (f := fun q => (⟨⟨q.1, q.2.1⟩, mem_univ _, q.2.2⟩ :
        ↥((univ : Set K) ∩ φ j ⁻¹' (trivializationAt (Euc n) E a).baseSet)))
          (by fun_prop)).congr
          fun q => ?_
      change _ = g' (φ j ⟨q.1, q.2.1⟩) _ _
      rw [hcell j ⟨q.1, q.2.1⟩]
      rfl

open RelCWComplex in
/-- There is a family of positive forms that is continuous along every cell. -/
theorem exists_cellwise_metric : ∃ g : ∀ x, E x →L[ℝ] E x →L[ℝ] ℝ,
    ∀ p, ∀ j : cell (univ : Set X) p, (∀ x ∈ closedCell p j, IsPositiveForm (g x)) ∧
      IsContinuousFormOn (n := n) (id : X → X) g (closedCell p j) := by
  classical
  let S : ℕ → Type := fun m => {g : ∀ x, E x →L[ℝ] E x →L[ℝ] ℝ //
    (∀ p < m, ∀ j : cell (univ : Set X) p, ∀ x ∈ closedCell p j, IsPositiveForm (g x)) ∧
      ∀ p < m, ∀ j : cell (univ : Set X) p,
        IsContinuousFormOn (n := n) (id : X → X) g (closedCell p j)}
  let next : ∀ m, S m → S (m + 1) := fun m g =>
    ⟨(exists_skeleton_extension m g.1 g.2.1 g.2.2).choose,
      (exists_skeleton_extension m g.1 g.2.1 g.2.2).choose_spec.2⟩
  let g : ∀ m, S m := fun m => Nat.rec ⟨fun _ => 0, by simp, by simp⟩ next m
  have hstep : ∀ m : ℕ, ∀ x ∈ (skeletonLT (univ : Set X) (m : ℕ∞) : Set X),
      (g (m + 1)).1 x = (g m).1 x := fun m =>
    (exists_skeleton_extension m (g m).1 (g m).2.1 (g m).2.2).choose_spec.1
  have hstable : ∀ p q : ℕ, p ≤ q →
      ∀ x ∈ (skeletonLT (univ : Set X) (p : ℕ∞) : Set X),
      (g q).1 x = (g p).1 x := by
    intro p q hpq
    induction q, hpq using Nat.le_induction with
    | base => simp
    | succ q hq ih =>
      exact fun x hx =>
        (hstep q x (RelCWComplex.skeletonLT_mono (mod_cast hq) hx)).trans (ih x hx)
  have hcov : ∀ x : X, ∃ p : ℕ, x ∈ (skeletonLT (univ : Set X) (p : ℕ∞) : Set X) :=
      fun x => by
    simpa [mem_iUnion] using
      (RelCWComplex.iUnion_skeletonLT_eq_complex (C := (univ : Set X))).symm.subset (mem_univ x)
  let G : ∀ x, E x →L[ℝ] E x →L[ℝ] ℝ := fun x => (g (hcov x).choose).1 x
  have hG : ∀ p : ℕ, ∀ x ∈ (skeletonLT (univ : Set X) (p : ℕ∞) : Set X),
      G x = (g p).1 x := fun p x hx =>
    (hstable _ (max p (hcov x).choose) (le_max_right _ _) x (hcov x).choose_spec).symm.trans
      (hstable p _ (le_max_left _ _) x hx)
  refine ⟨G, fun p j => ⟨fun x hx => ?_, fun a u v => ?_⟩⟩
  · rw [hG _ x (mem_skeletonLT_of_lt p.lt_succ_self hx)]
    exact (g (p + 1)).2.1 p p.lt_succ_self j x hx
  · exact ((g (p + 1)).2.2 p p.lt_succ_self j a u v).congr fun x hx =>
      congrArg (fun T : E x →L[ℝ] E x →L[ℝ] ℝ =>
          T ((trivializationAt (Euc n) E a).symmL ℝ x u)
        ((trivializationAt (Euc n) E a).symmL ℝ x v))
          (hG _ x (mem_skeletonLT_of_lt p.lt_succ_self hx.1))

/-- A function on an open set of a CW complex that is continuous on every closed cell is
continuous. -/
theorem continuousOn_of_closedCells {Z : Type*} [TopologicalSpace Z] {f : X → Z} {U : Set X}
    (hU : IsOpen U) (h : ∀ p, ∀ j : RelCWComplex.cell (univ : Set X) p,
      ContinuousOn f (RelCWComplex.closedCell p j ∩ U)) : ContinuousOn f U := by
  rw [continuousOn_open_iff hU]
  intro O hO
  rw [← isClosed_compl_iff]
  refine (CWComplex.closed (C := (univ : Set X)) _ (subset_univ _)).2 fun p j => ?_
  obtain ⟨V, hV, he⟩ := continuousOn_iff'.1 (h p j) O hO
  have : (U ∩ f ⁻¹' O)ᶜ ∩ RelCWComplex.closedCell p j =
      RelCWComplex.closedCell p j ∩ (V ∩ U)ᶜ := by
    ext x
    constructor
    · rintro ⟨hx, hj⟩
      exact ⟨hj, fun h' => hx ⟨h'.2, ((Set.ext_iff.1 he x).2 ⟨h'.1, hj, h'.2⟩).1⟩⟩
    · rintro ⟨hj, hx⟩
      exact ⟨fun h' => hx ⟨((Set.ext_iff.1 he x).1 ⟨h'.2, hj, h'.1⟩).1, h'.1⟩, hj⟩
  exact this ▸ RelCWComplex.isClosed_closedCell.inter (hV.inter hU).isClosed_compl

/-- A vector bundle of finite rank on a CW complex has a continuous family of positive forms. -/
theorem exists_continuous_positiveForm :
    ∃ g : ∀ x, E x →L[ℝ] E x →L[ℝ] ℝ, (∀ x, IsPositiveForm (g x)) ∧
      Continuous fun x => TotalSpace.mk' (Euc n →L[ℝ] Euc n →L[ℝ] ℝ) x (g x) := by
  obtain ⟨g, hg⟩ := exists_cellwise_metric (n := n) (X := X) (E := E)
  have hpos : ∀ x, IsPositiveForm (g x) := fun x => by
    have := (CWComplex.union (C := (univ : Set X))).symm.subset (mem_univ x)
    simp only [mem_iUnion] at this
    obtain ⟨p, j, hx⟩ := this
    exact (hg p j).1 x hx
  have hc : ∀ (a : X) (u v : Euc n), ContinuousOn
      (fun y => g y ((trivializationAt (Euc n) E a).symmL ℝ y u)
        ((trivializationAt (Euc n) E a).symmL ℝ y v)) (trivializationAt (Euc n) E a).baseSet :=
    fun a u v => continuousOn_of_closedCells (trivializationAt (Euc n) E a).open_baseSet
      fun p j => (hg p j).2 a u v
  refine ⟨g, hpos, ?_⟩
  rw [continuous_iff_continuousAt]
  intro a
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  rw [continuousAt_clm_apply]
  intro u
  rw [continuousAt_clm_apply]
  intro v
  have hn := (trivializationAt (Euc n) E a).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt (Euc n) E a)
  refine ((hc a u v).continuousAt hn).congr ?_
  filter_upwards [hn] with y hy
  rw [inCoordinates_apply_eq₂ hy hy (mem_univ _)]
  simp [Trivialization.symmL_apply _ hy]

/-- A real vector bundle of rank `n` on a CW complex carries a continuous Riemannian metric. -/
theorem nonempty_continuousRiemannianMetric_of_cwComplex :
    Nonempty (ContinuousRiemannianMetric (EuclideanSpace ℝ (Fin n)) E) := by
  obtain ⟨g, hg, hc⟩ := exists_continuous_positiveForm (n := n) (X := X) (E := E)
  exact nonempty_continuousRiemannianMetric g (fun x => (hg x).1) (fun x => (hg x).2) hc

end CobordismLurie.Completion
