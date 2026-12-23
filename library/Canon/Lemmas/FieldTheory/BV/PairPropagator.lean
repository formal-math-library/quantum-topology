/-
The free theory on two points with propagators between the points.
-/
import Canon.FieldTheory.BV.Quantisation
import Canon.Lemmas.FieldTheory.BV.FreePair

/-!
# Propagators between two points

For the free theory on two points and the gauge fixing that takes the antifield to the field there
is for each number `c` a parametrix with propagator `c` between the two points.  The zero
interactions are a quantisation.  The values of the field at the points are observables, the same at
every scale, and the flow to the scale of `c` takes their product to `φ(x) φ(y) + ħ c`.
-/

namespace BVTheory.FreePair

open scoped Manifold ContDiff Topology
open MeasureTheory Finset Filter

noncomputable section

/-- The operator of a matrix, the same at both points. -/
def matOp (A : Matrix (Fin 2) (Fin 2) ℝ) : FieldOp fields :=
  fun u x => A.mulVec (u x)

theorem isDiffOpOfOrder_matOp (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsDiffOpOfOrder (𝓡 0) 0 (matOp A) where
  contMDiff_apply _ _ := contMDiff_of_pair _
  map_add _ _ _ _ := funext fun _ => Matrix.mulVec_add _ _ _
  map_smul c u _ := funext fun x => Matrix.mulVec_smul A c (u x)
  iteratedCommutator_eq_zero fs hl _ u _ := by
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
    funext x
    simp [iteratedCommutator, commutator, matOp, Matrix.mulVec_smul]

theorem hasCompactSupport {V : Type*} [Zero V] (f : Pair → V) : HasCompactSupport f :=
  (Set.toFinite _).isCompact

/-- The transpose of a matrix. -/
theorem transpose_matOp (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Pair → Fin 2 → ℝ) :
    transpose (E := fields) Measure.count (matOp A) v = matOp A.transpose v := by
  have hex : IsTranspose (E := fields) Measure.count (matOp A) (matOp A.transpose) :=
    ⟨⟨0, isDiffOpOfOrder_matOp _⟩, fun u v _ _ _ _ => by
      rw [integral_count, integral_count]
      simp [matOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring⟩
  have h := Classical.epsilon_spec (p := IsTranspose (E := fields) Measure.count (matOp A)) ⟨_, hex⟩
  funext x a
  have e1 := h.2 (fun y => if y = x then Pi.single a 1 else 0) v (contMDiff_of_pair _)
    (hasCompactSupport _) (contMDiff_of_pair _) (hasCompactSupport _)
  have e2 := hex.2 (fun y => if y = x then Pi.single a 1 else 0) v (contMDiff_of_pair _)
    (hasCompactSupport _) (contMDiff_of_pair _) (hasCompactSupport _)
  rw [integral_count, integral_count] at e1 e2
  have := e1.symm.trans e2
  change transpose Measure.count (matOp A) v x a = _
  cases x <;> simpa [transpose, Pi.single_apply, ite_mul] using this

/-- The gauge fixing that takes the antifield to the field. -/
abbrev lowering : GaugeFixing theory where
  op := matOp !![0, 1; 0, 0]
  isFieldOperator :=
    { isDiffOp := ⟨0, isDiffOpOfOrder_matOp _⟩
      apply_projectField := fun u _ => by
        funext x
        simp [matOp, FieldBundle.projectField]
      projectField_apply := fun u _ => by
        funext x
        simp [matOp, FieldBundle.projectField]
      apply_eq_zero := fun u _ a x h => by
        fin_cases a
        · simpa [matOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h x (1 : Fin 2) (by simp)
        · simp [matOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two] }
  op_op u _ := by
    funext x
    simp only [matOp, Matrix.mulVec_mulVec]
    rw [show (!![0, 1; 0, 0] * !![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 0 by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]]
    exact Matrix.zero_mulVec _
  pairing_op p u v _ _ _ _ hu := by
    simp only [pairingIntegral]
    rw [integral_count, integral_count]
    by_cases hp : p = 1
    · subst hp
      have h0 : ∀ x, u x (0 : Fin 2) = 0 := fun x => hu x (0 : Fin 2) (by simp)
      simp [matOp, Fin.sum_univ_two, Matrix.mulVec, dotProduct, h0, add_comm]
    · have h1 : ∀ x, u x (1 : Fin 2) = 0 := fun x => hu x (1 : Fin 2) (by simpa using Ne.symm hp)
      simp [matOp, Fin.sum_univ_two, Matrix.mulVec, dotProduct, h1]
  isGeneralisedLaplacian := by
    have h : (fun u => theory.differential (matOp !![0, 1; 0, 0] u) +
        matOp !![0, 1; 0, 0] (theory.differential u)) =
        fun u => theory.differential (gauge.op u) + gauge.op (theory.differential u) := by
      funext u x
      simp [matOp]
    rw [h]
    exact gauge.isGeneralisedLaplacian

/-- The functional with value `c` on a field at the one point and an antifield at the other. -/
def cross (c : ℝ) : Functional fields 2 :=
  ofValues fun x α => if x 0 ≠ x 1 ∧ α 0 ≠ α 1 then c else 0

theorem sum_pair_two (f : (Fin 2 → Pair) → ℝ) : ∑ x, f x =
    f ![.left, .left] + f ![.left, .right] + f ![.right, .left] + f ![.right, .right] := by
  rw [show (Finset.univ : Finset (Fin 2 → Pair)) =
    {![.left, .left], ![.left, .right], ![.right, .left], ![.right, .right]} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem sum_word_two (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ α, f α = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [show (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem cross_apply (c : ℝ) (s : Kernel fields 2) :
    cross c s = c * (s ![.left, .right] ![0, 1] + s ![.left, .right] ![1, 0] +
      s ![.right, .left] ![0, 1] + s ![.right, .left] ![1, 0]) := by
  simp only [cross, ofValues, sum_pair_two, sum_word_two]
  simp
  ring

theorem cross_zero : cross 0 = 0 := by
  funext s
  rw [cross_apply]
  simp

theorem isParametrix_cross (c : ℝ) : IsParametrix lowering (cross c) where
  isDistribution := isDistribution_ofValues _
  isSymmetric π s _ := by
    have hπ : π = 1 ∨ π = Equiv.swap 0 1 := by revert π; decide
    rcases hπ with rfl | rfl
    · rw [cross_apply, cross_apply]
      simp [reindex, koszulSign]
    · rw [cross_apply, cross_apply]
      simp [reindex, koszulSign, Fin.prod_univ_two, Equiv.swap_apply_def]
      exact Or.inl (by ring)
  isOfDegree s _ hs := by
    rw [cross_apply, hs _ _ (by simp [FieldBundle.wordDegree, Fin.sum_univ_two]),
      hs _ _ (by simp [FieldBundle.wordDegree, Fin.sum_univ_two]),
      hs _ _ (by simp [FieldBundle.wordDegree, Fin.sum_univ_two]),
      hs _ _ (by simp [FieldBundle.wordDegree, Fin.sum_univ_two])]
    simp
  hasProperSupport := hasProperSupport _
  closed t _ := by
    show ∑ i, cross c
      (applyAt 1 (transpose (E := fields) Measure.count (0 : FieldOp fields)) i t) = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [cross_apply]
    simp [applyAt, transpose_zero]
  exists_smooth := by
    obtain ⟨k, hk, h⟩ := isParametrix_zero.exists_smooth
    refine ⟨k, hk, fun t ht => (congrArg (· - _) ?_).trans (h t ht)⟩
    show cross c (applyAt 0 (transpose (E := fields) Measure.count lowering.laplacian) 0 t) = 0
    rw [show lowering.laplacian = (0 : FieldOp fields) by
      funext u x
      simp [GaugeFixing.laplacian, matOp], cross_apply]
    simp [applyAt, transpose_zero]

/-- The scale with the propagator `c` between the two points. -/
def scale (c : ℝ) : Parametrix lowering := ⟨cross c, isParametrix_cross c⟩

theorem propagator_scale (c : ℝ) (t : Kernel fields 2) : propagator (scale c) t = c * apart t := by
  show 1 / 2 * ∑ i, cross c (applyAt 1
    (transpose (E := fields) Measure.count (matOp !![0, 1; 0, 0])) i t) = _
  rw [Fin.sum_univ_two, apart_apply]
  simp only [cross_apply, applyAt, transpose_matOp]
  simp [matOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Finset.sum_filter,
    Matrix.transpose_apply]
  rw [show Function.update ![Pair.left, Pair.right] 0 Pair.left = ![.left, .right] by decide,
    show Function.update ![Pair.right, Pair.left] 0 Pair.right = ![.right, .left] by decide,
    show Function.update ![Pair.left, Pair.right] 1 Pair.right = ![.left, .right] by decide,
    show Function.update ![Pair.right, Pair.left] 1 Pair.left = ![.right, .left] by decide,
    show Function.update (![1, 0] : Fin 2 → Fin 2) 0 0 = fun _ => 0 by decide,
    show Function.update (![0, 1] : Fin 2 → Fin 2) 1 0 = fun _ => 0 by decide]
  ring

/-- The kernel with value `c` on the field at the two different points. -/
def between (c : ℝ) : Kernel fields 2 :=
  fun x α => if x 0 ≠ x 1 ∧ α = (fun _ => 0) then c else 0

theorem isPropagatorDifference_between (c : ℝ) :
    IsPropagatorDifference (scale 0) (scale c) (between c) := by
  refine ⟨contMDiff_of_power _, fun t _ => ?_⟩
  rw [propagator_scale, propagator_scale, apart_apply]
  show _ = kernelIntegral (E := fields) Measure.count _ t
  rw [kernelIntegral, integral_count, integral_count, integral_count]
  simp [between, mul_add]

theorem isInteraction_zero : IsInteraction (0 : Series fields) where
  isDistribution _ _ := isDistribution_zero
  isSymmetric _ _ _ _ _ := rfl
  isOfDegree _ _ _ _ _ := rfl
  hasProperSupport _ _ := hasProperSupport _
  apply_zero _ := rfl
  apply_of_lt _ _ := rfl

theorem seriesCross_zero (K : Kernel fields 2) (A : Series fields) : seriesCross K 0 A = 0 := by
  funext i m w
  simp [seriesCross, jetCross, castFunctional, crossContract, tensor]

theorem distSupport_zero {k : ℕ} : distSupport (0 : Functional fields k) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨s, -, -, h⟩ := hx Set.univ isOpen_univ trivial
  exact h rfl

theorem hasCompactSupportIn {k : ℕ} (F : Functional fields k) : HasCompactSupportIn F Set.univ :=
  ⟨Set.univ, subset_rfl, (Set.toFinite _).isCompact, fun _ _ _ _ => trivial⟩

/-- The zero interactions quantise the theory. -/
abbrev quantisation : Quantisation lowering where
  interaction _ := 0
  isInteraction _ := isInteraction_zero
  exists_firstDerivative _ _ k := ⟨0, fun _ _ => isDistribution_zero,
    fun _ _ _ => contMDiff_const, fun _ _ => by simp⟩
  isRGFlow _ _ P _ := by
    refine ⟨fun _ => 0, rfl, rfl, fun _ => isInteraction_zero, fun i m _ w _ t => ?_⟩
    rcases i with _ | i <;>
      simpa [hbarShift, contract, seriesCross_zero] using hasDerivAt_const t (0 : ℝ)
  master_equation _ K _ i m _ w _ := by
    rcases i with _ | i <;>
      simp [hbarShift, bvLaplacian, contract, regularisedBracket, seriesCross_zero, opDerivation]
  locality i k W hW := ⟨Set.univ, ⟨isOpen_univ, fun _ => trivial⟩, fun _ _ => by
    simp [distSupport_zero]⟩
  tendsto_interaction _ _ _ k w _ := tendsto_const_nhds

/-- The value of the field at the point `x`. -/
def coordinate (x : Pair) : Series fields
  | 0, 1 => ofValues fun y α => if y = (fun _ => x) ∧ α = (fun _ => 0) then 1 else 0
  | _, _ => 0

/-- The product of the values of the field at the two points, plus `ħ c`. -/
def corrected (c : ℝ) : Series fields
  | 0, 2 => apart
  | 1, 0 => ofValues fun _ _ => c
  | _, _ => 0

theorem coordinate_eq_zero (x : Pair) {i k : ℕ} (h : ¬(i = 0 ∧ k = 1)) : coordinate x i k = 0 := by
  rcases i with _ | i <;> rcases k with _ | _ | k <;> first | rfl | exact absurd ⟨rfl, rfl⟩ h

theorem corrected_eq_zero (c : ℝ) {i k : ℕ} (h : ¬(i = 0 ∧ k = 2)) (h' : ¬(i = 1 ∧ k = 0)) :
    corrected c i k = 0 := by
  rcases i with _ | _ | i <;> rcases k with _ | _ | _ | k <;>
    first | rfl | exact absurd ⟨rfl, rfl⟩ h | exact absurd ⟨rfl, rfl⟩ h'

theorem coordinate_apply (x : Pair) (s : Kernel fields 1) :
    coordinate x 0 1 s = s (fun _ => x) fun _ => 0 := by
  simp only [coordinate, ofValues]
  rw [Finset.sum_eq_single (fun _ => x), Finset.sum_eq_single (fun _ => 0)] <;> simp +contextual

theorem corrected_apply (c : ℝ) (s : Kernel fields 0) :
    corrected c 1 0 s = c * s Fin.elim0 Fin.elim0 := by
  simp only [corrected, ofValues, Finset.univ_unique, Finset.sum_singleton]
  exact congrArg (c * ·) (congrArg₂ s (Subsingleton.elim _ _) (Subsingleton.elim _ _))

theorem isDistribution_coordinate (x : Pair) (i k : ℕ) : IsDistribution (coordinate x i k) := by
  by_cases h : i = 0 ∧ k = 1
  · obtain ⟨rfl, rfl⟩ := h
    exact isDistribution_ofValues _
  · rw [coordinate_eq_zero x h]
    exact isDistribution_zero

theorem isSymmetric_coordinate (x : Pair) (i k : ℕ) : IsSymmetric (coordinate x i k) := by
  by_cases h : i = 0 ∧ k = 1
  · obtain ⟨rfl, rfl⟩ := h
    intro π s _
    rw [Subsingleton.elim π 1]
    simp [coordinate_apply, reindex, koszulSign]
  · rw [coordinate_eq_zero x h]
    exact fun _ _ _ => rfl

theorem isDistribution_corrected (c : ℝ) (i k : ℕ) : IsDistribution (corrected c i k) := by
  by_cases h : i = 0 ∧ k = 2
  · obtain ⟨rfl, rfl⟩ := h
    exact isDistribution_ofValues fun x α => if x 0 ≠ x 1 ∧ α = (fun _ => 0) then 1 else 0
  by_cases h' : i = 1 ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := h'
    exact isDistribution_ofValues _
  · rw [corrected_eq_zero c h h']
    exact isDistribution_zero

theorem isSymmetric_corrected (c : ℝ) (i k : ℕ) : IsSymmetric (corrected c i k) := by
  by_cases h : i = 0 ∧ k = 2
  · obtain ⟨rfl, rfl⟩ := h
    intro π s _
    have hπ : π = 1 ∨ π = Equiv.swap 0 1 := by revert π; decide
    show apart _ = apart _
    rcases hπ with rfl | rfl
    · simp [apart_apply, reindex, koszulSign]
    · simp only [apart_apply, reindex, koszulSign]
      rw [show ![Pair.left, Pair.right] ∘ Equiv.swap (0 : Fin 2) 1 = ![.right, .left] by decide,
        show ![Pair.right, Pair.left] ∘ Equiv.swap (0 : Fin 2) 1 = ![.left, .right] by decide]
      simp [Function.comp_def, add_comm]
  by_cases h' : i = 1 ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := h'
    intro π s _
    rw [Subsingleton.elim π 1]
    simp [corrected_apply, reindex, koszulSign]
  · rw [corrected_eq_zero c h h']
    exact fun _ _ _ => rfl

/-- An observable whose contractions vanish is the same at all scales. -/
theorem isObservableFlow_const {P : Kernel fields 2} {O : Series fields}
    (hd : ∀ i k, IsDistribution (O i k)) (hs : ∀ i k, IsSymmetric (O i k))
    (h : ∀ i k, O i (2 + k) = 0) : IsObservableFlow P (0 : Series fields) O O := by
  refine ⟨fun _ => 0, fun _ => O, rfl, fun _ => isInteraction_zero, fun _ _ _ _ => rfl, rfl,
    fun _ i k => ⟨hd i k, hs i k, hasCompactSupportIn _⟩, fun i m _ w _ t => ?_,
    fun i m w _ t => ?_⟩
  · rcases i with _ | i <;>
      simpa [hbarShift, contract, seriesCross_zero] using hasDerivAt_const t (0 : ℝ)
  · rcases i with _ | i <;>
      simpa [hbarShift, contract, h, seriesCross_zero] using hasDerivAt_const t (O _ m w)

/-- The value of the field at a point is an observable on that point. -/
theorem isObservable_coordinate (x : Pair) :
    quantisation.IsObservable {x} 0 fun _ => coordinate x where
  isOpen := isOpen_discrete _
  isDistribution _ := isDistribution_coordinate x
  isSymmetric _ := isSymmetric_coordinate x
  isOfDegree _ i k s _ hs := by
    by_cases h : i = 0 ∧ k = 1
    · obtain ⟨rfl, rfl⟩ := h
      rw [coordinate_apply, hs _ _ (by simp [FieldBundle.wordDegree])]
    · rw [coordinate_eq_zero x h]
      rfl
  hasCompactSupportIn _ _ _ := hasCompactSupportIn _
  isObservableFlow _ _ P _ := isObservableFlow_const (isDistribution_coordinate x)
    (isSymmetric_coordinate x) fun i k => coordinate_eq_zero x (by omega)
  support i k := ⟨{x}, subset_rfl, isCompact_singleton, Set.univ, ⟨isOpen_univ, fun _ => trivial⟩,
    fun _ _ y hy => by
      by_cases h : i = 0 ∧ k = 1
      · obtain ⟨rfl, rfl⟩ := h
        obtain ⟨s, -, hs, hne⟩ := hy {y} (isOpen_discrete _) rfl
        rw [coordinate_apply] at hne
        have : (fun _ => x) ∈ tsupport s := subset_tsupport _ fun h0 => hne (by rw [h0]; rfl)
        exact fun j _ => congrFun (hs this) j ▸ rfl
      · rw [coordinate_eq_zero x h, distSupport_zero] at hy
        exact hy.elim⟩

theorem apply_zero {k : ℕ} {F : Functional fields k} (hF : IsDistribution F) : F 0 = 0 := by
  simpa using hF.map_smul 0 0 (isAdmissible _ _)

theorem shuffleProduct_eq_zero {k l : ℕ} {F : Functional fields k} {G : Functional fields l}
    (hF : IsDistribution F) (h : F = 0 ∨ G = 0) : shuffleProduct F G = 0 := by
  funext s
  refine Finset.sum_eq_zero fun π _ => ?_
  rcases h with rfl | rfl
  · rfl
  · exact apply_zero hF

theorem shuffles_one_one : shuffles 1 1 = {1, Equiv.swap 0 1} := by
  ext π
  simp only [shuffles, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨fun _ => by revert π; decide,
    fun _ => ⟨Subsingleton.strictMono _, Subsingleton.strictMono _⟩⟩

/-- The product of the values of the field at the two points. -/
theorem shuffleProduct_coordinate (s : Kernel fields 2) :
    shuffleProduct (coordinate .left 0 1) (coordinate .right 0 1) s = apart s := by
  have key : ∀ s : Kernel fields 2, tensor (coordinate .left 0 1) (coordinate .right 0 1) s =
      s ![.left, .right] fun _ => 0 := fun s => by
    simp only [tensor, coordinate_apply]
    rw [show Fin.append (fun _ : Fin 1 => Pair.left) (fun _ : Fin 1 => Pair.right) =
      ![.left, .right] by decide,
      show Fin.append (fun _ : Fin 1 => (0 : Fin 2)) (fun _ : Fin 1 => (0 : Fin 2)) =
        fun _ => 0 by decide]
    simp [FieldBundle.wordDegree]
  simp only [shuffleProduct, shuffles_one_one, key]
  rw [Finset.sum_pair (by decide), apart_apply]
  simp only [reindex, koszulSign]
  rw [show ![Pair.left, Pair.right] ∘ Equiv.swap (0 : Fin 2) 1 = ![.right, .left] by decide]
  simp [Function.comp_def]

theorem seriesMul_coordinate :
    seriesMul (coordinate .left) (coordinate .right) = corrected 0 := by
  funext i m w
  have key : ∀ q ∈ antidiagonal i, ∀ p : antidiagonal m, ¬(q = (0, 0) ∧ p.1 = (1, 1)) →
      castFunctional (Finset.mem_antidiagonal.mp p.2)
        (shuffleProduct (coordinate .left q.1 p.1.1) (coordinate .right q.2 p.1.2)) = 0 := by
    intro q hq p h
    rw [shuffleProduct_eq_zero (isDistribution_coordinate _ _ _)]
    · rfl
    · by_cases h1 : q.1 = 0 ∧ p.1.1 = 1
      · exact .inr (coordinate_eq_zero _ fun h2 => h ⟨Prod.ext h1.1 h2.1, Prod.ext h1.2 h2.2⟩)
      · exact .inl (coordinate_eq_zero _ h1)
  by_cases h : i = 0 ∧ m = 2
  · obtain ⟨rfl, rfl⟩ := h
    simp only [seriesMul, Finset.sum_apply, jetMul]
    rw [Finset.sum_eq_single (0, 0), Finset.sum_eq_single ⟨(1, 1), by simp⟩]
    · exact shuffleProduct_coordinate w
    · intro p _ hp
      rw [key (0, 0) (by simp) p fun h => hp (Subtype.ext h.2)]
      rfl
    · exact fun h => absurd (Finset.mem_univ _) h
    · intro q hq hq'
      exact Finset.sum_eq_zero fun p _ => by rw [key q hq p fun h => hq' h.1]; rfl
    · exact fun h => absurd (by simp) h
  · have hz : corrected 0 i m w = 0 := by
      by_cases h' : i = 1 ∧ m = 0
      · obtain ⟨rfl, rfl⟩ := h'
        rw [corrected_apply, zero_mul]
      · rw [corrected_eq_zero 0 h h']
        rfl
    rw [hz]
    simp only [seriesMul, Finset.sum_apply, jetMul]
    refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun p _ => ?_
    rw [key q hq p fun h' => h ?_]
    · rfl
    · have h1 := Finset.mem_antidiagonal.mp hq
      have h2 := Finset.mem_antidiagonal.mp p.2
      rw [h'.1] at h1
      rw [h'.2] at h2
      exact ⟨h1.symm, h2.symm⟩

/-- The flow to the scale of `c` adds `ħ c` to the product. -/
theorem isObservableFlow_corrected (c : ℝ) :
    IsObservableFlow (between c) (0 : Series fields) (corrected 0) (corrected c) := by
  refine ⟨fun _ => 0, fun t => corrected (t * c), rfl, fun _ => isInteraction_zero,
    fun i m w _ => by simp, by simp, fun t i k => ⟨isDistribution_corrected _ i k,
      isSymmetric_corrected _ i k, hasCompactSupportIn _⟩, fun i m _ w _ t => ?_,
    fun i m w _ t => ?_⟩
  · rcases i with _ | i <;>
      simpa [hbarShift, contract, seriesCross_zero] using hasDerivAt_const t (0 : ℝ)
  · rw [seriesCross_zero, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, add_zero]
    by_cases h : i = 1 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := h
      have e : hbarShift (fun _ => contract (between c)) (corrected (t * c)) 1 0 w =
          c * w Fin.elim0 Fin.elim0 := by
        show 1 / 2 * apart (insertKernel (between c) w) = _
        rw [apart_apply]
        have hw : ∀ x α, w x α = w Fin.elim0 Fin.elim0 := fun x α =>
          congrArg₂ w (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        simp only [insertKernel, between, hw]
        simp
        ring
      rw [e]
      simp only [corrected_apply]
      simpa using ((hasDerivAt_id t).mul_const c).mul_const (w Fin.elim0 Fin.elim0)
    · have h0 : hbarShift (fun _ => contract (between c)) (corrected (t * c)) i m w = 0 := by
        rcases i with _ | i
        · rfl
        · show contract _ (corrected (t * c) i (2 + m)) w = 0
          rw [corrected_eq_zero _ (by omega) (by omega)]
          simp [contract]
      have hc : ∀ s, corrected (s * c) i m w = corrected c i m w := fun s => by
        by_cases h' : i = 0 ∧ m = 2
        · obtain ⟨rfl, rfl⟩ := h'
          rfl
        · rw [corrected_eq_zero _ h' h, corrected_eq_zero _ h' h]
      simp only [h0, hc]
      exact hasDerivAt_const t _

/-- **The product of the values of the field at the two points** is `φ(x) φ(y) + ħ c` at the scale
with propagator `c` between them. -/
theorem observableProduct_coordinate {O : quantisation.Family}
    (h : quantisation.IsObservableProduct (fun _ => coordinate .left)
      (fun _ => coordinate .right) O) (c : ℝ) : O (scale c) = corrected c := by
  funext i m w
  obtain ⟨W, -, -, hW⟩ := h (scale c) i m
  have hs : (scale 0).IsWithin W := fun x hx => by
    simp [scale, cross_zero, distSupport_zero] at hx
  refine ((hW (scale 0) hs).2 _ (isPropagatorDifference_between c) _ ?_ w (isTestKernel w)).symm
  rw [seriesMul_coordinate]
  exact isObservableFlow_corrected c

end

end BVTheory.FreePair
