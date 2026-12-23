/-
An interaction on two points that carries an observable from one point to the other.
-/
import Canon.Lemmas.FieldTheory.BV.PairPropagator

/-!
# A mass at one of two points

On two points with the gauge fixing that takes the antifield to the field at the left point only,
no propagator joins the right point to itself, so the mass term `ħ φ(right)²` is a quantisation,
the same at every scale.  The value of the field at the left point is an observable on that point:
at a scale whose propagator joins the two points it is `φ(left) + ħ c φ(right)`.
-/

namespace BVTheory.FreePair

open scoped Manifold ContDiff Topology
open MeasureTheory Finset Filter

noncomputable section

/-- The operator of a matrix at each point. -/
def pointOp (A : Pair → Matrix (Fin 2) (Fin 2) ℝ) : FieldOp fields :=
  fun u x => (A x).mulVec (u x)

theorem isDiffOpOfOrder_pointOp (A : Pair → Matrix (Fin 2) (Fin 2) ℝ) :
    IsDiffOpOfOrder (𝓡 0) 0 (pointOp A) where
  contMDiff_apply _ _ := contMDiff_of_pair _
  map_add _ _ _ _ := funext fun _ => Matrix.mulVec_add _ _ _
  map_smul c u _ := funext fun x => Matrix.mulVec_smul (A x) c (u x)
  iteratedCommutator_eq_zero fs hl _ u _ := by
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
    funext x
    simp [iteratedCommutator, commutator, pointOp, Matrix.mulVec_smul]

theorem transpose_pointOp (A : Pair → Matrix (Fin 2) (Fin 2) ℝ) (v : Pair → Fin 2 → ℝ) :
    transpose (E := fields) Measure.count (pointOp A) v = pointOp (fun x => (A x).transpose) v := by
  have hex : IsTranspose (E := fields) Measure.count (pointOp A)
      (pointOp fun x => (A x).transpose) :=
    ⟨⟨0, isDiffOpOfOrder_pointOp _⟩, fun u v _ _ _ _ => by
      rw [integral_count, integral_count]
      simp [pointOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring⟩
  have h := Classical.epsilon_spec (p := IsTranspose (E := fields) Measure.count (pointOp A))
    ⟨_, hex⟩
  funext x a
  have e1 := h.2 (fun y => if y = x then Pi.single a 1 else 0) v (contMDiff_of_pair _)
    (hasCompactSupport _) (contMDiff_of_pair _) (hasCompactSupport _)
  have e2 := hex.2 (fun y => if y = x then Pi.single a 1 else 0) v (contMDiff_of_pair _)
    (hasCompactSupport _) (contMDiff_of_pair _) (hasCompactSupport _)
  rw [integral_count, integral_count] at e1 e2
  have := e1.symm.trans e2
  change transpose Measure.count (pointOp A) v x a = _
  cases x <;> simpa [transpose, Pi.single_apply, ite_mul] using this

/-- The matrix that takes the antifield to the field, at the left point only. -/
def leftMatrix : Pair → Matrix (Fin 2) (Fin 2) ℝ
  | .left => !![0, 1; 0, 0]
  | .right => 0

/-- The gauge fixing that takes the antifield to the field at the left point. -/
abbrev leftLowering : GaugeFixing theory where
  op := pointOp leftMatrix
  isFieldOperator :=
    { isDiffOp := ⟨0, isDiffOpOfOrder_pointOp _⟩
      apply_projectField := fun u _ => by
        funext x
        simp [pointOp, FieldBundle.projectField]
      projectField_apply := fun u _ => by
        funext x
        simp [pointOp, FieldBundle.projectField]
      apply_eq_zero := fun u _ a x h => by
        cases x
        · fin_cases a
          · simpa [pointOp, leftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
              h .left (1 : Fin 2) (by simp)
          · simp [pointOp, leftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · simp [pointOp, leftMatrix] }
  op_op u _ := by
    funext x
    cases x
    · funext a
      fin_cases a <;> simp [pointOp, leftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [pointOp, leftMatrix]
  pairing_op p u v _ _ _ _ hu := by
    simp only [pairingIntegral]
    rw [integral_count, integral_count]
    by_cases hp : p = 1
    · subst hp
      have h0 : ∀ x, u x (0 : Fin 2) = 0 := fun x => hu x (0 : Fin 2) (by simp)
      simp [pointOp, leftMatrix, Fin.sum_univ_two, Matrix.mulVec, dotProduct, h0]
    · have h1 : ∀ x, u x (1 : Fin 2) = 0 := fun x => hu x (1 : Fin 2) (by simpa using Ne.symm hp)
      simp [pointOp, leftMatrix, Fin.sum_univ_two, Matrix.mulVec, dotProduct, h1]
  isGeneralisedLaplacian := by
    have h : (fun u => theory.differential (pointOp leftMatrix u) +
        pointOp leftMatrix (theory.differential u)) =
        fun u => theory.differential (gauge.op u) + gauge.op (theory.differential u) := by
      funext u x
      simp [pointOp]
    rw [h]
    exact gauge.isGeneralisedLaplacian

/-- The functional `a φ(left)^k + b φ(right)^k`. -/
def powers {k : ℕ} (a b : ℝ) : Functional fields k :=
  fun s => a * s (fun _ => .left) (fun _ => 0) + b * s (fun _ => .right) fun _ => 0

theorem powers_zero {k : ℕ} : (powers 0 0 : Functional fields k) = 0 := by
  funext s
  simp [powers]

theorem isDistribution_powers {k : ℕ} (a b : ℝ) : IsDistribution (powers a b (k := k)) := by
  have h : (powers a b : Functional fields k) = ofValues fun y α =>
      if α = (fun _ => 0) then
        (if y = (fun _ => .left) then a else 0) + if y = (fun _ => .right) then b else 0
      else 0 := by
    funext s
    have key : ∀ y : Fin k → Pair, (∑ α : Fin k → Fin 2, (if α = (fun _ => 0) then
        (if y = (fun _ => .left) then a else 0) + if y = (fun _ => .right) then b else 0
        else 0) * s y α) =
          (if y = (fun _ => .left) then a * s (fun _ => .left) (fun _ => 0) else 0) +
            if y = (fun _ => .right) then b * s (fun _ => .right) (fun _ => 0) else 0 := fun y => by
      rw [Finset.sum_eq_single (fun _ => 0) (by simp +contextual) (by simp), if_pos rfl, add_mul]
      congr 1 <;> split_ifs with h <;> simp [h]
    simp only [ofValues, key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, powers]
  exact h ▸ isDistribution_ofValues _

theorem isSymmetric_powers {k : ℕ} (a b : ℝ) : IsSymmetric (powers a b (k := k)) := fun π s _ => by
  have h : koszulSign (E := fields) π (fun _ => 0) = 1 :=
    Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => by simp
  simp only [powers, reindex]
  rw [h]
  simp [Function.comp_def]

theorem isOfDegree_powers {k : ℕ} (a b : ℝ) : IsOfDegree (powers a b (k := k)) 0 := fun s _ hs => by
  have h : ∀ x, s x (fun _ => 0) = 0 := fun x => hs x _ (by simp [FieldBundle.wordDegree])
  simp [powers, h]

theorem distSupport_powers {k : ℕ} (a b : ℝ) {x : Fin k → Pair}
    (hx : x ∈ distSupport (powers a b : Functional fields k)) :
    (a ≠ 0 ∧ x = fun _ => .left) ∨ (b ≠ 0 ∧ x = fun _ => .right) := by
  obtain ⟨s, -, hs, h⟩ := hx {x} (isOpen_discrete _) rfl
  have h0 : ∀ y, y ≠ x → s y = 0 := fun y hy => by
    by_contra hne
    exact hy (hs (subset_tsupport _ hne))
  by_contra hcon
  push Not at hcon
  refine h ?_
  simp only [powers]
  by_cases hl : (fun _ => Pair.left) = x
  · by_cases hr : (fun _ => Pair.right) = x
    · rw [show a = 0 by by_contra ha; exact hcon.1 ha hl.symm,
        show b = 0 by by_contra hb; exact hcon.2 hb hr.symm]
      simp
    · rw [show a = 0 by by_contra ha; exact hcon.1 ha hl.symm, h0 _ hr]
      simp
  · by_cases hr : (fun _ => Pair.right) = x
    · rw [show b = 0 by by_contra hb; exact hcon.2 hb hr.symm, h0 _ hl]
      simp
    · rw [h0 _ hl, h0 _ hr]
      simp

/-- The value `1` at one pair of points. -/
def atPair (y : Fin 2 → Pair) : Kernel fields 2 :=
  fun x α => if x = y ∧ α = (fun _ => 0) then 1 else 0

theorem kernelIntegral_atPair (P : Kernel fields 2) (y : Fin 2 → Pair) :
    kernelIntegral Measure.count P (atPair y) = P y fun _ => 0 := by
  have h : ∀ a b, ∑ α, P ![a, b] α * atPair y ![a, b] α =
      if ![a, b] = y then P y fun _ => 0 else 0 := fun a b => by
    split_ifs with h
    · rw [h, Finset.sum_eq_single (fun _ => 0)] <;> simp +contextual [atPair]
    · simp [atPair, h]
  rw [kernelIntegral]
  simp only [integral_count]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h _ _) (h _ _))
    (congrArg₂ (· + ·) (h _ _) (h _ _))).trans ?_
  rw [show y = ![y 0, y 1] from funext fun i => by fin_cases i <;> rfl]
  cases y 0 <;> cases y 1 <;> simp

/-- The propagators see the value of a parametrix at an antifield on the left alone. -/
theorem propagator_leftLowering (Φ : Parametrix leftLowering) (t : Kernel fields 2) :
    propagator Φ t = 1 / 2 * ∑ i, Φ.1 (applyAt 1 (pointOp fun x => (leftMatrix x).transpose) i t) := by
  have h : (formalTranspose leftLowering.exists_isTranspose_op).1 =
      pointOp fun x => (leftMatrix x).transpose := funext (transpose_pointOp leftMatrix)
  rw [propagator, h]

theorem propagator_right (Φ : Parametrix leftLowering) :
    propagator Φ (atPair fun _ => .right) = 0 := by
  rw [propagator_leftLowering]
  have h : ∀ i, applyAt 1 (pointOp fun x => (leftMatrix x).transpose) i
      (atPair fun _ => .right) = 0 := fun i => by
    funext x α
    have hx : leftMatrix (x i) = 0 ∨ Function.update x i (x i) ≠ fun _ => .right := by
      rw [Function.update_eq_self]
      cases hi : x i
      · exact .inr fun h => by simp [h] at hi
      · exact .inl rfl
    obtain hx | hx := hx
    · simp [applyAt, pointOp, hx]
    · simp only [applyAt, pointOp, atPair, hx, false_and, if_false]
      simp [Matrix.mulVec, dotProduct]
  simp only [h]
  simp [apply_zero Φ.2.isDistribution]

/-- The propagator between the two points. -/
def drift (Φ : Parametrix leftLowering) : ℝ :=
  (propagator Φ (atPair ![.left, .right]) + propagator Φ (atPair ![.right, .left])) / 2

section Difference

variable {Φ Ψ : Parametrix leftLowering} {P : Kernel fields 2} (h : IsPropagatorDifference Φ Ψ P)
include h

theorem apply_right_eq_zero : P (fun _ => .right) (fun _ => 0) = 0 := by
  rw [← kernelIntegral_atPair P, ← h.2 _ (isTestKernel _), propagator_right, propagator_right,
    sub_zero]

theorem drift_sub : drift Ψ - drift Φ =
    (P ![.left, .right] (fun _ => 0) + P ![.right, .left] fun _ => 0) / 2 := by
  rw [← kernelIntegral_atPair P, ← kernelIntegral_atPair P, ← h.2 _ (isTestKernel _),
    ← h.2 _ (isTestKernel _), drift, drift]
  ring

end Difference

/-- A contraction with the powers of `φ(right)` that leaves one derivative on each factor. -/
theorem tensor_powers {k l : ℕ} (a b c : ℝ) (s : Kernel fields (k + l)) :
    tensor (powers 0 a : Functional fields k) (powers b c : Functional fields l) s =
      a * b * s (Fin.append (fun _ => .right) fun _ => .left) (fun _ => 0) +
        a * c * s (fun _ => .right) fun _ => 0 := by
  have h0 : (Fin.append (fun _ : Fin k => (0 : Fin 2)) fun _ : Fin l => 0) = fun _ => 0 :=
    funext fun i => Fin.addCases (fun j => by simp) (fun j => by simp) i
  have h1 : (Fin.append (fun _ : Fin k => Pair.right) fun _ : Fin l => Pair.right) =
      fun _ => .right := funext fun i => Fin.addCases (fun j => by simp) (fun j => by simp) i
  simp only [tensor, powers, h0, h1]
  simp [FieldBundle.wordDegree]
  ring

theorem crossContract_right {P : Kernel fields 2} (hP : P (fun _ => .right) (fun _ => 0) = 0)
    {k l : ℕ} (a c : ℝ) :
    crossContract P (powers 0 a : Functional fields (1 + k)) (powers 0 c : Functional fields (1 + l)) =
      0 := by
  funext w
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun π _ => ?_)
  rw [tensor_powers]
  have h : koszulSign (E := fields) π (fun _ => 0) = 1 :=
    Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => by simp
  simp only [reindex, castKernel, insertKernel, Function.comp_def, hP]
  simp

open scoped Classical in
theorem crossings_square_linear : ((shuffles (1 + 1) (1 + 0)).filter
    fun π : Equiv.Perm (Fin (1 + 1 + (1 + 0))) =>
      ¬((π ⟨0, by omega⟩ : ℕ) < 1 + 1 ↔ (π ⟨1, by omega⟩ : ℕ) < 1 + 1)) =
    {(finRotate 3).symm, Equiv.swap 1 2} := by
  simp only [shuffles, StrictMono]
  decide

theorem crossContract_left (P : Kernel fields 2) (a b c : ℝ) (w : Kernel fields 1)
    (hP : P (fun _ => .right) (fun _ => 0) = 0) :
    crossContract P (powers 0 a : Functional fields (1 + 1)) (powers b c : Functional fields (1 + 0)) w =
      a * b * ((P ![.left, .right] (fun _ => 0) + P ![.right, .left] fun _ => 0) / 2) *
        w (fun _ => .right) fun _ => 0 := by
  have h : ∀ π : Equiv.Perm (Fin 3), koszulSign (E := fields) π (fun _ => 0) = 1 := fun π =>
    Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => by simp
  simp only [crossContract]
  rw [crossings_square_linear, Finset.sum_pair (by decide), tensor_powers, tensor_powers]
  simp only [reindex, castKernel, insertKernel, Function.comp_def, hP, h]
  have e1 : (fun i : Fin 2 => Fin.append (fun _ : Fin (1 + 1) => Pair.right)
      (fun _ : Fin (1 + 0) => Pair.left) ((finRotate 3).symm
        (Fin.cast (by omega) (Fin.castAdd (1 + 0) i)))) = ![.left, .right] := by decide
  have e2 : (fun i : Fin (1 + 0) => Fin.append (fun _ : Fin (1 + 1) => Pair.right)
      (fun _ : Fin (1 + 0) => Pair.left) ((finRotate 3).symm
        (Fin.cast (by omega) (Fin.natAdd 2 i)))) = fun _ => .right := by decide
  have e3 : (fun i : Fin 2 => Fin.append (fun _ : Fin (1 + 1) => Pair.right)
      (fun _ : Fin (1 + 0) => Pair.left) (Equiv.swap (1 : Fin 3) 2
        (Fin.cast (by omega) (Fin.castAdd (1 + 0) i)))) = ![.right, .left] := by decide
  have e4 : (fun i : Fin (1 + 0) => Fin.append (fun _ : Fin (1 + 1) => Pair.right)
      (fun _ : Fin (1 + 0) => Pair.left) (Equiv.swap (1 : Fin 3) 2
        (Fin.cast (by omega) (Fin.natAdd 2 i)))) = fun _ => .right := by decide
  rw [e1, e2, e3, e4]
  ring

/-- The mass term `ħ φ(right)²`. -/
def mass : Series fields :=
  fun i k => powers 0 (if i = 1 ∧ k = 2 then 1 else 0)

/-- The series `φ(left) + ħ c φ(right)`. -/
def drifted (c : ℝ) : Series fields :=
  fun i k => powers (if i = 0 ∧ k = 1 then 1 else 0) (if i = 1 ∧ k = 1 then c else 0)

theorem isInteraction_mass : IsInteraction mass where
  isDistribution _ _ := isDistribution_powers _ _
  isSymmetric _ _ := isSymmetric_powers _ _
  isOfDegree _ _ := isOfDegree_powers _ _
  hasProperSupport _ _ := hasProperSupport _
  apply_zero _ := by simp [mass, powers_zero]
  apply_of_lt _ _ := by simp [mass, powers_zero]

theorem seriesCross_mass {P : Kernel fields 2} (hP : P (fun _ => .right) (fun _ => 0) = 0) :
    seriesCross P mass mass = 0 := by
  funext i m w
  simp [seriesCross, jetCross, mass, crossContract_right hP, castFunctional]

theorem hbarShift_mass (P : Kernel fields 2) (i : ℕ) {m : ℕ} (hm : 0 < m) (w : Kernel fields m) :
    hbarShift (fun _ => contract P) mass i m w = 0 := by
  rcases i with _ | i
  · rfl
  · simp [hbarShift, contract, mass, powers, hm.ne']

theorem crossContract_zero (P : Kernel fields 2) {k l : ℕ} (b c : ℝ) :
    crossContract P (powers 0 0 : Functional fields (1 + k))
      (powers b c : Functional fields (1 + l)) = 0 := by
  funext w
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun π _ => ?_)
  rw [tensor_powers]
  simp

theorem seriesCross_drifted {P : Kernel fields 2} (hP : P (fun _ => .right) (fun _ => 0) = 0)
    (c : ℝ) (i m : ℕ) (w : Kernel fields m) : seriesCross P mass (drifted c) i m w =
      (if i = 1 ∧ m = 1 then (P ![.left, .right] (fun _ => 0) + P ![.right, .left] fun _ => 0) / 2
        else 0) * w (fun _ => .right) fun _ => 0 := by
  have key : ∀ q ∈ antidiagonal i, ∀ p : antidiagonal m, ¬(q = (1, 0) ∧ p.1 = (1, 0)) →
      castFunctional (Finset.mem_antidiagonal.mp p.2)
        (crossContract P (mass q.1 (1 + p.1.1)) (drifted c q.2 (1 + p.1.2))) = 0 := by
    intro q hq p h
    have h0 : crossContract P (mass q.1 (1 + p.1.1)) (drifted c q.2 (1 + p.1.2)) = 0 := by
      by_cases h1 : q.1 = 1 ∧ 1 + p.1.1 = 2
      · have h2 : ¬(q.2 = 0 ∧ 1 + p.1.2 = 1) := fun h2 =>
          h ⟨Prod.ext h1.1 h2.1, Prod.ext (by omega) (by omega)⟩
        simp only [mass, drifted, if_neg h2]
        exact crossContract_right hP _ _
      · simp only [mass, if_neg h1]
        exact crossContract_zero P _ _
    rw [h0]
    rfl
  simp only [seriesCross, Finset.sum_apply, jetCross]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [Finset.sum_eq_single (1, 0), Finset.sum_eq_single ⟨(1, 0), by simp⟩]
    · refine (crossContract_left P 1 1 0 w hP).trans ?_
      ring
    · intro p _ hp
      rw [key (1, 0) (by simp) p fun h => hp (Subtype.ext h.2)]
      rfl
    · exact fun h => absurd (Finset.mem_univ _) h
    · intro q hq hq'
      exact Finset.sum_eq_zero fun p _ => by rw [key q hq p fun h => hq' h.1]; rfl
    · exact fun h => absurd (by simp) h
  · rw [zero_mul]
    refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun p _ => ?_
    rw [key q hq p fun h' => h ?_]
    · rfl
    · have h1 := Finset.mem_antidiagonal.mp hq
      have h2 := Finset.mem_antidiagonal.mp p.2
      rw [h'.1] at h1
      rw [h'.2] at h2
      exact ⟨h1.symm, h2.symm⟩

/-- The mass term quantises the theory. -/
abbrev massQuantisation : Quantisation leftLowering where
  interaction _ := mass
  isInteraction _ := isInteraction_mass
  exists_firstDerivative _ i k := by
    refine ⟨fun x c => if x = .right ∧ c = (0 : Fin 2) then
      powers 0 (if i = 1 ∧ 1 + k = 2 then 1 else 0) else 0, fun x c => ?_,
      fun _ _ _ => contMDiff_of_pair _, fun s _ => ?_⟩
    · dsimp only
      split_ifs
      exacts [isDistribution_powers _ _, isDistribution_powers _ _, isDistribution_zero]
    · have h0 : (Fin.append ![(0 : Fin 2)] fun _ : Fin k => 0) = fun _ => 0 :=
        funext fun i => Fin.addCases (fun j => by simp) (fun j => by simp) i
      have h1 : (Fin.append ![Pair.right] fun _ : Fin k => Pair.right) = fun _ => .right :=
        funext fun i => Fin.addCases (fun j => by simp) (fun j => by simp) i
      rw [integral_count]
      simp [Fin.sum_univ_two, mass, powers, sliceFirst, h0, h1]
  isRGFlow _ _ P hP := ⟨fun _ => mass, rfl, rfl, fun _ => isInteraction_mass, fun i m hm w _ t => by
    rw [hbarShift_mass P i hm, seriesCross_mass (apply_right_eq_zero hP)]
    simpa using hasDerivAt_const t (mass i m w)⟩
  master_equation Φ K hK i m hm w _ := by
    have hK0 : K (fun _ => .right) (fun _ => 0) = 0 := by
      rw [← kernelIntegral_atPair K, ← hK.2 _ (isTestKernel _)]
      have h : ∀ j, applyAt 1 (formalTranspose theory.exists_isTranspose_differential).1 j
          (atPair fun _ => .right) = 0 := fun j => by
        funext x α
        simp [applyAt, transpose_zero]
      simp only [h]
      have h0 : propagator Φ 0 = 0 := by
        rw [propagator_leftLowering]
        have h : ∀ j, applyAt 1 (pointOp fun x => (leftMatrix x).transpose) j
            (0 : Kernel fields 2) = 0 := fun j => by
          funext x α
          simp [applyAt, pointOp, Matrix.mulVec, dotProduct]
        simp [h, apply_zero Φ.2.isDistribution]
      rw [h0, diagonalIntegral, integral_count]
      simp [Fin.sum_univ_two, atPair, funext_iff]
    rw [regularisedBracket, seriesCross_mass hK0]
    have h1 : hbarShift (fun _ => bvLaplacian K) mass i m w = 0 := by
      rcases i with _ | i
      · rfl
      · simp [hbarShift, bvLaplacian, contract, mass, powers, hm.ne']
    rw [h1]
    simp [opDerivation, mass, powers, applyAt]
  locality i k W hW := ⟨Set.univ, ⟨isOpen_univ, fun _ => trivial⟩, fun _ _ x hx => by
    obtain ⟨h, rfl⟩ | ⟨-, rfl⟩ := distSupport_powers _ _ hx
    exacts [(h rfl).elim, hW.2 _]⟩
  tendsto_interaction _ _ _ k w _ := by
    simp [mass, powers]

theorem isObservableFlow_drifted {Φ Ψ : Parametrix leftLowering} {P : Kernel fields 2}
    (hP : IsPropagatorDifference Φ Ψ P) :
    IsObservableFlow P mass (drifted (drift Φ)) (drifted (drift Ψ)) := by
  refine ⟨fun _ => mass, fun t => drifted (drift Φ + t * (drift Ψ - drift Φ)), rfl,
    fun _ => isInteraction_mass, fun _ _ _ _ => by simp, by simp, fun _ _ _ =>
    ⟨isDistribution_powers _ _, isSymmetric_powers _ _, hasCompactSupportIn _⟩,
    fun i m hm w _ t => ?_, fun i m w _ t => ?_⟩
  · rw [hbarShift_mass P i hm, seriesCross_mass (apply_right_eq_zero hP)]
    simpa using hasDerivAt_const t (mass i m w)
  · have h0 : hbarShift (fun _ => contract P) (drifted (drift Φ + t * (drift Ψ - drift Φ))) i m w =
        0 := by
      rcases i with _ | i
      · rfl
      · simp [hbarShift, contract, drifted, powers, show 2 + m ≠ 1 by omega]
    rw [h0, zero_add, seriesCross_drifted (apply_right_eq_zero hP), ← drift_sub hP]
    by_cases h : i = 1 ∧ m = 1
    · simp only [drifted, powers, h]
      simpa using (((hasDerivAt_id t).mul_const (drift Ψ - drift Φ)).const_add
        (drift Φ)).mul_const (w (fun _ => .right) fun _ => 0)
    · simp only [drifted, h, if_false, zero_mul]
      exact hasDerivAt_const t _

/-- At the scales within the diagonal no propagator joins the points. -/
theorem drift_eq_zero {Φ : Parametrix leftLowering} (h : Φ.IsWithin {x | x 0 = x 1}) :
    drift Φ = 0 := by
  have key : ∀ y : Fin 2 → Pair, y 0 ≠ y 1 → propagator Φ (atPair y) = 0 := fun y hy => by
    rw [propagator_leftLowering]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    refine Φ.2.isDistribution.apply_of_disjoint _ (isAdmissible _ _)
      (Set.disjoint_left.2 fun x hx hx' => hy ?_)
    have hxy : x = y := by
      by_contra hne
      refine (isClosed_discrete _).closure_eq.subset hx (funext fun α => ?_)
      simp [applyAt, pointOp, Function.update_eq_self, atPair, hne, Matrix.mulVec, dotProduct]
    exact hxy ▸ h hx'
  rw [drift, key _ (by simp), key _ (by simp)]
  simp

/-- The value of the field at the left point is an observable on that point. -/
theorem isObservable_drifted :
    massQuantisation.IsObservable {.left} 0 fun Φ => drifted (drift Φ) where
  isOpen := isOpen_discrete _
  isDistribution _ _ _ := isDistribution_powers _ _
  isSymmetric _ _ _ := isSymmetric_powers _ _
  isOfDegree _ _ _ := isOfDegree_powers _ _
  hasCompactSupportIn _ _ _ := hasCompactSupportIn _
  isObservableFlow _ _ _ := isObservableFlow_drifted
  support i k := ⟨{.left}, subset_rfl, isCompact_singleton, {x | x 0 = x 1},
    ⟨isOpen_discrete _, fun _ => rfl⟩, fun Φ hΦ x hx => by
      simp only [drift_eq_zero hΦ, drifted, ite_self] at hx
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := distSupport_powers _ _ hx
      exacts [fun _ _ => rfl, (h rfl).elim]⟩

theorem isParametrix_cross_leftLowering (c : ℝ) : IsParametrix leftLowering (cross c) where
  isDistribution := (isParametrix_cross c).isDistribution
  isSymmetric := (isParametrix_cross c).isSymmetric
  isOfDegree := (isParametrix_cross c).isOfDegree
  hasProperSupport := (isParametrix_cross c).hasProperSupport
  closed := (isParametrix_cross c).closed
  exists_smooth := by
    obtain ⟨k, hk, h⟩ := isParametrix_zero.exists_smooth
    refine ⟨k, hk, fun t ht => (congrArg (· - _) ?_).trans (h t ht)⟩
    show cross c (applyAt 0 (transpose (E := fields) Measure.count leftLowering.laplacian) 0 t) = 0
    rw [show leftLowering.laplacian = (0 : FieldOp fields) by
      funext u x
      simp [GaugeFixing.laplacian, pointOp], cross_apply]
    simp [applyAt, transpose_zero]

/-- A scale whose propagator joins the two points. -/
theorem exists_drift_eq_one : ∃ Φ : Parametrix leftLowering, drift Φ = 1 := by
  refine ⟨⟨cross 2, isParametrix_cross_leftLowering 2⟩, ?_⟩
  simp only [drift, propagator_leftLowering, Fin.sum_univ_two, cross_apply, applyAt, pointOp,
    Matrix.mulVec, dotProduct]
  have h1 : Function.update (![1, 0] : Fin 2 → Fin 2) 0 0 = fun _ => 0 := by decide
  have h2 : Function.update (![0, 1] : Fin 2 → Fin 2) 1 0 = fun _ => 0 := by decide
  have h3 : Function.update ![Pair.right, Pair.left] 1 Pair.left ≠ ![.left, .right] := by decide
  have h4 : Function.update ![Pair.left, Pair.right] 0 Pair.left ≠ ![.right, .left] := by decide
  have h5 : (Finset.univ.filter fun x : Fin 2 => x = 0) = {0} := by decide
  simp [atPair, leftMatrix, Matrix.transpose_apply, h1, h2, h3, h4, h5]

theorem right_mem_distSupport : (fun _ => .right) ∈ distSupport (powers 0 1 : Functional fields 1) :=
  fun W _ hW => by
    refine ⟨fun y α => if y = (fun _ => .right) ∧ α = (fun _ => 0) then 1 else 0, isTestKernel _,
      closure_minimal (fun y hy => ?_) (isClosed_discrete W), ?_⟩
    · by_contra hn
      exact hy (funext fun β => if_neg fun h : _ ∧ _ => hn (by rwa [h.1]))
    · simp [powers]

end

end BVTheory.FreePair
