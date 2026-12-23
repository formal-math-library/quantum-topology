import Canon.KZ.FormalEquation
import Canon.KZ.ArrangementEquation
import Canon.Lemmas.RingTheory.GradedCompletionDeriv
import Canon.Topology.Knot.Kontsevich.KZOneForm.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Tests for the formal Knizhnik–Zamolodchikov equation

* The chords: the diagrams `u_jk` of the completed algebra are symmetric in the two strands, are
  not zero, have degree one and satisfy the two relations of the algebra of horizontal chord
  diagrams.
* The form: its values on two and three strands, its value on the line `(0, z, 1)`, which is the
  form `A dz / z + B dz / (z - 1)` of the reduced equation; it vanishes on one strand and on the
  diagonal direction, does not change under translations, scales with the inverse of the
  factor, and is the combination of the Knizhnik–Zamolodchikov forms `ω_jk`.
* The equation: the function zero is a solution, the constant function `1` on two strands is
  not; on one strand the constant functions are solutions; a solution restricts to open subsets
  and extends to unions, and on the whole space `X` of the points with distinct coordinates it
  is a function that satisfies the equation at every point; solutions form a vector space and
  are stable under multiplication by a constant on the right; the term of degree zero of a
  solution has the differential zero, the term of degree one has the differential `ω` where
  the term of degree zero is `1`; on two strands the function
  `exp (log (z_0 - z_1) u / (2 π i))` is a solution where the logarithm is defined, and the
  same function without the factor `(2 π i)⁻¹` is not.
* The arrangement of the diagonals: the formal equation is the Knizhnik–Zamolodchikov equation
  `KZ.IsArrangementSolutionOn` of the hyperplanes `z_j = z_k`, `j < k`, with the functions
  `z_j - z_k` and the elements `u_jk / (2 π i)`.
-/

namespace KZ

namespace FormalEquationSanity

open ChordDiagram GradedCompletion

variable {n : ℕ}

/-! ### The chords -/

/-- The term of degree `d` of the chord `u_jk` is the generator `u_jk` for `d = 1` and zero
otherwise. -/
theorem component_completedChord (j k : Fin n) (h : j ≠ k) (d : ℕ) :
    component (HorizontalAlgebra.gradedPart ℂ n) d (IsFormalSolutionOn.chord n j k h) =
      if d = 1 then HorizontalAlgebra.chord ℂ j k h else 0 :=
  component_ofHomogeneous _ _ _

/-- The chord `u_jk` is the chord `u_kj`. -/
theorem completedChord_comm (j k : Fin n) (h : j ≠ k) :
    IsFormalSolutionOn.chord n j k h = IsFormalSolutionOn.chord n k j h.symm := by
  ext d
  rw [component_completedChord, component_completedChord, HorizontalAlgebra.chord_comm]

/-- No chord is zero. -/
theorem completedChord_ne_zero (j k : Fin n) (h : j ≠ k) :
    IsFormalSolutionOn.chord n j k h ≠ 0 := by
  intro h0
  have h1 := congrArg (component (HorizontalAlgebra.gradedPart ℂ n) 1) h0
  rw [component_completedChord, if_pos rfl, map_zero] at h1
  exact HorizontalAlgebra.ι_ne_zero _ h1

/-- The chord `u_jk` commutes with `u_jl + u_kl`, for three distinct strands. -/
theorem completedChord_mul_add (j k l : Fin n) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    IsFormalSolutionOn.chord n j k hjk *
        (IsFormalSolutionOn.chord n j l hjl + IsFormalSolutionOn.chord n k l hkl) =
      (IsFormalSolutionOn.chord n j l hjl + IsFormalSolutionOn.chord n k l hkl) *
        IsFormalSolutionOn.chord n j k hjk := by
  ext d
  cases d with
  | zero =>
    rw [add_mul]
    unfold IsFormalSolutionOn.chord
    rw [component_zero_ofHomogeneous_one_mul, map_add, component_zero_ofHomogeneous_one_mul,
      component_zero_ofHomogeneous_one_mul, add_zero]
  | succ d =>
    rw [add_mul, map_add]
    unfold IsFormalSolutionOn.chord
    rw [component_succ_ofHomogeneous_one_mul, component_succ_ofHomogeneous_one_mul,
      component_succ_ofHomogeneous_one_mul, map_add, component_ofHomogeneous,
      component_ofHomogeneous, component_ofHomogeneous]
    split_ifs with hd
    · rw [← add_mul]
      exact HorizontalAlgebra.chord_mul_add j k l hjk hjl hkl
    · simp

/-- The chords `u_jk` and `u_lm` commute, for four distinct strands. -/
theorem completedChord_mul_comm (j k l m : Fin n) (hjk : j ≠ k) (hlm : l ≠ m) (hjl : j ≠ l)
    (hjm : j ≠ m) (hkl : k ≠ l) (hkm : k ≠ m) :
    IsFormalSolutionOn.chord n j k hjk * IsFormalSolutionOn.chord n l m hlm =
      IsFormalSolutionOn.chord n l m hlm * IsFormalSolutionOn.chord n j k hjk := by
  ext d
  cases d with
  | zero =>
    unfold IsFormalSolutionOn.chord
    rw [component_zero_ofHomogeneous_one_mul, component_zero_ofHomogeneous_one_mul]
  | succ d =>
    unfold IsFormalSolutionOn.chord
    rw [component_succ_ofHomogeneous_one_mul, component_succ_ofHomogeneous_one_mul,
      component_ofHomogeneous, component_ofHomogeneous]
    split_ifs with hd
    · exact HorizontalAlgebra.chord_mul_chord_of_disjoint j k l m hjk hlm hjl hjm hkl hkm
    · simp

/-! ### The form -/

/-- The value of the form at the point `z` on the tangent vector `v`. -/
theorem formalForm_apply (z v : Fin n → ℂ) :
    IsFormalSolutionOn.form n z v = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ∑ j : Fin n, ∑ k : Fin n,
        if h : j < k then ((v j - v k) / (z j - z k)) • IsFormalSolutionOn.chord n j k (ne_of_lt h)
        else 0 := by
  unfold IsFormalSolutionOn.form
  rw [LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.proj_apply, LinearMap.proj_apply, smul_eq_mul, div_eq_inv_mul]
  · rfl

/-- On two strands the form is `(2 π i)⁻¹ ((dz_0 - dz_1) / (z_0 - z_1)) u_01`. -/
theorem formalForm_two (z v : Fin 2 → ℂ) :
    IsFormalSolutionOn.form 2 z v =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((v 0 - v 1) / (z 0 - z 1))) •
        IsFormalSolutionOn.chord 2 0 1 (by decide) := by
  rw [formalForm_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    dif_neg (by decide), dif_pos (by decide), dif_neg (by decide), dif_neg (by decide),
    zero_add, add_zero, add_zero, smul_smul]

/-- On three strands the form has one term for each of the chords `u_01`, `u_02`, `u_12`. -/
theorem formalForm_three (z v : Fin 3 → ℂ) :
    IsFormalSolutionOn.form 3 z v = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      (((v 0 - v 1) / (z 0 - z 1)) • IsFormalSolutionOn.chord 3 0 1 (by decide) +
        ((v 0 - v 2) / (z 0 - z 2)) • IsFormalSolutionOn.chord 3 0 2 (by decide) +
        ((v 1 - v 2) / (z 1 - z 2)) • IsFormalSolutionOn.chord 3 1 2 (by decide)) := by
  rw [formalForm_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three, dif_neg (by decide), dif_pos (by decide), dif_pos (by decide),
    dif_neg (by decide), dif_neg (by decide), dif_pos (by decide), dif_neg (by decide),
    dif_neg (by decide), dif_neg (by decide)]
  congr 1
  abel

/-- On the line of the points `(0, z, 1)` of three strands the form is
`(2 π i)⁻¹ (u_01 dz / z + u_12 dz / (z - 1))`, the form of the reduced equation with
`A = u_01 / (2 π i)` and `B = u_12 / (2 π i)`. -/
theorem formalForm_three_line (z v : ℂ) :
    IsFormalSolutionOn.form 3 ![0, z, 1] ![0, v, 0] = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ((v / z) • IsFormalSolutionOn.chord 3 0 1 (by decide) +
        (v / (z - 1)) • IsFormalSolutionOn.chord 3 1 2 (by decide)) := by
  rw [formalForm_three]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, sub_zero, zero_sub, sub_self, zero_div, zero_smul, add_zero, neg_div_neg_eq]

/-- On one strand the form is zero. -/
theorem formalForm_one (z : Fin 1 → ℂ) : IsFormalSolutionOn.form 1 z = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [formalForm_apply, Fin.sum_univ_one, Fin.sum_univ_one, dif_neg (by decide), smul_zero,
    LinearMap.zero_apply]

/-- The form vanishes on the diagonal direction, the tangent vectors with equal coordinates. -/
theorem formalForm_const (z : Fin n → ℂ) (c : ℂ) :
    IsFormalSolutionOn.form n z (fun _ => c) = 0 := by
  rw [formalForm_apply]
  simp

/-- The form does not change when the point is translated along the diagonal. -/
theorem formalForm_add_const (z : Fin n → ℂ) (c : ℂ) :
    IsFormalSolutionOn.form n (fun i => z i + c) = IsFormalSolutionOn.form n z := by
  refine LinearMap.ext fun v => ?_
  rw [formalForm_apply, formalForm_apply]
  simp

/-- The form at the point `c z` is the form at `z` divided by `c`. -/
theorem formalForm_smul (z : Fin n → ℂ) (c : ℂ) :
    IsFormalSolutionOn.form n (c • z) = c⁻¹ • IsFormalSolutionOn.form n z := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.smul_apply, formalForm_apply, formalForm_apply, smul_smul c⁻¹, mul_comm c⁻¹,
    ← smul_smul]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [smul_smul]
    congr 1
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, div_eq_mul_inv,
      mul_inv, div_eq_mul_inv]
    ring
  · rw [smul_zero]

/-- At a point with pairwise distinct coordinates, the value of the form on the vector of the
point itself is the sum of all the chords, divided by `2 π i`. -/
theorem formalForm_self (z : Fin n → ℂ) (hz : Function.Injective z) :
    IsFormalSolutionOn.form n z z = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ∑ j : Fin n, ∑ k : Fin n,
        if h : j < k then IsFormalSolutionOn.chord n j k (ne_of_lt h) else 0 := by
  rw [formalForm_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [div_self (sub_ne_zero.mpr fun hjk => (ne_of_lt h) (hz hjk)), one_smul]
  · rfl

/-- The values of the form are homogeneous of degree one. -/
theorem component_formalForm (z v : Fin n → ℂ) {d : ℕ} (hd : d ≠ 1) :
    component (HorizontalAlgebra.gradedPart ℂ n) d (IsFormalSolutionOn.form n z v) = 0 := by
  rw [formalForm_apply, map_smul, map_sum]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs with h
  · rw [map_smul, component_completedChord, if_neg hd, smul_zero]
  · rw [map_zero]

/-- The form is the combination `(2 π i)⁻¹ ∑_{j < k} ω_jk u_jk` of the
Knizhnik–Zamolodchikov forms `ω_jk = d log (z_j - z_k)` on the configuration space. -/
theorem formalForm_eq_sum_oneForm (z : KnizhnikZamolodchikov.configurationSpace n)
    (v : Fin n → ℂ) :
    IsFormalSolutionOn.form n z.1 v = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ∑ j : Fin n, ∑ k : Fin n,
        if h : j < k then
          KnizhnikZamolodchikov.oneForm j k (ne_of_lt h) z v •
            IsFormalSolutionOn.chord n j k (ne_of_lt h)
        else 0 := by
  rw [formalForm_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · congr 1
    simp [KnizhnikZamolodchikov.oneForm, div_eq_inv_mul]
  · rfl

/-- On two strands the form is not zero at a point with distinct coordinates. -/
theorem formalForm_two_ne_zero (z : Fin 2 → ℂ) (hz : z 0 ≠ z 1) :
    IsFormalSolutionOn.form 2 z ![1, 0] ≠ 0 := by
  rw [formalForm_two]
  refine smul_ne_zero (mul_ne_zero (inv_ne_zero ?_) ?_) (completedChord_ne_zero _ _ _)
  · exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  · simp [sub_ne_zero.mpr hz]

/-! ### The equation -/

variable {U V : Set (Fin n → ℂ)}
  {I J : (Fin n → ℂ) → GradedCompletion (HorizontalAlgebra.gradedPart ℂ n)}

/-- The function zero is a solution on every open set of points with distinct coordinates. -/
theorem isFormalSolutionOn_zero (hU : IsOpen U) (hX : ∀ z ∈ U, Function.Injective z) :
    IsFormalSolutionOn n U fun _ => 0 := by
  refine ⟨hU, hX, fun z _ d φ => ?_⟩
  simp only [map_zero]
  refine (hasFDerivAt_const (0 : ℂ) z).congr_fderiv ?_
  ext v
  simp

/-- A solution on `U` is a solution on every open subset of `U`. -/
theorem mono (h : IsFormalSolutionOn n U I) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsFormalSolutionOn n V I :=
  ⟨hV, fun z hz => h.2.1 z (hVU hz), fun z hz => h.2.2 z (hVU hz)⟩

/-- The set on which a function is a solution lies in the space `X` of the points with pairwise
distinct coordinates. -/
theorem subset_configurationSpace (h : IsFormalSolutionOn n U I) :
    U ⊆ KnizhnikZamolodchikov.configurationSpace n :=
  fun z hz =>
    (KnizhnikZamolodchikov.OneFormSanity.mem_configurationSpace_iff_injective z).mpr (h.2.1 z hz)

/-- On the space `X` of all the points with pairwise distinct coordinates, the domain of the
source, a function is a solution exactly when it satisfies the equation `dI = ω · I` at every
point of `X`. -/
theorem isFormalSolutionOn_configurationSpace_iff :
    IsFormalSolutionOn n (KnizhnikZamolodchikov.configurationSpace n) I ↔
      ∀ z ∈ KnizhnikZamolodchikov.configurationSpace n,
        ∀ (d : ℕ) (φ : Module.Dual ℂ (HorizontalAlgebra ℂ n)),
          HasFDerivAt
            (fun w => φ (component (HorizontalAlgebra.gradedPart ℂ n) d (I w)))
            (LinearMap.toContinuousLinearMap
              (φ ∘ₗ component (HorizontalAlgebra.gradedPart ℂ n) d ∘ₗ
                LinearMap.mulRight ℂ (I z) ∘ₗ IsFormalSolutionOn.form n z)) z :=
  ⟨fun h => h.2.2, fun h =>
    ⟨KnizhnikZamolodchikov.OneFormSanity.isOpen_configurationSpace n, fun z hz =>
      (KnizhnikZamolodchikov.OneFormSanity.mem_configurationSpace_iff_injective z).mp hz, h⟩⟩

/-- A function that is a solution on two sets is a solution on their union. -/
theorem union (hU : IsFormalSolutionOn n U I) (hV : IsFormalSolutionOn n V I) :
    IsFormalSolutionOn n (U ∪ V) I :=
  ⟨hU.1.union hV.1, fun z hz => hz.elim (hU.2.1 z) (hV.2.1 z),
    fun z hz => hz.elim (hU.2.2 z) (hV.2.2 z)⟩

/-- There is no solution on a set that contains a point with two equal coordinates, where the
form is not defined. -/
theorem not_isFormalSolutionOn_of_not_injective {z : Fin n → ℂ} (hz : z ∈ U)
    (h : ¬ Function.Injective z) : ¬ IsFormalSolutionOn n U I :=
  fun hI => h (hI.2.1 z hz)

/-- On two strands the function zero is not a solution on the whole of `ℂ²`, which contains the
diagonal. -/
theorem not_isFormalSolutionOn_univ :
    ¬ IsFormalSolutionOn 2 Set.univ
      fun _ => (0 : GradedCompletion (HorizontalAlgebra.gradedPart ℂ 2)) :=
  not_isFormalSolutionOn_of_not_injective (z := fun _ => 0) (Set.mem_univ _) fun h =>
    absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- The function zero is not a solution on a one-point set, which is not open. -/
theorem not_isFormalSolutionOn_singleton (z : Fin 2 → ℂ) :
    ¬ IsFormalSolutionOn 2 {z}
      fun _ => (0 : GradedCompletion (HorizontalAlgebra.gradedPart ℂ 2)) :=
  fun h => not_isOpen_singleton z h.1

/-- On one strand the constant functions are solutions on every open set. -/
theorem isFormalSolutionOn_one_const {U : Set (Fin 1 → ℂ)} (hU : IsOpen U)
    (c : GradedCompletion (HorizontalAlgebra.gradedPart ℂ 1)) :
    IsFormalSolutionOn 1 U fun _ => c := by
  refine ⟨hU, fun z _ => Function.injective_of_subsingleton z, fun z _ d φ => ?_⟩
  refine (hasFDerivAt_const _ z).congr_fderiv ?_
  ext v
  simp [formalForm_one]

/-- Without strands, outside the source's `n ≥ 1`, every function is a solution. -/
theorem isFormalSolutionOn_zero_strands (U : Set (Fin 0 → ℂ))
    (I : (Fin 0 → ℂ) → GradedCompletion (HorizontalAlgebra.gradedPart ℂ 0)) :
    IsFormalSolutionOn 0 U I :=
  ⟨isOpen_discrete U, fun z _ => Function.injective_of_subsingleton z, fun z _ _ _ =>
    (hasFDerivAt_of_subsingleton _ z).congr_fderiv (Subsingleton.elim _ _)⟩

/-- The sum of two solutions is a solution. -/
theorem add (hI : IsFormalSolutionOn n U I) (hJ : IsFormalSolutionOn n U J) :
    IsFormalSolutionOn n U fun z => I z + J z := by
  refine ⟨hI.1, hI.2.1, fun z hz d φ => ?_⟩
  simp only [map_add]
  refine ((hI.2.2 z hz d φ).add (hJ.2.2 z hz d φ)).congr_fderiv ?_
  ext v
  simp [mul_add]

/-- A scalar multiple of a solution is a solution. -/
theorem smul (hI : IsFormalSolutionOn n U I) (c : ℂ) :
    IsFormalSolutionOn n U fun z => c • I z := by
  refine ⟨hI.1, hI.2.1, fun z hz d φ => ?_⟩
  simp only [map_smul, smul_eq_mul]
  refine ((hI.2.2 z hz d φ).const_mul c).congr_fderiv ?_
  ext v
  simp

/-- A solution times a constant element of the completed algebra on the right is a solution. -/
theorem mul_const (hI : IsFormalSolutionOn n U I)
    (c : GradedCompletion (HorizontalAlgebra.gradedPart ℂ n)) :
    IsFormalSolutionOn n U fun z => I z * c := by
  refine ⟨hI.1, hI.2.1, fun z hz d φ => ?_⟩
  have hfun : (fun w => φ (component (HorizontalAlgebra.gradedPart ℂ n) d (I w * c))) =
      fun w => ∑ p ∈ Finset.antidiagonal d,
        (φ ∘ₗ LinearMap.mulRight ℂ (component (HorizontalAlgebra.gradedPart ℂ n) p.2 c))
          (component (HorizontalAlgebra.gradedPart ℂ n) p.1 (I w)) := by
    funext w
    rw [component_mul, map_sum]
    rfl
  rw [hfun]
  refine (HasFDerivAt.fun_sum fun p _ => hI.2.2 z hz p.1
    (φ ∘ₗ LinearMap.mulRight ℂ (component (HorizontalAlgebra.gradedPart ℂ n) p.2 c))).congr_fderiv
      ?_
  ext v
  simp only [_root_.sum_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply]
  rw [← mul_assoc, component_mul (x := IsFormalSolutionOn.form n z v * I z), map_sum]

/-- The term of degree zero of a solution has the differential zero. -/
theorem hasFDerivAt_component_zero (hI : IsFormalSolutionOn n U I) {z : Fin n → ℂ} (hz : z ∈ U)
    (φ : Module.Dual ℂ (HorizontalAlgebra ℂ n)) :
    HasFDerivAt (fun w => φ (component (HorizontalAlgebra.gradedPart ℂ n) 0 (I w)))
      (0 : (Fin n → ℂ) →L[ℂ] ℂ) z := by
  refine (hI.2.2 z hz 0 φ).congr_fderiv ?_
  ext v
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulRight_apply, _root_.zero_apply]
  rw [component_zero_mul, component_formalForm z v (d := 0) (by norm_num), zero_mul, map_zero]

/-- At a point where the term of degree zero of a solution is `1`, the differential of its term
of degree one is the form `ω`. -/
theorem hasFDerivAt_component_one (hI : IsFormalSolutionOn n U I) {z : Fin n → ℂ} (hz : z ∈ U)
    (h1 : component (HorizontalAlgebra.gradedPart ℂ n) 0 (I z) = 1)
    (φ : Module.Dual ℂ (HorizontalAlgebra ℂ n)) :
    HasFDerivAt (fun w => φ (component (HorizontalAlgebra.gradedPart ℂ n) 1 (I w)))
      (LinearMap.toContinuousLinearMap
        (φ ∘ₗ component (HorizontalAlgebra.gradedPart ℂ n) 1 ∘ₗ
          IsFormalSolutionOn.form n z)) z := by
  refine (hI.2.2 z hz 1 φ).congr_fderiv ?_
  ext v
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulRight_apply]
  rw [component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => component (HorizontalAlgebra.gradedPart ℂ n) i (IsFormalSolutionOn.form n z v) *
      component (HorizontalAlgebra.gradedPart ℂ n) j (I z)) 1, Finset.sum_range_succ,
    Finset.sum_range_one, component_formalForm z v (d := 0) (by norm_num), zero_mul, zero_add,
    Nat.sub_self, h1, mul_one]

/-- A linear functional on the algebra of horizontal chord diagrams on two strands that is not
zero on the chord. -/
theorem exists_dual_chord_ne_zero :
    ∃ φ : Module.Dual ℂ (HorizontalAlgebra ℂ 2),
      φ (HorizontalAlgebra.chord ℂ (0 : Fin 2) 1 (by decide)) ≠ 0 := by
  by_contra h
  push Not at h
  exact HorizontalAlgebra.ι_ne_zero (k := ℂ) _
    ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp h)

/-- The `2 π i` of the equation is not zero. -/
theorem two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- On two strands the constant function `1` is not a solution on any nonempty set: its
differential is zero, and the form is not. -/
theorem not_isFormalSolutionOn_two_one {U : Set (Fin 2 → ℂ)} (hU : U.Nonempty) :
    ¬ IsFormalSolutionOn 2 U fun _ => 1 := by
  intro h
  obtain ⟨z, hz⟩ := hU
  obtain ⟨φ, hφ⟩ := exists_dual_chord_ne_zero
  have h01 : z 0 ≠ z 1 := fun h0 => absurd (h.2.1 z hz h0) (by decide)
  have h1 := (hasFDerivAt_component_one h hz (by rw [component_zero_one]) φ).unique
    (hasFDerivAt_const _ z)
  have h2 := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L ![1, 0]) h1
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
    _root_.zero_apply] at h2
  rw [formalForm_two, map_smul, component_completedChord, if_pos rfl, map_smul, smul_eq_mul,
    mul_eq_zero] at h2
  rcases h2 with h2 | h2
  · rw [mul_eq_zero, inv_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact two_pi_I_ne_zero h2
    · simp [sub_ne_zero.mpr h01] at h2
  · exact hφ h2

/-- The domain of the logarithm of `z_0 - z_1`: the points of `ℂ²` whose difference of
coordinates is not a real number `≤ 0`. -/
def slitDomain : Set (Fin 2 → ℂ) :=
  {z | z 0 - z 1 ∈ Complex.slitPlane}

/-- The domain of the logarithm of `z_0 - z_1` is open. -/
theorem isOpen_slitDomain : IsOpen slitDomain :=
  Complex.isOpen_slitPlane.preimage ((continuous_apply 0).sub (continuous_apply 1))

/-- The coordinates of a point of the domain of the logarithm are distinct. -/
theorem injective_of_mem_slitDomain {z : Fin 2 → ℂ} (hz : z ∈ slitDomain) :
    Function.Injective z := by
  have h01 : z 0 ≠ z 1 := fun h => Complex.slitPlane_ne_zero hz (sub_eq_zero.mpr h)
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij h01 | exact absurd hij.symm h01

/-- The differential of `c log (z_0 - z_1)` on the domain of the logarithm. -/
theorem hasFDerivAt_log_sub (c : ℂ) {z : Fin 2 → ℂ} (hz : z ∈ slitDomain) :
    HasFDerivAt (fun w : Fin 2 → ℂ => c * Complex.log (w 0 - w 1))
      ((c * (z 0 - z 1)⁻¹) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0 -
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1)) z := by
  have h1 : HasFDerivAt (fun w : Fin 2 → ℂ => w 0 - w 1)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0 -
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1) z :=
    (hasFDerivAt_apply 0 z).sub (hasFDerivAt_apply 1 z)
  have h2 := ((Complex.hasStrictDerivAt_log hz).hasDerivAt.comp_hasFDerivAt z h1).const_mul c
  refine h2.congr_fderiv ?_
  rw [smul_smul]

/-- On two strands, the function `exp (log (z_0 - z_1) u / (2 π i))`, where `u` is the chord,
is a solution on the domain of the logarithm. -/
theorem isFormalSolutionOn_exp :
    IsFormalSolutionOn 2 slitDomain fun z =>
      exp (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.log (z 0 - z 1)) •
        IsFormalSolutionOn.chord 2 0 1 (by decide)) := by
  refine ⟨isOpen_slitDomain, fun z hz => injective_of_mem_slitDomain hz, fun z hz d φ => ?_⟩
  refine (hasFDerivAt_component_exp_smul
    (⟨HorizontalAlgebra.chord ℂ (0 : Fin 2) 1 (by decide),
      HorizontalAlgebra.chord_mem_gradedPart_one _ _ _⟩ : HorizontalAlgebra.gradedPart ℂ 2 1)
    (hasFDerivAt_log_sub (2 * (Real.pi : ℂ) * Complex.I)⁻¹ hz) d φ).congr_fderiv ?_
  ext v
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulRight_apply]
  rw [formalForm_two, smul_mul_assoc, map_smul, map_smul]
  simp only [_root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  unfold IsFormalSolutionOn.chord
  ring

/-- On two strands, the function `exp (log (z_0 - z_1) u / (2 π i))` takes the value `1` at the
point `(1, 0)`. -/
theorem exp_log_apply_one :
    exp (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.log ((![1, 0] : Fin 2 → ℂ) 0 -
      (![1, 0] : Fin 2 → ℂ) 1)) • IsFormalSolutionOn.chord 2 0 1 (by decide)) = 1 := by
  simp [exp_zero]

/-- On two strands, the function `exp (log (z_0 - z_1) u)`, without the factor `(2 π i)⁻¹`, is
not a solution on the domain of the logarithm. -/
theorem not_isFormalSolutionOn_exp_log :
    ¬ IsFormalSolutionOn 2 slitDomain fun z =>
      exp (Complex.log (z 0 - z 1) • IsFormalSolutionOn.chord 2 0 1 (by decide)) := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_dual_chord_ne_zero
  have hz : (![1, 0] : Fin 2 → ℂ) ∈ slitDomain := by
    show (1 : ℂ) - 0 ∈ Complex.slitPlane
    rw [sub_zero]
    exact Complex.one_mem_slitPlane
  have h0 := hasFDerivAt_component_exp_smul
    (⟨HorizontalAlgebra.chord ℂ (0 : Fin 2) 1 (by decide),
      HorizontalAlgebra.chord_mem_gradedPart_one _ _ _⟩ : HorizontalAlgebra.gradedPart ℂ 2 1)
    (hasFDerivAt_log_sub 1 hz) 1 φ
  simp only [one_mul] at h0
  have h1 := (hasFDerivAt_component_one h hz (component_zero_exp _) φ).unique h0
  have h2 := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L ![1, 0]) h1
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
    _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul] at h2
  rw [formalForm_two, map_smul, component_completedChord, if_pos rfl, map_smul, smul_eq_mul,
    component_succ_ofHomogeneous_one_mul, component_zero_exp, mul_one] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, div_one, mul_one,
    inv_one] at h2
  have h3 : ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ - 1) *
      φ (HorizontalAlgebra.chord ℂ (0 : Fin 2) 1 (by decide)) = 0 := by
    rw [sub_mul, h2, one_mul, sub_self]
  rcases mul_eq_zero.mp h3 with h4 | h4
  · have h5 : (2 * (Real.pi : ℂ) * Complex.I) = 1 := by
      rw [sub_eq_zero] at h4
      exact inv_eq_one.mp h4
    have h6 := congrArg Complex.re h5
    simp at h6
  · exact hφ h4

/-! ### The equation of the arrangement of the diagonals -/

/-- A sum over the pairs of strands `j < k`, numbered by `e`. -/
theorem sum_sum_dite_lt {M : Type*} [AddCommMonoid M] {p : ℕ}
    (e : Fin p ≃ {q : Fin n × Fin n // q.1 < q.2}) (f : (j k : Fin n) → j < k → M) :
    (∑ j : Fin n, ∑ k : Fin n, if h : j < k then f j k h else 0) =
      ∑ a : Fin p, f (e a).1.1 (e a).1.2 (e a).2 := by
  rw [← Fintype.sum_prod_type' (f := fun j k => if h : j < k then f j k h else 0),
    Equiv.sum_comp e fun q : {q : Fin n × Fin n // q.1 < q.2} => f q.1.1 q.1.2 q.2,
    ← Finset.sum_filter_of_ne (p := fun q : Fin n × Fin n => q.1 < q.2) (fun q _ hq => by
      by_contra hlt
      exact hq (dif_neg hlt)),
    Finset.sum_subtype (p := fun q : Fin n × Fin n => q.1 < q.2)
      (Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2) (fun q => by simp)
      fun q : Fin n × Fin n => if h : q.1 < q.2 then f q.1 q.2 h else 0]
  exact Finset.sum_congr rfl fun q _ => dif_pos q.2

/-- The formal Knizhnik–Zamolodchikov equation is the Knizhnik–Zamolodchikov equation of the
arrangement of the diagonal hyperplanes `z_j = z_k`, `j < k`, with the elements
`u_jk / (2 π i)`: for a numbering `e` of the pairs of strands `j < k`, a function is a solution
of the formal equation on `U` exactly when it is a solution on `U` of the equation of the
functions `z_j - z_k` and the elements `u_jk / (2 π i)`. -/
theorem isFormalSolutionOn_iff_isArrangementSolutionOn {p : ℕ}
    (e : Fin p ≃ {q : Fin n × Fin n // q.1 < q.2}) :
    IsFormalSolutionOn n U I ↔
      IsArrangementSolutionOn (HorizontalAlgebra.gradedPart ℂ n)
        (fun a => ((LinearMap.proj (e a).1.1 : (Fin n → ℂ) →ₗ[ℂ] ℂ) -
          LinearMap.proj (e a).1.2).toAffineMap)
        (fun a => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          IsFormalSolutionOn.chord n (e a).1.1 (e a).1.2 (ne_of_lt (e a).2)) U I := by
  have hinj : ∀ z : Fin n → ℂ, Function.Injective z ↔ ∀ a, z (e a).1.1 - z (e a).1.2 ≠ 0 := by
    intro z
    constructor
    · intro hz a h0
      exact (ne_of_lt (e a).2) (hz (sub_eq_zero.1 h0))
    · intro h j k hjk
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 := h (e.symm ⟨(j, k), hlt⟩)
        rw [Equiv.apply_symm_apply] at h1
        exact h1 (sub_eq_zero.2 hjk)
      · have h1 := h (e.symm ⟨(k, j), hlt⟩)
        rw [Equiv.apply_symm_apply] at h1
        exact h1 (sub_eq_zero.2 hjk.symm)
  have hD : ∀ (z : Fin n → ℂ) (d : ℕ) (φ : Module.Dual ℂ (HorizontalAlgebra ℂ n)),
      LinearMap.toContinuousLinearMap
          (φ ∘ₗ component (HorizontalAlgebra.gradedPart ℂ n) d ∘ₗ
            LinearMap.mulRight ℂ (I z) ∘ₗ IsFormalSolutionOn.form n z) =
        ∑ a, (φ (component (HorizontalAlgebra.gradedPart ℂ n) d
            (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
              IsFormalSolutionOn.chord n (e a).1.1 (e a).1.2 (ne_of_lt (e a).2)) * I z)) /
            (z (e a).1.1 - z (e a).1.2)) •
          LinearMap.toContinuousLinearMap
            ((LinearMap.proj (e a).1.1 : (Fin n → ℂ) →ₗ[ℂ] ℂ) - LinearMap.proj (e a).1.2) := by
    intro z d φ
    ext v
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      LinearMap.mulRight_apply, sum_apply, smul_apply,
      LinearMap.sub_apply, LinearMap.proj_apply, smul_eq_mul]
    rw [formalForm_apply, sum_sum_dite_lt e (fun j k h =>
      ((v j - v k) / (z j - z k)) • IsFormalSolutionOn.chord n j k (ne_of_lt h)), Finset.smul_sum,
      Finset.sum_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  constructor
  · rintro ⟨hU, hX, hder⟩
    refine ⟨fun a h0 => ?_, fun a d hd => ?_, hU, fun z hz a => (hinj z).1 (hX z hz) a,
      fun z hz d φ => (hder z hz d φ).congr_fderiv (hD z d φ)⟩
    · have h1 := congrArg (fun f : (Fin n → ℂ) →ₗ[ℂ] ℂ => f (Pi.single (e a).1.1 1)) h0
      have hne : (e a).1.2 ≠ (e a).1.1 := (ne_of_lt (e a).2).symm
      simp [hne] at h1
    · rw [map_smul, component_completedChord, if_neg hd, smul_zero]
  · rintro ⟨-, -, hU, hX, hder⟩
    exact ⟨hU, fun z hz => (hinj z).2 (hX z hz),
      fun z hz d φ => (hder z hz d φ).congr_fderiv (hD z d φ).symm⟩

/-- On two strands the formal equation is the Knizhnik–Zamolodchikov equation of the one
hyperplane `z_0 = z_1`, with the function `z_0 - z_1` and the element `u_01 / (2 π i)`. -/
theorem isFormalSolutionOn_two_iff_isArrangementSolutionOn {U : Set (Fin 2 → ℂ)}
    {I : (Fin 2 → ℂ) → GradedCompletion (HorizontalAlgebra.gradedPart ℂ 2)} :
    IsFormalSolutionOn 2 U I ↔
      IsArrangementSolutionOn (HorizontalAlgebra.gradedPart ℂ 2)
        (fun _ : Fin 1 => ((LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) -
          LinearMap.proj 1).toAffineMap)
        (fun _ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          IsFormalSolutionOn.chord 2 0 1 (by decide)) U I :=
  isFormalSolutionOn_iff_isArrangementSolutionOn
    { toFun := fun _ => ⟨(0, 1), by decide⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := by decide }

end FormalEquationSanity

end KZ
