/-
An acyclic pair of residual coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Wick
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Quadratic
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualFrame

/-!
# An acyclic pair of residual coordinates

Two residual fields come from forms of the degrees `p` and `p + 1`.  The coordinate `z` of the first
and the coordinate `z⁺` dual to the second span a Lagrangian plane, on which `a z z⁺` is a quadratic
form.  Both are even for odd `p` and odd for even `p`.

## Main results

* `FieldTheoryResults.BVBFV.AcyclicPair.gaussianIntegral_matrix`: the Gaussian integral of the weight
  `exp ((i/ħ) a z z⁺)`.
* `FieldTheoryResults.BVBFV.AcyclicPair.isValueAtHbar_factor`: the expectation value of `1 + λ (i/ħ) b z z⁺`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.AcyclicPair

open _root_.BVBFV

/-! ### The coordinates -/

/-- The form degrees of the two residual fields. -/
abbrev deg (p : ℕ) (r : Fin 2) : ℕ := r + p

/-- The coordinates `z` and `z⁺` of the two lines. -/
def line : Fin 2 → Bool × Unit × Fin 2 := ![(true, (), 0), (false, (), 1)]

/-- Their conjugates. -/
def conjugate : Fin 2 → Bool × Unit × Fin 2 := ![(false, (), 0), (true, (), 1)]

/-- The degrees of the lines. -/
def lineDegree (p : ℕ) : Fin 2 → ℤ := ![1 - p, p - 1]

/-- The sign in the pairing of a line with its conjugate. -/
abbrev sign (n p : ℕ) (r : Fin 2) : ℝ := koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (deg p r : ℤ)))

/-- The lines as vectors. -/
def e (r : Fin 2) : Bool × Unit × Fin 2 → ℝ := Pi.single (line r) 1

/-- The conjugate vectors. -/
def f (n p : ℕ) (r : Fin 2) : Bool × Unit × Fin 2 → ℝ := Pi.single (conjugate r) (sign n p r)

/-- The Lagrangian plane of the lines. -/
def plane : Submodule ℝ (Bool × Unit × Fin 2 → ℝ) := Submodule.span ℝ (Set.range e)

/-- The image of a space without residual coordinates. -/
def noImage {ρ' : Type} [IsEmpty ρ'] : Bool × Unit × ρ' → Bool × Unit × Fin 2 → ℝ :=
  fun x => isEmptyElim x.2.2

theorem coordinate_cases (y : Bool × Unit × Fin 2) :
    y = line 0 ∨ y = line 1 ∨ y = conjugate 0 ∨ y = conjugate 1 := by
  obtain ⟨b, ⟨⟩, r⟩ := y
  cases b <;> fin_cases r <;> simp [line, conjugate]

theorem sign_mul_sign (n p : ℕ) (r : Fin 2) : sign n p r * sign n p r = 1 := by
  unfold sign koszulSign
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

theorem line_injective : Function.Injective line := by
  intro r s h
  fin_cases r <;> fin_cases s <;> simp_all [line]

theorem coordinateDegree_line (p : ℕ) (r : Fin 2) :
    coordinateDegree (deg p) (line r) = lineDegree p r := by
  fin_cases r
  · simp [line, coordinateDegree, lineDegree]
  · simp [line, coordinateDegree, lineDegree]
    ring

theorem coordinateDegree_conjugate (p : ℕ) (r : Fin 2) :
    coordinateDegree (deg p) (conjugate r) = -1 - lineDegree p r := by
  fin_cases r
  all_goals
    simp [conjugate, coordinateDegree, lineDegree]
    ring

theorem coordinatePairing_eq (n p : ℕ) (v w : Bool × Unit × Fin 2 → ℝ) :
    coordinatePairing n (deg p) v w =
      sign n p 0 * (v (conjugate 0) * w (line 0) + v (line 0) * w (conjugate 0)) +
        sign n p 1 * (v (line 1) * w (conjugate 1) + v (conjugate 1) * w (line 1)) := by
  rw [coordinatePairing, Fintype.sum_unique, Fin.sum_univ_two]
  rfl

section Frame

variable {ρ' : Type} [IsEmpty ρ']

/-- The lines are a basis of a Lagrangian subspace. -/
theorem isLagrangianFrame (n p : ℕ) :
    IsLagrangianFrame n (deg p) (noImage (ρ' := ρ')) plane (lineDegree p) e (f n p) := by
  refine ⟨rfl, fun r y => ⟨fun h => ?_, fun h => ?_⟩, fun r x => isEmptyElim x.2.2,
    fun r s => ?_, ?_⟩
  · exact Pi.single_eq_of_ne (fun hy => h (by rw [hy]; exact coordinateDegree_line p r)) _
  · exact Pi.single_eq_of_ne (fun hy => h (by rw [hy]; exact coordinateDegree_conjugate p r)) _
  · rw [coordinatePairing_eq, coordinatePairing_eq]
    have h0 := sign_mul_sign n p 0
    have h1 := sign_mul_sign n p 1
    fin_cases r <;> fin_cases s <;> simp [e, f, line, conjugate, h0, h1]
  · rw [eq_top_iff, ← (Pi.basisFun ℝ (Bool × Unit × Fin 2)).span_eq, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    rw [Pi.basisFun_apply]
    have he : ∀ r, e r ∈ Submodule.span ℝ (Set.range (noImage (ρ' := ρ')) ∪ Set.range e ∪
        Set.range (f n p)) := fun r => Submodule.subset_span (Or.inl (Or.inr ⟨r, rfl⟩))
    have hf : ∀ r, (Pi.single (conjugate r) 1 : Bool × Unit × Fin 2 → ℝ) ∈ Submodule.span ℝ
        (Set.range (noImage (ρ' := ρ')) ∪ Set.range e ∪ Set.range (f n p)) := fun r => by
      rw [show (Pi.single (conjugate r) 1 : Bool × Unit × Fin 2 → ℝ) = sign n p r • f n p r by
        rw [f, ← Pi.single_smul, smul_eq_mul, sign_mul_sign]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨r, rfl⟩))
    rcases coordinate_cases y with rfl | rfl | rfl | rfl
    · exact he 0
    · exact he 1
    · exact hf 0
    · exact hf 1

/-- The four coordinates as lines and conjugates. -/
def frame : (Bool × Unit × ρ') ⊕ Fin 2 ⊕ Fin 2 ≃ Bool × Unit × Fin 2 where
  toFun := Sum.elim (fun x => isEmptyElim x.2.2) (Sum.elim line conjugate)
  invFun y := if y = line 0 then Sum.inr (Sum.inl 0) else if y = line 1 then Sum.inr (Sum.inl 1)
    else if y = conjugate 0 then Sum.inr (Sum.inr 0) else Sum.inr (Sum.inr 1)
  left_inv := by
    rintro (x | r | r)
    · exact isEmptyElim x.2.2
    all_goals fin_cases r <;> simp [line, conjugate]
  right_inv y := by
    rcases coordinate_cases y with rfl | rfl | rfl | rfl <;> simp [line, conjugate]

theorem even_frame (p : ℕ) (deg' : ρ' → ℕ) (x : (Bool × Unit × ρ') ⊕ Fin 2 ⊕ Fin 2) :
    Even (coordinateDegree (deg p) (frame x)) ↔ Even (frameDegree deg' (lineDegree p) x) := by
  rcases x with x | r | r
  · exact isEmptyElim x.2.2
  · exact Iff.of_eq (congrArg Even (coordinateDegree_line p r))
  · exact Iff.of_eq (congrArg Even (coordinateDegree_conjugate p r))

/-- The frame has the Berezinian one. -/
theorem frameBerezinian_eq_one [Fintype ρ'] (n p : ℕ) (deg' : ρ' → ℕ) :
    frameBerezinian deg' (lineDegree p) frame noImage e (f n p) = 1 := by
  have hs : ∀ r, |sign n p r| = 1 := fun r =>
    (abs_eq zero_le_one).2 (mul_self_eq_one_iff.1 (sign_mul_sign n p r))
  rw [frameBerezinian_diagonal (c := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (sign n p)))]
  · rw [Finset.prod_eq_one fun x _ => ?_, Finset.prod_eq_one fun x _ => ?_, div_one]
    all_goals
      split
      · rcases x with x | r | r
        · simp
        · simp
        · exact hs r
      · rfl
  · rintro (x | r | r)
    · exact isEmptyElim x.2.2
    · exact Pi.single_eq_same _ _
    · exact Pi.single_eq_same _ _
  · rintro (x | r | r) y h
    · exact isEmptyElim x.2.2
    · exact Pi.single_eq_of_ne
        (fun h' => h (frame.injective (h'.symm : frame (Sum.inr (Sum.inl r)) = _))) _
    · exact Pi.single_eq_of_ne
        (fun h' => h (frame.injective (h'.symm : frame (Sum.inr (Sum.inr r)) = _))) _

end Frame

/-! ### The quadratic form -/

/-- The matrix of the form `a z z⁺`. -/
def matrix (p : ℕ) (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, a; (-1) ^ (p + 1) * a, 0]

theorem det_matrix_ne_zero (p : ℕ) {a : ℝ} (ha : a ≠ 0) : (matrix p a).det ≠ 0 := by
  simp [matrix, Matrix.det_fin_two_of, ha]

/-- The matrix as an invertible one. -/
def unitMatrix (p : ℕ) {a : ℝ} (ha : a ≠ 0) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (matrix p a) (det_matrix_ne_zero p ha)

theorem sign_mul_self (p : ℕ) : (-1 : ℝ) ^ (p + 1) * (-1) ^ (p + 1) = 1 := by
  rw [← mul_pow]
  norm_num

theorem inv_matrix (p : ℕ) {a : ℝ} (ha : a ≠ 0) :
    (matrix p a)⁻¹ = !![0, (-1) ^ (p + 1) * a⁻¹; a⁻¹, 0] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix, ha]
  rw [mul_mul_mul_comm, sign_mul_self, mul_inv_cancel₀ ha, one_mul]

/-- The matrix is graded symmetric of degree zero. -/
theorem matrix_spec (p : ℕ) (a : ℝ) (r s : Fin 2) :
    matrix p a r s = koszulSign ℝ (lineDegree p r) (lineDegree p s) * matrix p a s r ∧
      (matrix p a r s ≠ 0 → lineDegree p r + lineDegree p s = 0) := by
  have h : koszulSign ℝ (1 - p) (p - 1) = (-1) ^ (p + 1) := by
    rcases p.even_or_odd with hp | hp
    · have h1 : Odd (((1 : ℤ) - p) * (p - 1)) := by simp [parity_simps, hp]
      rw [koszulSign, Int.negOnePow_odd _ h1, hp.add_one.neg_one_pow]
      simp
    · have h1 : Even (((1 : ℤ) - p) * (p - 1)) := by simp [parity_simps, hp]
      rw [koszulSign, Int.negOnePow_even _ h1, hp.add_one.neg_one_pow]
      simp
  have h' : koszulSign ℝ (p - 1) (1 - p) = (-1) ^ (p + 1) := by
    rw [← h, koszulSign, koszulSign, mul_comm]
  fin_cases r <;> fin_cases s <;>
    simp [matrix, lineDegree, h, h', ← mul_assoc, sign_mul_self]

theorem even_lineDegree (p : ℕ) (r : Fin 2) : Even (lineDegree p r) ↔ Odd p := by
  fin_cases r <;> simp [lineDegree, parity_simps]

/-- A form without squares has signature zero. -/
theorem signature_crossed (a : ℝ) : Matrix.signature !![0, a; a, 0] = 0 := by
  have h : !![0, a; a, 0].IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h' := signature_congr h (P := Matrix.diagonal ![1, -1]) (by simp [Matrix.det_diagonal])
  rw [show (Matrix.diagonal ![1, -1]).transpose * !![0, a; a, 0] * Matrix.diagonal ![1, -1] =
    -!![0, a; a, 0] by
      ext i j
      fin_cases i <;> fin_cases j <;> simp, Matrix.signature_neg] at h'
  omega

/-- **The Gaussian integral** is `2πħ / |a|` over two even coordinates and `(i/ħ) |a|` over two odd
ones. -/
theorem gaussianIntegral_matrix (p : ℕ) {a ħ : ℝ} (ha : a ≠ 0) (hħ : 0 < ħ) :
    gaussianIntegral (lineDegree p) (matrix p a) ħ =
      if Odd p then ((2 * Real.pi * ħ / |a| : ℝ) : ℂ) else Complex.I / ħ * (|a| : ℝ) := by
  rw [gaussianIntegral_eq_of_det_ne_zero hħ (fun r s h => ?_) (fun r s => (matrix_spec p a r s).1)
    (det_matrix_ne_zero p ha)]
  · split_ifs with hp
    · have h0 := fun r => (even_lineDegree p r).2 hp
      have : IsEmpty {r : Fin 2 // Odd (lineDegree p r)} :=
        ⟨fun r => Int.not_odd_iff_even.2 (h0 r.1) r.2⟩
      set σ : {r : Fin 2 // Even (lineDegree p r)} ≃ Fin 2 := Equiv.subtypeUnivEquiv h0
      rw [gaussianNormalisation, show (fun r : {r : Fin 2 // Even (lineDegree p r)} => r.1) = σ
        from rfl, signature_submatrix_equiv, Matrix.det_submatrix_equiv_self, Fintype.card_congr σ,
        matrix, (hp.add_one).neg_one_pow, one_mul, signature_crossed]
      simp [Matrix.det_fin_two, Real.sqrt_mul_self_eq_abs, div_eq_mul_inv]
    · have h1 : ∀ r, Odd (lineDegree p r) := fun r => by
        rwa [← Int.not_even_iff_odd, even_lineDegree]
      have : IsEmpty {r : Fin 2 // Even (lineDegree p r)} :=
        ⟨fun r => Int.not_even_iff_odd.2 (h1 r.1) r.2⟩
      set σ : {r : Fin 2 // Odd (lineDegree p r)} ≃ Fin 2 := Equiv.subtypeUnivEquiv h1
      rw [gaussianNormalisation, show (fun r : {r : Fin 2 // Odd (lineDegree p r)} => r.1) = σ
        from rfl, Matrix.det_submatrix_equiv_self, Fintype.card_congr σ]
      simp [matrix, Matrix.det_fin_two, Matrix.signature, Matrix.posInertia, Matrix.negInertia,
        abs_mul, Real.sqrt_mul_self_eq_abs]
  · rw [(matrix_spec p a r s).2 h]
    exact Even.zero

/-! ### The action -/

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} (p : ℕ) (a : ℝ)

/-- The coefficients of the form `a z z⁺` on the residual coordinates. -/
def coefficient (x y : Bool × Unit × Fin 2) : ℝ :=
  ∑ r, ∑ s, if line r = x ∧ line s = y then matrix p a r s else 0

/-- The action `(i/ħ) a z z⁺`. -/
def action : List (compositeSpace n N Unit (Fin 2) aPart (deg p)).Point → StateRing
  | [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] => PowerSeries.C (hbarMonomial
      (Complex.I * ((show ℝ from v) * (show ℝ from w) * coefficient p a x y : ℝ)) (-1))
  | _ => 0

theorem coefficient_line (r s : Fin 2) : coefficient p a (line r) (line s) = matrix p a r s := by
  simp [coefficient, line_injective.eq_iff, ite_and]

theorem coefficient_spec (x y : Bool × Unit × Fin 2) :
    coefficient p a x y = koszulSign ℝ (coordinateDegree (deg p) x) (coordinateDegree (deg p) y) *
        coefficient p a y x ∧
      (coefficient p a x y ≠ 0 → coordinateDegree (deg p) x + coordinateDegree (deg p) y = 0) := by
  by_cases h : ∃ r s, line r = x ∧ line s = y
  · obtain ⟨r, s, rfl, rfl⟩ := h
    simpa only [coefficient_line, coordinateDegree_line] using matrix_spec p a r s
  · have h0 : coefficient p a x y = 0 := Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      if_neg fun hh => h ⟨r, s, hh⟩
    have h1 : coefficient p a y x = 0 := Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      if_neg fun hh => h ⟨s, r, hh.symm⟩
    rw [h0, h1, mul_zero]
    exact ⟨rfl, fun h => absurd rfl h⟩

theorem action_eq_zero (l : List (compositeSpace n N Unit (Fin 2) aPart (deg p)).Point)
    (hl : l.length ≠ 2) : action (aPart := aPart) p a l = 0 := by
  unfold action
  split
  · simp at hl
  · rfl

theorem action_nil :
    action p a ([] : List (compositeSpace n N Unit (Fin 2) aPart (deg p)).Point) = 0 := rfl

open QuantisationTheory.BVBFV in
theorem action_mem : action (aPart := aPart) p a ∈
    formalFunctions (compositeSpace n N Unit (Fin 2) aPart (deg p)) StateRing := by
  have h : ∀ x y (v w : ℝ), action (n := n) (aPart := aPart) p a [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] =
      actionCoeff (v * w * coefficient p a x y) := fun x y v w => (actionCoeff_apply _).symm
  have hadd : ∀ x y (v v' w : ℝ), action (n := n) (aPart := aPart) p a
      [⟨Sum.inl x, (v + v' : ℝ)⟩, ⟨Sum.inl y, w⟩] = action p a [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] +
        action p a [⟨Sum.inl x, v'⟩, ⟨Sum.inl y, w⟩] := fun x y v v' w => by
    rw [h, h, h, ← map_add]
    ring_nf
  have hsmul : ∀ x y (c v w : ℝ), action (n := n) (aPart := aPart) p a
      [⟨Sum.inl x, (c * v : ℝ)⟩, ⟨Sum.inl y, w⟩] =
        c • action p a [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] := fun x y c v w => by
    rw [h, h, ← map_smul, smul_eq_mul]
    ring_nf
  have hswap : ∀ x y (v w : ℝ), action (n := n) (aPart := aPart) p a
      [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] =
        koszulSign StateRing (coordinateDegree (deg p) x) (coordinateDegree (deg p) y) *
          action p a [⟨Sum.inl y, w⟩, ⟨Sum.inl x, v⟩] := fun x y v w => by
    rw [h, h, ← koszulSign_smul_actionCoeff]
    congr 1
    rw [(coefficient_spec p a x y).1]
    ring
  refine mem_formalFunctionals_of_pairs (action_eq_zero p a) ?_ ?_ ?_
  · rintro (x | x) v v' ⟨y | y, w⟩
    · exact hadd x y v v' w
    all_goals exact (add_zero (0 : StateRing)).symm
  · rintro (x | x) c v ⟨y | y, w⟩
    · exact hsmul x y c v w
    all_goals exact (smul_zero (M := ℝ) (A := StateRing) c).symm
  · rintro ⟨x | x, v⟩ ⟨y | y, w⟩
    · exact hswap x y v w
    all_goals exact (mul_zero _).symm

open QuantisationTheory.BVBFV in
theorem twist_action (b : ℤ) :
    twist b (action (n := n) (N := N) (aPart := aPart) p a) = action p a := by
  refine twist_eq_self_of_hasDegree (hasDegree_zero_of_pairs
    (action_eq_zero (n := n) (N := N) (aPart := aPart) p a) ?_) b
  rintro ⟨x | x, v⟩ ⟨y | y, w⟩ h
  · have h0 : coefficient p a x y = 0 := by_contra fun h' => h ((coefficient_spec p a x y).2 h')
    show PowerSeries.C (hbarMonomial (Complex.I * (_ * coefficient p a x y : ℝ)) (-1)) = 0
    rw [h0]
    simp [hbarMonomial]
  all_goals rfl

/-- The values of the action on the lines. -/
theorem action_line (r s : Fin 2) : action p a
    [(⟨Sum.inl (line r), (1 : ℝ)⟩ : (compositeSpace n N Unit (Fin 2) aPart (deg p)).Point),
      ⟨Sum.inl (line s), (1 : ℝ)⟩] =
      PowerSeries.C (hbarMonomial (Complex.I * (matrix p a r s : ℝ)) (-1)) := by
  show PowerSeries.C (hbarMonomial
    (Complex.I * ((1 : ℝ) * 1 * coefficient p a (line r) (line s) : ℝ)) (-1)) = _
  rw [coefficient_line, mul_one, one_mul]

/-- The factor `1 + λ (i/ħ) b z z⁺`, with the vertex variable `λ`. -/
def factor (b : ℝ) : List (compositeSpace n N Unit (Fin 2) aPart (deg p)).Point → StateRing :=
  one + (PowerSeries.X : StateRing) • action p b

theorem factor_mem (b : ℝ) : factor p b ∈
    formalFunctions (compositeSpace n N Unit (Fin 2) aPart (deg p)) StateRing :=
  add_mem one_mem (Submodule.smul_mem _ _ (action_mem p b))

/-- The weight `exp ((i/ħ) a z z⁺)` times `1 + λ (i/ħ) b z z⁺`. -/
def weight (b : ℝ) : List (compositeSpace n N Unit (Fin 2) aPart (deg p)).Point → StateRing :=
  mul (exponential (action p a) (action_nil p a)) (factor p b)

theorem weight_mem (b : ℝ) : weight p a b ∈
    formalFunctions (compositeSpace n N Unit (Fin 2) aPart (deg p)) StateRing :=
  mul_mem (by rw [exponential_eq_exp]; exact exp_mem (action_mem p a)) (factor_mem p b)

/-- Its constant is one. -/
theorem weight_nil (b : ℝ) :
    weight p a b ([] : List (compositeSpace n N Unit (Fin 2) aPart (deg p)).Point) = 1 := by
  simp [weight, factor, exponential, action_nil, one, pow]

/-! ### The restriction to the lines -/

variable {ρ' : Type} [IsEmpty ρ'] {deg' : ρ' → ℕ}

/-- The residual coordinates of the lines. -/
def lineIndex : (Bool × Unit × ρ') ⊕ Fin 2 → Bool × Unit × Fin 2
  | Sum.inl x => isEmptyElim x.2.2
  | Sum.inr r => line r

theorem degree_lineIndex (x : ((compositeSpace n N Unit ρ' aPart deg').prod
    (lineSpace (lineDegree p))).Point) :
    (compositeSpace n N Unit (Fin 2) aPart (deg p)).degree (frameVariable lineIndex x).1 =
      ((compositeSpace n N Unit ρ' aPart deg').prod (lineSpace (lineDegree p))).degree x.1 :=
  degree_frameVariable (fun x => isEmptyElim x.2.2) (coordinateDegree_line p) x

/-- The restriction renames the variables. -/
theorem comap_frame {F : List (compositeSpace n N Unit (Fin 2) aPart (deg p)).Point → StateRing}
    (hF : F ∈ formalFunctions _ StateRing)
    (l : List ((compositeSpace n N Unit ρ' aPart deg').prod (lineSpace (lineDegree p))).Point) :
    (frameMap n aPart (deg p) deg' noImage (lineDegree p) e).comap F l =
      F (l.map (frameVariable lineIndex)) :=
  comap_frameMap_single (fun x => isEmptyElim x.2.2)
    (fun r => by unfold e lineIndex; congr; exact Subsingleton.elim _ _)
    (fun x => isEmptyElim x.2.2) (coordinateDegree_line p) hF l

theorem action_lineIndex
    (l : List ((compositeSpace n N Unit ρ' aPart deg').prod (lineSpace (lineDegree p))).Point) :
    action p a (l.map (frameVariable lineIndex)) =
      quadraticExponent (lineDegree p) (matrix p a) _ l := by
  by_cases hl : l.length = 2
  · obtain ⟨⟨(x | x) | r, v⟩, ⟨(y | y) | s, w⟩, rfl⟩ := List.length_eq_two.1 hl
    all_goals first
      | exact isEmptyElim x.2.2
      | exact isEmptyElim y.2.2
      | rfl
      | skip
    exact congrArg (fun t : ℝ => PowerSeries.C (hbarMonomial
      (Complex.I * ((show ℝ from v) * (show ℝ from w) * t : ℝ)) (-1))) (coefficient_line p a r s)
  · rw [action_eq_zero p a _ (by simpa using hl)]
    unfold quadraticExponent
    split
    · simp at hl
    · rfl

/-- The restriction of the factor. -/
def lineFactor (b : ℝ) : List ((compositeSpace n N Unit ρ' aPart deg').prod
    (lineSpace (lineDegree p))).Point → StateRing :=
  fun l => factor p b (l.map (frameVariable lineIndex))

theorem lineFactor_mem (b : ℝ) : lineFactor p b ∈ formalFunctions
    ((compositeSpace n N Unit ρ' aPart deg').prod (lineSpace (lineDegree p))) StateRing := by
  rw [show lineFactor p b = _ from (funext (comap_frame p (factor_mem p b))).symm,
    comap_frameMap _ _ _ (factor_mem p b)]
  exact comap_mem _ (factor_mem p b)

/-- **The weight restricts to the Gaussian weight times the factor.** -/
theorem comap_weight (b : ℝ) :
    (frameMap n aPart (deg p) deg' noImage (lineDegree p) e).comap (weight p a b) =
      mul (exponential (quadraticExponent (lineDegree p) (matrix p a) _)
        (quadraticExponent_nil _ _ _)) (lineFactor p b) := by
  funext l
  rw [comap_frame p (weight_mem p a b), weight, mul_comp_map _ (degree_lineIndex p),
    exponential_eq_exp, exponential_eq_exp]
  refine congrArg (fun E => mul E (lineFactor p b) l) (funext fun m => ?_)
  rw [exp_comp_map _ (degree_lineIndex p) (twist_action p a)]
  exact congrArg (fun S => exp S m) (funext fun m => action_lineIndex p a m)

/-- At order zero it has no quadratic terms. -/
theorem coeff_lineFactor (b : ℝ) (r s : Fin 2) :
    PowerSeries.coeff 0 (lineFactor p b [(⟨Sum.inr r, (1 : ℝ)⟩ : ((compositeSpace n N Unit ρ' aPart
      deg').prod (lineSpace (lineDegree p))).Point), ⟨Sum.inr s, (1 : ℝ)⟩]) = 0 := by
  rw [lineFactor, factor, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
    PowerSeries.coeff_zero_X_mul]
  simp [one]

/-! ### The expectation value -/

/-- Multiples of a term with one vertex. -/
theorem smul_vertexTerm (c z : ℂ) (d : ℤ) :
    c • (PowerSeries.X * PowerSeries.C (hbarMonomial z d) : StateRing) =
      PowerSeries.X * PowerSeries.C (hbarMonomial (c * z) d) := by
  rw [← mul_smul_comm]
  refine congrArg (PowerSeries.X * ·) (PowerSeries.ext fun k => ?_)
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split
  · simp [hbarMonomial, LaurentPolynomial.smul_eq_C_mul, mul_assoc]
  · exact smul_zero _

variable {a} (ha : a ≠ 0) (b : ℝ)

/-- The contraction of the factor. -/
theorem contraction_lineFactor
    (l : List ((compositeSpace n N Unit ρ' aPart deg').prod (lineSpace (lineDegree p))).Point) :
    wickContraction (lineDegree p) (unitMatrix p ha : Matrix (Fin 2) (Fin 2) ℝ)
      (compositeSpace n N Unit ρ' aPart deg') (lineFactor p b) l = PowerSeries.X * PowerSeries.C
        (hbarMonomial (Complex.I * ((-1) ^ (p + 1) * 2 * b / a : ℝ)) (-1)) * one l := by
  rcases l with _ | ⟨x, l⟩
  · have h : ∀ r s, factor p b
        [(⟨Sum.inl (line r), (1 : ℝ)⟩ : (compositeSpace n N Unit (Fin 2) aPart (deg p)).Point),
          ⟨Sum.inl (line s), (1 : ℝ)⟩] =
        PowerSeries.X * PowerSeries.C (hbarMonomial (Complex.I * (matrix p b r s : ℝ)) (-1)) :=
      fun r s => by
        rw [factor, Pi.add_apply, Pi.smul_apply, action_line]
        simp [one]
    refine (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      congrArg (((unitMatrix p ha : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ r s : ℂ) • ·) (h r s)).trans ?_
    have hadd : ∀ z w : ℂ, hbarMonomial z (-1) + hbarMonomial w (-1) = hbarMonomial (z + w) (-1) :=
      fun z w => by simp [hbarMonomial, add_mul]
    simp only [show ((unitMatrix p ha : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = _ from inv_matrix p ha,
      Fin.sum_univ_two, smul_vertexTerm, ← mul_add, ← map_add, hadd]
    rw [show (one ([] : List ((compositeSpace n N Unit ρ' aPart deg').prod
      (lineSpace (lineDegree p))).Point) : StateRing) = 1 from rfl, mul_one]
    refine congrArg (fun z => PowerSeries.X * PowerSeries.C (hbarMonomial z (-1))) ?_
    simp [matrix]
    ring
  · have h0 : ∀ r s, factor p b (((⟨Sum.inr r, (1 : ℝ)⟩ : ((compositeSpace n N Unit ρ' aPart
        deg').prod (lineSpace (lineDegree p))).Point) :: ⟨Sum.inr s, (1 : ℝ)⟩ :: x :: l).map
          (frameVariable lineIndex)) = 0 := fun r s => by
      rw [factor, Pi.add_apply, Pi.smul_apply, action_eq_zero p b _ (by simp)]
      simp [one]
    refine (Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      (congrArg (_ • ·) (h0 r s)).trans (smul_zero _)).trans ?_
    simp [one]

/-- The factor is one on composite fields. -/
theorem lineFactor_composite (l : List (compositeSpace n N Unit ρ' aPart deg').Point) :
    lineFactor p b (l.map fun x => (⟨Sum.inl x.1, x.2⟩ : ((compositeSpace n N Unit ρ' aPart
      deg').prod (lineSpace (lineDegree p))).Point)) = one l := by
  have h : action p b ((l.map fun x => (⟨Sum.inl x.1, x.2⟩ : ((compositeSpace n N Unit ρ' aPart
      deg').prod (lineSpace (lineDegree p))).Point)).map (frameVariable lineIndex)) = 0 := by
    rcases l with _ | ⟨⟨x | x, v⟩, l⟩
    · rfl
    · exact isEmptyElim x.2.2
    · rfl
  rw [lineFactor, factor, Pi.add_apply, Pi.smul_apply, h, smul_zero, add_zero]
  simp [one]

/-- The expectation value is a polynomial of degree one. -/
theorem coeff_expectationValue_lineFactor
    (l : List (compositeSpace n N Unit ρ' aPart deg').Point) (k : ℕ) :
    PowerSeries.coeff k (expectationValue (lineDegree p) (unitMatrix p ha) _ (lineFactor p b) l) =
      if k = 0 then one l
      else if k = 1 then
        PowerSeries.X * PowerSeries.C (hbarMonomial ((-1) ^ p * b / a : ℝ) (-1)) * one l
      else 0 := by
  have h1 := funext
    (contraction_lineFactor (n := n) (N := N) (aPart := aPart) (deg' := deg') p ha b)
  have h2 : ∀ k, (wickContraction (lineDegree p) (unitMatrix p ha : Matrix (Fin 2) (Fin 2) ℝ)
      (compositeSpace n N Unit ρ' aPart deg'))^[k + 1] (fun l => PowerSeries.X * PowerSeries.C
        (hbarMonomial (Complex.I * ((-1) ^ (p + 1) * 2 * b / a : ℝ)) (-1)) * one l :
          _ → StateRing) = 0 := by
    intro k
    induction k with
    | zero =>
      funext l
      simp [wickContraction, one]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      funext l
      simp [wickContraction]
  rw [expectationValue, PowerSeries.coeff_mk]
  rcases k with _ | _ | k
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, Function.iterate_zero,
      id_eq, if_true]
    exact lineFactor_composite p b l
  · rw [zero_add, Function.iterate_one, h1, if_neg one_ne_zero, if_pos rfl]
    show _ • (_ * one (l.map _)) = _
    rw [← smul_mul_assoc, smul_vertexTerm]
    refine congrArg₂ (· * ·) (congrArg
      (fun z => PowerSeries.X * PowerSeries.C (hbarMonomial z (-1))) ?_) (by simp [one])
    push_cast
    linear_combination (-(-1 : ℂ) ^ p * b / a) * Complex.I_sq
  · rw [Function.iterate_succ_apply, h1, h2]
    simp

/-- **The expectation value of `1 + λ (i/ħ) b z z⁺` is `1 ∓ λ b / a`**, as `a + λ b` takes the place
of `a` in the Gaussian integral. -/
theorem isValueAtHbar_factor (l : List (compositeSpace n N Unit ρ' aPart deg').Point) :
    IsValueAtHbar (expectationValue (lineDegree p) (unitMatrix p ha) _ (lineFactor p b) l)
      ((1 + PowerSeries.X * PowerSeries.C (hbarMonomial ((-1) ^ p * b / a : ℝ) 0)) * one l) := by
  have h := isValueAtHbar_sum 2 fun j hj => (coeff_expectationValue_lineFactor p ha b l j).trans
    ((if_neg (by omega)).trans (if_neg (by omega)))
  rw [Finset.sum_range_succ, Finset.sum_range_one, coeff_expectationValue_lineFactor,
    coeff_expectationValue_lineFactor, if_pos rfl, if_neg one_ne_zero, if_pos rfl] at h
  convert h using 1
  rw [add_mul]
  refine congrArg₂ (· + ·) (congrArg (· * one l) ?_) ?_
  · simp [hbarMonomial]
  · rw [← mul_assoc]
    refine congrArg (· * one l) ?_
    rw [mul_left_comm, ← map_mul]
    simp [hbarMonomial]

end FieldTheoryResults.BVBFV.AcyclicPair
