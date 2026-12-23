/-
Tests of the Hilbert-scheme invariant of torus knots.
-/
import Canon.EllipticHall.HilbertInvariant
import Canon.EllipticHall.HilbertInvariant.Witnesses.FullTwists
import Canon.Lemmas.FurtherTheory.EllipticHall.FixedPointBasis
import Canon.Lemmas.FurtherTheory.EllipticHall.HorizontalRay
import Canon.Lemmas.FurtherTheory.EllipticHall.PrincipalValue
import Canon.Lemmas.FurtherTheory.EllipticHall.UnknotClasses
import Canon.SymmetricFunction.ModifiedMacdonald.Sanity

/-!
# Tests of the localised classes and of the invariant

For algebraically independent `q`, `t` in any field of characteristic zero:

* every isomorphism of the geometric action with the polynomial representation gives, up to a
  factor, the correspondence of classes and symmetric functions;
* the class of a fixed point corresponds to its modified Macdonald function; the functions of the
  fixed points of at most two points are `1`, `h₁`, `h₂ + q e₂` and `h₂ + t e₂`, and every symmetric
  function corresponds to exactly one class;
* exchanging `q` and `t` transposes the diagrams of the fixed points, and the line bundle `O(1)`
  corresponds to the operator `∇`;
* the classes of fixed points are joint eigenvectors of the vertical generators, whose eigenvalues
  are the power sums of the weights of the boxes;
* there is exactly one Macdonald representation, and every torus knot has exactly one invariant in
  every colour: the sum over the fixed points of the class that its element of the algebra makes of
  the empty subscheme, and a principal specialisation;
* each full twist multiplies the class by `O(1)`, and the unknots `(1, m)` have their invariants in
  every colour;
* in the colour of one box it is symmetric in `q` and `t` up to a factor, and it is computed for the
  unknots `(1, m)` and `(n, ±1)` and all torus knots with two strands, the trefoil among them.

For dependent `q`, `t` and for vectors that are not primitive there are none.
-/

noncomputable section

namespace EllipticHall.HilbertInvariantTests

open MvPolynomial SymmetricFunction SymmetricFunction.MacdonaldSanity
  SymmetricFunction.ModifiedMacdonaldTests HallAlgebra FurtherTheory FurtherNotions.HilbertAction
  SkeinStructure

variable {K : Type*} [Field K] [CharZero K] {q t : K}

/-! ### The classes of the fixed points -/

/-- The Macdonald function of a row of two boxes. -/
theorem isMacdonaldFunction_row_generic (h : AlgebraicIndependent ℚ ![q, t]) :
    IsMacdonaldFunction q t row (X 1 + ((q - t) / (1 - q * t)) • (X 0 * X 0 - X 1)) := by
  obtain ⟨P, hP, -⟩ := existsUnique_isMacdonaldFunction h row
  convert hP using 1
  obtain ⟨_, ht, c, hc, rfl, -⟩ := hP
  have ho := hc.2.2 column column_le_row row_ne_column.symm
  rw [sum_row_column hc (fun A a => a * schurPairing q t A column) (by simp), hc.1,
    schurPairing_column _ _ _ (Or.inl rfl), schurPairing_column _ _ _ (Or.inr rfl)] at ho
  rw [sum_row_column hc (fun A a => a • schur K A) (by simp), hc.1, one_smul,
    SmallDiagrams.schur_row_eq_X K (n := 1) row_lens.2.2.1 row_lens.2.2.2.1, TwoBoxes.schur_column]
  congr 2
  have hq1 : 1 - q ≠ 0 := fun e => by
    have := (eq_zero_of_zpow_mul_zpow_eq_one h (a := 1) (b := 0)
      (by simpa using (sub_eq_zero.1 e).symm)).1
    omega
  have h1 : 1 - t ≠ 0 := sub_ne_zero.2 fun e => ht 0 (by simpa using e.symm)
  have h2 : 1 + t ≠ 0 := fun e => ht 1 (by linear_combination (t - 1) * e)
  have h12 : 1 - t ^ 2 ≠ 0 := sub_ne_zero.2 fun e => ht 1 e.symm
  have hqt : 1 - q * t ≠ 0 := fun e => by
    have := (eq_zero_of_zpow_mul_zpow_eq_one h (a := 1) (b := 1)
      (by simpa using (sub_eq_zero.1 e).symm)).1
    omega
  rw [div_eq_iff hqt]
  simp only [coeff_values] at ho
  push_cast at ho
  field_simp at ho
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hq1 h1) two_ne_zero) ?_
  linear_combination -ho

/-- The modified Macdonald functions of at most two boxes. -/
theorem isModifiedMacdonald_values (h : AlgebraicIndependent ℚ ![q, t]) :
    IsModifiedMacdonald q t ⊥ 1 ∧ IsModifiedMacdonald q t box (X 0) ∧
      IsModifiedMacdonald q t row (X 1 + q • (X 0 * X 0 - X 1)) ∧
      IsModifiedMacdonald q t column (X 1 + t • (X 0 * X 0 - X 1)) := by
  have ht0 : t ≠ 0 := h.ne_zero 1
  have hinv : AlgebraicIndependent ℚ ![q, t⁻¹] := by
    simpa using algebraicIndependent_zpow h one_ne_zero (neg_ne_zero.2 one_ne_zero)
  have hmon : ∀ a b : ℤ, q ^ a * t⁻¹ ^ b = 1 → a = 0 ∧ b = 0 := fun a b =>
    eq_zero_of_zpow_mul_zpow_eq_one hinv
  have ht : ∀ k : ℕ, t⁻¹ ^ (k + 1) ≠ 1 := fun k e => by
    have := (hmon 0 (k + 1) (by rw [zpow_zero, one_mul]; exact_mod_cast e)).2
    omega
  refine ⟨isModifiedMacdonald_bot q t ht, isModifiedMacdonald_box q t ht, ?_,
    isModifiedMacdonald_column q t ht ht0⟩
  refine ⟨_, isMacdonaldFunction_row_generic hinv, ?_⟩
  have hc : row.cells = {(0, 0), (0, 1)} := by decide
  have hr : row.colLen 1 = 1 := SmallDiagrams.colLen_eq fun i => by
    rcases i with _ | i <;> simp [YoungDiagram.mem_ofRowLens]
  obtain ⟨h0, h1⟩ := powerSumScaling_X (K := K) fun k => (1 - t⁻¹ ^ k)⁻¹
  have a1 : 1 - t⁻¹ ≠ 0 := sub_ne_zero.2 fun e => ht 0 (by simpa using e.symm)
  have a2 : 1 - t⁻¹ ^ 2 ≠ 0 := sub_ne_zero.2 fun e => ht 1 e.symm
  have aq : 1 - q * t⁻¹ ≠ 0 := fun e => by
    have := (hmon 1 1 (by simpa using (sub_eq_zero.1 e).symm)).1
    omega
  have hF : t ^ (∑ b ∈ row.cells, b.1) * integralFormFactor q t⁻¹ row =
      (1 - q * t⁻¹) * (1 - t⁻¹) := by
    simp [integralFormFactor, hc, hr, row_lens]
  rw [hF, map_add, map_smul, map_sub, map_mul, h0]
  have : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  refine MvPolynomial.funext fun x => ?_
  have e1 := congrArg (eval x) h1
  simp only [pow_one, smul_eq_C_mul, map_mul, map_pow, map_sub, map_add, map_ofNat, eval_C,
    eval_X] at e1 ⊢
  generalize eval x (powerSumScaling _ (X 1)) = y at e1 ⊢
  obtain rfl : y = ((1 - t⁻¹)⁻¹ ^ 2 * x 0 ^ 2 + (1 - t⁻¹ ^ 2)⁻¹ * (2 * x 1 - x 0 ^ 2)) / 2 := by
    rw [eq_div_iff two_ne_zero]
    linear_combination e1
  generalize t⁻¹ = T at *
  field_simp
  ring

/-- The class of the fixed point of `μ` corresponds to the modified Macdonald function of `μ`. -/
theorem isFixedPointExpansion_single_iff (hqt : AlgebraicIndependent ℚ ![q, t]) (μ : YoungDiagram)
    (H : MvPolynomial ℕ K) :
    IsFixedPointExpansion q t H (Finsupp.single μ 1) ↔ IsModifiedMacdonald q t μ H :=
  (isModifiedMacdonald_iff hqt).symm

/-- Values: the classes of the fixed points of the Hilbert schemes of at most two points. -/
theorem isFixedPointExpansion_values (hqt : AlgebraicIndependent ℚ ![q, t]) :
    IsFixedPointExpansion q t 1 (Finsupp.single ⊥ 1) ∧
      IsFixedPointExpansion q t (X 0) (Finsupp.single box 1) ∧
      IsFixedPointExpansion q t (X 1 + q • (X 0 * X 0 - X 1)) (Finsupp.single row 1) ∧
      IsFixedPointExpansion q t (X 1 + t • (X 0 * X 0 - X 1)) (Finsupp.single column 1) := by
  obtain ⟨h0, h1, h2, h3⟩ := isModifiedMacdonald_values hqt
  exact ⟨(isModifiedMacdonald_iff hqt).1 h0, (isModifiedMacdonald_iff hqt).1 h1,
    (isModifiedMacdonald_iff hqt).1 h2, (isModifiedMacdonald_iff hqt).1 h3⟩

/-- **The isomorphism is unique up to a factor**: every isomorphism of the geometric action with the
polynomial representation conjugated by `φ` is, after division by its constant value at the class of
the empty subscheme, the correspondence. -/
theorem isFixedPointExpansion_of_isomorphism
    {A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)} (hA : IsGeometricAction q t A)
    {ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    (hρ : IsMacdonaldRepresentation q⁻¹ t ρ) {Φ : (YoungDiagram →₀ K) ≃ₗ[K] MvPolynomial ℕ K}
    (hΦ : ∀ a c, Φ (A a c) = powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹)
      (ρ a (powerSumScaling (fun k => 1 - t⁻¹ ^ k) (Φ c)))) :
    ∃ a : K, a ≠ 0 ∧ Φ (Finsupp.single ⊥ 1) = C a ∧
      ∀ f c, IsFixedPointExpansion q t f c ↔ Φ c = a • f := by
  have hqt := hA.independent
  obtain ⟨B, hB⟩ := exists_modifiedBasis hqt
  have hB1 : B ⊥ = 1 := eq_one_of_isModifiedMacdonald_bot ((hB ⊥ _).2 rfl)
  have h01 : ((0, 1) : ℤ × ℤ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  -- a vertical operator kills the class of the empty subscheme, and only constants
  have h0 : geometricOperator ρ ⟨(0, 1), h01⟩ le_rfl (Φ (Finsupp.single ⊥ 1)) = 0 :=
    (hΦ _ _).symm.trans (by rw [hA.tautological 1 _ _ rfl]; simp)
  have hrepr : Φ (Finsupp.single ⊥ 1) = B.repr (Φ (Finsupp.single ⊥ 1)) ⊥ • 1 := by
    refine B.repr.injective (Finsupp.ext fun μ => ?_)
    rw [← hB1, map_smul, B.repr_self, Finsupp.smul_single_one]
    obtain rfl | hμ := eq_or_ne μ ⊥
    · rw [Finsupp.single_eq_same]
    have e := repr_vertical hqt hρ hB (x := ⟨(0, 1), h01⟩) le_rfl rfl (Φ (Finsupp.single ⊥ 1)) μ
    rw [h0, map_zero, Finsupp.zero_apply, eq_comm] at e
    rw [Finsupp.single_eq_of_ne hμ]
    refine (mul_eq_zero.1 e).resolve_left fun e => hμ (eq_of_sum_zpow_eq hqt ?_)
    simpa using e
  set a := B.repr (Φ (Finsupp.single ⊥ 1)) ⊥
  have ha : a ≠ 0 := fun h => by simp [h] at hrepr
  have hiso : ∀ c, IsFixedPointExpansion q t (a⁻¹ • Φ c) c := fun c =>
    ⟨A, ρ, Φ.trans (LinearEquiv.smulOfNeZero K _ a⁻¹ (inv_ne_zero ha)), hA, hρ,
      fun x c => by simp [hΦ], by simp [hrepr, ha], rfl⟩
  have key : ∀ f c, IsFixedPointExpansion q t f c ↔ f = c.sum fun μ b => b • B μ := fun f c =>
    isFixedPointExpansion_iff.trans
      ((and_iff_right hqt).trans (FixedPoint.isFixedPointExpansion_iff hB))
  refine ⟨a, ha, by rw [hrepr, smul_eq_C_mul, mul_one], fun f c => ?_⟩
  rw [key, ← (key _ c).1 (hiso c), eq_inv_smul_iff₀ ha, eq_comm]

/-- **The correspondence carries the geometric action to the polynomial representation**, whose
operator `P` becomes `φ P φ⁻¹`; so `(q - 1) u_(1,0)` acts on the classes as `p₁ / (1 - t⁻¹)`. -/
theorem isFixedPointExpansion_horizontal
    {A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)} (hA : IsGeometricAction q t A)
    {f : MvPolynomial ℕ K} {c : YoungDiagram →₀ K} (h : IsFixedPointExpansion q t f c) {x : Index}
    (hx : 0 ≤ (x : ℤ × ℤ).1) (hx1 : (x : ℤ × ℤ) = (1, 0)) :
    IsFixedPointExpansion q t (powerSum K 1 * f)
      (((q - 1) * (1 - t⁻¹)) • A (nonnegativeU q⁻¹ t x hx) c) := by
  obtain ⟨A', ρ, Φ, hA', hρ, hΦ, h1, rfl⟩ := h
  obtain rfl := hA'.unique hA
  refine ⟨A', ρ, Φ, hA, hρ, hΦ, h1, ?_⟩
  rw [map_smul, hΦ]
  exact geometricOperator_horizontal hA.independent hρ hx hx1 (Φ c)

/-- **The correspondence carries the line bundle `O(1)` to the operator `∇`**: the product with
`O(1)` multiplies the class of the fixed point `μ` by the weight of its boxes, and `∇` does the same
with the modified Macdonald function of `μ`. -/
theorem isFixedPointExpansion_nabla {D : Module.End K (YoungDiagram →₀ K)}
    (hD : ∀ μ, D (Finsupp.single μ 1) = Finsupp.single μ (∏ b ∈ μ.cells, q ^ b.2 * t ^ b.1))
    {N : Module.End K (MvPolynomial ℕ K)}
    (hN : ∀ μ H, IsModifiedMacdonald q t μ H → N H = (∏ b ∈ μ.cells, q ^ b.2 * t ^ b.1) • H)
    {f : MvPolynomial ℕ K} {c : YoungDiagram →₀ K} (h : IsFixedPointExpansion q t f c) :
    IsFixedPointExpansion q t (N f) (D c) := by
  obtain ⟨A, ρ, Φ, hA, hρ, hΦ, h1, rfl⟩ := h
  refine ⟨A, ρ, Φ, hA, hρ, hΦ, h1, ?_⟩
  suffices Φ.toLinearMap ∘ₗ D = N ∘ₗ Φ.toLinearMap from LinearMap.congr_fun this c
  refine Finsupp.lhom_ext' fun μ => LinearMap.ext_ring ?_
  change Φ (D (Finsupp.single μ 1)) = N (Φ (Finsupp.single μ 1))
  rw [hD, ← Finsupp.smul_single_one, map_smul,
    hN μ _ ((isModifiedMacdonald_iff hA.independent).2 ⟨A, ρ, Φ, hA, hρ, hΦ, h1, rfl⟩)]

/-- Value: `(q - t) e₂` is the difference of the classes of the two fixed points of two points. -/
theorem isFixedPointExpansion_sub (hqt : AlgebraicIndependent ℚ ![q, t]) :
    IsFixedPointExpansion q t ((q - t) • (X 0 * X 0 - X 1))
      (Finsupp.single row 1 - Finsupp.single column 1) := by
  classical
  obtain ⟨-, -, h2, h3⟩ := isModifiedMacdonald_values hqt
  refine isFixedPointExpansion_iff.2 ⟨hqt, fun μ => if μ = row then X 1 + q • (X 0 * X 0 - X 1)
    else X 1 + t • (X 0 * X 0 - X 1), fun μ hμ => ?_, ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_sub hμ) with hμ | hμ <;>
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hμ)
    · simpa only [if_true] using h2
    · simpa only [if_neg row_ne_column.symm] using h3
  · rw [Finsupp.sum_sub_index fun μ a b => sub_smul a b _, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp)]
    simp only [if_true, if_neg row_ne_column.symm, one_smul, add_sub_add_left_eq_sub, sub_smul]

/-- Every symmetric function has exactly one expansion in the fixed points. -/
theorem existsUnique_expansion (hqt : AlgebraicIndependent ℚ ![q, t]) (f : MvPolynomial ℕ K) :
    ∃! c, IsFixedPointExpansion q t f c :=
  existsUnique_isFixedPointExpansion hqt f

/-- Exchanging `q` and `t` transposes the diagrams: `H̃_μ(q, t) = H̃_μ'(t, q)`. -/
theorem isFixedPointExpansion_transpose_iff {f : MvPolynomial ℕ K} {c : YoungDiagram →₀ K} :
    IsFixedPointExpansion t q f (c.mapDomain YoungDiagram.transpose) ↔
      IsFixedPointExpansion q t f c := by
  refine ⟨fun h => ?_, isFixedPointExpansion_transpose⟩
  have := isFixedPointExpansion_transpose h
  rwa [← Finsupp.mapDomain_comp, show YoungDiagram.transpose ∘ YoungDiagram.transpose = id from
    funext YoungDiagram.transpose_transpose, Finsupp.mapDomain_id] at this

/-- Failing examples: `0` is not the class of a fixed point, and `p₁` is not twice one. -/
theorem not_isFixedPointExpansion (hqt : AlgebraicIndependent ℚ ![q, t]) :
    ¬ IsFixedPointExpansion q t 0 (Finsupp.single box 1) ∧
      ¬ IsFixedPointExpansion q t (X 0) (Finsupp.single box 2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 : IsFixedPointExpansion q t 0 0 :=
      isFixedPointExpansion_iff.2 ⟨hqt, fun _ => 0, by simp, by simp⟩
    have := DFunLike.congr_fun ((existsUnique_expansion hqt 0).unique h h0) box
    simp at this
  · have := DFunLike.congr_fun ((existsUnique_expansion hqt _).unique h
      (isFixedPointExpansion_values hqt).2.1) box
    norm_num at this

/-- Failing examples: for dependent parameters nothing has an expansion. -/
theorem not_isFixedPointExpansion_of_dependent :
    (∀ (q : K) f c, ¬ IsFixedPointExpansion q q f c) ∧
      ∀ (f : MvPolynomial ℕ ℚ) c, ¬ IsFixedPointExpansion 2 3 f c := by
  refine ⟨fun q f c h => ?_, fun f c h => ?_⟩
  · exact absurd ((isFixedPointExpansion_iff.1 h).1.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)
  · exact (isFixedPointExpansion_iff.1 h).1.transcendental 0 (isAlgebraic_algebraMap (2 : ℚ))

/-! ### The representation on functions of degree at most two -/

variable {ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)}

/-- The classes of fixed points are joint eigenvectors of the generators `u_(0,k)`, `k > 0`: the
eigenvalue is the `k`th power sum of the weights of the boxes. -/
theorem apply_fixedPoint (h : IsMacdonaldRepresentation q⁻¹ t ρ) {μ : YoungDiagram}
    {f : MvPolynomial ℕ K}
    (hf : IsFixedPointExpansion q t (powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) f)
      (Finsupp.single μ 1)) {k : ℕ} (hk : 0 < k) {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1)
    (hxk : (x : ℤ × ℤ) = (0, (k : ℤ))) :
    ρ (nonnegativeU q⁻¹ t x hx) f = (∑ b ∈ μ.cells, (q ^ b.2 * t ^ b.1) ^ k) • f := by
  obtain ⟨hqt, H, hH, e⟩ := isFixedPointExpansion_iff.1 hf
  obtain ⟨P, hP, hPH⟩ := hH μ (by simp)
  rw [Finsupp.sum_single_index (by simp), one_smul, hPH, ← map_smul] at e
  have hP' : IsMacdonaldFunction q⁻¹ t μ P := by
    have := SkeinStructure.Macdonald.isMacdonaldFunction_inv (hqt.ne_zero 0)
      (inv_ne_zero (hqt.ne_zero 1)) hP
    rwa [inv_inv] at this
  rw [(powerSumScaling_bijective hqt).1 e, map_smul, h.vertical k x hx hxk μ P hP', smul_comm]
  simp [verticalEigenvalue, Int.sign_natCast_of_ne_zero hk.ne']

/-- The Macdonald function `P_(2)(q⁻¹, t)` of a row of two boxes. -/
theorem isMacdonaldFunction_row_inv (hqt : AlgebraicIndependent ℚ ![q, t]) :
    IsMacdonaldFunction q⁻¹ t row (X 1 + ((1 - q * t) / (q - t)) • (X 0 * X 0 - X 1)) := by
  have hq : q ≠ 0 := hqt.ne_zero 0
  convert isMacdonaldFunction_row_generic (algebraicIndependent_inv_left hqt) using 3
  rw [← mul_div_mul_left (q⁻¹ - t) (1 - q⁻¹ * t) hq]
  congr 1 <;> field_simp

/-- Values of `u_(0,1)` and `u_(0,-1)`. -/
theorem apply_vertical (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) {e : ℤ} (he : e = 1 ∨ e = -1) {y : Index}
    (hy : 0 ≤ (y : ℤ × ℤ).1) (hye : (y : ℤ × ℤ) = (0, e)) :
    ρ (nonnegativeU q⁻¹ t y hy) 1 = 0 ∧ ρ (nonnegativeU q⁻¹ t y hy) (X 0) = (e : K) • X 0 ∧
      ρ (nonnegativeU q⁻¹ t y hy) (X 1 + ((1 - q * t) / (q - t)) • (X 0 * X 0 - X 1)) =
        ((e : K) * (1 + q ^ e)) • (X 1 + ((1 - q * t) / (q - t)) • (X 0 * X 0 - X 1)) ∧
      ρ (nonnegativeU q⁻¹ t y hy) (X 0 * X 0 - X 1) =
        ((e : K) * (1 + t ^ e)) • (X 0 * X 0 - X 1) := by
  have ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1 := fun k => (h.generic.2.2 (k + 1) k.succ_pos).2
  have hc : box.cells = {(0, 0)} ∧ row.cells = {(0, 0), (0, 1)} ∧
      column.cells = {(0, 0), (1, 0)} := by decide
  have hs : (Int.sign e : K) = e := by obtain rfl | rfl := he <;> simp
  have hcol := isMacdonaldFunction_column q⁻¹ t ht
  rw [TwoBoxes.schur_column] at hcol
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.vertical e y hy hye ⊥ 1 (MacdonaldSanity.bot q⁻¹ t ht)]
    simp [verticalEigenvalue]
  · rw [h.vertical e y hy hye box _ (isMacdonaldFunction_box q⁻¹ t ht)]
    simp [verticalEigenvalue, hc.1, hs]
  · rw [h.vertical e y hy hye row _ (isMacdonaldFunction_row_inv hqt)]
    simp [verticalEigenvalue, hc.2.1, hs]
  · rw [h.vertical e y hy hye column _ hcol]
    simp [verticalEigenvalue, hc.2.2, hs]

/-- Values of `u_(1,k)`: adding a box of weight `χ` to a Macdonald function takes the factor
`χ^k`. -/
theorem apply_one (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) (k : ℤ) :
    ∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1), (x : ℤ × ℤ) = (1, k) →
      (q - 1) • ρ (nonnegativeU q⁻¹ t x hx) 1 = X 0 ∧
        (q - 1) • ρ (nonnegativeU q⁻¹ t x hx) (X 0) =
          q ^ k • (X 1 + ((1 - q * t) / (q - t)) • (X 0 * X 0 - X 1)) +
            (t ^ k * ((q - 1) * (1 + t) / (q - t))) • (X 0 * X 0 - X 1) := by
  have hq0 : q ≠ 0 := hqt.ne_zero 0
  have ht0 : t ≠ 0 := hqt.ne_zero 1
  have hqt' : q - t ≠ 0 := sub_ne_zero.2 fun e => by
    have := (eq_zero_of_zpow_mul_zpow_eq_one hqt (a := 1) (b := -1) (by simp [e, ht0])).1
    omega
  -- the step from `k` to `k + e`
  have step : ∀ (e k : ℤ), e = 1 ∨ e = -1 → (∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1),
      (x : ℤ × ℤ) = (1, k) → (q - 1) • ρ (nonnegativeU q⁻¹ t x hx) 1 = X 0 ∧
        (q - 1) • ρ (nonnegativeU q⁻¹ t x hx) (X 0) =
          q ^ k • (X 1 + ((1 - q * t) / (q - t)) • (X 0 * X 0 - X 1)) +
            (t ^ k * ((q - 1) * (1 + t) / (q - t))) • (X 0 * X 0 - X 1)) →
      ∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1), (x : ℤ × ℤ) = (1, k + e) →
        (q - 1) • ρ (nonnegativeU q⁻¹ t x hx) 1 = X 0 ∧
        (q - 1) • ρ (nonnegativeU q⁻¹ t x hx) (X 0) =
          q ^ (k + e) • (X 1 + ((1 - q * t) / (q - t)) • (X 0 * X 0 - X 1)) +
            (t ^ (k + e) * ((q - 1) * (1 + t) / (q - t))) • (X 0 * X 0 - X 1) := by
    intro e k he ih z hz hze
    have hx0 : ((1, k) : ℤ × ℤ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
    have hy0 : ((0, e) : ℤ × ℤ) ≠ 0 := fun h => by
      have : e = 0 := congrArg Prod.snd h
      omega
    obtain ⟨h1, hX⟩ := ih ⟨(1, k), hx0⟩ zero_le_one rfl
    obtain ⟨v1, vX, vr, vc⟩ := apply_vertical hqt h he (y := ⟨(0, e), hy0⟩) le_rfl rfl
    set U := ρ (nonnegativeU q⁻¹ t ⟨(1, k), hx0⟩ zero_le_one) with hU
    set V := ρ (nonnegativeU q⁻¹ t ⟨(0, e), hy0⟩ le_rfl) with hV
    have key : ∀ f, ρ (nonnegativeU q⁻¹ t z hz) f = (e : K) • (V (U f) - U (V f)) := fun f => by
      rw [hU, hV]
      obtain rfl | rfl := he
      · rw [Int.cast_one, one_smul]
        exact apply_add hqt h _ _ hz (by simp [det]) (by rw [hze]; rfl) f
      · rw [Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub]
        exact apply_add hqt h _ _ hz (by simp [det]) (by rw [hze, add_comm]; rfl) f
    have hee : (e : K) * e = 1 := by obtain rfl | rfl := he <;> norm_num
    rw [key, key, v1, vX]
    refine ⟨?_, ?_⟩
    · rw [map_zero, sub_zero, smul_comm, ← map_smul, h1, vX, smul_smul, hee, one_smul]
    · rw [smul_comm, smul_sub, ← map_smul, hX, map_add, map_smul, map_smul, vr, vc, map_smul,
        smul_comm (q - 1), hX, zpow_add₀ hq0, zpow_add₀ ht0]
      generalize (X 1 + ((1 - q * t) / (q - t)) • (X 0 * X 0 - X 1) : MvPolynomial ℕ K) = R
      generalize (X 0 * X 0 - X 1 : MvPolynomial ℕ K) = C
      match_scalars
      · linear_combination q ^ k * q ^ e * hee
      · linear_combination t ^ k * ((q - 1) * (1 + t) / (q - t)) * t ^ e * hee
  induction k using Int.induction_on with
  | zero =>
    intro x hx hxe
    have hm : ∀ f, (q - 1) • ρ (nonnegativeU q⁻¹ t x hx) f = X 0 * f := fun f => by
      have := h.horizontal x hx hxe f
      rwa [inv_inv, show powerSum K 1 = X 0 by rw [powerSum]; simp [complete]] at this
    refine ⟨by rw [hm, mul_one], ?_⟩
    rw [hm, zpow_zero, zpow_zero]
    match_scalars <;> field_simp <;> ring
  | succ k ih => exact step 1 k (Or.inl rfl) ih
  | pred k ih => exact step (-1) (-k) (Or.inr rfl) ih

/-- The class `P_(2,2k+1) · 1` before the plethysm. -/
theorem apply_two (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) (k : ℤ) {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1)
    (hxe : (x : ℤ × ℤ) = (2, 2 * k + 1)) :
    (q - 1) • ρ (nonnegativeU q⁻¹ t x hx) 1 =
      q ^ k • (X 1 + ((1 - q * t) / (q - t)) • (X 0 * X 0 - X 1)) -
        (t ^ k * (1 - t ^ 2) / (q - t)) • (X 0 * X 0 - X 1) := by
  have hq0 : q ≠ 0 := hqt.ne_zero 0
  have ht0 : t ≠ 0 := hqt.ne_zero 1
  have hq1 : q - 1 ≠ 0 := fun e => by
    have := (eq_zero_of_zpow_mul_zpow_eq_one hqt (a := 1) (b := 0)
      (by simpa using sub_eq_zero.1 e)).1
    omega
  have h0 : ∀ k : ℤ, ((1, k) : ℤ × ℤ) ≠ 0 := fun k h => one_ne_zero (congrArg Prod.fst h)
  obtain ⟨h1, hX⟩ := apply_one hqt h k ⟨_, h0 k⟩ zero_le_one rfl
  obtain ⟨h1', hX'⟩ := apply_one hqt h (k + 1) ⟨_, h0 (k + 1)⟩ zero_le_one rfl
  have hd : det ((1, k) : ℤ × ℤ) (1, k + 1) = 1 := by simp [det]
  have hs : ((2, 2 * k + 1) : ℤ × ℤ) = (1, k) + (1, k + 1) := by
    rw [Prod.mk_add_mk]
    congr 1
    ring
  rw [apply_add hqt h (x := ⟨_, h0 k⟩) (y := ⟨_, h0 (k + 1)⟩) zero_le_one zero_le_one hx hd
    (hxe.trans hs)]
  generalize ρ (nonnegativeU q⁻¹ t ⟨(1, k), h0 k⟩ zero_le_one) = U at h1 hX ⊢
  generalize ρ (nonnegativeU q⁻¹ t ⟨(1, k + 1), h0 (k + 1)⟩ zero_le_one) = U' at h1' hX' ⊢
  refine smul_right_injective _ hq1 ?_
  show (q - 1) • (q - 1) • (U' (U 1) - U (U' 1)) = (q - 1) • _
  rw [smul_sub, ← map_smul U', h1, ← map_smul U, h1', smul_sub, hX, hX', zpow_add_one₀ hq0,
    zpow_add_one₀ ht0]
  generalize (X 1 + ((1 - q * t) / (q - t)) • (X 0 * X 0 - X 1) : MvPolynomial ℕ K) = R
  generalize (X 0 * X 0 - X 1 : MvPolynomial ℕ K) = C
  match_scalars <;> ring

/-! ### The invariants -/

/-- For independent parameters there is exactly one Macdonald representation. -/
theorem existsUnique_representation (hqt : AlgebraicIndependent ℚ ![q, t]) :
    ∃! ρ, IsMacdonaldRepresentation q⁻¹ t ρ :=
  existsUnique_isMacdonaldRepresentation (algebraicIndependent_inv_left hqt)

/-- Every torus knot has exactly one invariant in every colour, for exactly one representation. -/
theorem existsUnique_isHilbertSchemeInvariant (hqt : AlgebraicIndependent ℚ ![q, t])
    (lam : YoungDiagram) {n : ℕ} {m : ℤ} (hn : 0 < n) (hco : IsCoprime (n : ℤ) m) :
    ∃! p : (nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)) × Polynomial K,
      IsHilbertSchemeInvariant q t p.1 n m hn p.2 lam := by
  obtain ⟨ρ, hρ, hu⟩ := existsUnique_representation hqt
  obtain ⟨P, hP, -⟩ := existsUnique_isMacdonaldFunction (algebraicIndependent_inv_right hqt) lam
  have hx : ((n : ℤ), m) ≠ 0 := fun h => hn.ne' (by simpa using congrArg Prod.fst h)
  obtain ⟨ι, hι, -⟩ := existsUnique_isRayMap (t := t) hρ.not_root (fun k => q ^ k - 1) ⟨_, hx⟩
    (Int.natCast_nonneg n)
  have e := isHilbertSchemeInvariant_iff_of_colour hqt hρ hn hco rfl hP hι
  refine ⟨(ρ, _), (e _).2 rfl, fun ⟨ρ', HS⟩ h => ?_⟩
  obtain rfl := hu ρ' h.2.1
  exact Prod.ext rfl ((e HS).1 h)

/-- **The invariant in the K-theory**: the element of the algebra is applied to the class of the
empty subscheme by the geometric action, and the Euler characteristics are summed over the fixed
points. -/
theorem isHilbertSchemeInvariant_iff_geometric
    {A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)} (hA : IsGeometricAction q t A)
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) {lam : YoungDiagram} {n : ℕ} {m : ℤ} (hn : 0 < n)
    (hco : IsCoprime (n : ℤ) m) {x : Index} (hxn : (x : ℤ × ℤ) = ((n : ℤ), m))
    {P : MvPolynomial ℕ K} (hP : IsMacdonaldFunction q t⁻¹ lam P)
    {ι : MvPolynomial ℕ K →ₐ[K] nonnegative q⁻¹ t} (hι : IsRayMap (fun k => q ^ k - 1) x ι)
    (HS : Polynomial K) :
    IsHilbertSchemeInvariant q t ρ n m hn HS lam ↔
      HS = HilbertScheme.exteriorEulerSeries q t (A (ι P) (Finsupp.single ⊥ 1)) := by
  have hqt := hA.independent
  obtain ⟨A', ρ', Φ, hA', hρ', hΦ, h1, -⟩ := (isFixedPointExpansion_values hqt).1
  obtain rfl := hA'.unique hA
  obtain rfl := (existsUnique_representation hqt).unique hρ' h
  rw [isHilbertSchemeInvariant_iff_of_colour hqt h hn hco hxn hP hι, ← exteriorEulerSeries_eq
    (c := A' (ι P) (Finsupp.single ⊥ 1)) ⟨A', ρ', Φ, hA', hρ', hΦ, h1, by rw [hΦ, h1, map_one]⟩]

/-- **Full twists**: the invariants of the torus knots `(n, m + k n)` in a colour come from one
class, whose coefficient at each fixed point takes the weight of the boxes as a factor for every
twist. -/
theorem exists_fullTwists (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) (lam : YoungDiagram) {n : ℕ} {m : ℤ} (hn : 0 < n)
    (hco : IsCoprime (n : ℤ) m) :
    ∃ c : YoungDiagram →₀ K, ∀ k : ℤ, IsHilbertSchemeInvariant q t ρ n (m + k * n) hn
      (∑ μ ∈ c.support, Polynomial.C (c μ * (∏ b ∈ μ.cells, q ^ b.2 * t ^ b.1) ^ k) *
        ∏ b ∈ μ.cells, (1 - Polynomial.C (q ^ b.2 * t ^ b.1) * Polynomial.X)) lam := by
  obtain ⟨P, hP, -⟩ := existsUnique_isMacdonaldFunction (algebraicIndependent_inv_right hqt) lam
  have hx : ∀ m : ℤ, ((n : ℤ), m) ≠ 0 := fun m h => hn.ne' (by simpa using congrArg Prod.fst h)
  have hmap := fun m : ℤ => existsUnique_isRayMap (t := t) h.not_root (fun k => q ^ k - 1)
    ⟨_, hx m⟩ (Int.natCast_nonneg n)
  obtain ⟨ι, hι, -⟩ := hmap m
  obtain ⟨A, -, -, hA, -⟩ := (isFixedPointExpansion_values hqt).1
  refine ⟨A (ι P) (Finsupp.single ⊥ 1), fun k => ?_⟩
  obtain ⟨ι', hι', -⟩ := hmap (m + k * n)
  have hco' : IsCoprime (n : ℤ) (m + k * n) := hco.add_mul_right_right k
  have e := apply_rayMap_add_mul hA hn rfl k rfl hι hι' P
  have hs : (A (ι' P) (Finsupp.single ⊥ 1)).support ⊆ (A (ι P) (Finsupp.single ⊥ 1)).support :=
    fun μ hμ => by
      rw [Finsupp.mem_support_iff, e] at hμ
      exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hμ)
  rw [isHilbertSchemeInvariant_iff_geometric hA h hn hco' rfl hP hι',
    HilbertScheme.exteriorEulerSeries, Finsupp.linearCombination_apply]
  refine ((Finsupp.sum_of_support_subset _ hs _ (by simp)).trans
    (Finset.sum_congr rfl fun μ _ => ?_)).symm
  rw [e, Polynomial.smul_eq_C_mul, mul_comm (_ ^ k)]

/-- Value: the invariant of the unknot `(1, m)` in the colour `λ`: each full twist gives the weight
of `λ`, and that of `(1, 0)` is `t^(-n(λ)) ∏ (1 - q^j t^i a) / ∏ (1 - q^arm t^(-leg-1))`, the
products over the boxes `(i, j)`. -/
theorem isHilbertSchemeInvariant_unknot_colour (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) (lam : YoungDiagram) (m : ℤ) (HS : Polynomial K) :
    IsHilbertSchemeInvariant q t ρ 1 m one_pos HS lam ↔
      Polynomial.C (t ^ (∑ b ∈ lam.cells, b.1) * integralFormFactor q t⁻¹ lam) * HS =
        Polynomial.C ((∏ b ∈ lam.cells, q ^ b.2 * t ^ b.1) ^ m) *
          ∏ b ∈ lam.cells, (1 - Polynomial.C (q ^ b.2 * t ^ b.1) * Polynomial.X) := by
  have hx : ∀ m : ℤ, ((1, m) : ℤ × ℤ) ≠ 0 := fun m h => one_ne_zero (congrArg Prod.fst h)
  obtain ⟨P, hP, -⟩ := existsUnique_isMacdonaldFunction (algebraicIndependent_inv_right hqt) lam
  have hmap := fun m : ℤ => existsUnique_isRayMap (t := t) h.not_root (fun k => q ^ k - 1)
    ⟨_, hx m⟩ zero_le_one
  obtain ⟨ι, hι, -⟩ := hmap 0
  obtain ⟨ι', hι', -⟩ := hmap m
  have h1 : ρ (ι P) 1 = P :=
    (apply_rayMap_horizontal h rfl (by simpa only [inv_inv] using hι) P 1).trans (mul_one P)
  set a := t ^ (∑ b ∈ lam.cells, b.1) * integralFormFactor q t⁻¹ lam
  have ha0 : a ≠ 0 := mul_ne_zero (pow_ne_zero _ (hqt.ne_zero 1))
    (integralFormFactor_ne_zero (algebraicIndependent_inv_right hqt) lam)
  obtain ⟨A, ρ', Φ, hA, hρ', hΦ, h0, -⟩ := (isFixedPointExpansion_values hqt).1
  obtain rfl := (existsUnique_representation hqt).unique hρ' h
  -- the class of the unknot `(1, 0)` is a multiple of that of the fixed point of the colour
  have e0 : a • A (ι P) (Finsupp.single ⊥ 1) = Finsupp.single lam 1 :=
    (existsUnique_expansion hqt _).unique
      ⟨A, ρ', Φ, hA, h, hΦ, h0, by rw [map_smul, hΦ, h0, map_one, h1]⟩
      ((isModifiedMacdonald_iff hqt).1 ⟨P, hP, rfl⟩)
  have e1 : a • A (ι' P) (Finsupp.single ⊥ 1) =
      Finsupp.single lam ((∏ b ∈ lam.cells, q ^ b.2 * t ^ b.1) ^ m) := Finsupp.ext fun μ => by
    have := DFunLike.congr_fun e0 μ
    rw [Finsupp.smul_apply, smul_eq_mul] at this ⊢
    rw [apply_rayMap_add_mul hA one_pos rfl m (by simp) hι hι', mul_left_comm, this]
    by_cases hμ : μ = lam
    · rw [hμ, Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one]
    · rw [Finsupp.single_eq_of_ne hμ, Finsupp.single_eq_of_ne hμ, mul_zero]
  rw [isHilbertSchemeInvariant_iff_geometric hA h one_pos isCoprime_one_left (by rfl) hP hι',
    ← mul_right_inj' (Polynomial.C_ne_zero.2 ha0), ← Polynomial.smul_eq_C_mul (a := a),
    ← Polynomial.smul_eq_C_mul (a := a), ← map_smul, e1]
  simp [HilbertScheme.exteriorEulerSeries, Polynomial.smul_eq_C_mul]

/-- In the colour of one box the localisation formula gives the principal specialisation,
`p_k ↦ (1 - a^k) / (1 - t^(-k))`, of `(q - 1) u_(n,m) · 1`. -/
theorem isHilbertSchemeInvariant_iff_principalSpecialization (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) {n : ℕ} {m : ℤ} (hn : 0 < n)
    (hco : IsCoprime (n : ℤ) m) {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1)
    (hxn : (x : ℤ × ℤ) = ((n : ℤ), m)) (HS : Polynomial K) :
    IsHilbertSchemeInvariant q t ρ n m hn HS ↔
      HS = principalSpecialization t⁻¹ Polynomial.X
        ((q - 1) • ρ (nonnegativeU q⁻¹ t x hx) 1) :=
  isHilbertSchemeInvariant_iff hqt h hn hco hx hxn HS

omit [CharZero K] in
/-- The principal specialisations of `h₁` and `h₂`. -/
theorem principalSpecialization_X (t : K) :
    principalSpecialization t (Polynomial.X : Polynomial K) (X 0) =
        (1 - Polynomial.X) * Polynomial.C (1 - t)⁻¹ ∧
      principalSpecialization t (Polynomial.X : Polynomial K) (X 1) =
        (1 - Polynomial.X) * Polynomial.C (1 - t)⁻¹ *
          ((1 - Polynomial.X * Polynomial.C t) * Polynomial.C (1 - t ^ 2)⁻¹) := by
  constructor <;>
    simp only [principalSpecialization, aeval_X, Finset.prod_range_succ, Finset.prod_range_zero,
      pow_zero, map_one, mul_one, one_mul, zero_add, pow_one, Polynomial.algebraMap_eq,
      Nat.reduceAdd]

/-- Value: the invariant of the torus knots `(1, m)`, unknots, is `(1 - a) / (1 - t⁻¹)`. -/
theorem isHilbertSchemeInvariant_one (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) (m : ℤ) :
    IsHilbertSchemeInvariant q t ρ 1 m one_pos
      (Polynomial.C (1 - t⁻¹)⁻¹ * (1 - Polynomial.X)) := by
  refine (isHilbertSchemeInvariant_iff hqt h one_pos isCoprime_one_left
    (x := ⟨(1, m), fun h => one_ne_zero (congrArg Prod.fst h)⟩) zero_le_one rfl _).2 ?_
  rw [(apply_one hqt h m _ zero_le_one rfl).1, (principalSpecialization_X _).1, mul_comm]

/-- Value: the invariants of all torus knots with two strands, `(2, 2k+1)`. -/
theorem isHilbertSchemeInvariant_two_iff (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) (k : ℤ) (HS : Polynomial K) :
    IsHilbertSchemeInvariant q t ρ 2 (2 * k + 1) two_pos HS ↔
      Polynomial.C ((1 - t⁻¹) * (t - q)) * HS = Polynomial.C t * ((1 - Polynomial.X) *
        (Polynomial.C (q ^ k) * (1 - Polynomial.C q * Polynomial.X) -
          Polynomial.C (t ^ k) * (1 - Polynomial.C t * Polynomial.X))) := by
  have hco : IsCoprime ((2 : ℕ) : ℤ) (2 * k + 1) := ⟨-k, 1, by push_cast; ring⟩
  have ht0 : t ≠ 0 := hqt.ne_zero 1
  have h1 : 1 - t⁻¹ ≠ 0 := by simpa using one_sub_inv_pow_ne_zero hqt 1 one_pos
  have h2 := one_sub_inv_pow_ne_zero hqt 2 two_pos
  have hqt' : t - q ≠ 0 := sub_ne_zero.2 fun e => by
    have := (eq_zero_of_zpow_mul_zpow_eq_one hqt (a := 1) (b := -1) (by simp [← e, ht0])).1
    omega
  rw [isHilbertSchemeInvariant_iff hqt h two_pos hco
    (x := ⟨(2, 2 * k + 1), fun h => two_ne_zero (congrArg Prod.fst h)⟩) zero_le_two rfl,
    apply_two hqt h k zero_le_two rfl,
    ← mul_right_inj' (Polynomial.C_ne_zero.2 (mul_ne_zero h1 hqt'))]
  refine Eq.congr_right ?_
  obtain ⟨e0, e1⟩ := principalSpecialization_X t⁻¹
  rw [map_sub, map_smul, map_smul, map_add, map_smul, map_sub,
    map_mul (principalSpecialization t⁻¹ Polynomial.X), e0, e1]
  have : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  refine Polynomial.funext fun a => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_smul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, smul_eq_mul]
  have e1 : t - 1 ≠ 0 := fun e => h1 (by rw [sub_eq_zero.1 e, inv_one, sub_self])
  have e2 : t ^ 2 - 1 ≠ 0 := fun e => h2 (by rw [inv_pow, sub_eq_zero.1 e, inv_one, sub_self])
  have e3 : q - t ≠ 0 := fun e => hqt' (by rw [sub_eq_zero.1 e, sub_self])
  rw [show (1 - t⁻¹)⁻¹ = t / (t - 1) by field_simp, show (1 - t⁻¹ ^ 2)⁻¹ = t ^ 2 / (t ^ 2 - 1) by
    field_simp]
  field_simp
  ring

/-- Values: the invariants of `(n + 1, 1)` and `(n + 1, -1)`, unknots, are
`(t a)^n (1 - a) / (1 - t⁻¹)` and `q^(-n) (1 - a) / (1 - t⁻¹)`. -/
theorem isHilbertSchemeInvariant_unknot (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) (n : ℕ) :
    IsHilbertSchemeInvariant q t ρ (n + 1) 1 n.succ_pos
        ((Polynomial.C t * Polynomial.X) ^ n *
          (Polynomial.C (1 - t⁻¹)⁻¹ * (1 - Polynomial.X))) ∧
      IsHilbertSchemeInvariant q t ρ (n + 1) (-1) n.succ_pos
        (Polynomial.C q⁻¹ ^ n * (Polynomial.C (1 - t⁻¹)⁻¹ * (1 - Polynomial.X))) := by
  have h0 : ∀ e : ℤ, e ≠ 0 → ((n : ℤ) + 1, e) ≠ 0 := fun e he h => he (congrArg Prod.snd h)
  obtain ⟨h1, h2⟩ := principalSpecialization_apply_unknot hqt h n (x := ⟨_, h0 1 one_ne_zero⟩)
    (y := ⟨_, h0 (-1) (by decide)⟩) (by positivity) (by positivity) rfl rfl
  refine ⟨(isHilbertSchemeInvariant_iff hqt h n.succ_pos ?_ _ (by simp) _).2 h1.symm,
    (isHilbertSchemeInvariant_iff hqt h n.succ_pos ?_ _ (by simp) _).2 h2.symm⟩
  exacts [isCoprime_one_right, isCoprime_one_right.neg_right]

/-- Value: the invariant of `(2, 3)`, the trefoil, is `-t (1 - a) (1 - a (q + t)) / (1 - t⁻¹)`. -/
theorem isHilbertSchemeInvariant_trefoil (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) :
    IsHilbertSchemeInvariant q t ρ 2 3 two_pos
      (Polynomial.C (-t / (1 - t⁻¹)) * ((1 - Polynomial.X) *
        (1 - Polynomial.C (q + t) * Polynomial.X))) := by
  have h1 : 1 - t⁻¹ ≠ 0 := by simpa using one_sub_inv_pow_ne_zero hqt 1 one_pos
  refine (isHilbertSchemeInvariant_two_iff hqt h 1 _).2 ?_
  rw [← mul_assoc, ← map_mul, show (1 - t⁻¹) * (t - q) * (-t / (1 - t⁻¹)) = -t * (t - q) by
    rw [mul_right_comm, mul_div_cancel₀ _ h1]]
  simp only [zpow_one, map_mul, map_sub, map_add, map_neg]
  ring

/-- The invariant of every torus knot is symmetric in `q` and `t` up to a factor, which comes from
the normalisation of `(q - 1) u_(n,m) · 1`. -/
theorem isHilbertSchemeInvariant_exchange
    {ρ' : nonnegative t⁻¹ q →ₐ[K] Module.End K (MvPolynomial ℕ K)} {n : ℕ} {m : ℤ} {hn : 0 < n}
    {HS HS' : Polynomial K} (h : IsHilbertSchemeInvariant q t ρ n m hn HS)
    (h' : IsHilbertSchemeInvariant t q ρ' n m hn HS') :
    Polynomial.C ((t - 1) * q ^ n) * HS = Polynomial.C ((q - 1) * t ^ n) * HS' :=
  isHilbertSchemeInvariant_symm h h'

/-- Example: over the field of rational functions in `q` and `t` the trefoil has its invariant. -/
theorem exists_isHilbertSchemeInvariant :
    let q : FractionRing (MvPolynomial (Fin 2) ℚ) := algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0)
    let t : FractionRing (MvPolynomial (Fin 2) ℚ) := algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1)
    ∃ ρ, IsHilbertSchemeInvariant q t ρ 2 3 two_pos
      (Polynomial.C (-t / (1 - t⁻¹)) * ((1 - Polynomial.X) *
        (1 - Polynomial.C (q + t) * Polynomial.X))) := by
  intro q t
  have hqt : AlgebraicIndependent ℚ ![q, t] := algebraicIndependent_variables (RingHom.id _)
  obtain ⟨ρ, hρ, -⟩ := existsUnique_representation hqt
  exact ⟨ρ, isHilbertSchemeInvariant_trefoil hqt hρ⟩

/-- Failing examples: no invariant for the vector `(2, 2)`, none for dependent parameters, and that
of an unknot is not `0`. -/
theorem not_isHilbertSchemeInvariant (HS : Polynomial K) :
    (∀ ρ lam, ¬ IsHilbertSchemeInvariant q t ρ 2 2 two_pos HS lam) ∧
      (∀ ρ n m hn lam, ¬ IsHilbertSchemeInvariant q q ρ n m hn HS lam) ∧
      ∀ ρ m, ¬ IsHilbertSchemeInvariant q t ρ 1 m one_pos 0 := by
  refine ⟨fun ρ lam h => ?_, fun ρ n m hn lam ⟨_, _, _, _, _, _, _, _, h, _⟩ => ?_,
    fun ρ m h => ?_⟩
  · exact absurd (Int.isCoprime_iff_gcd_eq_one.1 h.1) (by decide)
  · exact not_isFixedPointExpansion_of_dependent.1 q _ _ h
  · obtain ⟨hco, hρ, _, _, _, -, -, -, h1, -⟩ := id h
    have hqt := (isFixedPointExpansion_iff.1 h1).1
    have e := (existsUnique_isHilbertSchemeInvariant hqt _ one_pos hco).unique (y₁ := (ρ, _))
      (y₂ := (ρ, _)) h (isHilbertSchemeInvariant_one hqt hρ m)
    have h1 := congrArg (Polynomial.coeff · 0) (Prod.ext_iff.1 e).2
    have h2 := one_sub_inv_pow_ne_zero hqt 1 one_pos
    simp only [Polynomial.coeff_zero, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_one_zero, Polynomial.coeff_X_zero, sub_zero, mul_one] at h1
    rw [pow_one] at h2
    exact inv_ne_zero h2 h1.symm

end EllipticHall.HilbertInvariantTests

end
