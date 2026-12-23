import Canon.GPPV.SurgerySum
import Canon.Lemmas.ComplementaryLemmas.FramedDiagramInertia
import Canon.Lemmas.Checks.Plumbing.NeumannInvariance
import Canon.Lemmas.Checks.PlumbingBlowUps
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Plumbing.SurgerySumVertex
import Canon.Lemmas.Plumbing.WRTSum
import Canon.Lemmas.FurtherNotions.PlumbingWRT.SurgerySum
import Canon.WRT.WittenRoot
import Mathlib.Tactic

/-!
# Tests of the quantum invariant of a plumbed manifold

Quantum integers are quotients of sines; the sum of one vertex is the sum of the framed unknot in
the surgery formula of the library at `A = -exp (πi/(2k))`; at `k = 2` every invariant is `1`; and
at `k = 3` two presentations of the 3-sphere have the value `1` and the lens space of the vertex
`-3` has the value `i`.  On every tree the sum is that of the coloured Jones polynomials of the
plumbing link times those of the unknot, and on a graph without edges it is the product of the
sums of the vertices.  The value of a tree is the invariant of the library on every diagram of its
link.  The sums at `±1` have their closed values for every `k ≥ 2`, so the 3-sphere has the value
`1` there, and so has the connected sum of its two one-vertex presentations; at `0` the quotient of
`S² × S¹` needs the factor `√(2/k) sin(π/k)` twice to become `Z = 1`.
The value is an invariant of the plumbed manifold: neither blow-ups nor chains of Neumann moves
through trees change it.
-/

namespace Plumbing.SurgerySumTests

open Complex Finset

theorem qNumber_eq_sin (k : ℕ) (x : ℤ) :
    qNumber k x = sin (Real.pi * x / k) / sin (Real.pi / k) := by
  have h : ∀ z : ℂ, exp (z * I) - exp (-(z * I)) = 2 * I * sin z := fun z => by
    rw [exp_mul_I, show -(z * I) = -z * I by ring, exp_mul_I, cos_neg, sin_neg]
    ring
  rw [qNumber, show (Real.pi : ℂ) * I * x / k = Real.pi * x / k * I by ring,
    show (Real.pi : ℂ) * I / k = Real.pi / k * I by ring, h, h,
    mul_div_mul_left _ _ (by simp : (2 * I : ℂ) ≠ 0)]

theorem sin_pi_div_ne_zero {k : ℕ} (hk : 2 ≤ k) : sin ((Real.pi : ℂ) / k) ≠ 0 := by
  rw [show (Real.pi : ℂ) / k = ((Real.pi / k : ℝ) : ℂ) by push_cast; ring, ← ofReal_sin,
    ne_eq, ofReal_eq_zero]
  have h1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

theorem qNumber_one {k : ℕ} (hk : 2 ≤ k) : qNumber k 1 = 1 := by
  rw [qNumber_eq_sin]
  simp [div_self (sin_pi_div_ne_zero hk)]

theorem degree_singleVertex (w : ℤ) (v : Fin 1) : (singleVertex w).degree v = 0 := by
  simp [Graph.degree, singleVertex, SimpleGraph.neighborSet]

theorem surgerySum_singleVertex (w : ℤ) (k : ℕ) :
    (singleVertex w).surgerySum k = ∑ n ∈ Finset.Icc 1 (k - 1),
      qNumber k n ^ 2 * exp (2 * Real.pi * I * (w * ((n : ℤ) ^ 2 - 1) : ℤ) / (4 * k)) := by
  rw [Graph.surgerySum]
  refine Finset.sum_nbij' (fun n => n 0) (fun a _ => a) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Fintype.mem_piFinset] at hn ⊢
    exact hn 0
  · intro a ha
    simp only [Fintype.mem_piFinset] at ha ⊢
    exact fun _ => ha
  · intro n _
    funext i
    rw [Subsingleton.elim i 0]
  · intro a _
    rfl
  · intro n _
    simp [degree_singleVertex, zpow_ofNat]
    simp [singleVertex]

theorem eval_S_eq_qNumber {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    (Polynomial.Chebyshev.S ℂ i).eval (-(2 * cos ((Real.pi : ℂ) / k))) =
      (-1) ^ i * qNumber k (i + 1 : ℕ) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [qNumber_one hk]
  | one =>
    rw [qNumber_eq_sin]
    simp only [Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.eval_X]
    have h := sin_pi_div_ne_zero hk
    push_cast
    norm_num
    rw [show (Real.pi : ℂ) * 2 / k = 2 * (Real.pi / k) by ring, sin_two_mul]
    field_simp
  | more i ih ih' =>
    rw [show ((i + 2 : ℕ) : ℤ) = (i : ℤ) + 2 by push_cast; ring,
      Polynomial.Chebyshev.S_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring, ih, ih',
      qNumber_eq_sin, qNumber_eq_sin, qNumber_eq_sin]
    push_cast
    set x := (Real.pi : ℂ) / k with hx
    rw [show (Real.pi : ℂ) * ((i : ℂ) + 2 + 1) / k = Real.pi * ((i : ℂ) + 1 + 1) / k + x by
        rw [hx]; ring, show (Real.pi : ℂ) * ((i : ℂ) + 1) / k =
        Real.pi * ((i : ℂ) + 1 + 1) / k - x by rw [hx]; ring, sin_add, sin_sub,
      pow_succ, pow_succ]
    ring

/-- The sum of one vertex is that of the unknot of the same framing coloured by the Kirby colour,
at the Kauffman variable of the invariant of Kirby and Melvin. -/
theorem surgerySum_singleVertex_eq_colouredStabilizer (w : ℤ) {k : ℕ} (hk : 2 ≤ k) :
    (singleVertex w).surgerySum k =
      WRT.colouredStabilizer (WRT.wittenRoot k) (Finset.range (k - 1)) w := by
  have hA : -((WRT.wittenRoot k ^ 2 : ℂˣ) : ℂ) - ((WRT.wittenRoot k ^ 2)⁻¹ : ℂˣ) =
      -(2 * cos ((Real.pi : ℂ) / k)) := by
    simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, WRT.wittenRoot, Units.val_mk0,
      neg_sq, ← exp_nat_mul, ← exp_neg]
    rw [two_cos, show ((2 : ℕ) : ℂ) * (Real.pi * I / (2 * k)) = Real.pi / k * I by
      push_cast; ring, show -((Real.pi : ℂ) / k) * I = -(Real.pi / k * I) by ring]
    ring
  have htwist : ∀ i : ℕ, ((WRT.twistFactor (WRT.wittenRoot k) i : ℂˣ) : ℂ) =
      exp (Real.pi * I / (2 * k) * ((i * (i + 2) : ℕ) : ℂ)) := fun i => by
    rw [mul_comm (Real.pi * I / (2 * k) : ℂ), exp_nat_mul]
    simp only [WRT.twistFactor, WRT.wittenRoot, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, Units.val_mk0]
    rw [neg_pow (exp _), ← mul_assoc, ← pow_add,
      (show Even (i + i * (i + 2)) by
        rw [show i + i * (i + 2) = i * (i + 3) by ring, Nat.even_mul]
        rcases Nat.even_or_odd i with h | h
        · exact Or.inl h
        · exact Or.inr (h.add_odd ⟨1, rfl⟩)).neg_one_pow, one_mul]
  rw [surgerySum_singleVertex, WRT.colouredStabilizer, WRT.twistedColor, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, hA, eval_S_eq_qNumber hk,
    Units.val_zpow_eq_zpow_val, htwist, ← exp_int_mul]
  rw [Finset.range_eq_Ico, show Finset.Icc 1 (k - 1) = Finset.Ico (0 + 1) (k - 1 + 1) by
    ext; simp, ← Finset.sum_Ico_add' (fun n : ℕ => qNumber k n ^ 2 *
      exp (2 * Real.pi * I * (w * ((n : ℤ) ^ 2 - 1) : ℤ) / (4 * k))) 0 (k - 1) 1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsq : ((-1 : ℂ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [show (2 * Real.pi * I * (w * ((((i + 1 : ℕ)) : ℤ) ^ 2 - 1) : ℤ) / (4 * k) : ℂ) =
    (w : ℂ) * (Real.pi * I / (2 * k) * ((i * (i + 2) : ℕ) : ℂ)) by push_cast; ring]
  linear_combination (-(qNumber k (i + 1 : ℕ)) ^ 2 *
    exp ((w : ℂ) * (Real.pi * I / (2 * k) * ((i * (i + 2) : ℕ) : ℂ)))) * hsq

open scoped Manifold in
/-- On every diagram of the framed link of a plumbing tree, the quotient is the invariant of
Witten, Reshetikhin and Turaev of the library. -/
theorem diagramInvariant_eq_wrtValue {s : ℕ} {Γ : Graph s}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s}
    (hL : IsChainedLink Γ.graph L) (hM : L.linkingMatrix Γ.weight = Γ.linkingMatrix)
    {k : ℕ} (hk : 2 ≤ k) {P : Diagram.PD} {o : P.Orientation} {f : P.Component → ℤ}
    (h : P.IsFramedDiagramOfSphere o f ⟨L, Γ.weight⟩) :
    WRT.diagramInvariant (WRT.wittenRoot k) k P o f = Γ.wrtValue k := by
  obtain ⟨hp, hn⟩ := ComplementaryLemmas.FramedDiagramInertia.inertia_framedLinkingMatrix h
  rw [WRT.diagramInvariant_of_ne_one _ (by omega), hp, hn, hM, Graph.wrtValue,
    FurtherNotions.PlumbingWRT.colouredSum_wittenRoot_eq_surgerySum Γ hL hk h,
    surgerySum_singleVertex_eq_colouredStabilizer 1 hk,
    surgerySum_singleVertex_eq_colouredStabilizer (-1) hk]

theorem surgerySum_two {s : ℕ} (Γ : Graph s) : Γ.surgerySum 2 = 1 := by
  rw [Graph.surgerySum, show (Fintype.piFinset fun _ : Fin s => Finset.Icc 1 (2 - 1)) =
    {fun _ => 1} by ext n; simp [funext_iff]]
  simp [qNumber_one le_rfl]

/-- At `k = 2` every plumbed manifold has the value `1`. -/
theorem wrtValue_two {s : ℕ} (Γ : Graph s) : Γ.wrtValue 2 = 1 := by
  simp [Graph.wrtValue, surgerySum_two]

theorem inertia_singleVertex {w : ℤ} (hw : w < 0) :
    ((singleVertex w).linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia = 0 ∧
      ((singleVertex w).linkingMatrix.map (Int.cast : ℤ → ℝ)).negInertia = 1 := by
  have h : (singleVertex w).linkingMatrix.map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun _ => (w : ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Graph.linkingMatrix, singleVertex]
  have h1 : (w : ℝ) < 0 := by exact_mod_cast hw
  rw [h, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal, Fintype.card_subtype,
    Fintype.card_subtype]
  simp [h1, h1.not_gt]

theorem exp_pi_half : exp (Real.pi / 2 * I) = I := by simp [exp_mul_I]

theorem exp_int_quarter (a : ℤ) : exp (2 * Real.pi * I * ((3 * a : ℤ) : ℂ) / (4 * (3 : ℕ))) =
    I ^ a := by
  rw [show (2 * Real.pi * I * ((3 * a : ℤ) : ℂ) / (4 * (3 : ℕ)) : ℂ) =
    (a : ℂ) * (Real.pi / 2 * I) by push_cast; ring, exp_int_mul, exp_pi_half]

theorem qNumber_three : qNumber 3 2 = 1 ∧ qNumber 3 4 = -1 := by
  have h := sin_pi_div_ne_zero (by norm_num : 2 ≤ 3)
  constructor
  · rw [qNumber_eq_sin, show (Real.pi : ℂ) * (2 : ℤ) / (3 : ℕ) = Real.pi - Real.pi / (3 : ℕ) by
      push_cast; ring, sin_pi_sub, div_self h]
  · rw [qNumber_eq_sin, show (Real.pi : ℂ) * (4 : ℤ) / (3 : ℕ) = Real.pi / (3 : ℕ) + Real.pi by
      push_cast; ring, sin_add_pi, neg_div, div_self h]

theorem surgerySum_singleVertex_three (w : ℤ) :
    (singleVertex w).surgerySum 3 = 1 + I ^ w := by
  rw [surgerySum_singleVertex, show Finset.Icc 1 (3 - 1) = {1, 2} by decide,
    Finset.sum_pair (by norm_num)]
  rw [show ((2 : ℕ) : ℤ) = 2 from rfl, qNumber_three.1,
    show w * ((2 : ℤ) ^ 2 - 1) = 3 * w by ring, exp_int_quarter]
  simp [qNumber_one (by norm_num : 2 ≤ 3)]

/-- At `k = 4` the unknot with framing `0` has the sum `[1]² + [2]² + [3]² = 4`, the squares of
the quantum dimensions `1, √2, 1`. -/
theorem surgerySum_singleVertex_four : (singleVertex 0).surgerySum 4 = 4 := by
  have h := sin_pi_div_ne_zero (by norm_num : 2 ≤ 4)
  have h3 : qNumber 4 3 = 1 := by
    rw [qNumber_eq_sin, show (Real.pi : ℂ) * (3 : ℤ) / (4 : ℕ) = Real.pi - Real.pi / (4 : ℕ) by
      push_cast; ring, sin_pi_sub, div_self h]
  have h2 : qNumber 4 2 ^ 2 = 2 := by
    rw [qNumber_eq_sin, show (Real.pi : ℂ) * (2 : ℤ) / (4 : ℕ) = Real.pi / 2 by push_cast; ring,
      sin_pi_div_two, div_pow, one_pow, show (Real.pi : ℂ) / (4 : ℕ) = ((Real.pi / 4 : ℝ) : ℂ) by
      push_cast; ring, ← ofReal_sin, Real.sin_pi_div_four]
    push_cast
    rw [div_pow, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [surgerySum_singleVertex, show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [qNumber_one (by norm_num : 2 ≤ 4), h3, h2]
  norm_num

/-- The lens space of the vertex `-3` has the value `i` at `k = 3`. -/
theorem wrtValue_neg_three : (singleVertex (-3)).wrtValue 3 = I := by
  obtain ⟨h1, h2⟩ := inertia_singleVertex (w := -3) (by norm_num)
  rw [Graph.wrtValue, h1, h2, surgerySum_singleVertex_three, surgerySum_singleVertex_three,
    surgerySum_singleVertex_three]
  have hI : I ^ (-3 : ℤ) = I := by simp [zpow_neg, zpow_ofNat, I_pow_three, inv_neg]
  rw [hI, pow_zero, one_mul, pow_one, zpow_neg_one, inv_I, div_eq_iff]
  · linear_combination I_sq
  · intro h
    simpa using congrArg Complex.re h

/-- The 3-sphere as the vertex `-1`. -/
theorem wrtValue_neg_one (k : ℕ) (h : (singleVertex (-1)).surgerySum k ≠ 0) :
    (singleVertex (-1)).wrtValue k = 1 := by
  obtain ⟨h1, h2⟩ := inertia_singleVertex (w := -1) (by norm_num)
  rw [Graph.wrtValue, h1, h2, pow_zero, one_mul, pow_one, div_self h]

/-- The edge with the weights `-2, -1`, a blow-up of the 3-sphere. -/
def edgeSphere : Graph 2 := ⟨⊤, ![-2, -1]⟩

theorem inertia_edgeSphere :
    (edgeSphere.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia = 0 ∧
      (edgeSphere.linkingMatrix.map (Int.cast : ℤ → ℝ)).negInertia = 2 := by
  have hM : edgeSphere.linkingMatrix.map (Int.cast : ℤ → ℝ) = !![(-2 : ℝ), 1; 1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Graph.linkingMatrix, edgeSphere]
  have hH : (!![(-2 : ℝ), 1; 1, -1]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hP : IsUnit (!![(1 : ℝ), 0; 1, 1]).det := by
    rw [Matrix.det_fin_two_of]; norm_num
  have hc : (!![(1 : ℝ), 0; 1, 1]).transpose * !![(-2 : ℝ), 1; 1, -1] * !![(1 : ℝ), 0; 1, 1] =
      Matrix.diagonal ![(-1 : ℝ), -1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [hM, ← hH.posInertia_congr _ hP, ← hH.negInertia_congr _ hP, hc,
    Matrix.posInertia_diagonal, Matrix.negInertia_diagonal, Fintype.card_subtype,
    Fintype.card_subtype]
  have h1 : (Finset.univ.filter fun i : Fin 2 => 0 < ![(-1 : ℝ), -1] i) = ∅ := by
    ext i; fin_cases i <;> norm_num
  have h2 : (Finset.univ.filter fun i : Fin 2 => ![(-1 : ℝ), -1] i < 0) = Finset.univ := by
    ext i; fin_cases i <;> norm_num
  simp [h1, h2]

theorem surgerySum_edgeSphere : edgeSphere.surgerySum 3 = -2 * I := by
  have hd : ∀ v, edgeSphere.degree v = 1 := by
    intro v
    simp only [Graph.degree, edgeSphere, Set.ncard_eq_one]
    fin_cases v
    · exact ⟨1, by ext x; fin_cases x <;> simp⟩
    · exact ⟨0, by ext x; fin_cases x <;> simp⟩
  have hp : (Fintype.piFinset fun _ : Fin 2 => Finset.Icc 1 (3 - 1)) =
      {![1, 1], ![1, 2], ![2, 1], ![2, 2]} := by decide
  rw [Graph.surgerySum, hp]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [Fin.prod_univ_two, hd, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hadj : edgeSphere.graph.Adj 0 1 := by simp [edgeSphere]
  simp only [lt_self_iff_false, false_and, if_false,
    show (0 : Fin 2) < 1 by decide, show ¬ (1 : Fin 2) < 0 by decide, true_and,
    hadj, if_true, show edgeSphere.weight 0 = -2 from rfl, show edgeSphere.weight 1 = -1 from rfl]
  norm_num [qNumber_one (by norm_num : 2 ≤ 3), qNumber_three.1, qNumber_three.2]
  rw [show (-(2 * Real.pi * I * 6) / 12 : ℂ) = ((-2 : ℤ) : ℂ) * (Real.pi / 2 * I) by
      push_cast; ring,
    show (-(2 * Real.pi * I * 3) / 12 : ℂ) = ((-1 : ℤ) : ℂ) * (Real.pi / 2 * I) by
      push_cast; ring, exp_int_mul, exp_int_mul, exp_pi_half, zpow_neg_one, inv_I,
    zpow_neg, zpow_ofNat, I_sq]
  ring

/-- That edge has the value `1` of the 3-sphere at `k = 3`. -/
theorem wrtValue_edgeSphere : edgeSphere.wrtValue 3 = 1 := by
  rw [Graph.wrtValue, inertia_edgeSphere.1, inertia_edgeSphere.2, surgerySum_edgeSphere,
    surgerySum_singleVertex_three, surgerySum_singleVertex_three, pow_zero, one_mul,
    zpow_neg_one, inv_I]
  have h : (1 + -I) ^ 2 = -2 * I := by linear_combination I_sq
  rw [h, div_self (by simp)]

theorem qNumber_four : qNumber 4 2 ^ 2 = 2 ∧ qNumber 4 3 = 1 ∧ qNumber 4 4 = 0 ∧
    qNumber 4 6 = -qNumber 4 2 ∧ qNumber 4 9 = 1 := by
  have h := sin_pi_div_ne_zero (by norm_num : 2 ≤ 4)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [qNumber_eq_sin, show (Real.pi : ℂ) * (2 : ℤ) / (4 : ℕ) = Real.pi / 2 by push_cast; ring,
      sin_pi_div_two, div_pow, one_pow, show (Real.pi : ℂ) / (4 : ℕ) = ((Real.pi / 4 : ℝ) : ℂ) by
      push_cast; ring, ← ofReal_sin, Real.sin_pi_div_four]
    push_cast
    rw [div_pow, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [qNumber_eq_sin, show (Real.pi : ℂ) * (3 : ℤ) / (4 : ℕ) = Real.pi - Real.pi / (4 : ℕ) by
      push_cast; ring, sin_pi_sub, div_self h]
  · rw [qNumber_eq_sin, show (Real.pi : ℂ) * (4 : ℤ) / (4 : ℕ) = Real.pi by push_cast; ring,
      sin_pi, zero_div]
  · rw [qNumber_eq_sin, qNumber_eq_sin, show (Real.pi : ℂ) * (6 : ℤ) / (4 : ℕ) =
      Real.pi * (2 : ℤ) / (4 : ℕ) + Real.pi by push_cast; ring, sin_add_pi, neg_div]
  · rw [qNumber_eq_sin, show (Real.pi : ℂ) * (9 : ℤ) / (4 : ℕ) =
      Real.pi / (4 : ℕ) + 2 * Real.pi by push_cast; ring, sin_add_two_pi, div_self h]

/-- At `k = 4` the edge with the weights `0, 1`, another 3-sphere, has the sum `4`: each end of
the edge carries the quantum dimension to the first power. -/
theorem surgerySum_edge_four : (⟨⊤, ![0, 1]⟩ : Graph 2).surgerySum 4 = 4 := by
  have hd : ∀ v, (⟨⊤, ![0, 1]⟩ : Graph 2).degree v = 1 := by
    intro v
    simp only [Graph.degree, Set.ncard_eq_one]
    fin_cases v
    · exact ⟨1, by ext x; fin_cases x <;> simp⟩
    · exact ⟨0, by ext x; fin_cases x <;> simp⟩
  have hp : (Fintype.piFinset fun _ : Fin 2 => Finset.Icc 1 (4 - 1)) =
      {![1, 1], ![1, 2], ![1, 3], ![2, 1], ![2, 2], ![2, 3], ![3, 1], ![3, 2], ![3, 3]} := by
    decide
  obtain ⟨h2, h3, h4, h6, h9⟩ := qNumber_four
  have hP : exp (2 * Real.pi * I * 8 / 16) = -1 := by
    rw [show (2 * Real.pi * I * 8 / 16 : ℂ) = Real.pi * I by ring, exp_pi_mul_I]
  rw [Graph.surgerySum, hp]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Fin.prod_univ_two, hd, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num [qNumber_one (by norm_num : 2 ≤ 4), h3, h4, h6, h9, hP]
  linear_combination 2 * h2

open Classical in
/-- The coloured Jones polynomial of the link of a plumbing tree, as the source writes it in the
normalisation in which an unlink has the product of the quantum integers. -/
noncomputable def colouredJones {s : ℕ} (Γ : Graph s) (k : ℕ) (n : Fin s → ℕ) : ℂ :=
  2 * I / quantumSine k 1 *
    (∏ v, exp (2 * Real.pi * I / k * ((Γ.weight v : ℂ) * ((n v : ℂ) ^ 2 - 1) / 4)) *
      (2 * I / quantumSine k (n v)) ^ ((Γ.degree v : ℤ) - 1)) *
    ∏ e ∈ Γ.graph.edgeFinset, Sym2.lift
      ⟨fun u w => quantumSine k ((n u : ℤ) * n w) / (2 * I),
        fun u w => by simp only [mul_comm (n u : ℤ)]⟩ e

open Classical in
/-- On a tree the sum is `∑ J · ∏ [n_v]`, the coloured Jones polynomial of the plumbing link times
the quantum dimensions. -/
theorem surgerySum_eq_sum_colouredJones {s : ℕ} (Γ : Graph s) (hΓ : Γ.graph.IsTree) {k : ℕ}
    (hk : 2 ≤ k) :
    Γ.surgerySum k = ∑ n ∈ Fintype.piFinset fun _ : Fin s => Finset.Icc 1 (k - 1),
      colouredJones Γ k n * ∏ v, qNumber k (n v) := by
  refine Finset.sum_congr rfl fun n hn => ?_
  set D := quantumSine k 1 with hD
  have hD0 : D ≠ 0 := quantumSine_one_ne_zero hk
  have hq : ∀ x : ℤ, qNumber k x = quantumSine k x / D := fun x => by
    simp [qNumber, hD, quantumSine]
  have hs : ∀ v, quantumSine k (n v) ≠ 0 := fun v h => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hn v)
    have := Nat.le_of_dvd (by omega)
      (Int.natCast_dvd_natCast.1 ((quantumSine_eq_zero_iff (by omega) _).1 h))
    omega
  set c := 2 * I / D with hc
  have hc0 : c ≠ 0 := div_ne_zero (by simp) hD0
  have hdeg : ∀ v, Γ.degree v = Γ.graph.degree v := fun v => by
    rw [Graph.degree, ← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card',
      Set.toFinset_card]
  set A : Fin s → ℂ := fun v => qNumber k (n v) ^ (2 - (Γ.degree v : ℤ)) *
    exp (2 * Real.pi * I * (Γ.weight v * ((n v : ℤ) ^ 2 - 1) : ℤ) / (4 * k))
  set B : Sym2 (Fin s) → ℂ := fun e => Sym2.lift
    ⟨fun u w => qNumber k ((n u : ℤ) * n w), fun u w => by simp only [mul_comm (n u : ℤ)]⟩ e
  have hvert : ∀ v, exp (2 * Real.pi * I / k * ((Γ.weight v : ℂ) * ((n v : ℂ) ^ 2 - 1) / 4)) *
      (2 * I / quantumSine k (n v)) ^ ((Γ.degree v : ℤ) - 1) * qNumber k (n v) =
        A v * (c ^ Γ.degree v / c) := fun v => by
    simp only [A]
    rw [show (2 * Real.pi * I * (Γ.weight v * ((n v : ℤ) ^ 2 - 1) : ℤ) / (4 * k) : ℂ) =
      2 * Real.pi * I / k * ((Γ.weight v : ℂ) * ((n v : ℂ) ^ 2 - 1) / 4) by push_cast; ring,
      hq, zpow_sub₀ (div_ne_zero (by simp) (hs v)),
      zpow_sub₀ (div_ne_zero (hs v) hD0), zpow_one, zpow_natCast, zpow_natCast, zpow_ofNat, hc,
      div_pow, div_pow, div_pow, div_pow]
    have := hs v
    have hI : (2 * I : ℂ) ≠ 0 := by simp
    field_simp
  have hedge : ∀ e ∈ Γ.graph.edgeFinset, Sym2.lift
      ⟨fun u w => quantumSine k ((n u : ℤ) * n w) / (2 * I),
        fun u w => by simp only [mul_comm (n u : ℤ)]⟩ e = B e / c := fun e _ => by
    induction e using Sym2.inductionOn with
    | hf u w =>
      simp only [B, Sym2.lift_mk, hq, hc]
      field_simp
  have hprod : (∏ u, ∏ v, if u < v ∧ Γ.graph.Adj u v then qNumber k (n u * n v) else 1) =
      ∏ e ∈ Γ.graph.edgeFinset, B e := by
    refine Eq.trans ?_ ((Γ.graph.prod_neighborFinset_eq_prod_edgeFinset fun u w =>
      if u < w then qNumber k ((n u : ℤ) * n w) else 1).trans
        (Finset.prod_congr rfl fun e he => ?_))
    · refine Finset.prod_congr rfl fun u _ => ?_
      rw [SimpleGraph.neighborFinset_eq_filter, Finset.prod_filter]
      exact Finset.prod_congr rfl fun w _ => by by_cases h : Γ.graph.Adj u w <;> simp [h]
    · induction e using Sym2.inductionOn with
      | hf u w =>
        simp only [B, Sym2.lift_mk]
        rcases lt_or_gt_of_ne (SimpleGraph.mem_edgeFinset.1 he : Γ.graph.Adj u w).ne with h | h
        · rw [if_pos h, if_neg h.not_gt, mul_one]
        · rw [if_neg h.not_gt, if_pos h, one_mul, mul_comm (n w : ℤ)]
  set E := Γ.graph.edgeFinset.card
  have hs' : E + 1 = s := by simpa using hΓ.card_edgeFinset
  have hsum : ∑ v, Γ.degree v = 2 * E := by
    simp only [hdeg]
    exact Γ.graph.sum_degrees_eq_twice_card_edges
  have hV : ∏ v, A v * (c ^ Γ.degree v / c) = (∏ v, A v) * (c ^ (2 * E) / c ^ (E + 1)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsum,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, hs']
  have hE : ∏ e ∈ Γ.graph.edgeFinset, B e / c = (∏ e ∈ Γ.graph.edgeFinset, B e) / c ^ E := by
    rw [Finset.prod_div_distrib, Finset.prod_const]
  rw [colouredJones, hprod, mul_right_comm (2 * I / _ * _), mul_assoc (2 * I / _),
    ← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun v _ => hvert v),
    Finset.prod_congr rfl hedge, hV, hE]
  change (∏ v, A v) * _ = c * _ * _
  rw [show c ^ (2 * E) = c ^ E * c ^ E by rw [← pow_add, two_mul], pow_succ]
  have := pow_ne_zero E hc0
  field_simp

/-- Without edges the sum is the product of the sums of the vertices, as for an unlink. -/
theorem surgerySum_edgeless {s : ℕ} (w : Fin s → ℤ) (k : ℕ) :
    (⟨⊥, w⟩ : Graph s).surgerySum k = ∏ v, (singleVertex (w v)).surgerySum k := by
  simp only [surgerySum_singleVertex]
  rw [Finset.prod_univ_sum, Graph.surgerySum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hd : ∀ v, (⟨⊥, w⟩ : Graph s).degree v = 0 := fun v => by
    simp [Graph.degree, SimpleGraph.neighborSet]
  simp [hd, zpow_ofNat]

theorem inertia_edgeless {s : ℕ} (w : Fin s → ℤ) :
    ((⟨⊥, w⟩ : Graph s).linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia =
        (Finset.univ.filter fun v => 0 < w v).card ∧
      ((⟨⊥, w⟩ : Graph s).linkingMatrix.map (Int.cast : ℤ → ℝ)).negInertia =
        (Finset.univ.filter fun v => w v < 0).card := by
  have h : (⟨⊥, w⟩ : Graph s).linkingMatrix.map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun v => (w v : ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [Graph.linkingMatrix, hij]
  rw [h, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal, Fintype.card_subtype,
    Fintype.card_subtype]
  simp


/-- The default at a singular matrix: `S² × S¹`, the vertex `0`, has the sum over the squares of
the quantum dimensions, here `2`, the zero eigenvalue entering no normalising factor. -/
theorem wrtValue_zero_three : (singleVertex 0).wrtValue 3 = 2 := by
  have h : (⟨⊥, fun _ => 0⟩ : Graph 1) = singleVertex 0 := rfl
  rw [← h, Graph.wrtValue, (inertia_edgeless _).1, (inertia_edgeless _).2, h,
    surgerySum_singleVertex_three]
  norm_num

/-- Without edges the quotient is the product of those of the vertices, as for a connected sum. -/
theorem wrtValue_edgeless {s : ℕ} (w : Fin s → ℤ) (k : ℕ) :
    (⟨⊥, w⟩ : Graph s).wrtValue k = ∏ v, (singleVertex (w v)).wrtValue k := by
  have h : ∀ v, (singleVertex (w v)).wrtValue k = (singleVertex (w v)).surgerySum k /
      ((if 0 < w v then (singleVertex 1).surgerySum k else 1) *
        (if w v < 0 then (singleVertex (-1)).surgerySum k else 1)) := fun v => by
    have e : (⟨⊥, fun _ => w v⟩ : Graph 1) = singleVertex (w v) := rfl
    rw [← e, Graph.wrtValue, (inertia_edgeless _).1, (inertia_edgeless _).2]
    by_cases h1 : 0 < w v <;> by_cases h2 : w v < 0 <;> simp [h1, h2, e]
  simp only [h, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const_one, mul_one, one_pow]
  rw [Graph.wrtValue, (inertia_edgeless w).1, (inertia_edgeless w).2, surgerySum_edgeless]


/-- The closed values of `F(±1)`; at `+1` with the sign that the value `1` at `k = 2` forces. -/
theorem surgerySum_singleVertex_pm_one {k : ℕ} (hk : 2 ≤ k) :
    (singleVertex 1).surgerySum k = -((Real.sqrt (2 * k) : ℂ) * exp (Real.pi * I / 4) *
        exp (-(3 * Real.pi * I / (2 * k)))) / (exp (Real.pi * I / k) - exp (-(Real.pi * I / k))) ∧
      (singleVertex (-1)).surgerySum k = (Real.sqrt (2 * k) : ℂ) * exp (-(Real.pi * I / 4)) *
        exp (3 * Real.pi * I / (2 * k)) / (exp (Real.pi * I / k) - exp (-(Real.pi * I / k))) :=
  ⟨surgerySum_singleVertex_one hk, surgerySum_singleVertex_neg_one hk⟩

/-- The 3-sphere as the vertex `+1` and as the vertex `-1` has the value `1` at every `k ≥ 2`. -/
theorem wrtValue_pm_one {k : ℕ} (hk : 2 ≤ k) :
    (singleVertex 1).wrtValue k = 1 ∧ (singleVertex (-1)).wrtValue k = 1 := by
  refine ⟨?_, wrtValue_neg_one k (surgerySum_singleVertex_neg_one_ne_zero hk)⟩
  have h : (⟨⊥, fun _ => 1⟩ : Graph 1) = singleVertex 1 := rfl
  rw [← h, Graph.wrtValue, (inertia_edgeless _).1, (inertia_edgeless _).2, h]
  simp [div_self (surgerySum_singleVertex_one_ne_zero hk)]

/-- The connected sum of the two presentations of the 3-sphere. -/
theorem wrtValue_connectedSum {k : ℕ} (hk : 2 ≤ k) :
    (⟨⊥, ![1, -1]⟩ : Graph 2).wrtValue k = 1 := by
  rw [wrtValue_edgeless, Fin.prod_univ_two]
  simp [wrtValue_pm_one hk]

/-- The regime: at the singular matrix of `S² × S¹` the quotient is `k / (2 sin² (π/k))`, so
`Z = 1` asks for `√(2/k) sin(π/k)` twice, where a rational homology sphere asks for it once. -/
theorem wrtValue_zero {k : ℕ} (hk : 2 ≤ k) :
    (singleVertex 0).wrtValue k = (k : ℂ) / (2 * sin (Real.pi / k) ^ 2) ∧
      (((√(2 / k) * Real.sin (Real.pi / k)) ^ 2 : ℝ) : ℂ) * (singleVertex 0).wrtValue k = 1 := by
  have h : (⟨⊥, fun _ => 0⟩ : Graph 1) = singleVertex 0 := rfl
  have e : (singleVertex 0).wrtValue k = (k : ℂ) / (2 * sin (Real.pi / k) ^ 2) := by
    rw [← h, Graph.wrtValue, (inertia_edgeless _).1, (inertia_edgeless _).2, h,
      surgerySum_singleVertex_zero hk]
    simp
  have hs := sin_pi_div_ne_zero hk
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨e, ?_⟩
  rw [e, mul_pow, Real.sq_sqrt (by positivity)]
  push_cast
  field_simp


/-- **An invariant of the plumbed manifold**: blow-ups do not change the value. -/
theorem wrtValue_of_isBlowUp {s k : ℕ} (hk : 2 ≤ k) {Γ : Graph s} {Γ' : Graph (s + 1)}
    (h : Γ.IsBlowUp Γ') : Γ'.wrtValue k = Γ.wrtValue k :=
  Checks.PlumbingBlowUps.wrtValue_of_isBlowUp hk h

/-- Chains of Neumann moves through plumbing trees do not change the value. -/
theorem wrtValue_eq_of_neumannMoves {k : ℕ} (hk : 2 ≤ k)
    {X Y : {X : Σ s, Graph s // X.2.graph.IsTree}}
    (h : Relation.EqvGen (fun X Y => Checks.NeumannMoves.Move X.1.2 Y.1.2) X Y) :
    X.1.2.wrtValue k = Y.1.2.wrtValue k :=
  Checks.NeumannMoves.wrtValue_eq hk h

end Plumbing.SurgerySumTests
