/-
Tests for the Hennings algorithm on rotational Gauss codes.
-/
import Canon.Hennings.Bead
import Canon.Lemmas.Hopf.KleinFour
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.RibbonCurl
import Canon.Lemmas.Hopf.TwistForm
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the Hennings algorithm

* The helper `Hennings.antipodePow` is the power of the antipode: its values `S⁰`, `S¹`, `S²`,
  `S⁻¹`, `S⁻²` are the expected ones, it is linear, and when `G` is a pivotal element it is
  additive in the exponent (`Hennings.antipodePow_succ`, `Hennings.antipodePow_natCast`).
* Words of beads are products, later beads to the left (`Hennings.word_append`).
* General values in a ribbon Hopf algebra: the diagram without components gives `1`, a closed
  curve without crossings gives `λ(G ^ (1 - W))`, so the round circle gives `λ(1)`; the curl of
  writhe `1` gives `λ(v)` and the curl of writhe `-1` gives `λ(v⁻¹)`
  (`Hennings.bracket_curl_pos`, `Hennings.bracket_curl_neg`); the curl with its loop inside, of
  Whitney degree `2`, gives `λ(v⁻¹)` (`Hennings.bracket_inner_curl`), where the power of `G` is
  not trivial; two overlapping circles give the
  scalar `λ(1) λ(1)` of two disjoint circles, the second Reidemeister move
  (`Hennings.bracket_overlapping_circles`); the same circles with one crossing switched, the Hopf
  link, give `λ(v⁻¹) λ(v)` when the Hopf algebra is factorizable and `λ` is a right integral
  (`Hennings.bracket_hopf_link`), so that the normalised scalar of this link is `1`; in the
  double of the group of order two the scalar is `¼` (`Hennings.bracket_hopf_link_toric`).
* Independence of the base point: when `S²` is conjugation by `G` and `λ (x y) = λ (S² y x)`,
  as for a right integral on a unimodular Hopf algebra, the scalar does not change when the base
  point of a component is moved past a passage (`Hennings.bracket_rotate_code`) or when full
  turns are added to the tangent angle (`Hennings.bracket_add_full_turns`), and the power of `G`
  may stand on either side of the beads (`Hennings.bracket_eq_sum_prod_word_mul`); in Sweedler's
  Hopf algebra, which is not unimodular, the base point matters
  (`Hennings.bracket_rotate_code_sweedler_ne`).
* Closed computations in Sweedler's Hopf algebra over the integers (where `S² ≠ id` and the
  algebra is not commutative), with the legs of twice its R-matrix, and in the field with seven
  elements (where the power of `G` is visible); they fix the order of the beads, the legs, the
  antipodes, the power of `G` and the shape of the sum.
-/

namespace Hennings

open HopfAlgebra TensorProduct

section General

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] (G : Hˣ)

/-! ### Powers of the antipode -/

/-- The zeroth power of the antipode is the identity. -/
theorem antipodePow_zero (x : H) : antipodePow k G 0 x = x := by
  simp [antipodePow]

/-- The first power of the antipode is the antipode. -/
theorem antipodePow_one (x : H) : antipodePow k G 1 x = antipode k x := by
  simp [antipodePow]

/-- The second power of the antipode is conjugation by `G`. -/
theorem antipodePow_two (x : H) : antipodePow k G 2 x = ↑G * x * ↑G⁻¹ := by
  simp [antipodePow]

/-- The power `-1` of the antipode is the antipode followed by conjugation by `G⁻¹`. -/
theorem antipodePow_neg_one (x : H) : antipodePow k G (-1) x = ↑G⁻¹ * antipode k x * ↑G := by
  have h1 : (-1 : ℤ) / 2 = -1 := by decide
  have h2 : (-1 : ℤ) % 2 = 1 := by decide
  simp [antipodePow, h1, h2]

/-- The power `-2` of the antipode is conjugation by `G⁻¹`. -/
theorem antipodePow_neg_two (x : H) : antipodePow k G (-2) x = ↑G⁻¹ * x * ↑G := by
  have h1 : (-2 : ℤ) / 2 = -1 := by decide
  have h2 : (-2 : ℤ) % 2 = 0 := by decide
  simp [antipodePow, h1, h2]

/-- Raising the exponent by two conjugates by `G`. -/
theorem antipodePow_add_two (h : ℤ) (x : H) :
    antipodePow k G (h + 2) x = ↑G * antipodePow k G h x * ↑G⁻¹ := by
  have h1 : (h + 2) / 2 = h / 2 + 1 := by omega
  have h2 : (h + 2) % 2 = h % 2 := by omega
  have e1 : (G ^ (h / 2 + 1) : Hˣ) = G * G ^ (h / 2) := by rw [add_comm, zpow_one_add]
  have e2 : (G ^ (-(h / 2 + 1)) : Hˣ) = G ^ (-(h / 2)) * G⁻¹ := by
    rw [neg_add, zpow_add, zpow_neg_one]
  simp only [antipodePow, h1, h2, e1, e2, Units.val_mul, mul_assoc]

/-- The powers of the antipode are additive in the argument. -/
theorem antipodePow_add (h : ℤ) (x y : H) :
    antipodePow k G h (x + y) = antipodePow k G h x + antipodePow k G h y := by
  unfold antipodePow
  split_ifs <;> simp [mul_add, add_mul]

/-- The powers of the antipode commute with scalars. -/
theorem antipodePow_smul (h : ℤ) (c : k) (x : H) :
    antipodePow k G h (c • x) = c • antipodePow k G h x := by
  unfold antipodePow
  split_ifs <;> simp

/-- The powers of the antipode send `1` to `1`. -/
theorem antipodePow_apply_one (h : ℤ) : antipodePow k G h (1 : H) = 1 := by
  unfold antipodePow
  split_ifs <;> simp [← Units.val_mul]

/-- For a pivotal unit `G`, raising the exponent by one applies the antipode. -/
theorem antipodePow_succ (hG : Hopf.IsPivotalElem k (G : H)) (h : ℤ) (x : H) :
    antipodePow k G (h + 1) x = antipode k (antipodePow k G h x) := by
  have hinv : antipode k (G : H) = ↑G⁻¹ := by
    rw [← mul_one (antipode k (G : H)), ← Units.mul_inv G, ← mul_assoc, hG.antipode_mul_cancel,
      one_mul]
  have hS : ∀ n : ℤ, antipode k ((G ^ n : Hˣ) : H) = ((G ^ (-n) : Hˣ) : H) := by
    intro n
    have hgl : IsGroupLikeElem k ((G ^ n : Hˣ) : H) := by
      have := hG.isGroupLikeElem
      have hu : IsGroupLikeElem k ((G : Hˣ) : H) := this
      induction n using Int.induction_on with
      | zero => simpa using IsGroupLikeElem.one (R := k) (A := H)
      | succ n ih => rw [zpow_add_one, Units.val_mul]; exact ih.mul hu
      | pred n ih =>
        rw [zpow_sub_one, Units.val_mul, ← hinv]
        exact ih.mul hu.antipode
    rw [zpow_neg]
    rw [← mul_one (antipode k ((G ^ n : Hˣ) : H)), ← Units.mul_inv (G ^ n), ← mul_assoc,
      hgl.antipode_mul_cancel, one_mul]
  rcases Int.emod_two_eq_zero_or_one h with h0 | h1
  · have e1 : (h + 1) / 2 = h / 2 := by omega
    have e2 : (h + 1) % 2 = 1 := by omega
    simp only [antipodePow, e1, e2, h0, if_true, one_ne_zero, if_false]
    rw [antipode_mul_antidistrib, antipode_mul_antidistrib, hS, hS, neg_neg, mul_assoc]
  · have e1 : (h + 1) / 2 = h / 2 + 1 := by omega
    have e2 : (h + 1) % 2 = 0 := by omega
    simp only [antipodePow, e1, e2, h1, if_true, one_ne_zero, if_false]
    rw [antipode_mul_antidistrib, antipode_mul_antidistrib, hS, hS, neg_neg,
      hG.antipode_antipode, hinv, mul_assoc]
    rw [neg_add, zpow_add, zpow_add, zpow_one, zpow_neg_one, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]
    congr 1
    have : (G⁻¹ : Hˣ) * G ^ (-(h / 2)) = G ^ (-(h / 2)) * G⁻¹ := by
      rw [← zpow_neg_one, ← zpow_add, ← zpow_add, add_comm]
    rw [← Units.val_mul, ← this, Units.val_mul]

/-- For a pivotal unit `G` and a natural exponent, `antipodePow` is the iterated antipode. -/
theorem antipodePow_natCast (hG : Hopf.IsPivotalElem k (G : H)) (n : ℕ) (x : H) :
    antipodePow k G (n : ℤ) x = (antipode k)^[n] x := by
  induction n with
  | zero => simp [antipodePow_zero]
  | succ n ih =>
    rw [Nat.cast_succ, antipodePow_succ G hG, ih, Function.iterate_succ_apply']

/-! ### Words -/

section Word

variable {ι : Type*} {m : ℕ} (s t : ι → H) (pos : Fin m → Bool) (f : Fin m → ι)

/-- The empty word is `1`. -/
theorem word_nil : word k G s t pos f [] = 1 := by
  simp [word]

/-- The bead of the first passage is the rightmost factor of a word. -/
theorem word_cons (p : Fin m × Bool × ℤ) (l : List (Fin m × Bool × ℤ)) :
    word k G s t pos f (p :: l) = word k G s t pos f l * bead k G s t pos f p := by
  simp [word]

/-- The word of a list with one passage is its bead. -/
theorem word_singleton (p : Fin m × Bool × ℤ) :
    word k G s t pos f [p] = bead k G s t pos f p := by
  simp [word]

/-- The word of a concatenation: the beads of the later passages stand to the left. -/
theorem word_append (l₁ l₂ : List (Fin m × Bool × ℤ)) :
    word k G s t pos f (l₁ ++ l₂) = word k G s t pos f l₂ * word k G s t pos f l₁ := by
  simp [word]

end Word

/-! ### Values of the bracket -/

section Bracket

variable {ι : Type*} [Fintype ι] (lam : H →ₗ[k] k) (s t : ι → H)

/-- The diagram without components has `T_λ = 1`. -/
theorem bracket_empty (pos : Fin 0 → Bool) (W : Fin 0 → ℤ)
    (code : Fin 0 → List (Fin 0 × Bool × ℤ)) : bracket lam G s t pos W code = 1 := by
  simp [bracket]

/-- A component without crossings and with Whitney degree `W` contributes `λ(G ^ (1 - W))`. -/
theorem bracket_circle (pos : Fin 0 → Bool) (W : ℤ) :
    bracket lam G s t pos (fun _ : Fin 1 => W) (fun _ => []) = lam ↑(G ^ (1 - W)) := by
  simp [bracket, word]

/-- Value. The round circle run counterclockwise, a diagram of the unknot with framing `0`, has
`T_λ = λ(1)`. -/
theorem bracket_round_circle (pos : Fin 0 → Bool) :
    bracket lam G s t pos (fun _ : Fin 1 => 1) (fun _ => []) = lam 1 := by
  rw [bracket_circle]
  simp

/-- The curl of writhe `1` with its base point on an upward branch: for a pivotal `G` its scalar
is `λ(G ∑ s S(t))`. -/
theorem bracket_curl_pos_eq (hG : Hopf.IsPivotalElem k (G : H)) :
    bracket lam G s t (fun _ : Fin 1 => true) (fun _ : Fin 1 => 0)
      (fun _ => [(0, true, 1), (0, false, -1)]) = lam (↑G * ∑ j, s j * antipode k (t j)) := by
  have hinv : antipode k (G : H) = ↑G⁻¹ := by
    rw [← mul_one (antipode k (G : H)), ← Units.mul_inv G, ← mul_assoc, hG.antipode_mul_cancel,
      one_mul]
  rw [bracket, Hopf.sum_fun_fin_one, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.univ_unique, Finset.prod_singleton, sub_zero, zpow_one, word, bead,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, if_true, Bool.false_eq_true, if_false,
    antipodePow_one, antipodePow_neg_one, hG.antipode_antipode, hinv]
  congr 2
  simp [mul_assoc]

/-- The curl of writhe `-1` with its base point on an upward branch: its scalar is
`λ(∑ S(t) G S(s))`. -/
theorem bracket_curl_neg_eq :
    bracket lam G s t (fun _ : Fin 1 => false) (fun _ : Fin 1 => 0)
      (fun _ => [(0, false, 1), (0, true, -1)]) =
      lam (∑ j, antipode k (t j) * ↑G * antipode k (s j)) := by
  rw [bracket, Hopf.sum_fun_fin_one, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.univ_unique, Finset.prod_singleton, sub_zero, zpow_one, word, bead,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, if_true, Bool.false_eq_true, if_false,
    antipodePow_one, antipodePow_neg_one]
  congr 1
  simp [mul_assoc]

variable {R : H ⊗[k] H} {v : H}

/-- In a ribbon Hopf algebra the curl of writhe `1` has `T_λ = λ(v)`. -/
theorem bracket_curl_pos (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j) :
    bracket lam G s t (fun _ : Fin 1 => true) (fun _ : Fin 1 => 0)
      (fun _ => [(0, true, 1), (0, false, -1)]) = lam v := by
  have hp : Hopf.IsPivotalElem k (G : H) := hG ▸ hv.isPivotalElem_balancingElement
  rw [bracket_curl_pos_eq G lam s t hp, Hopf.sum_mul_antipode_eq hv.toIsUniversalRMatrix hR, hG,
    Hopf.balancing_mul_antipode_drinfeld hv]

/-- In a ribbon Hopf algebra the curl of writhe `-1` has `T_λ = λ(v⁻¹)`. -/
theorem bracket_curl_neg (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j) :
    bracket lam G s t (fun _ : Fin 1 => false) (fun _ : Fin 1 => 0)
      (fun _ => [(0, false, 1), (0, true, -1)]) = lam (Ring.inverse v) := by
  have hp : Hopf.IsPivotalElem k (G : H) := hG ▸ hv.isPivotalElem_balancingElement
  have hu := hv.toIsUniversalRMatrix
  rw [bracket_curl_neg_eq G lam s t]
  congr 1
  -- apply `a ⊗ b ↦ b G a` to `(S ⊗ S) R = R`
  have h1 := congrArg (LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
    (LinearMap.mulLeft k (G : H)).rTensor H) hu.map_antipode
  rw [hR] at h1
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearMap.mulLeft_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    LinearMap.mul'_apply] at h1
  have h2 : ∑ j, antipode k (t j) * ↑G * antipode k (s j) =
      ∑ j, antipode k (t j) * (↑G * antipode k (s j)) :=
    Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [h2, h1]
  -- `∑ t G s = (∑ t S²(s)) G`
  have h3 : ∑ j, t j * (↑G * s j) = (∑ j, t j * antipode k (antipode k (s j))) * ↑G := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hp.antipode_antipode, mul_assoc, mul_assoc, hp.antipode_mul_cancel, mul_one]
  rw [h3, hG]
  exact Hopf.inverse_drinfeld_mul_balancing (Hopf.sum_mul_antipode_antipode_mul_drinfeld hu hR)

/-- The curl whose small loop lies inside the large one, run counterclockwise from the rightmost
point: Whitney degree `2`, the strand passes over the crossing after two half-turns and under it
after three.  With a crossing of positive type the two branches run in opposite vertical
directions, so the writhe is `-1`, and in a ribbon Hopf algebra `T_λ = λ(v⁻¹)`: the word is
`G⁻¹ S⁴(s) S²(t) = S²(s) t G⁻¹`, and `∑ S²(s) t G⁻¹ = S(G u⁻¹) = v⁻¹`.  Here the power
`G ^ (1 - W)` is not trivial, so that the value ties it to the count of the half-turns. -/
theorem bracket_inner_curl (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j) :
    bracket lam G s t (fun _ : Fin 1 => true) (fun _ : Fin 1 => 2)
      (fun _ => [(0, true, 2), (0, false, 3)]) = lam (Ring.inverse v) := by
  have hp : Hopf.IsPivotalElem k (G : H) := hG ▸ hv.isPivotalElem_balancingElement
  have hu := hv.toIsUniversalRMatrix
  have hinv : antipode k (G : H) = ↑G⁻¹ := by
    rw [← mul_one (antipode k (G : H)), ← Units.mul_inv G, ← mul_assoc, hp.antipode_mul_cancel,
      one_mul]
  have h3 : ∀ x : H, antipodePow k G 3 x = ↑G * antipode k x * ↑G⁻¹ := fun x => by
    have := antipodePow_add_two (k := k) G 1 x
    rw [antipodePow_one] at this
    exact this
  -- the scalar is `λ(∑ S²(s) t S(G))`
  have key : bracket lam G s t (fun _ : Fin 1 => true) (fun _ : Fin 1 => 2)
      (fun _ => [(0, true, 2), (0, false, 3)]) =
      lam ((∑ j, antipode k (antipode k (s j)) * t j) * antipode k (G : H)) := by
    rw [bracket, Hopf.sum_fun_fin_one, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (1 : ℤ) - 2 = -1 := by norm_num
    simp only [Finset.univ_unique, Finset.prod_singleton, word, bead, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, if_true, Bool.false_eq_true, if_false,
      antipodePow_two, h3, hp.antipode_antipode, hinv, e, zpow_neg_one]
    congr 1
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [key]
  congr 1
  -- `∑ S²(s) t = S(∑ t S²(s))`, from `(S ⊗ S)(R) = R`
  have h1 := congrArg (LinearMap.mul' k H ∘ₗ
    (antipode k ∘ₗ antipode k).rTensor H) hu.map_antipode
  rw [hR] at h1
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply] at h1
  have h2 : ∑ j, antipode k (antipode k (antipode k (s j))) * antipode k (t j) =
      antipode k (Hopf.drinfeldInvMap k R) := by
    rw [hR, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Hopf.drinfeldInvMap_tmul, antipode_mul_antidistrib]
  rw [← h1, h2, ← antipode_mul_antidistrib, hG, Hopf.balancingElement,
    ← Hopf.ringInverse_central hv.isUnit_ribbon hv.central, mul_assoc, Hopf.drinfeldElement_eq,
    hu.drinfeldMap_mul_drinfeldInvMap, mul_one, Hopf.antipode_inverse_ribbon hv]

/-- A diagram without crossings: the scalar is the product, over the components, of the scalars
`λ(G ^ (1 - W))` of closed curves; two disjoint counterclockwise circles give `λ(1) λ(1)`. -/
theorem bracket_of_no_crossings {n : ℕ} (pos : Fin 0 → Bool) (W : Fin n → ℤ) :
    bracket lam G s t pos W (fun _ => []) = ∏ i, lam ↑(G ^ (1 - W i)) := by
  simp [bracket, word]

/-- The second Reidemeister move.  Two overlapping circles, the second passing over the first at
both of their common points, both run counterclockwise from their rightmost points: the first
circle passes under a crossing of positive type before any half-turn and under a crossing of
negative type after two half-turns, the second passes over both after one half-turn.  In a
ribbon Hopf algebra `T_λ = λ(1) λ(1)`, the scalar of two disjoint circles: the beads are the
legs of `(S² ⊗ S)(R) (S ⊗ S)(R) = R⁻¹ R = 1`. -/
theorem bracket_overlapping_circles (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j) :
    bracket lam G s t ![true, false] ![1, 1]
      ![[(0, false, 0), (1, false, 2)], [(0, true, 1), (1, true, 1)]] = lam 1 * lam 1 := by
  have hp : Hopf.IsPivotalElem k (G : H) := hG ▸ hv.isPivotalElem_balancingElement
  have hu := hv.toIsUniversalRMatrix
  have hinv : antipode k (G : H) = ↑G⁻¹ := by
    rw [← mul_one (antipode k (G : H)), ← Units.mul_inv G, ← mul_assoc, hp.antipode_mul_cancel,
      one_mul]
  -- the identity `(S² ⊗ S)(R) (S ⊗ S)(R) = 1`
  have e1 : ∑ j, antipode k (s j) ⊗ₜ[k] antipode k (t j) = R := by
    have h := hu.map_antipode
    conv_lhs at h => rw [hR]
    simpa [map_sum] using h
  have e2 : ∑ j, antipode k (antipode k (s j)) ⊗ₜ[k] antipode k (t j) =
      (antipode k).rTensor H R := by
    conv_rhs => rw [← e1]
    simp [map_sum]
  have h1 : (∑ j, antipode k (antipode k (s j)) ⊗ₜ[k] antipode k (t j)) *
      (∑ j, antipode k (s j) ⊗ₜ[k] antipode k (t j)) = (1 : H ⊗[k] H) := by
    rw [e2, e1]
    exact hu.antipode_rTensor_mul
  -- apply `λ ⊗ λ`
  have h2 := congrArg (LinearMap.mul' k k ∘ₗ TensorProduct.map lam lam) h1
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, Algebra.TensorProduct.tmul_mul_tmul,
    LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    Algebra.TensorProduct.one_def] at h2
  rw [← h2, bracket, ← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Fin.prod_univ_two, finTwoArrowEquiv_symm_apply, word, bead, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_self, zpow_zero, Units.val_one, one_mul,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, if_true, Bool.false_eq_true, if_false,
    antipodePow_zero, antipodePow_one, antipodePow_two, hp.antipode_antipode, hinv]

end Bracket

/-! ### Independence of the base point -/

section BasePoint

variable {ι : Type*} {m : ℕ} (s t : ι → H) (pos : Fin m → Bool)

/-- Raising the exponent by `2 * a` conjugates by `G ^ a`. -/
theorem antipodePow_add_two_mul (h a : ℤ) (x : H) :
    antipodePow k G (h + 2 * a) x = ↑(G ^ a) * antipodePow k G h x * ↑(G ^ (-a)) := by
  have h1 : (h + 2 * a) / 2 = h / 2 + a := by omega
  have h2 : (h + 2 * a) % 2 = h % 2 := by omega
  have e1 : (G ^ (h / 2 + a) : Hˣ) = G ^ a * G ^ (h / 2) := by rw [add_comm, zpow_add]
  have e2 : (G ^ (-(h / 2 + a)) : Hˣ) = G ^ (-(h / 2)) * G ^ (-a) := by
    rw [neg_add, zpow_add]
  simp only [antipodePow, h1, h2, e1, e2, Units.val_mul, mul_assoc]

/-- Adding `2 * a` half-turns to every passage of a list conjugates its word by `G ^ a`. -/
theorem word_map_add_two_mul (f : Fin m → ι) (a : ℤ) (l : List (Fin m × Bool × ℤ)) :
    word k G s t pos f (l.map fun q => (q.1, q.2.1, q.2.2 + 2 * a)) =
      ↑(G ^ a) * word k G s t pos f l * ↑(G ^ (-a)) := by
  have e : ((G ^ (-a) : Hˣ) : H) * ↑(G ^ a) = 1 := by
    rw [← Units.val_mul, ← zpow_add]; simp
  induction l with
  | nil => simp [word_nil, ← Units.val_mul]
  | cons p l ih =>
    rw [List.map_cons, word_cons, word_cons, ih]
    simp only [bead, antipodePow_add_two_mul]
    calc ↑(G ^ a) * word k G s t pos f l * ↑(G ^ (-a)) *
          (↑(G ^ a) * bead k G s t pos f p * ↑(G ^ (-a)))
        = ↑(G ^ a) * word k G s t pos f l * (↑(G ^ (-a)) * ↑(G ^ a)) *
            bead k G s t pos f p * ↑(G ^ (-a)) := by simp only [mul_assoc]
      _ = ↑(G ^ a) * (word k G s t pos f l * bead k G s t pos f p) * ↑(G ^ (-a)) := by
          rw [e]; simp only [mul_one, mul_assoc]

variable [Fintype ι] (lam : H →ₗ[k] k)

/-- If `S²` is conjugation by `G` and `λ (x y) = λ (S² y x)` for all `x` and `y`, then the
powers of `G` pass from the right to the left under `λ`. -/
theorem apply_mul_zpow_comm (hG : Hopf.IsPivotalElem k (G : H))
    (hlam : ∀ x y : H, lam (x * y) = lam (antipode k (antipode k y) * x)) (b : ℤ) (x : H) :
    lam (x * ↑(G ^ b)) = lam (↑(G ^ b) * x) := by
  have hinv : antipode k (G : H) = ↑G⁻¹ := by
    rw [← mul_one (antipode k (G : H)), ← Units.mul_inv G, ← mul_assoc, hG.antipode_mul_cancel,
      one_mul]
  rw [hlam, hG.antipode_antipode, hinv]
  congr 2
  rw [← Units.val_mul, ← Units.val_mul]
  congr 1
  rw [mul_assoc, ← zpow_neg_one, ← zpow_add, ← zpow_one_add]
  congr 1
  ring

/-- Harmless choice (the side of the power of `G`).  If `S²` is conjugation by `G` and
`λ (x y) = λ (S² y x)`, as for a right integral on a unimodular Hopf algebra, the power of `G`
may as well stand to the right of the beads. -/
theorem bracket_eq_sum_prod_word_mul (hG : Hopf.IsPivotalElem k (G : H))
    (hlam : ∀ x y : H, lam (x * y) = lam (antipode k (antipode k y) * x))
    {n : ℕ} (W : Fin n → ℤ) (code : Fin n → List (Fin m × Bool × ℤ)) :
    bracket lam G s t pos W code =
      ∑ f : Fin m → ι, ∏ i, lam (word k G s t pos f (code i) * ↑(G ^ (1 - W i))) := by
  unfold bracket
  refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun i _ => ?_
  rw [apply_mul_zpow_comm G lam hG hlam]

/-- Harmless choice (the tangent angle at the base point).  If `S²` is conjugation by `G` and
`λ (x y) = λ (S² y x)`, the scalar does not change when `a` full turns are added to the angle
of the tangent along a component `i`, that is `2 * a` half-turns to each of its passages: the
angle at the base point need not lie in `[0, 2π)`. -/
theorem bracket_add_full_turns (hG : Hopf.IsPivotalElem k (G : H))
    (hlam : ∀ x y : H, lam (x * y) = lam (antipode k (antipode k y) * x))
    {n : ℕ} (W : Fin n → ℤ) (code : Fin n → List (Fin m × Bool × ℤ)) (i : Fin n) (a : ℤ) :
    bracket lam G s t pos W
        (Function.update code i ((code i).map fun q => (q.1, q.2.1, q.2.2 + 2 * a))) =
      bracket lam G s t pos W code := by
  unfold bracket
  refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, word_map_add_two_mul]
    have e : (↑(G ^ (1 - W j)) : H) * (↑(G ^ a) * word k G s t pos f (code j) * ↑(G ^ (-a))) =
        (↑(G ^ a) * (↑(G ^ (1 - W j)) * word k G s t pos f (code j))) * ↑(G ^ (-a)) := by
      have u : ((G ^ (1 - W j) : Hˣ) : H) * ↑(G ^ a) = ↑(G ^ a) * ↑(G ^ (1 - W j)) := by
        rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, add_comm]
      calc (↑(G ^ (1 - W j)) : H) * (↑(G ^ a) * word k G s t pos f (code j) * ↑(G ^ (-a)))
          = (↑(G ^ (1 - W j)) * ↑(G ^ a)) * word k G s t pos f (code j) * ↑(G ^ (-a)) := by
            simp only [mul_assoc]
        _ = (↑(G ^ a) * (↑(G ^ (1 - W j)) * word k G s t pos f (code j))) * ↑(G ^ (-a)) := by
            rw [u]; simp only [mul_assoc]
    rw [e, apply_mul_zpow_comm G lam hG hlam, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    simp
  · rw [Function.update_of_ne hj]

/-- Harmless choice (the base point).  If `S²` is conjugation by `G` and `λ (x y) = λ (S² y x)`
for all `x` and `y`, as for a right integral on a unimodular Hopf algebra, the scalar does not
change when the base point of a component `i` is moved forward past its first passage
`(c, o, h)`: this passage is then met last, after the full rotation `2π W i` of the tangent
along the component, that is with `h + 2 * W i` half-turns.  The angle of the tangent at the new
base point is brought back into `[0, 2π)` by `Hennings.bracket_add_full_turns`. -/
theorem bracket_rotate_code (hG : Hopf.IsPivotalElem k (G : H))
    (hlam : ∀ x y : H, lam (x * y) = lam (antipode k (antipode k y) * x))
    {n : ℕ} (W : Fin n → ℤ) (code : Fin n → List (Fin m × Bool × ℤ)) (i : Fin n)
    (c : Fin m) (o : Bool) (h : ℤ) (l : List (Fin m × Bool × ℤ))
    (hcode : code i = (c, o, h) :: l) :
    bracket lam G s t pos W (Function.update code i (l ++ [(c, o, h + 2 * W i)])) =
      bracket lam G s t pos W code := by
  have hinv : antipode k (G : H) = ↑G⁻¹ := by
    rw [← mul_one (antipode k (G : H)), ← Units.mul_inv G, ← mul_assoc, hG.antipode_mul_cancel,
      one_mul]
  unfold bracket
  refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, hcode, word_append, word_singleton, word_cons]
    simp only [bead, antipodePow_add_two_mul]
    set b := antipodePow k G h
      (if o then t (f c) else if pos c then antipode k (s (f c)) else s (f c)) with hb
    set w := word k G s t pos f l with hw
    -- left side: `λ (G^(1-W) G^W b G^(-W) w)`; right side: `λ (G^(1-W) w b)`
    have e2 : (↑(G ^ (1 - W j)) : H) * (w * b) = (↑(G ^ (1 - W j)) * w) * b := by
      rw [mul_assoc]
    rw [e2, hlam (↑(G ^ (1 - W j)) * w) b, hG.antipode_antipode, hinv]
    congr 1
    have u1 : ((G ^ (1 - W j) : Hˣ) : H) * ↑(G ^ W j) = ↑G := by
      rw [← Units.val_mul, ← zpow_add]; congr 1; rw [show 1 - W j + W j = 1 by ring, zpow_one]
    have u2 : ((G⁻¹ : Hˣ) : H) * ↑(G ^ (1 - W j)) = ↑(G ^ (-W j)) := by
      rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add]; congr 2; ring
    calc (↑(G ^ (1 - W j)) : H) * (↑(G ^ W j) * b * ↑(G ^ (-W j)) * w)
        = (↑(G ^ (1 - W j)) * ↑(G ^ W j)) * b * ↑(G ^ (-W j)) * w := by simp only [mul_assoc]
      _ = ↑G * b * (↑G⁻¹ * ↑(G ^ (1 - W j))) * w := by rw [u1, u2]
      _ = ↑G * b * ↑G⁻¹ * (↑(G ^ (1 - W j)) * w) := by simp only [mul_assoc]
  · rw [Function.update_of_ne hj]

end BasePoint

end General

/-! ### Closed computations in Sweedler's Hopf algebra -/

section Sweedler

open Hopf

/-- Value. In Sweedler's Hopf algebra `S² x = g x g⁻¹ = -x`. -/
theorem antipodePow_two_sweedler_x :
    (antipodePow ℤ Sweedler.gUnit 2 (Sweedler.x : Sweedler ℤ)).coeffX = -1 := by decide

/-- Value. In Sweedler's Hopf algebra `S³ x = -(g x)`. -/
theorem antipodePow_three_sweedler_x :
    (antipodePow ℤ Sweedler.gUnit 3 (Sweedler.x : Sweedler ℤ)).coeffGX = -1 := by decide

/-- Value. In Sweedler's Hopf algebra `S⁻¹ x = -(g x)`. -/
theorem antipodePow_neg_one_sweedler_x :
    (antipodePow ℤ Sweedler.gUnit (-1) (Sweedler.x : Sweedler ℤ)).coeffGX = -1 := by decide

/-- Value. In Sweedler's Hopf algebra `S⁵ x = S x = g x`. -/
theorem antipodePow_five_sweedler_x :
    (antipodePow ℤ Sweedler.gUnit 5 (Sweedler.x : Sweedler ℤ)).coeffGX = 1 := by decide

/-- Value. In Sweedler's Hopf algebra `S⁻² (g x) = -(g x)`. -/
theorem antipodePow_neg_two_sweedler_gx :
    (antipodePow ℤ Sweedler.gUnit (-2) (Sweedler.gx : Sweedler ℤ)).coeffGX = -1 := by decide

/-- Value. The even powers are conjugations by powers of `G`, with `G` on the left: for the
unit `G = 1 + x` of Sweedler's Hopf algebra (which is not its balancing element), the power with
exponent `2` sends `g` to `(1 + x) g (1 - x) = g - 2 g x`, and the power with exponent `-2` sends
it to `(1 - x) g (1 + x) = g + 2 g x`. -/
theorem antipodePow_two_sweedler_unipotent :
    (antipodePow ℤ Sweedler.xUnit 2 (Sweedler.g : Sweedler ℤ)).coeffGX = -2 ∧
      (antipodePow ℤ Sweedler.xUnit (-2) (Sweedler.g : Sweedler ℤ)).coeffGX = 2 ∧
      (antipodePow ℤ Sweedler.xUnit 4 (Sweedler.g : Sweedler ℤ)).coeffGX = -4 := by
  decide

/-- Value. The word of an overpassage followed by an underpassage of a negative crossing, both
without half-turns, is `s t`, the later bead on the left: with `s = x` and `t = g` it is
`x g = -(g x)`. -/
theorem word_over_under_sweedler :
    (word ℤ Sweedler.gUnit (fun _ : Fin 1 => (Sweedler.x : Sweedler ℤ)) (fun _ => Sweedler.g)
      (fun _ : Fin 1 => false) (fun _ => 0) [(0, true, 0), (0, false, 0)]).coeffGX = -1 := by
  decide

/-- Value. The word of an underpassage followed by an overpassage of a negative crossing is
`t s`: with `s = x` and `t = g` it is `g x`. -/
theorem word_under_over_sweedler :
    (word ℤ Sweedler.gUnit (fun _ : Fin 1 => (Sweedler.x : Sweedler ℤ)) (fun _ => Sweedler.g)
      (fun _ : Fin 1 => false) (fun _ => 0) [(0, false, 0), (0, true, 0)]).coeffGX = 1 := by
  decide

/-- Value. At a positive crossing the underpassage carries `S s`: with `s = x` and `t = 1` the
word is `S x = g x`. -/
theorem word_positive_sweedler :
    (word ℤ Sweedler.gUnit (fun _ : Fin 1 => (Sweedler.x : Sweedler ℤ)) (fun _ => 1)
      (fun _ : Fin 1 => true) (fun _ => 0) [(0, true, 0), (0, false, 0)]).coeffGX = 1 := by
  decide

/-- Value. The overpassage carries `t` and never the antipode of the crossing: with `s = 1` and
`t = x` the word of a positive crossing is `x`. -/
theorem word_positive_over_sweedler :
    (word ℤ Sweedler.gUnit (fun _ : Fin 1 => (1 : Sweedler ℤ)) (fun _ => Sweedler.x)
      (fun _ : Fin 1 => true) (fun _ => 0) [(0, true, 0), (0, false, 0)]).coeffX = 1 := by
  decide

/-- Value. A bead with `h` half-turns is replaced by its image under `S ^ h`: the overpassage
with one half-turn carries `S t`, and the underpassage of a negative crossing with `-1`
half-turns carries `S⁻¹ s`.  With `s = x` and `t = x` the two words are `g x` and `-(g x)`. -/
theorem word_half_turns_sweedler :
    (word ℤ Sweedler.gUnit (fun _ : Fin 1 => (Sweedler.x : Sweedler ℤ)) (fun _ => Sweedler.x)
        (fun _ : Fin 1 => false) (fun _ => 0) [(0, true, 1)]).coeffGX = 1 ∧
      (word ℤ Sweedler.gUnit (fun _ : Fin 1 => (Sweedler.x : Sweedler ℤ)) (fun _ => Sweedler.x)
        (fun _ : Fin 1 => false) (fun _ => 0) [(0, false, -1)]).coeffGX = -1 := by
  decide

/-- Value. Sweedler's Hopf algebra over a ring where `2` is invertible is a ribbon Hopf algebra
with R-matrix `R_a`, ribbon element `1` and balancing element `g`.  With the eight legs of
`2 R_1`, over the integers, the word of the curl of writhe `1` summed over the legs, and
multiplied by `g`, is `2 v = 2`: its coordinates are `(2, 0, 0, 0)`. -/
theorem bracket_curl_sweedler :
    (bracket Sweedler.coeffOneLin (Sweedler.gUnit : (Sweedler ℤ)ˣ) (Sweedler.rLegFst 1)
        Sweedler.rLegSnd (fun _ : Fin 1 => true) (fun _ : Fin 1 => 0)
        (fun _ => [(0, true, 1), (0, false, -1)]) : ℤ) = 2 ∧
      (bracket Sweedler.coeffGLin (Sweedler.gUnit : (Sweedler ℤ)ˣ) (Sweedler.rLegFst 1)
        Sweedler.rLegSnd (fun _ : Fin 1 => true) (fun _ : Fin 1 => 0)
        (fun _ => [(0, true, 1), (0, false, -1)]) : ℤ) = 0 ∧
      (bracket Sweedler.coeffXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ) (Sweedler.rLegFst 1)
        Sweedler.rLegSnd (fun _ : Fin 1 => true) (fun _ : Fin 1 => 0)
        (fun _ => [(0, true, 1), (0, false, -1)]) : ℤ) = 0 ∧
      (bracket Sweedler.coeffGXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ) (Sweedler.rLegFst 1)
        Sweedler.rLegSnd (fun _ : Fin 1 => true) (fun _ : Fin 1 => 0)
        (fun _ => [(0, true, 1), (0, false, -1)]) : ℤ) = 0 := by
  decide

/-- Value. With the same legs the curl of writhe `-1` gives `2 v⁻¹ = 2`. -/
theorem bracket_curl_neg_sweedler :
    (bracket Sweedler.coeffOneLin (Sweedler.gUnit : (Sweedler ℤ)ˣ) (Sweedler.rLegFst 1)
        Sweedler.rLegSnd (fun _ : Fin 1 => false) (fun _ : Fin 1 => 0)
        (fun _ => [(0, false, 1), (0, true, -1)]) : ℤ) = 2 ∧
      (bracket Sweedler.coeffXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ) (Sweedler.rLegFst 1)
        Sweedler.rLegSnd (fun _ : Fin 1 => false) (fun _ : Fin 1 => 0)
        (fun _ => [(0, false, 1), (0, true, -1)]) : ℤ) = 0 := by
  decide

/-- Value. The code of the curl of writhe `1` puts `S t` on the overpassage (one half-turn) and
`S⁻¹ (S s)` on the underpassage (positive crossing, `-1` half-turns), and multiplies by `G`: with
`s = x`, `t = g` the word is `g · x · g = -x`. -/
theorem bracket_curl_beads_sweedler :
    (bracket Sweedler.coeffXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ) (fun _ : Fin 1 => Sweedler.x)
      (fun _ => Sweedler.g) (fun _ : Fin 1 => true) (fun _ : Fin 1 => 0)
      (fun _ => [(0, true, 1), (0, false, -1)]) : ℤ) = -1 := by
  decide

/-- Non-example. The type of the crossing matters: the same code with its crossing declared
negative gives `g · S⁻¹ x · g = g x`, whose coordinate along `x` is `0` and not `-1`. -/
theorem bracket_curl_wrong_type_sweedler :
    (bracket Sweedler.coeffXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ) (fun _ : Fin 1 => Sweedler.x)
      (fun _ => Sweedler.g) (fun _ : Fin 1 => false) (fun _ : Fin 1 => 0)
      (fun _ => [(0, true, 1), (0, false, -1)]) : ℤ) ≠ -1 := by
  decide

/-- Value. The power of `G` stands to the left of the word: for a component with Whitney degree
`0` and the single bead `x`, the scalar is `λ(g x)`, which is `1` for the coordinate along `g x`,
whereas `λ(x g) = -1`. -/
theorem bracket_left_mul_sweedler :
    (bracket Sweedler.coeffGXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ) (fun _ : Fin 1 => Sweedler.x)
      (fun _ => Sweedler.g) (fun _ : Fin 1 => false) (fun _ : Fin 1 => 0)
      (fun _ => [(0, false, 0)]) : ℤ) = 1 := by
  decide

/-- Value. A bead met after two half-turns is replaced by its image under `S²`, the conjugate by
`G`: for a counterclockwise component whose only passage is an underpassage of a negative
crossing after two half-turns, with `s = x`, the scalar is `λ(S² x) = λ(g x g⁻¹) = λ(-x)`, which
is `-1` for the coordinate along `x`. -/
theorem bracket_two_half_turns_sweedler :
    (bracket Sweedler.coeffXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ) (fun _ : Fin 1 => Sweedler.x)
      (fun _ => Sweedler.g) (fun _ : Fin 1 => false) (fun _ : Fin 1 => 1)
      (fun _ => [(0, false, 2)]) : ℤ) = -1 := by
  decide

/-- Non-example.  The base point matters without the trace property of `λ`.  Sweedler's Hopf
algebra is not unimodular, the coordinate along `g x` is a right integral on it and
`S² a = g a g⁻¹`.  For the curl of writhe `1` with the beads `s = g` and `t = x`, the scalar is
`λ(g · g · S x) = λ(g x) = 1`; with the base point moved past the overpassage it is
`λ(g · S x · g) = λ(-(g x)) = -1`. -/
theorem bracket_rotate_code_sweedler_ne :
    (bracket Sweedler.coeffGXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ) (fun _ : Fin 1 => Sweedler.g)
        (fun _ => Sweedler.x) (fun _ : Fin 1 => true) (fun _ : Fin 1 => 0)
        (fun _ => [(0, true, 1), (0, false, -1)]) : ℤ) = 1 ∧
      (bracket Sweedler.coeffGXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ) (fun _ : Fin 1 => Sweedler.g)
        (fun _ => Sweedler.x) (fun _ : Fin 1 => true) (fun _ : Fin 1 => 0)
        (fun _ => [(0, false, -1), (0, true, 1 + 2 * 0)]) : ℤ) = -1 := by
  decide

end Sweedler

/-! ### Closed computations in the field with seven elements

The Hopf algebra is the field itself, the unit `G` is `3`, with inverse `5`, and `λ` is the
identity. -/

section ZMod

/-- Value. A curve without crossings with Whitney degree `2` contributes `λ(G⁻¹)`: for `G = 3`
in the field with seven elements and `λ` the identity this is `5`. -/
theorem bracket_whitney_two_zmod :
    bracket (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7) (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)
      (fun _ : Fin 1 => (1 : ZMod 7)) (fun _ => 1) (fun _ : Fin 0 => true) (fun _ : Fin 1 => 2)
      (fun _ => []) = 5 := by
  decide

/-- Value. A curve without crossings with Whitney degree `-1` contributes `λ(G²)`: for `G = 3`
this is `2`. -/
theorem bracket_whitney_neg_one_zmod :
    bracket (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7) (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)
      (fun _ : Fin 1 => (1 : ZMod 7)) (fun _ => 1) (fun _ : Fin 0 => true) (fun _ : Fin 1 => -1)
      (fun _ => []) = 2 := by
  decide

/-- Value. For two components that meet in one crossing, the first passing over, the scalar is
the sum over the index `j` of the products `λ(G^(1 - W₀) t_j) λ(G^(1 - W₁) s_j)`: with
`s = (1, 2)`, `t = (3, 4)`, `G = 3`, Whitney degrees `1` and `0` and `λ` the identity it is
`3 · 3 + 4 · 6 = 5`. -/
theorem bracket_two_components_zmod :
    bracket (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7) (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)
      (![1, 2] : Fin 2 → ZMod 7) ![3, 4] (fun _ : Fin 1 => false) (![1, 0] : Fin 2 → ℤ)
      (![[(0, true, 0)], [(0, false, 0)]] : Fin 2 → List (Fin 1 × Bool × ℤ)) = 5 := by
  decide

/-- Non-example. The scalar of a diagram with two components is not the product of the scalars
obtained by summing separately on each component: in the example above the two separate sums
are `3 + 4 = 0` and `3 · (1 + 2) = 2`. -/
theorem bracket_two_components_ne_mul_zmod :
    bracket (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7) (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)
        (![1, 2] : Fin 2 → ZMod 7) ![3, 4] (fun _ : Fin 1 => false) (![1, 0] : Fin 2 → ℤ)
        (![[(0, true, 0)], [(0, false, 0)]] : Fin 2 → List (Fin 1 × Bool × ℤ)) ≠
      bracket (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7)
          (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) (![1, 2] : Fin 2 → ZMod 7) ![3, 4]
          (fun _ : Fin 1 => false) (fun _ : Fin 1 => 1) (fun _ => [(0, true, 0)]) *
        bracket (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7)
          (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) (![1, 2] : Fin 2 → ZMod 7) ![3, 4]
          (fun _ : Fin 1 => false) (fun _ : Fin 1 => 0) (fun _ => [(0, false, 0)]) := by
  decide

/-- Value. With two crossings the sum runs over all pairs of indices: for one component passing
over the first crossing and under the second, and a second component passing under the first
and over the second, with `s = (1, 2)`, `t = (3, 4)`, `G = 1` and `λ` the identity, the scalar
is `(∑ s_j t_j)² = 11² = 2`. -/
theorem bracket_two_crossings_zmod :
    bracket (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7) 1 (![1, 2] : Fin 2 → ZMod 7)
      ![3, 4] (fun _ : Fin 2 => false) (![1, 1] : Fin 2 → ℤ)
      (![[(0, true, 0), (1, false, 0)], [(0, false, 0), (1, true, 0)]] :
        Fin 2 → List (Fin 2 × Bool × ℤ)) = 2 := by
  decide

end ZMod

/-! ### The Hopf link in a factorizable ribbon Hopf algebra -/

section HopfLink

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H] (G : Hˣ)
  {ι : Type*} [Fintype ι] (lam : H →ₗ[k] k) (s t : ι → H) {R : H ⊗[k] H} {v : H}

/-- Value.  The Hopf link with both framings `0`: the two overlapping circles of
`Hennings.bracket_overlapping_circles`, run counterclockwise from their rightmost points, with
the lower crossing switched.  The first circle passes under the upper common point before any
half-turn and over the lower one after two half-turns; the second passes over the upper one and
under the lower one, both after one half-turn; both crossings are positive.  In a factorizable
ribbon Hopf algebra of finite dimension over a field, with a right integral `λ` on it,
`T_λ = λ(v⁻¹) λ(v)`: the beads are the legs of `(S² ⊗ S²)(R₂₁) (S ⊗ S)(R) = R₂₁ R`.  The
linking matrix of this link has one positive and one negative eigenvalue, so the normalised
scalar is `1`, the value of the 3-sphere. -/
theorem bracket_hopf_link (hv : Hopf.IsRibbonElement k R v) (hF : Hopf.IsFactorizable k R)
    (hlam : Hopf.IsRightIntegralOn k lam) (hG : (G : H) = Hopf.balancingElement k R v)
    (hR : R = ∑ j, s j ⊗ₜ[k] t j) :
    bracket lam G s t ![true, true] ![1, 1]
      ![[(0, false, 0), (1, true, 2)], [(0, true, 1), (1, false, 1)]] =
        lam (Ring.inverse v) * lam v := by
  have hp : Hopf.IsPivotalElem k (G : H) := hG ▸ hv.isPivotalElem_balancingElement
  have hu := hv.toIsUniversalRMatrix
  have hinv : antipode k (G : H) = ↑G⁻¹ := by
    rw [← mul_one (antipode k (G : H)), ← Units.mul_inv G, ← mul_assoc, hp.antipode_mul_cancel,
      one_mul]
  -- `(S ⊗ S)(R) = R` and `(S² ⊗ S²)(R₂₁) = R₂₁`
  have e1 : ∑ j, antipode k (s j) ⊗ₜ[k] antipode k (t j) = R := by
    have h := hu.map_antipode
    conv_lhs at h => rw [hR]
    simpa [map_sum] using h
  have e2 : ∑ j, antipode k (antipode k (t j)) ⊗ₜ[k] antipode k (antipode k (s j)) =
      TensorProduct.comm k H H R := by
    have h := congrArg (TensorProduct.map (antipode k) (antipode k)) e1
    rw [hu.map_antipode] at h
    rw [← h]
    simp [map_sum]
  have h1 : (∑ j, antipode k (antipode k (t j)) ⊗ₜ[k] antipode k (antipode k (s j))) *
      (∑ j, antipode k (s j) ⊗ₜ[k] antipode k (t j)) = TensorProduct.comm k H H R * R := by
    rw [e2, e1]
  -- apply `λ ⊗ λ`
  have h2 := congrArg (fun Z => lam (TensorProduct.lid k H (lam.rTensor H Z))) h1
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, Algebra.TensorProduct.tmul_mul_tmul,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul] at h2
  rw [← hv.apply_lid_rTensor_comm_mul_self_of_isRightIntegralOn hF hlam, ← h2, bracket,
    ← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Fin.prod_univ_two, finTwoArrowEquiv_symm_apply, word, bead, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_self, zpow_zero, Units.val_one, one_mul,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, if_true, Bool.false_eq_true, if_false,
    antipodePow_zero, antipodePow_one, antipodePow_two, hp.antipode_antipode, hinv]

/-- Value.  The Hopf link in the double of the group of order two: the group algebra of
`ℤ/2 × ℤ/2` with generators `a`, `b`, the R-matrix `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` written
with four pairs of legs, the ribbon element `v = ½ (1 + b + a - b a)`, the balancing element `1`
and the integral `λ` that reads the coefficient of the unit.  This Hopf algebra is ribbon and
factorizable, `v⁻¹ = v` and `λ(v) = ½`; so `T_λ = ¼ = λ(v⁻¹) λ(v)` and the normalised scalar of
the Hopf link is `1`. -/
theorem bracket_hopf_link_toric (𝕜 : Type*) [Field 𝕜] [Invertible (2 : 𝕜)] :
    bracket (Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ)) 1
      ![(⅟2 : 𝕜) • (1 : MonoidAlgebra 𝕜 (ℤˣ × ℤˣ)), (⅟2 : 𝕜) • 1,
        (⅟2 : 𝕜) • Hopf.KleinFour.genA 𝕜, -((⅟2 : 𝕜) • Hopf.KleinFour.genA 𝕜)]
      ![1, Hopf.KleinFour.genB 𝕜, 1, Hopf.KleinFour.genB 𝕜] ![true, true] ![1, 1]
      ![[(0, false, 0), (1, true, 2)], [(0, true, 1), (1, false, 1)]] = ⅟2 * ⅟2 := by
  have hu : Hopf.drinfeldElement 𝕜
      (Hopf.Bicharacter.rMatrix 𝕜 (Hopf.KleinFour.genA 𝕜) (Hopf.KleinFour.genB 𝕜)) =
      (⅟2 : 𝕜) • (1 + Hopf.KleinFour.genB 𝕜 + Hopf.KleinFour.genA 𝕜 -
        Hopf.KleinFour.genB 𝕜 * Hopf.KleinFour.genA 𝕜) :=
    Hopf.Bicharacter.drinfeldElement_rMatrix (Hopf.KleinFour.genA 𝕜)
      (Hopf.KleinFour.isGroupLikeElem_genB 𝕜) (Hopf.KleinFour.genB_mul_self 𝕜)
  have hv : Hopf.IsRibbonElement 𝕜
      (Hopf.Bicharacter.rMatrix 𝕜 (Hopf.KleinFour.genA 𝕜) (Hopf.KleinFour.genB 𝕜))
      (Hopf.drinfeldElement 𝕜
        (Hopf.Bicharacter.rMatrix 𝕜 (Hopf.KleinFour.genA 𝕜) (Hopf.KleinFour.genB 𝕜))) :=
    (Hopf.Bicharacter.isUniversalRMatrix_rMatrix (Hopf.KleinFour.isGroupLikeElem_genA 𝕜)
      (Hopf.KleinFour.isGroupLikeElem_genB 𝕜) (Hopf.KleinFour.genA_mul_self 𝕜)
      (Hopf.KleinFour.genB_mul_self 𝕜)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
      (Hopf.Bicharacter.antipode_drinfeldElement_rMatrix (Hopf.KleinFour.isGroupLikeElem_genA 𝕜)
        (Hopf.KleinFour.genA_mul_self 𝕜) (Hopf.KleinFour.isGroupLikeElem_genB 𝕜)
        (Hopf.KleinFour.genB_mul_self 𝕜))
  have h := bracket_hopf_link (1 : (MonoidAlgebra 𝕜 (ℤˣ × ℤˣ))ˣ) (Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ))
    ![(⅟2 : 𝕜) • (1 : MonoidAlgebra 𝕜 (ℤˣ × ℤˣ)), (⅟2 : 𝕜) • 1,
      (⅟2 : 𝕜) • Hopf.KleinFour.genA 𝕜, -((⅟2 : 𝕜) • Hopf.KleinFour.genA 𝕜)]
    ![1, Hopf.KleinFour.genB 𝕜, 1, Hopf.KleinFour.genB 𝕜] hv
    ⟨hv.toIsUniversalRMatrix, Hopf.KleinFour.bijective_contractSnd_comm_rMatrix_mul_rMatrix 𝕜⟩
    Hopf.isRightIntegralOn_coeffOne
    (by rw [Hopf.balancingElement, Units.val_one, Ring.mul_inverse_cancel _ hv.isUnit_ribbon])
    (by
      simp [Hopf.Bicharacter.rMatrix, Hopf.Bicharacter.tensor, Fin.sum_univ_four, smul_add,
        TensorProduct.smul_tmul', TensorProduct.neg_tmul, sub_eq_add_neg])
  have hsq := Hopf.Bicharacter.invOf_two_smul_mul_self (k := 𝕜) (Hopf.KleinFour.genA_mul_self 𝕜)
    (Hopf.KleinFour.genB_mul_self 𝕜)
  rw [← hu] at hsq
  have hinv : Ring.inverse (Hopf.drinfeldElement 𝕜
      (Hopf.Bicharacter.rMatrix 𝕜 (Hopf.KleinFour.genA 𝕜) (Hopf.KleinFour.genB 𝕜))) =
      Hopf.drinfeldElement 𝕜
        (Hopf.Bicharacter.rMatrix 𝕜 (Hopf.KleinFour.genA 𝕜) (Hopf.KleinFour.genB 𝕜)) := by
    conv_lhs => rw [← mul_one (Ring.inverse _), ← hsq, ← mul_assoc,
      Ring.inverse_mul_cancel _ hv.isUnit_ribbon, one_mul]
  have hc : Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ) (Hopf.drinfeldElement 𝕜
      (Hopf.Bicharacter.rMatrix 𝕜 (Hopf.KleinFour.genA 𝕜) (Hopf.KleinFour.genB 𝕜))) = ⅟2 := by
    rw [hu, ← Hopf.KleinFour.of_one_one, Hopf.KleinFour.genA, Hopf.KleinFour.genB, ← map_mul]
    simp only [map_smul, map_sub, map_add, MonoidAlgebra.of_apply, Hopf.coeffOne_single]
    simp
  rw [h, hinv, hc]

/-- Harmless choice (the base point), in the setting of the sources.  On a unimodular Hopf
algebra of finite dimension over a field, with a right integral `λ` and a pivotal element `G`,
the scalar does not change when `2 * a` half-turns are added to every passage of a component,
nor when the first passage `(c, o, h)` of a component `i` is moved to the end of its list with
`h + 2 * W i` half-turns. -/
theorem bracket_basePoint_of_isRightIntegralOn (hG : Hopf.IsPivotalElem k (G : H))
    (hlam : Hopf.IsRightIntegralOn k lam) (hu : Hopf.IsUnimodular k H) {m n : ℕ}
    (pos : Fin m → Bool) (W : Fin n → ℤ) (code : Fin n → List (Fin m × Bool × ℤ)) (i : Fin n) :
    (∀ a : ℤ, bracket lam G s t pos W
        (Function.update code i ((code i).map fun q => (q.1, q.2.1, q.2.2 + 2 * a))) =
      bracket lam G s t pos W code) ∧
    ∀ (c : Fin m) (o : Bool) (h : ℤ) (l : List (Fin m × Bool × ℤ)), code i = (c, o, h) :: l →
      bracket lam G s t pos W (Function.update code i (l ++ [(c, o, h + 2 * W i)])) =
        bracket lam G s t pos W code :=
  ⟨fun a => bracket_add_full_turns G s t pos lam hG (hlam.mul_comm hu) W code i a,
    fun c o h l hcode => bracket_rotate_code G s t pos lam hG (hlam.mul_comm hu) W code i c o h l
      hcode⟩

end HopfLink

end Hennings
