import Canon.Lemmas.AltlandZirnbauer.SameAsymptotics
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Sums of systems

Two systems of a symmetry class form a system of this class, their orthogonal sum. On two copies of
one system the turns that mix the copies act. A turned admissible family is admissible.

## Main definitions

* `AltlandZirnbauer.ClassSpace.sum`: the sum of two systems.
* `AltlandZirnbauer.ClassSpace.diag`: two operators, on one summand each.
* `AltlandZirnbauer.turn`: the turns.
-/

namespace AltlandZirnbauer

open Filter Topology

variable {L : CartanLabel}

/-! ### Turns -/

section Turn

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {J : W →L[ℂ] W}

/-- The turn with the entries `c` and `s`, if `J` is the quarter turn. -/
noncomputable def turn (J : W →L[ℂ] W) (c s : ℝ) : W →L[ℂ] W := (c : ℂ) • 1 + (s : ℂ) • J

lemma turn_apply (c s : ℝ) (v : W) : turn J c s v = (c : ℂ) • v + (s : ℂ) • J v := rfl

lemma continuous_turn (J : W →L[ℂ] W) : Continuous fun x : ℝ × ℝ => turn J x.1 x.2 := by
  unfold turn
  fun_prop

lemma turn_mul_turn (hJ : J * J = -1) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    turn J c s * turn J c (-s) = 1 := by
  have h' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast congrArg Complex.ofReal h
  have e : turn J c s * turn J c (-s) = ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) • 1 := by
    simp only [turn, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ]
    push_cast
    module
  rw [e, h', one_smul]

lemma inner_turn (hJ : ∀ v w, inner ℂ (J v) w = -inner ℂ v (J w)) (c s : ℝ) (v w : W) :
    inner ℂ (turn J c s v) w = inner ℂ v (turn J c (-s) w) := by
  rw [turn_apply, turn_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, Complex.conj_ofReal, Complex.conj_ofReal, hJ]
  push_cast
  ring

lemma norm_turn (hJ : J * J = -1) (hJ' : ∀ v w, inner ℂ (J v) w = -inner ℂ v (J w)) {c s : ℝ}
    (h : c ^ 2 + s ^ 2 = 1) (v : W) : ‖turn J c s v‖ = ‖v‖ := by
  have e : inner ℂ (turn J c s v) (turn J c s v) = inner ℂ v v := by
    rw [inner_turn hJ']
    refine congrArg (inner ℂ v) ?_
    have := turn_mul_turn hJ (c := c) (s := -s) (by rw [neg_sq]; exact h)
    rw [neg_neg] at this
    exact DFunLike.congr_fun this v
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) v, e]

lemma tendsto_turn (hJ : J * J = -1) (hJ' : ∀ v w, inner ℂ (J v) w = -inner ℂ v (J w)) {Y : Type*}
    {l : Filter Y} {X : Y → W →L[ℂ] W} (h : Tendsto X l (𝓝 1)) {c s : Y → ℝ}
    (hcs : ∀ y, c y ^ 2 + s y ^ 2 = 1) :
    Tendsto (fun y => turn J (c y) (s y) * X y * turn J (c y) (-s y)) l (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) h
  have e : turn J (c y) (s y) * X y * turn J (c y) (-s y) - 1 =
      turn J (c y) (s y) * (X y - 1) * turn J (c y) (-s y) := by
    rw [mul_sub, sub_mul, mul_one, turn_mul_turn hJ (hcs y)]
  rw [e]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  show ‖turn J (c y) (s y) ((X y - 1) (turn J (c y) (-s y) v))‖ ≤ _
  rw [norm_turn hJ hJ' (hcs y)]
  refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
  rw [norm_turn hJ hJ' (by rw [neg_sq]; exact hcs y)]

/-- An isometry, unitary or antiunitary, that commutes with the quarter turn commutes with turns. -/
lemma map_turn {τ τ' : ℂ →+* ℂ} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ] (f : W ≃ₛₗᵢ[τ] W)
    (hτ : ∀ a : ℝ, τ a = a) (hf : ∀ v, f (J v) = J (f v)) (c s : ℝ) (v : W) :
    f (turn J c s v) = turn J c s (f v) := by
  rw [turn_apply, turn_apply, map_add, LinearIsometryEquiv.map_smulₛₗ,
    LinearIsometryEquiv.map_smulₛₗ, hτ, hτ, hf]

/-- A turned admissible family is admissible. -/
lemma isAdmissible_turn {V : ClassSpace L} {J : V.carrier →L[ℂ] V.carrier} (hJ : J * J = -1)
    (hJ' : ∀ v w, inner ℂ (J v) w = -inner ℂ v (J w))
    (hT : ∀ ε h v, V.timeReversalOp ε h (J v) = J (V.timeReversalOp ε h v))
    (hC : ∀ ε h v, V.particleHoleOp ε h (J v) = J (V.particleHoleOp ε h v))
    (hS : ∀ h v, V.chiralOp h (J v) = J (V.chiralOp h v)) {K : Type} [Neg K]
    {D : K → V.carrier →L[ℂ] V.carrier} (h : V.IsAdmissible D) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    V.IsAdmissible fun k => turn J c s * D k * turn J c (-s) := by
  have := V.finiteDimensional
  have := FiniteDimensional.complete ℂ V.carrier
  have h1 : turn J c s * turn J c (-s) = 1 := turn_mul_turn hJ hcs
  have h2 : turn J c (-s) * turn J c s = 1 := by
    simpa using turn_mul_turn hJ (c := c) (s := -s) (by rw [neg_sq]; exact hcs)
  have hu : ∀ k, IsUnit (turn J c s * D k * turn J c (-s)) := fun k =>
    (IsUnit.mul ⟨⟨_, _, h1, h2⟩, rfl⟩ (h.isUnit k)).mul ⟨⟨_, _, h2, h1⟩, rfl⟩
  refine ⟨fun k => ⟨fun x y => ?_, ContinuousLinearMap.isUnit_iff_bijective.1 (hu k)⟩,
    fun ε hε k v => ?_, fun ε hε k v => ?_, fun hε k v => ?_⟩
  · show inner ℂ (turn J c s (D k (turn J c (-s) x))) y =
      inner ℂ x (turn J c s (D k (turn J c (-s) y)))
    have e' := inner_turn hJ' c (-s) x (D k (turn J c (-s) y))
    rw [neg_neg] at e'
    rw [inner_turn hJ', ← e']
    exact (h.1 k).1 (turn J c (-s) x) (turn J c (-s) y)
  · have e := map_turn (V.timeReversalOp ε hε) Complex.conj_ofReal (hT ε hε)
    show V.timeReversalOp ε hε (turn J c s (D k (turn J c (-s) v))) =
      turn J c s (D (-k) (turn J c (-s) (V.timeReversalOp ε hε v)))
    rw [e, ← e c (-s), h.2.1]
  · have e := map_turn (V.particleHoleOp ε hε) Complex.conj_ofReal (hC ε hε)
    show V.particleHoleOp ε hε (turn J c s (D k (turn J c (-s) v))) =
      -turn J c s (D (-k) (turn J c (-s) (V.particleHoleOp ε hε v)))
    rw [e, ← e c (-s), h.2.2.1, map_neg]
  · have e := map_turn (V.chiralOp hε) (fun _ => rfl) (hS hε)
    show V.chiralOp hε (turn J c s (D k (turn J c (-s) v))) =
      -turn J c s (D k (turn J c (-s) (V.chiralOp hε v)))
    rw [e, ← e c (-s), h.2.2.2, map_neg]

end Turn

/-! ### Sums -/

/-- Two symmetries, on one summand each. -/
noncomputable def sumIsometry {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] {τ τ' : ℂ →+* ℂ} [RingHomInvPair τ τ']
    [RingHomInvPair τ' τ] (f : V ≃ₛₗᵢ[τ] V) (g : W ≃ₛₗᵢ[τ] W) :
    WithLp 2 (V × W) ≃ₛₗᵢ[τ] WithLp 2 (V × W) where
  toFun v := WithLp.toLp 2 (f v.fst, g v.snd)
  invFun v := WithLp.toLp 2 (f.symm v.fst, g.symm v.snd)
  map_add' v w := WithLp.ofLp_injective 2 (Prod.ext (map_add f _ _) (map_add g _ _))
  map_smul' c v := WithLp.ofLp_injective 2 (Prod.ext (map_smulₛₗ f _ _) (map_smulₛₗ g _ _))
  left_inv v := WithLp.ofLp_injective 2 (Prod.ext (f.symm_apply_apply _) (g.symm_apply_apply _))
  right_inv v := WithLp.ofLp_injective 2 (Prod.ext (f.apply_symm_apply _) (g.apply_symm_apply _))
  norm_map' v := by simp [WithLp.prod_norm_eq_of_L2]

namespace ClassSpace

/-- The orthogonal sum of two systems. -/
noncomputable def sum (V W : ClassSpace L) : ClassSpace L where
  carrier := WithLp 2 (V.carrier × W.carrier)
  finiteDimensional := by
    have := V.finiteDimensional
    have := W.finiteDimensional
    infer_instance
  timeReversalOp ε h := sumIsometry (V.timeReversalOp ε h) (W.timeReversalOp ε h)
  particleHoleOp ε h := sumIsometry (V.particleHoleOp ε h) (W.particleHoleOp ε h)
  chiralOp h := sumIsometry (V.chiralOp h) (W.chiralOp h)
  timeReversalOp_sq ε h v := WithLp.ofLp_injective 2
    (Prod.ext (V.timeReversalOp_sq ε h v.fst) (W.timeReversalOp_sq ε h v.snd))
  particleHoleOp_sq ε h v := WithLp.ofLp_injective 2
    (Prod.ext (V.particleHoleOp_sq ε h v.fst) (W.particleHoleOp_sq ε h v.snd))
  commute_ops ε h η h' v := WithLp.ofLp_injective 2
    (Prod.ext (V.commute_ops ε h η h' v.fst) (W.commute_ops ε h η h' v.snd))
  chiralOp_sq h v := WithLp.ofLp_injective 2
    (Prod.ext (V.chiralOp_sq h v.fst) (W.chiralOp_sq h v.snd))

variable {V W : ClassSpace L}

/-- The first vector of a pair. -/
noncomputable def left : (V.sum W).carrier →L[ℂ] V.carrier :=
  (ContinuousLinearMap.fst ℂ V.carrier W.carrier).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ V.carrier W.carrier).toContinuousLinearMap

/-- The second vector of a pair. -/
noncomputable def right : (V.sum W).carrier →L[ℂ] W.carrier :=
  (ContinuousLinearMap.snd ℂ V.carrier W.carrier).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ V.carrier W.carrier).toContinuousLinearMap

/-- The first summand. -/
noncomputable def inLeft : V.carrier →L[ℂ] (V.sum W).carrier :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ V.carrier W.carrier).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ V.carrier W.carrier)

/-- The second summand. -/
noncomputable def inRight : W.carrier →L[ℂ] (V.sum W).carrier :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ V.carrier W.carrier).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ V.carrier W.carrier)

/-- Two operators, on one summand each. -/
noncomputable def diag (A : V.carrier →L[ℂ] V.carrier) (B : W.carrier →L[ℂ] W.carrier) :
    (V.sum W).carrier →L[ℂ] (V.sum W).carrier :=
  inLeft.comp (A.comp left) + inRight.comp (B.comp right)

/-- The quarter turn. -/
noncomputable def quarter : (V.sum V).carrier →L[ℂ] (V.sum V).carrier :=
  inRight.comp left - inLeft.comp right

lemma ext_sum {v w : (V.sum W).carrier} (h : left v = left w) (h' : right v = right w) : v = w :=
  WithLp.ofLp_injective 2 (Prod.ext h h')

@[simp] lemma left_inLeft (x : V.carrier) : left (inLeft x : (V.sum W).carrier) = x := rfl
@[simp] lemma left_inRight (x : W.carrier) : left (inRight x : (V.sum W).carrier) = 0 := rfl
@[simp] lemma right_inLeft (x : V.carrier) : right (inLeft x : (V.sum W).carrier) = 0 := rfl
@[simp] lemma right_inRight (x : W.carrier) : right (inRight x : (V.sum W).carrier) = x := rfl

section

variable (A : V.carrier →L[ℂ] V.carrier) (B : W.carrier →L[ℂ] W.carrier) (v : (V.sum W).carrier)

@[simp] lemma left_diag : left (diag A B v) = A (left v) := by simp [diag]

@[simp] lemma right_diag : right (diag A B v) = B (right v) := by simp [diag]

@[simp] lemma left_timeReversalOp (ε : ℤˣ) (h) :
    left ((V.sum W).timeReversalOp ε h v) = V.timeReversalOp ε h (left v) := rfl

@[simp] lemma right_timeReversalOp (ε : ℤˣ) (h) :
    right ((V.sum W).timeReversalOp ε h v) = W.timeReversalOp ε h (right v) := rfl

@[simp] lemma left_particleHoleOp (ε : ℤˣ) (h) :
    left ((V.sum W).particleHoleOp ε h v) = V.particleHoleOp ε h (left v) := rfl

@[simp] lemma right_particleHoleOp (ε : ℤˣ) (h) :
    right ((V.sum W).particleHoleOp ε h v) = W.particleHoleOp ε h (right v) := rfl

@[simp] lemma left_chiralOp (h) :
    left ((V.sum W).chiralOp h v) = V.chiralOp h (left v) := rfl

@[simp] lemma right_chiralOp (h) :
    right ((V.sum W).chiralOp h v) = W.chiralOp h (right v) := rfl

end

@[simp] lemma left_quarter (v : (V.sum V).carrier) : left (quarter v) = -right v := by
  simp [quarter]

@[simp] lemma right_quarter (v : (V.sum V).carrier) : right (quarter v) = left v := by
  simp [quarter]

lemma inner_sum (v w : (V.sum W).carrier) :
    inner ℂ v w = inner ℂ (left v) (left w) + inner ℂ (right v) (right w) :=
  WithLp.prod_inner_apply v w

lemma diag_mul (A A' : V.carrier →L[ℂ] V.carrier) (B B' : W.carrier →L[ℂ] W.carrier) :
    diag A B * diag A' B' = diag (A * A') (B * B') :=
  ContinuousLinearMap.ext fun v => ext_sum (by simp) (by simp)

lemma diag_one : diag (V := V) (W := W) 1 1 = 1 :=
  ContinuousLinearMap.ext fun v => ext_sum (by simp) (by simp)

lemma continuous_diag :
    Continuous fun x : (V.carrier →L[ℂ] V.carrier) × (W.carrier →L[ℂ] W.carrier) =>
      diag x.1 x.2 := by
  unfold diag
  fun_prop

lemma isUnit_diag {A : V.carrier →L[ℂ] V.carrier} {B : W.carrier →L[ℂ] W.carrier} (hA : IsUnit A)
    (hB : IsUnit B) : IsUnit (diag A B) := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  exact ⟨⟨diag a b, diag ↑a⁻¹ ↑b⁻¹, by rw [diag_mul, a.mul_inv, b.mul_inv, diag_one],
    by rw [diag_mul, a.inv_mul, b.inv_mul, diag_one]⟩, rfl⟩

lemma inverse_diag {A : V.carrier →L[ℂ] V.carrier} {B : W.carrier →L[ℂ] W.carrier} (hA : IsUnit A)
    (hB : IsUnit B) : Ring.inverse (diag A B) = diag (Ring.inverse A) (Ring.inverse B) := by
  refine ((isUnit_diag hA hB).mul_right_injective ?_).symm
  beta_reduce
  rw [Ring.mul_inverse_cancel _ (isUnit_diag hA hB), diag_mul, Ring.mul_inverse_cancel _ hA,
    Ring.mul_inverse_cancel _ hB, diag_one]

lemma tendsto_diag {Y : Type*} {l : Filter Y} {A A' : Y → V.carrier →L[ℂ] V.carrier}
    {B B' : Y → W.carrier →L[ℂ] W.carrier} (hA : ∀ y, IsUnit (A y)) (hB : ∀ y, IsUnit (B y))
    (h : Tendsto (fun y => Ring.inverse (A y) * A' y) l (𝓝 1))
    (h' : Tendsto (fun y => Ring.inverse (B y) * B' y) l (𝓝 1)) :
    Tendsto (fun y => Ring.inverse (diag (A y) (B y)) * diag (A' y) (B' y)) l (𝓝 1) := by
  have e := (continuous_diag.tendsto ((1 : V.carrier →L[ℂ] V.carrier),
    (1 : W.carrier →L[ℂ] W.carrier))).comp (h.prodMk_nhds h')
  rw [diag_one] at e
  refine e.congr fun y => ?_
  rw [inverse_diag (hA y) (hB y), diag_mul]
  rfl

/-- Two admissible families form one on the sum of the systems. -/
lemma isAdmissible_diag {K : Type} [Neg K] {H : K → V.carrier →L[ℂ] V.carrier}
    {H' : K → W.carrier →L[ℂ] W.carrier} (h : V.IsAdmissible H) (h' : W.IsAdmissible H') :
    (V.sum W).IsAdmissible fun k => diag (H k) (H' k) := by
  have := (V.sum W).finiteDimensional
  have := FiniteDimensional.complete ℂ (V.sum W).carrier
  refine ⟨fun k => ⟨fun x y => ?_,
    ContinuousLinearMap.isUnit_iff_bijective.1 (isUnit_diag (h.isUnit k) (h'.isUnit k))⟩,
    fun ε hε k v => ext_sum ?_ ?_, fun ε hε k v => ext_sum ?_ ?_, fun hε k v => ext_sum ?_ ?_⟩
  · show inner ℂ (diag (H k) (H' k) x) y = inner ℂ x (diag (H k) (H' k) y)
    rw [inner_sum, inner_sum, left_diag, right_diag, left_diag, right_diag]
    exact congrArg₂ (· + ·) ((h.1 k).1 _ _) ((h'.1 k).1 _ _)
  · simpa using h.2.1 ε hε k (left v)
  · simpa using h'.2.1 ε hε k (right v)
  · simpa using h.2.2.1 ε hε k (left v)
  · simpa using h'.2.2.1 ε hε k (right v)
  · simpa using h.2.2.2 hε k (left v)
  · simpa using h'.2.2.2 hε k (right v)

lemma quarter_mul_quarter : quarter (V := V) * quarter = -1 :=
  ContinuousLinearMap.ext fun v => ext_sum (by simp) (by simp)

lemma quarter_mul_diag (A B : V.carrier →L[ℂ] V.carrier) :
    quarter * diag A B = diag B A * quarter :=
  ContinuousLinearMap.ext fun v => ext_sum (by simp) (by simp)

lemma inner_quarter (v w : (V.sum V).carrier) : inner ℂ (quarter v) w = -inner ℂ v (quarter w) := by
  rw [inner_sum, inner_sum]
  simp [add_comm]

end ClassSpace

end AltlandZirnbauer
