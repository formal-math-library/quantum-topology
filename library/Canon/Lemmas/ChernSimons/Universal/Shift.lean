/-
Coordinate shifts of the sequence space and turns between them.
-/
import Canon.Lemmas.ChernSimons.Universal.Truncation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Shifts of `ℓ²`

An injection of the coordinates is an isometry of `ℓ²`.  Two of them that agree below `k` and
have disjoint images above are joined by a turn: fixed on the first `k` coordinates and
`cos θ S + sin θ T` on the others.  The turn consists of isometries `A` with `A^* A' = 0`, so it
adds no component in time to the connection form, and it moves only the tail.

## Main definitions and results

* `coordShift σ`: the isometry, `adjoint_coordShift_comp_self`.
* `headProj k`, `tailProj k`: the projections, `tendsto_tailProj`.
* `shiftTurn k σ τ`: the turn, `adjoint_shiftTurn_comp_self`, `adjoint_shiftTurn_comp_deriv`.
* `evenShift k`, `oddShift k k'`: the shifts joining `evenShift k` to `evenShift k'`.
-/

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace ContDiff

noncomputable section

namespace ChernSimons.Universal

/-- The `i`th basis vector of `ℓ²`. -/
abbrev coordVec (i : ℕ) : EllTwo :=
  lp.single 2 i 1

/-- The inner products of the basis vectors. -/
theorem inner_coordVec (i j : ℕ) : ⟪coordVec i, coordVec j⟫_ℂ = if i = j then 1 else 0 := by
  rw [lp.inner_single_left]
  simp [lp.single_apply, Pi.single_apply]

/-- A map out of `ℓ²` is determined by the images of the basis vectors. -/
theorem ext_coordVec {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {A B : EllTwo →L[ℂ] W} (h : ∀ i, A (coordVec i) = B (coordVec i)) : A = B := by
  ext x
  refine ((lp.hasSum_single ENNReal.ofNat_ne_top x).mapL A).unique ?_
  convert (lp.hasSum_single ENNReal.ofNat_ne_top x).mapL B using 1
  funext i
  have hi : lp.single 2 i (x i) = x i • coordVec i := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [hi, map_smul, map_smul, h]

/-- The isometry of `ℓ²` moving the coordinate `i` to the coordinate `σ i`. -/
def coordShift (σ : ℕ ↪ ℕ) : EllTwo →L[ℂ] EllTwo :=
  (Orthonormal.orthogonalFamily (𝕜 := ℂ) (v := fun i => coordVec (σ i))
    (orthonormal_iff_ite.2 fun i j => by
      simp [inner_coordVec])).linearIsometry.toContinuousLinearMap

/-- The shift on a basis vector. -/
theorem coordShift_coordVec (σ : ℕ ↪ ℕ) (i : ℕ) : coordShift σ (coordVec i) = coordVec (σ i) := by
  rw [coordShift, LinearIsometry.coe_toContinuousLinearMap,
    OrthogonalFamily.linearIsometry_apply_single]
  simp

/-- The adjoint of a shift is left inverse to it. -/
theorem adjoint_coordShift_comp_self (σ : ℕ ↪ ℕ) :
    adjoint (coordShift σ) ∘L coordShift σ = 1 :=
  (norm_map_iff_adjoint_comp_self _).1 fun x => LinearIsometry.norm_map _ x

/-- Shifts with disjoint images have orthogonal images. -/
theorem adjoint_coordShift_comp_eq_zero {σ τ : ℕ ↪ ℕ} (h : ∀ i j, σ i ≠ τ j) :
    adjoint (coordShift σ) ∘L coordShift τ = 0 := by
  refine ext_coordVec fun j => ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.comp_apply, coordShift_coordVec, adjoint_inner_right, zero_apply,
    inner_zero_right]
  have h0 : innerSL ℂ (coordVec (τ j)) ∘L coordShift σ = 0 := ext_coordVec fun i => by
    simp [coordShift_coordVec, innerSL_apply_apply, inner_coordVec, Ne.symm (h i j)]
  rw [← inner_conj_symm, show ⟪coordVec (τ j), coordShift σ y⟫_ℂ = 0 from DFunLike.congr_fun h0 y,
    map_zero]

/-- The projection to the first `k` coordinates. -/
def headProj (k : ℕ) : EllTwo →L[ℂ] EllTwo :=
  coordIncl k ∘L adjoint (coordIncl k)

/-- The projection to the coordinates from `k` on. -/
def tailProj (k : ℕ) : EllTwo →L[ℂ] EllTwo :=
  1 - headProj k

/-- The head projection as a sum. -/
theorem headProj_apply (k : ℕ) (x : EllTwo) :
    headProj k x = ∑ i ∈ Finset.range k, lp.single 2 i (x i) := by
  rw [headProj, ContinuousLinearMap.comp_apply, coordIncl_apply, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adjoint_coordIncl_apply, ← lp.single_smul, smul_eq_mul, mul_one]

/-- The head projection on a basis vector. -/
theorem headProj_coordVec (k i : ℕ) :
    headProj k (coordVec i) = if i < k then coordVec i else 0 := by
  rw [headProj_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 h) fun j _ hj => by
      simp [lp.single_apply, hj]]
    simp [lp.single_apply]
  · exact Finset.sum_eq_zero fun j hj => by
      have hj' : j ≠ i := fun e => h (e ▸ Finset.mem_range.1 hj)
      simp [lp.single_apply, hj']

/-- The tail projection on a basis vector. -/
theorem tailProj_coordVec (k i : ℕ) :
    tailProj k (coordVec i) = if i < k then 0 else coordVec i := by
  rw [tailProj, sub_apply, one_apply_eq_self, headProj_coordVec]
  split_ifs <;> simp

/-- The tails of a vector tend to zero. -/
theorem tendsto_tailProj (x : EllTwo) : Tendsto (fun k => tailProj k x) atTop (𝓝 0) := by
  have h := ((lp.hasSum_single ENNReal.ofNat_ne_top x).tendsto_sum_nat).const_sub x
  rw [sub_self] at h
  exact h.congr fun k => by rw [tailProj, sub_apply, one_apply_eq_self, headProj_apply]

/-- The head projection is self-adjoint. -/
theorem adjoint_headProj (k : ℕ) : adjoint (headProj k) = headProj k := by
  rw [headProj, adjoint_comp, adjoint_adjoint]

/-- The tail projection is self-adjoint. -/
theorem adjoint_tailProj (k : ℕ) : adjoint (tailProj k) = tailProj k := by
  rw [tailProj, map_sub, adjoint_headProj, one_def, adjoint_id]

/-- The head projection is idempotent. -/
theorem headProj_comp_self (k : ℕ) : headProj k ∘L headProj k = headProj k :=
  ext_coordVec fun i => by
    rw [ContinuousLinearMap.comp_apply, headProj_coordVec]
    split_ifs with h <;> simp [headProj_coordVec, h]

/-- The tail projection is idempotent. -/
theorem tailProj_comp_self (k : ℕ) : tailProj k ∘L tailProj k = tailProj k :=
  ext_coordVec fun i => by
    rw [ContinuousLinearMap.comp_apply, tailProj_coordVec]
    split_ifs with h <;> simp [tailProj_coordVec, h]

/-- The two projections are orthogonal. -/
theorem headProj_comp_tailProj (k : ℕ) : headProj k ∘L tailProj k = 0 :=
  ext_coordVec fun i => by
    rw [ContinuousLinearMap.comp_apply, tailProj_coordVec]
    split_ifs with h <;> simp [headProj_coordVec, h]

/-- The tail projections are contractions. -/
theorem norm_tailProj_le (k : ℕ) : ‖tailProj k‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have h0 : ⟪headProj k x, tailProj k x⟫_ℂ = 0 := by
    rw [← adjoint_inner_right, adjoint_headProj, ← ContinuousLinearMap.comp_apply,
      headProj_comp_tailProj, zero_apply, inner_zero_right]
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [show headProj k x + tailProj k x = x by simp [tailProj]] at h1
  nlinarith [norm_nonneg (headProj k x), norm_nonneg (tailProj k x), norm_nonneg x]

variable (k : ℕ) (σ τ : ℕ ↪ ℕ)

/-- The turn from `σ` to `τ`, fixed below `k`. -/
def shiftTurn (θ : ℝ) : EllTwo →L[ℂ] EllTwo :=
  coordShift σ ∘L headProj k + Real.cos θ • (coordShift σ ∘L tailProj k) +
    Real.sin θ • (coordShift τ ∘L tailProj k)

/-- The velocity of the turn. -/
def shiftTurnDeriv (θ : ℝ) : EllTwo →L[ℂ] EllTwo :=
  (-Real.sin θ) • (coordShift σ ∘L tailProj k) + Real.cos θ • (coordShift τ ∘L tailProj k)

/-- The turn is smooth. -/
theorem contDiff_shiftTurn : ContDiff ℝ ∞ (shiftTurn k σ τ) :=
  (contDiff_const.add (Real.contDiff_cos.smul contDiff_const)).add
    (Real.contDiff_sin.smul contDiff_const)

/-- The derivative of the turn. -/
theorem hasDerivAt_shiftTurn (θ : ℝ) :
    HasDerivAt (shiftTurn k σ τ) (shiftTurnDeriv k σ τ θ) θ := by
  have h1 := (Real.hasDerivAt_cos θ).smul_const (coordShift σ ∘L tailProj k)
  have h2 := (Real.hasDerivAt_sin θ).smul_const (coordShift τ ∘L tailProj k)
  exact (h1.const_add _).add h2

/-- The turn starts at the first shift. -/
theorem shiftTurn_zero : shiftTurn k σ τ 0 = coordShift σ := by
  rw [shiftTurn, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, ← comp_add,
    tailProj, add_sub_cancel, one_def, comp_id]

variable {k σ τ}

/-- Shifts that agree below `k` agree on the head. -/
theorem coordShift_comp_headProj (hlo : ∀ i < k, τ i = σ i) :
    coordShift τ ∘L headProj k = coordShift σ ∘L headProj k :=
  ext_coordVec fun i => by
    simp only [ContinuousLinearMap.comp_apply, headProj_coordVec]
    split_ifs with h
    · rw [coordShift_coordVec, coordShift_coordVec, hlo i h]
    · simp

/-- The turn ends at the second shift. -/
theorem shiftTurn_pi_div_two (hlo : ∀ i < k, τ i = σ i) :
    shiftTurn k σ τ (Real.pi / 2) = coordShift τ := by
  rw [shiftTurn, Real.cos_pi_div_two, Real.sin_pi_div_two, one_smul, zero_smul, add_zero,
    ← coordShift_comp_headProj hlo, ← comp_add, tailProj, add_sub_cancel, one_def, comp_id]

/-- A combination of two tail shifts. -/
theorem shiftTurn_sub (θ a b : ℝ) :
    shiftTurn k σ τ θ - (coordShift σ ∘L headProj k + a • (coordShift σ ∘L tailProj k) +
        b • (coordShift τ ∘L tailProj k)) =
      ((Real.cos θ - a) • coordShift σ + (Real.sin θ - b) • coordShift τ) ∘L tailProj k := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [shiftTurn, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_smul]
  abel

variable (hdis : ∀ i j, k ≤ j → σ i ≠ τ j)

include hdis in
/-- The first shift is orthogonal to the tail of the second. -/
theorem adjoint_coordShift_comp_tail :
    adjoint (coordShift σ) ∘L (coordShift τ ∘L tailProj k) = 0 := by
  refine ext_coordVec fun j => ?_
  simp only [ContinuousLinearMap.comp_apply, tailProj_coordVec]
  split_ifs with h
  · simp
  · refine ext_inner_left ℂ fun y => ?_
    rw [coordShift_coordVec, adjoint_inner_right, zero_apply, inner_zero_right]
    have h0 : innerSL ℂ (coordVec (τ j)) ∘L coordShift σ = 0 := ext_coordVec fun i => by
      simp [coordShift_coordVec, innerSL_apply_apply, inner_coordVec,
        Ne.symm (hdis i j (not_lt.1 h))]
    rw [← inner_conj_symm,
      show ⟪coordVec (τ j), coordShift σ y⟫_ℂ = 0 from DFunLike.congr_fun h0 y, map_zero]

include hdis in
/-- The products of the three parts of the turn. -/
theorem adjoint_turnParts :
    (adjoint (coordShift σ ∘L headProj k) ∘L (coordShift σ ∘L headProj k) = headProj k ∧
      adjoint (coordShift σ ∘L headProj k) ∘L (coordShift σ ∘L tailProj k) = 0 ∧
      adjoint (coordShift σ ∘L headProj k) ∘L (coordShift τ ∘L tailProj k) = 0) ∧
    (adjoint (coordShift σ ∘L tailProj k) ∘L (coordShift σ ∘L headProj k) = 0 ∧
      adjoint (coordShift σ ∘L tailProj k) ∘L (coordShift σ ∘L tailProj k) = tailProj k ∧
      adjoint (coordShift σ ∘L tailProj k) ∘L (coordShift τ ∘L tailProj k) = 0) ∧
    (adjoint (coordShift τ ∘L tailProj k) ∘L (coordShift σ ∘L headProj k) = 0 ∧
      adjoint (coordShift τ ∘L tailProj k) ∘L (coordShift σ ∘L tailProj k) = 0 ∧
      adjoint (coordShift τ ∘L tailProj k) ∘L (coordShift τ ∘L tailProj k) = tailProj k) := by
  have e : ∀ (ρ : ℕ ↪ ℕ) (A B : EllTwo →L[ℂ] EllTwo),
      adjoint (coordShift ρ ∘L A) ∘L (coordShift ρ ∘L B) = adjoint A ∘L B := fun ρ A B => by
    rw [adjoint_comp, comp_assoc, ← comp_assoc (adjoint (coordShift ρ)),
      adjoint_coordShift_comp_self, one_def, id_comp]
  have hz : ∀ A : EllTwo →L[ℂ] EllTwo,
      adjoint (coordShift σ ∘L A) ∘L (coordShift τ ∘L tailProj k) = 0 := fun A => by
    rw [adjoint_comp, comp_assoc, adjoint_coordShift_comp_tail hdis, comp_zero]
  have hz' : ∀ A : EllTwo →L[ℂ] EllTwo,
      adjoint (coordShift τ ∘L tailProj k) ∘L (coordShift σ ∘L A) = 0 := fun A => by
    have h := congrArg adjoint (hz A)
    rwa [adjoint_comp, adjoint_adjoint, map_zero] at h
  have hQP : tailProj k ∘L headProj k = 0 := by
    have h := congrArg adjoint (headProj_comp_tailProj k)
    rwa [adjoint_comp, adjoint_headProj, adjoint_tailProj, map_zero] at h
  refine ⟨⟨?_, ?_, hz _⟩, ⟨?_, ?_, hz _⟩, hz' _, hz' _, ?_⟩ <;> rw [e]
  · rw [adjoint_headProj, headProj_comp_self]
  · rw [adjoint_headProj, headProj_comp_tailProj]
  · rw [adjoint_tailProj, hQP]
  · rw [adjoint_tailProj, tailProj_comp_self]
  · rw [adjoint_tailProj, tailProj_comp_self]

/-- The adjoint commutes with real scalars. -/
theorem adjoint_real_smul (r : ℝ) (A : EllTwo →L[ℂ] EllTwo) :
    adjoint (r • A) = r • adjoint A :=
  ((adjoint (𝕜 := ℂ) (E := EllTwo) (F := EllTwo)).map_smulₛₗ (r : ℂ) A).trans
    (congrArg (· • adjoint A) (Complex.conj_ofReal r))

include hdis in
/-- The turn consists of isometries. -/
theorem adjoint_shiftTurn_comp_self (θ : ℝ) :
    adjoint (shiftTurn k σ τ θ) ∘L shiftTurn k σ τ θ = 1 := by
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8, h9⟩ := adjoint_turnParts hdis
  have hsum : headProj k + tailProj k = 1 := by rw [tailProj, add_sub_cancel]
  simp only [shiftTurn, map_add, adjoint_real_smul, add_comp, comp_add, smul_comp, comp_smul, h1,
    h2, h3, h4, h5, h6, h7, h8, h9, smul_zero, add_zero, zero_add, smul_smul, ← pow_two]
  rw [add_assoc, ← add_smul, Real.cos_sq_add_sin_sq, one_smul, hsum]

include hdis in
/-- The velocity of the turn is orthogonal to it. -/
theorem adjoint_shiftTurn_comp_deriv (θ : ℝ) :
    adjoint (shiftTurn k σ τ θ) ∘L shiftTurnDeriv k σ τ θ = 0 := by
  obtain ⟨⟨-, h2, h3⟩, ⟨-, h5, h6⟩, -, h8, h9⟩ := adjoint_turnParts hdis
  simp only [shiftTurn, shiftTurnDeriv, map_add, adjoint_real_smul, add_comp, comp_add,
    smul_comp, comp_smul, h2, h3, h5, h6, h8, h9, smul_zero, add_zero, zero_add, smul_smul,
    ← add_smul]
  rw [show -Real.sin θ * Real.cos θ + Real.cos θ * Real.sin θ = 0 by ring, zero_smul]

/-- The shift fixing the coordinates below `k` and doubling the others. -/
def evenShift (k : ℕ) : ℕ ↪ ℕ :=
  ⟨fun i => if i < k then i else 2 * i, fun i j => by dsimp only; split_ifs <;> omega⟩

/-- The shift fixing the coordinates below `k` and moving the others to odd ones above `2 k'`. -/
def oddShift (k k' : ℕ) : ℕ ↪ ℕ :=
  ⟨fun i => if i < k then i else 2 * (max k k' + i) + 1,
    fun i j => by dsimp only; split_ifs <;> omega⟩

/-- The value of the doubling shift. -/
theorem evenShift_apply (k i : ℕ) : evenShift k i = if i < k then i else 2 * i :=
  rfl

/-- The value of the odd shift. -/
theorem oddShift_apply (k k' i : ℕ) :
    oddShift k k' i = if i < k then i else 2 * (max k k' + i) + 1 :=
  rfl

/-- For `k ≤ j` the shifts `evenShift j` and `oddShift k k'` can be turned into one another. -/
theorem oddShift_turnable {k k' j : ℕ} (hk : k ≤ j) (hj : j ≤ max k k') :
    (∀ i < k, oddShift k k' i = evenShift j i) ∧
      ∀ i l, k ≤ l → evenShift j i ≠ oddShift k k' l := by
  refine ⟨fun i hi => ?_, fun i l hl => ?_⟩
  · rw [oddShift_apply, evenShift_apply, if_pos hi, if_pos (hi.trans_le hk)]
  · rw [oddShift_apply, evenShift_apply, if_neg (not_lt.2 hl)]
    split_ifs <;> omega

/-- The doubling shift fixes the head. -/
theorem coordShift_evenShift_comp_headProj (k : ℕ) :
    coordShift (evenShift k) ∘L headProj k = headProj k :=
  ext_coordVec fun i => by
    simp only [ContinuousLinearMap.comp_apply, headProj_coordVec]
    split_ifs with h
    · rw [coordShift_coordVec, evenShift_apply, if_pos h]
    · simp

/-- The doubling shift differs from the identity only on the tail. -/
theorem coordShift_evenShift_sub_one (k : ℕ) :
    coordShift (evenShift k) - 1 = (coordShift (evenShift k) - 1) ∘L tailProj k := by
  rw [tailProj, comp_sub, one_def, comp_id, sub_comp, id_comp,
    coordShift_evenShift_comp_headProj, sub_self, sub_zero]

/-- The images of the doubling and of the odd shift of all coordinates are orthogonal. -/
theorem adjoint_evenShift_zero_comp_oddShift :
    adjoint (coordShift (evenShift 0)) ∘L coordShift (oddShift 0 0) = 0 :=
  adjoint_coordShift_comp_eq_zero fun i j => by
    rw [evenShift_apply, oddShift_apply]
    simp only [Nat.not_lt_zero, if_false]
    omega

/-- A shift of the tail is a contraction. -/
theorem norm_coordShift_comp_tailProj_le (σ : ℕ ↪ ℕ) (k : ℕ) :
    ‖coordShift σ ∘L tailProj k‖ ≤ 1 := by
  refine (opNorm_comp_le _ _).trans (mul_le_one₀ ?_ (norm_nonneg _) (norm_tailProj_le k))
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact ((norm_map_iff_adjoint_comp_self _).2 (adjoint_coordShift_comp_self σ) x).le

/-- The doubling shifts tend to the identity pointwise. -/
theorem tendsto_coordShift_evenShift (x : EllTwo) :
    Tendsto (fun k => coordShift (evenShift k) x) atTop (𝓝 x) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
    (by simpa using (tendsto_tailProj x).norm.const_mul 2))
  have h : coordShift (evenShift k) x - x =
      coordShift (evenShift k) (tailProj k x) - tailProj k x := by
    simpa using DFunLike.congr_fun (coordShift_evenShift_sub_one k) x
  rw [h]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [(norm_map_iff_adjoint_comp_self _).2 (adjoint_coordShift_comp_self _), two_mul]

/-- The derivatives of a combination of two tail shifts are bounded by those of the
coefficients, whatever the shifts. -/
theorem norm_iteratedFDeriv_tailShifts_le (σ τ : ℕ ↪ ℕ) (k : ℕ) {a b : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (i : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ i
        (fun s => a s • (coordShift σ ∘L tailProj k) + b s • (coordShift τ ∘L tailProj k)) t‖ ≤
      ‖iteratedFDeriv ℝ i a t‖ + ‖iteratedFDeriv ℝ i b t‖ := by
  have hc : ∀ {c : ℝ → ℝ}, ContDiff ℝ ∞ c → ∀ ρ : ℕ ↪ ℕ,
      ContDiffAt ℝ i (fun s => c s • (coordShift ρ ∘L tailProj k)) t := fun hc ρ =>
    ((hc.smul contDiff_const).of_le (by exact_mod_cast le_top)).contDiffAt
  have hb' : ∀ {c : ℝ → ℝ}, ContDiff ℝ ∞ c → ∀ ρ : ℕ ↪ ℕ,
      ‖iteratedFDeriv ℝ i (fun s => c s • (coordShift ρ ∘L tailProj k)) t‖ ≤
        ‖iteratedFDeriv ℝ i c t‖ := fun {c} hc ρ => by
    have hi : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    rw [show (fun s => c s • (coordShift ρ ∘L tailProj k)) =
      ⇑((1 : ℝ →L[ℝ] ℝ).smulRight (coordShift ρ ∘L tailProj k)) ∘ c from rfl,
      ContinuousLinearMap.iteratedFDeriv_comp_left _ (hc.contDiffAt (n := ∞)) hi]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [norm_smulRight_apply]
    exact mul_le_one₀ norm_id_le (norm_nonneg _) (norm_coordShift_comp_tailProj_le ρ k)
  rw [fun_iteratedFDeriv_add_apply (hc ha σ) (hc hb τ)]
  exact (norm_add_le _ _).trans (add_le_add (hb' ha σ) (hb' hb τ))

end ChernSimons.Universal
