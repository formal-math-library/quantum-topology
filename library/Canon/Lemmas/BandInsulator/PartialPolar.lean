import Canon.Lemmas.FreeFermion.FlatContinuous

/-!
# The polar part of a map between ranges of projections

A matrix `R` from the range of a projection `P` onto that of a projection `Q` which is invertible
between the ranges has a partial isometry as polar part. It is read off from the sign of the
Hermitian matrix with blocks `1 - Q`, `R`, `Rᴴ`, `1 - P`, hence is natural for intertwiners and
continuous in the data.

## Main definitions

* `FreeFermion.polar`: the polar part.
* `FreeFermion.RangeInverse`: the hypothesis of invertibility between the ranges.
-/

noncomputable section

namespace FreeFermion

open Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The Hermitian matrix whose sign gives the polar part. -/
def polarBlock (P : Matrix n n ℂ) (Q : Matrix m m ℂ) (R : Matrix m n ℂ) :
    Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  fromBlocks (1 - Q) R Rᴴ (1 - P)

/-- The polar part of a map from the range of `P` onto that of `Q`. -/
def polar (P : Matrix n n ℂ) (Q : Matrix m m ℂ) (R : Matrix m n ℂ) : Matrix m n ℂ :=
  (flat (polarBlock P Q R)).toBlocks₁₂

/-- `R'` inverts `R` between the ranges of the projections `P` and `Q`. -/
structure RangeInverse (P : Matrix n n ℂ) (Q : Matrix m m ℂ) (R : Matrix m n ℂ)
    (R' : Matrix n m ℂ) : Prop where
  /-- `P` is Hermitian. -/
  hermP : P.IsHermitian
  /-- `Q` is Hermitian. -/
  hermQ : Q.IsHermitian
  /-- `P` is idempotent. -/
  idemP : P * P = P
  /-- `Q` is idempotent. -/
  idemQ : Q * Q = Q
  /-- The values of `R` lie in the range of `Q`. -/
  left : Q * R = R
  /-- `R` vanishes on the complement of `P`. -/
  right : R * P = R
  /-- The values of `R'` lie in the range of `P`. -/
  left' : P * R' = R'
  /-- `R'` vanishes on the complement of `Q`. -/
  right' : R' * Q = R'
  /-- `R'` is a left inverse. -/
  inv_mul : R' * R = P
  /-- `R'` is a right inverse. -/
  mul_inv : R * R' = Q

/-- The sign of the identity is the identity. -/
lemma flat_one : flat (1 : Matrix n n ℂ) = 1 :=
  (eq_flat_of_commute isHermitian_one isUnit_one (Matrix.one_mul 1) rfl fun v => by
    rw [Matrix.one_mul, one_mulVec]
    open ComplexOrder in exact (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg v)).1).symm

/-- A Hermitian involution is its own sign. -/
lemma flat_of_involution {A : Matrix n n ℂ} (hA : A.IsHermitian) (h : A * A = 1) : flat A = A :=
  (eq_flat_of_commute hA (IsUnit.of_mul_eq_one _ h) h rfl fun v => by
    rw [h, one_mulVec]
    open ComplexOrder in exact (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg v)).1).symm

/-- The sign of the inverse is the sign. -/
lemma flat_of_mul_eq_one {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A * B = 1) : flat B = flat A := by
  have h' : B * A = 1 := mul_eq_one_comm.1 h
  have hu : IsUnit A := IsUnit.of_mul_eq_one _ h
  have hc : flat A * B = B * flat A :=
    calc flat A * B = B * (A * flat A) * B := by rw [← Matrix.mul_assoc, h', Matrix.one_mul]
      _ = B * (flat A * A) * B := by rw [(flat_commute A).eq]
      _ = B * flat A := by rw [Matrix.mul_assoc, Matrix.mul_assoc (flat A), h, Matrix.mul_one]
  refine (eq_flat_of_commute hB (IsUnit.of_mul_eq_one _ h') (flat_mul_flat hA hu) hc
    fun v => ?_).symm
  have e : B * flat A = Bᴴ * (A * flat A) * B := by
    rw [hB.eq, ← hc, (flat_commute A).symm.eq, Matrix.mul_assoc, Matrix.mul_assoc (flat A), h,
      Matrix.mul_one, hc]
  rw [e, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  rcases eq_or_ne (B *ᵥ v) 0 with h0 | h0
  · simp [h0]
  · exact (pos_mul_flat hA hu h0).le

namespace RangeInverse

variable {P : Matrix n n ℂ} {Q : Matrix m m ℂ} {R : Matrix m n ℂ} {R' : Matrix n m ℂ}

variable (h : RangeInverse P Q R R')

include h

/-- The block matrix is Hermitian. -/
lemma isHermitian_polarBlock : (polarBlock P Q R).IsHermitian :=
  (isHermitian_one.sub h.hermQ).fromBlocks rfl (isHermitian_one.sub h.hermP)

/-- The inverse of the block matrix. -/
lemma polarBlock_mul : polarBlock P Q R * fromBlocks (1 - Q) R'ᴴ R' (1 - P) = 1 := by
  rw [polarBlock, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h.idemQ, h.mul_inv]; simp
  · have e : (1 - Q) * R'ᴴ = (R' * (1 - Q))ᴴ := by
      rw [conjTranspose_mul, (isHermitian_one.sub h.hermQ).eq]
    rw [e, Matrix.mul_sub, Matrix.mul_sub, h.right', h.right]; simp
  · have e : Rᴴ * (1 - Q) = ((1 - Q) * R)ᴴ := by
      rw [conjTranspose_mul, (isHermitian_one.sub h.hermQ).eq]
    rw [e, Matrix.sub_mul, Matrix.sub_mul, h.left, h.left']; simp
  · rw [← conjTranspose_mul, h.inv_mul, h.hermP.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      h.idemP]; simp

/-- The block matrix is invertible. -/
lemma isUnit_polarBlock : IsUnit (polarBlock P Q R) := IsUnit.of_mul_eq_one _ h.polarBlock_mul

/-- The blocks of the sign. -/
lemma flat_polarBlock :
    flat (polarBlock P Q R) = fromBlocks (1 - Q) (polar P Q R) (polar P Q R)ᴴ (1 - P) := by
  set H := polarBlock P Q R
  set F := flat H with hF
  let C : Matrix (m ⊕ n) (m ⊕ n) ℂ := fromBlocks (1 - Q) 0 0 (1 - P)
  let J : Matrix (m ⊕ n) (m ⊕ n) ℂ := fromBlocks 1 0 0 (-1)
  have hH := h.isHermitian_polarBlock
  have hu := h.isUnit_polarBlock
  have hC : C.IsHermitian :=
    (isHermitian_one.sub h.hermQ).fromBlocks (by simp) (isHermitian_one.sub h.hermP)
  have hRQ : Rᴴ * Q = Rᴴ := by simpa [h.hermQ.eq] using congrArg conjTranspose h.left
  have hHC : H * C = C := by
    simp [H, C, polarBlock, fromBlocks_multiply, Matrix.mul_sub, Matrix.sub_mul, h.idemP, h.idemQ,
      h.right, hRQ]
  have hFC : F * C = C := by
    rw [← flat_intertwine hH isHermitian_one (by rw [Matrix.mul_one, hHC]), flat_one,
      Matrix.mul_one]
  have hCF : C * F = C := by
    have := congrArg conjTranspose hFC
    rwa [conjTranspose_mul, hC.eq, (isHermitian_flat hH).eq] at this
  have hCH : C * H = C := by
    have := congrArg conjTranspose hHC
    rwa [conjTranspose_mul, hC.eq, hH.eq] at this
  have hC2 : C * C = C := by
    simp [C, fromBlocks_multiply, Matrix.mul_sub, Matrix.sub_mul, h.idemP, h.idemQ]
  have hX : (H - (2 : ℂ) • C).IsHermitian := hH.sub (hC.smul (by simp [IsSelfAdjoint, star_ofNat]))
  have hY2 : (F - (2 : ℂ) • C) * (F - (2 : ℂ) • C) = 1 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, flat_mul_flat hH hu, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hFC, hCF, hC2]
    module
  have hXY : (H - (2 : ℂ) • C) * (F - (2 : ℂ) • C) = H * F := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, hHC, hCF, hC2]
    module
  have hYX : (F - (2 : ℂ) • C) * (H - (2 : ℂ) • C) = H * F := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, hFC, hCH, hC2, (flat_commute H).eq]
    module
  have hflat : F - (2 : ℂ) • C = flat (H - (2 : ℂ) • C) := by
    refine eq_flat_of_commute hX ?_ hY2 (hYX.trans hXY.symm) fun v => ?_
    · have hFH : IsUnit (H * F) := hu.mul (isUnit_flat hH hu)
      rw [← hXY] at hFH
      exact isUnit_of_mul_isUnit_left hFH
    · rw [hXY]
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact (pos_mul_flat hH hu hv).le
  have hJ : J * J = 1 := by simp [J, fromBlocks_multiply]
  have hJH : J * H = -(H - (2 : ℂ) • C) * J := by
    simp only [J, H, C, polarBlock, fromBlocks_smul, fromBlocks_neg, sub_eq_add_neg,
      fromBlocks_add, fromBlocks_multiply]
    simp only [smul_zero, neg_zero, add_zero, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, zero_add]
    congr 1 <;> module
  have key := flat_intertwine hX.neg hH hJH
  rw [flat_neg hX, ← hflat, ← hF] at key
  obtain ⟨a, b, c, d, hb⟩ : ∃ a b c d, F = fromBlocks a b c d :=
    ⟨_, _, _, _, (fromBlocks_toBlocks F).symm⟩
  have hherm : (fromBlocks a b c d).IsHermitian := hb ▸ isHermitian_flat hH
  obtain ⟨-, hbc, -, -⟩ := isHermitian_fromBlocks_iff.1 hherm
  have hpol : polar P Q R = b := by
    show F.toBlocks₁₂ = b
    rw [hb, toBlocks_fromBlocks₁₂]
  rw [hb] at key
  simp only [J, C, fromBlocks_smul, fromBlocks_neg, sub_eq_add_neg, fromBlocks_add,
    fromBlocks_multiply, smul_zero, neg_zero, add_zero, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, zero_add,
    fromBlocks_inj] at key
  obtain ⟨k1, -, -, k4⟩ := key
  have ha : a = 1 - Q := by
    refine smul_right_injective (Matrix m m ℂ) (two_ne_zero : (2 : ℂ) ≠ 0) ?_
    show (2 : ℂ) • a = (2 : ℂ) • (1 - Q)
    linear_combination (norm := module) k1
  have hd : d = 1 - P := by
    refine smul_right_injective (Matrix n n ℂ) (two_ne_zero : (2 : ℂ) ≠ 0) ?_
    show (2 : ℂ) • d = (2 : ℂ) • (1 - P)
    linear_combination (norm := module) (-1 : ℂ) • k4
  rw [hb, hpol, hbc, ha, hd]

/-- The equations between the blocks of the sign. -/
lemma flat_blocks_eq :
    polar P Q R * (polar P Q R)ᴴ = Q ∧ (polar P Q R)ᴴ * polar P Q R = P ∧
      Q * polar P Q R = polar P Q R ∧ polar P Q R * P = polar P Q R := by
  have h2 := flat_mul_flat h.isHermitian_polarBlock h.isUnit_polarBlock
  rw [h.flat_polarBlock, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h2
  obtain ⟨h11, -, -, h22⟩ := h2
  have hQ : (1 - Q) * (1 - Q) = 1 - Q := by
    simp [Matrix.mul_sub, Matrix.sub_mul, h.idemQ]
  have hP : (1 - P) * (1 - P) = 1 - P := by
    simp [Matrix.mul_sub, Matrix.sub_mul, h.idemP]
  rw [hQ] at h11
  rw [hP] at h22
  have e1 : polar P Q R * (polar P Q R)ᴴ = Q := by
    linear_combination (norm := module) h11
  have e2 : (polar P Q R)ᴴ * polar P Q R = P := by
    linear_combination (norm := module) h22
  refine ⟨e1, e2, ?_, ?_⟩
  · have e : ((1 - Q) * polar P Q R) * ((1 - Q) * polar P Q R)ᴴ = 0 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (polar P Q R), e1,
        (isHermitian_one.sub h.hermQ).eq, ← Matrix.mul_assoc, Matrix.sub_mul 1 Q, Matrix.one_mul,
        h.idemQ, sub_self, Matrix.zero_mul]
    open ComplexOrder in
    rw [self_mul_conjTranspose_eq_zero, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at e
    exact e.symm
  · have e : (polar P Q R * (1 - P))ᴴ * (polar P Q R * (1 - P)) = 0 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (polar P Q R), e2,
        Matrix.mul_sub P, Matrix.mul_one, h.idemP, sub_self, Matrix.mul_zero]
    open ComplexOrder in
    rw [conjTranspose_mul_self_eq_zero, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at e
    exact e.symm

/-- The polar part is coisometric onto the range of `Q`. -/
lemma polar_mul_conjTranspose : polar P Q R * (polar P Q R)ᴴ = Q := h.flat_blocks_eq.1

/-- The polar part is isometric on the range of `P`. -/
lemma conjTranspose_mul_polar : (polar P Q R)ᴴ * polar P Q R = P := h.flat_blocks_eq.2.1

/-- The values of the polar part lie in the range of `Q`. -/
lemma mul_polar : Q * polar P Q R = polar P Q R := h.flat_blocks_eq.2.2.1

/-- The polar part vanishes on the complement of `P`. -/
lemma polar_mul : polar P Q R * P = polar P Q R := h.flat_blocks_eq.2.2.2

/-- The product with the adjoint of the polar part is positive on the range of `Q`. -/
lemma pos_mul_polar {v : m → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ ((1 - Q + R * (polar P Q R)ᴴ) *ᵥ v)).re := by
  have hne : (Sum.elim v 0 : m ⊕ n → ℂ) ≠ 0 := fun h0 => hv (funext fun i =>
    congrFun h0 (Sum.inl i))
  have hpos := pos_mul_flat h.isHermitian_polarBlock h.isUnit_polarBlock hne
  have hQ : (1 - Q) * (1 - Q) = 1 - Q := by
    simp [Matrix.mul_sub, Matrix.sub_mul, h.idemQ]
  rw [h.flat_polarBlock, polarBlock, fromBlocks_multiply, fromBlocks_mulVec, hQ] at hpos
  simpa [dotProduct, Fintype.sum_sum_type, star_zero] using hpos

omit h in
/-- A partial isometry is its own polar part. -/
lemma polar_eq_self (h : RangeInverse P Q R Rᴴ) : polar P Q R = R := by
  have e : polarBlock P Q R * polarBlock P Q R = 1 := by
    have := h.polarBlock_mul
    rwa [conjTranspose_conjTranspose] at this
  rw [polar, flat_of_involution h.isHermitian_polarBlock e, polarBlock, toBlocks_fromBlocks₁₂]

omit h in
/-- The polar part of an involution of the range of a projection is Hermitian. -/
lemma isHermitian_polar {A : Matrix n n ℂ} (h : RangeInverse P P A A) :
    (polar P P A).IsHermitian := by
  set H := polarBlock P P A
  let S : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 0 1 1 0
  have hB : (fromBlocks (1 - P) Aᴴ A (1 - P)).IsHermitian :=
    (isHermitian_one.sub h.hermP).fromBlocks (conjTranspose_conjTranspose A)
      (isHermitian_one.sub h.hermP)
  have hS : S * H = fromBlocks (1 - P) Aᴴ A (1 - P) * S := by
    simp [S, H, polarBlock, fromBlocks_multiply]
  have e := flat_intertwine hB h.isHermitian_polarBlock hS
  rw [flat_of_mul_eq_one h.isHermitian_polarBlock hB h.polarBlock_mul, h.flat_polarBlock] at e
  simp only [S, fromBlocks_multiply, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_zero,
    Matrix.mul_one, zero_add, add_zero, fromBlocks_inj] at e
  exact e.1

end RangeInverse

/-- The polar part is natural for intertwiners, possibly antiunitary ones. -/
theorem polar_intertwine {n' m' : Type*} [Fintype n'] [DecidableEq n'] [Fintype m']
    [DecidableEq m'] {P : Matrix n n ℂ} {Q : Matrix m m ℂ} {R : Matrix m n ℂ}
    {P₂ : Matrix n' n' ℂ} {Q₂ : Matrix m' m' ℂ} {R₂ : Matrix m' n' ℂ} (hP : P.IsHermitian)
    (hQ : Q.IsHermitian) (hP₂ : P₂.IsHermitian) (hQ₂ : Q₂.IsHermitian) (b : Bool)
    {U : Matrix n' n ℂ} {V : Matrix m' m ℂ} (hU : U * cj b P = P₂ * U) (hV : V * cj b Q = Q₂ * V)
    (hR : V * cj b R = R₂ * U) (hR' : U * cj b Rᴴ = R₂ᴴ * V) :
    V * cj b (polar P Q R) = polar P₂ Q₂ R₂ * U := by
  have hH : (polarBlock P Q R).IsHermitian :=
    (isHermitian_one.sub hQ).fromBlocks rfl (isHermitian_one.sub hP)
  have hH₂ : (polarBlock P₂ Q₂ R₂).IsHermitian :=
    (isHermitian_one.sub hQ₂).fromBlocks rfl (isHermitian_one.sub hP₂)
  have e : fromBlocks V 0 0 U * cj b (polarBlock P Q R) =
      polarBlock P₂ Q₂ R₂ * fromBlocks V 0 0 U := by
    simp only [polarBlock, cj_fromBlocks, fromBlocks_multiply, cj_sub, cj_one, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, sub_zero, hU, hV, hR, hR']
  have key := flat_intertwine hH₂ (isHermitian_cj b hH) e
  rw [flat_cj b hH, ← fromBlocks_toBlocks (flat (polarBlock P Q R)),
    ← fromBlocks_toBlocks (flat (polarBlock P₂ Q₂ R₂)), cj_fromBlocks, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_inj] at key
  simpa [polar] using key.2.1

/-- The polar part is continuous in the data. -/
theorem continuous_polar {X : Type*} [TopologicalSpace X] {P : X → Matrix n n ℂ}
    {Q : X → Matrix m m ℂ} {R : X → Matrix m n ℂ} {R' : X → Matrix n m ℂ} (hP : Continuous P)
    (hQ : Continuous Q) (hR : Continuous R) (h : ∀ x, RangeInverse (P x) (Q x) (R x) (R' x)) :
    Continuous fun x => polar (P x) (Q x) (R x) := by
  have hc := continuous_flat_comp (H := fun x => polarBlock (P x) (Q x) (R x))
    ((continuous_const.sub hQ).matrix_fromBlocks hR hR.matrix_conjTranspose
      (continuous_const.sub hP))
    (fun x => (h x).isHermitian_polarBlock) fun x => (h x).isUnit_polarBlock
  exact continuous_matrix fun i j => hc.matrix_elem (Sum.inl i) (Sum.inr j)

end FreeFermion

end
