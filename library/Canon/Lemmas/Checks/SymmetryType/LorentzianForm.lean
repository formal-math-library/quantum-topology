/-
Lorentzian real forms of homomorphisms from compact groups with a reversal of time.
-/
import Canon.Lemmas.Checks.SymmetryType.BlockHull
import Canon.Lemmas.Checks.SymmetryType.LorentzComponent
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# A construction of Lorentzian real forms

Let `ρ : K → O(n)` be a continuous homomorphism from a compact group with a faithful orthogonal
representation `φ`.  The complex group of a Lorentzian real form of `ρ` is the algebraic hull of
`K` in the direct sum of `φ` and `ρ`, and `ρ(ℂ)` is the last block.

The Lorentz group depends on a reversal of time (`Checks.LorentzianForm.IsTimeReversal`): an
orthogonal matrix `P` such that conjugation by `P` and by the Lorentz form `η` is an involution of
`K`, trivial over the identity.  With complex conjugation it gives a complex conjugation of the
hull, and the Lorentz group consists of its real points over the orthochronous Lorentz matrices.

## Main definitions

* `Checks.LorentzianForm.IsTimeReversal φ ρ P`: the matrix `P` is a reversal of time.
* `Checks.LorentzianForm.IsTimeReversal.lorentzSubgroup`: the Lorentz group.
* `Checks.LorentzianForm.IsTimeReversal.lorentzianRealForm`: the Lorentzian real form.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Checks.LorentzianForm

open AlgebraicHull JonesRep SymmetryType

/-! ### Exponentials -/

section Exponential

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The complexification of a one-parameter group of real matrices. -/
theorem map_exp_smul (X : Matrix m m ℝ) (t : ℝ) :
    (NormedSpace.exp (t • X)).map (algebraMap ℝ ℂ) =
      NormedSpace.exp (t • X.map (algebraMap ℝ ℂ)) := by
  let +nondep : NormedAlgebra ℚ (Matrix m m ℝ) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix m m ℂ) := .restrictScalars ℚ ℝ _
  have h : (t • X).map (algebraMap ℝ ℂ) = t • X.map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  rw [← h]
  exact NormedSpace.map_exp (algebraMap ℝ ℂ).mapMatrix
    (continuous_id.matrix_map Complex.continuous_ofReal) (t • X)

/-- A Hermitian matrix whose exponential is the identity is zero. -/
theorem eq_zero_of_exp_eq_one {S : Matrix m m ℂ} (hS : S.IsHermitian)
    (h : NormedSpace.exp S = 1) : S = 0 := by
  have h1 := CFC.log_exp S hS
  rw [← h1, h, CFC.log_one]

open scoped MatrixOrder ComplexOrder in
/-- The matrix `gᴴ g`, for an invertible matrix `g`, is the exponential of a Hermitian matrix. -/
theorem exists_isHermitian_exp_eq {g : Matrix m m ℂ} (hg : IsUnit g) :
    ∃ S : Matrix m m ℂ, S.IsHermitian ∧ NormedSpace.exp S = gᴴ * g := by
  have hp : (gᴴ * g).PosDef := Matrix.PosDef.conjTranspose_mul_self g
    (Matrix.mulVec_injective_of_isUnit hg)
  refine ⟨CFC.log (gᴴ * g), IsSelfAdjoint.log, CFC.exp_log _ ?_⟩
  exact Matrix.isStrictlyPositive_iff_posDef.2 hp

end Exponential

/-! ### The Lie algebra of a hull -/

section LieAlgebra

variable {m : Type*} [Fintype m] [DecidableEq m] {K : Type*} [Group K]
  {σ : K →* orthogonalGroup m ℝ}

/-- The Lie algebra of a hull is stable under multiplication by complex numbers. -/
theorem smul_mem_lieSet (z : ℂ) {X : Matrix m m ℂ} (hX : X ∈ lieSet (hull σ)) :
    z • X ∈ lieSet (hull σ) := fun t => by
  have h := exp_smul_mem_of_forall_real hX (t * z)
  rwa [mul_smul, Complex.coe_smul] at h

/-- The Lie algebra of a hull is stable under addition. -/
theorem add_mem_lieSet {X Y : Matrix m m ℂ} (hX : X ∈ lieSet (hull σ))
    (hY : Y ∈ lieSet (hull σ)) : X + Y ∈ lieSet (hull σ) :=
  lieSet_add_mem (isClosed_hull σ) (fun _ ha _ hb => mul_mem' ha hb) hX hY

/-- The Lie algebra of a hull is stable under complex conjugation. -/
theorem map_conj_mem_lieSet {X : Matrix m m ℂ} (hX : X ∈ lieSet (hull σ)) :
    X.map (starRingEnd ℂ) ∈ lieSet (hull σ) := fun t => by
  have h := map_conj_mem (hX t)
  have e : (t • X).map (starRingEnd ℂ) = t • X.map (starRingEnd ℂ) := by
    ext i j
    simp
  rwa [LorentzMatrix.exp_map_conj, e] at h

/-- The conjugate transpose of a matrix of a hull is in the hull. -/
theorem conjTranspose_mem {x : Matrix m m ℂ} (hx : x ∈ hull σ) : xᴴ ∈ hull σ :=
  transpose_mem (map_conj_mem hx)

end LieAlgebra

/-! ### The complex group -/

section Group

variable {K : Type*} [Group K] {N : ℕ} {σ : K →* orthogonalGroup (Fin N) ℝ}

variable (σ) in
/-- The hull as a group of invertible complex matrices. -/
def hullGroup : Subgroup (GL (Fin N) ℂ) where
  carrier := {g | (g : Matrix (Fin N) (Fin N) ℂ) ∈ hull σ}
  mul_mem' := mul_mem'
  one_mem' := one_mem
  inv_mem' {g} hg := by
    have h : ((g⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
        (g : Matrix (Fin N) (Fin N) ℂ)ᵀ :=
      coe_inv_of_mem_complexOrthogonalGroup (mul_transpose hg)
    show ((g⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) ∈ hull σ
    rw [h]
    exact transpose_mem hg

/-- Every matrix of the hull is an element of its group. -/
theorem exists_coe_eq {x : Matrix (Fin N) (Fin N) ℂ} (hx : x ∈ hull σ) :
    ∃ g : hullGroup σ, ((g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = x :=
  ⟨⟨⟨x, xᵀ, mul_transpose hx, transpose_mul hx⟩, hx⟩, rfl⟩

variable (σ) in
/-- The group of the hull is closed. -/
theorem isClosed_hullGroup : IsClosed (hullGroup σ : Set (GL (Fin N) ℂ)) :=
  (isClosed_hull σ).preimage Units.continuous_val

/-- The Lie algebra of the group of the hull. -/
theorem mem_matrixLieAlgebra_hullGroup_iff (X : Matrix (Fin N) (Fin N) ℂ) :
    X ∈ matrixLieAlgebra (hullGroup σ) ↔ X ∈ lieSet (hull σ) := by
  rw [mem_matrixLieAlgebra_iff]
  refine forall_congr' fun t => ⟨?_, fun h => ?_⟩
  · rintro ⟨g, hg, h⟩
    exact h ▸ hg
  · obtain ⟨g, hg⟩ := exists_coe_eq h
    exact ⟨g, g.2, hg⟩

/-- The Lie algebra of a subgroup of the group of the hull. -/
theorem mem_matrixLieAlgebra_map_iff {S : Subgroup (hullGroup σ)}
    {L : Set (Matrix (Fin N) (Fin N) ℂ)}
    (hL : ∀ x, x ∈ L ↔ ∃ g ∈ S, ((g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = x)
    (X : Matrix (Fin N) (Fin N) ℂ) :
    X ∈ matrixLieAlgebra (S.map (hullGroup σ).subtype) ↔ X ∈ lieSet L := by
  rw [mem_matrixLieAlgebra_map_subtype_iff]
  exact forall_congr' fun t => (hL _).symm

variable (σ) in
/-- The homomorphism from the group to the group of its hull. -/
def toHull : K →* hullGroup σ where
  toFun k := ⟨⟨point σ k, (point σ k)ᵀ, mul_transpose (point_mem σ k),
    transpose_mul (point_mem σ k)⟩, point_mem σ k⟩
  map_one' := Subtype.ext (Units.ext (point_one σ))
  map_mul' k k' := Subtype.ext (Units.ext (point_mul σ k k'))

/-- The homomorphism to the group of the hull of a faithful representation is injective. -/
theorem toHull_injective (hσ : Function.Injective σ) : Function.Injective (toHull σ) :=
  fun _ _ h => hσ (Subtype.ext (Matrix.map_injective (algebraMap ℝ ℂ).injective
    (congrArg (fun g : hullGroup σ => ((g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) h)))

variable [TopologicalSpace K]

/-- The homomorphism to the group of the hull is continuous. -/
theorem continuous_toHull (hσ : Continuous σ) : Continuous (toHull σ) := by
  have h1 : Continuous (point σ) :=
    (continuous_subtype_val.comp hσ).matrix_map Complex.continuous_ofReal
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
  exacts [h1, h1.matrix_transpose]

variable [IsTopologicalGroup K] [CompactSpace K]

/-- The Lie algebra of a compact group consists of the real matrices of the Lie algebra of its
hull. -/
theorem mem_lieSet_range_iff (hσ : Continuous σ) (X : Matrix (Fin N) (Fin N) ℂ) :
    X ∈ lieSet (Set.range (point σ)) ↔ X ∈ lieSet (hull σ) ∧ X.map (starRingEnd ℂ) = X := by
  refine ⟨fun h => ⟨fun t => ?_, LorentzMatrix.map_conj_eq_of_exp fun t => ?_⟩, fun h t => ?_⟩
  · obtain ⟨k, hk⟩ := h t
    exact hk ▸ point_mem σ k
  · obtain ⟨k, hk⟩ := h t
    rw [← hk, point_map_conj]
  · have h1 := LorentzMatrix.map_ofReal_map_re (LorentzMatrix.exp_smul_map_conj h.2 t)
    obtain ⟨k, hk⟩ := exists_eq_of_map_mem hσ (h1.symm ▸ h.1 t)
    exact ⟨k, by rw [point, hk, h1]⟩

/-- A compact group is a real form of the group of its hull. -/
theorem isRealForm_range_toHull (hσ : Continuous σ) : IsRealForm (toHull σ).range := by
  have hL : ∀ x, x ∈ Set.range (point σ) ↔
      ∃ g ∈ (toHull σ).range, ((g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = x := fun x => by
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨_, ⟨k, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, rfl⟩
  refine ⟨?_, fun X hX hIX => ?_, fun X => ?_⟩
  · rw [MonoidHom.coe_range]
    exact (isCompact_range (continuous_toHull hσ)).isClosed
  · rw [mem_matrixLieAlgebra_map_iff hL, mem_lieSet_range_iff hσ] at hX hIX
    exact LorentzMatrix.eq_zero_of_map_conj hX.2 hIX.2
  · simp only [mem_matrixLieAlgebra_map_iff hL, mem_lieSet_range_iff hσ,
      mem_matrixLieAlgebra_hullGroup_iff]
    constructor
    · intro hX
      obtain ⟨Z₁, h₁, Z₂, h₂, hc₁, hc₂, h⟩ := LorentzMatrix.exists_real_add_I_smul_real
        (P := lieSet (hull σ))
        (fun a b X Y hX hY => add_mem_lieSet (smul_mem_lieSet a hX) (smul_mem_lieSet b hY))
        (fun X hX => map_conj_mem_lieSet hX) hX
      exact ⟨Z₁, ⟨h₁, hc₁⟩, Z₂, ⟨h₂, hc₂⟩, h⟩
    · rintro ⟨X₁, h₁, X₂, h₂, rfl⟩
      exact add_mem_lieSet h₁.1 (smul_mem_lieSet _ h₂.1)

end Group

/-! ### The Wick rotations of the Lorentz matrices -/

section Wick

/-- The Wick rotations of the orthochronous Lorentz matrices form a closed set. -/
theorem isClosed_image_wickRotate (n : ℕ) :
    IsClosed (wickRotate n '' orthochronousLorentz n) := by
  have hset : wickRotate n '' orthochronousLorentz n =
      (fun B : Matrix (Fin n) (Fin n) ℂ => (wickRotation n)⁻¹ * B * wickRotation n) ⁻¹'
        ((fun B : Matrix (Fin n) (Fin n) ℝ => B.map (algebraMap ℝ ℂ)) ''
          orthochronousLorentz n) := by
    ext B
    constructor
    · rintro ⟨Λ, hΛ, rfl⟩
      exact ⟨Λ, hΛ, (wickRotation_inv_mul_mul_mul _).symm⟩
    · rintro ⟨Λ, hΛ, h⟩
      refine ⟨Λ, hΛ, ?_⟩
      have h1 : Λ.map (algebraMap ℝ ℂ) = (wickRotation n)⁻¹ * B * wickRotation n := h
      rw [wickRotate, h1, wickRotation_mul_inv_mul_mul]
  rw [hset]
  exact (Complex.isometry_ofReal.isClosedEmbedding.matrix_map.isClosedMap _
    (isClosed_orthochronousLorentz n)).preimage (by fun_prop)

/-- The Lie algebra of the Wick rotation of the orthochronous Lorentz group. -/
theorem mem_lieSet_image_wickRotate_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    X ∈ lieSet (wickRotate n '' orthochronousLorentz n) ↔
      X ∈ matrixLieAlgebra ((wickLorentzSubgroup n).map (complexOrthogonalGroup n).subtype) := by
  rw [mem_matrixLieAlgebra_map_subtype_iff]
  refine forall_congr' fun t => ⟨?_, ?_⟩
  · rintro ⟨Λ, hΛ, h⟩
    have h1 := wickRotate_mul_transpose hΛ
    exact ⟨⟨⟨wickRotate n Λ, (wickRotate n Λ)ᵀ, h1, mul_eq_one_comm.1 h1⟩, h1⟩, ⟨Λ, hΛ, rfl⟩, h⟩
  · rintro ⟨g, ⟨Λ, hΛ, h⟩, h'⟩
    exact ⟨Λ, hΛ, h.symm.trans h'⟩

end Wick

/-! ### The last block -/

section LastBlock

variable {K : Type*} [Group K] {N n : ℕ} {φ : K →* orthogonalGroup (Fin N) ℝ}
  {ρ : K →* orthogonalGroup (Fin n) ℝ}

/-- The last block of a matrix of the Lie algebra is skew-symmetric. -/
theorem lastBlock_transpose {X : Matrix (Fin (N + n)) (Fin (N + n)) ℂ}
    (hX : X ∈ lieSet (hull (pair φ ρ))) : (lastBlock N X)ᵀ = -lastBlock N X := by
  have h : Xᵀ = -X := LorentzMatrix.transpose_eq_neg_of_exp fun t => mul_transpose (hX t)
  ext i j
  exact congrFun (congrFun h _) _

/-- The last block of the identity. -/
theorem lastBlock_one : lastBlock N (1 : Matrix (Fin (N + n)) (Fin (N + n)) ℂ) = 1 := by
  rw [← map_one (blocks N n ℂ), lastBlock_blocks]
  rfl

omit [Group K] in
/-- The last block of the product of a matrix with two block diagonal matrices. -/
theorem lastBlock_blocks_mul_mul_blocks (a b : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin n) (Fin n) ℂ)
    (x : Matrix (Fin (N + n)) (Fin (N + n)) ℂ) :
    lastBlock N (blocks N n ℂ a * x * blocks N n ℂ b) = a.2 * lastBlock N x * b.2 := by
  ext i j
  simp [lastBlock, blocks, Matrix.mul_apply, Fin.sum_univ_add]

variable (φ ρ) in
/-- The last block as a homomorphism from the group of the hull to the complex orthogonal
group. -/
def lastHom : hullGroup (pair φ ρ) →* complexOrthogonalGroup n where
  toFun g :=
    have h : lastBlock N ((g : GL (Fin (N + n)) ℂ) : Matrix (Fin (N + n)) (Fin (N + n)) ℂ) *
        (lastBlock N ((g : GL (Fin (N + n)) ℂ) : Matrix (Fin (N + n)) (Fin (N + n)) ℂ))ᵀ = 1 := by
      have h1 := lastBlock_mul g.2 (transpose_mem g.2)
      rw [mul_transpose g.2, lastBlock_one] at h1
      exact h1.symm
    ⟨⟨_, _, h, mul_eq_one_comm.1 h⟩, h⟩
  map_one' := Subtype.ext (Units.ext lastBlock_one)
  map_mul' g g' := Subtype.ext (Units.ext (lastBlock_mul g.2 g'.2))

/-- The matrix of the last block. -/
theorem coe_lastHom (g : hullGroup (pair φ ρ)) :
    ((lastHom φ ρ g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      lastBlock N ((g : GL (Fin (N + n)) ℂ) : Matrix (Fin (N + n)) (Fin (N + n)) ℂ) :=
  rfl

variable (φ ρ) in
/-- The last block is continuous. -/
theorem continuous_lastHom : Continuous (lastHom φ ρ) := by
  have h : Continuous fun g : hullGroup (pair φ ρ) =>
      lastBlock N ((g : GL (Fin (N + n)) ℂ) : Matrix (Fin (N + n)) (Fin (N + n)) ℂ) :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_submatrix _ _
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨h, ?_⟩)
  exact h.matrix_transpose

end LastBlock

/-! ### Reversals of time -/

section Reversal

variable {K : Type*} [Group K] {N n : ℕ}

variable (n) in
/-- The block diagonal matrix of an orthogonal matrix `P` and the Lorentz form. -/
def turnUnit (P : orthogonalGroup (Fin N) ℝ) : GL (Fin (N + n)) ℂ where
  val := blocks N n ℂ (P.1.map (algebraMap ℝ ℂ), (lorentzForm n).map (algebraMap ℝ ℂ))
  inv := blocks N n ℂ (P.1ᵀ.map (algebraMap ℝ ℂ), (lorentzForm n).map (algebraMap ℝ ℂ))
  val_inv := by
    rw [← map_mul, Prod.mk_mul_mk, ← Matrix.map_mul, (mem_orthogonalGroup_iff (Fin N) ℝ).1 P.2,
      Matrix.map_one _ (map_zero _) (map_one _),
      LorentzMatrix.form_map_mul_form_map (lorentzForm_eq n)]
    exact map_one _
  inv_val := by
    rw [← map_mul, Prod.mk_mul_mk, ← Matrix.map_mul, (mem_orthogonalGroup_iff' (Fin N) ℝ).1 P.2,
      Matrix.map_one _ (map_zero _) (map_one _),
      LorentzMatrix.form_map_mul_form_map (lorentzForm_eq n)]
    exact map_one _

/-- The complex conjugate of a block diagonal matrix. -/
theorem map_conj_blocks (x : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    (blocks N n ℂ x).map (starRingEnd ℂ) =
      blocks N n ℂ (x.1.map (starRingEnd ℂ), x.2.map (starRingEnd ℂ)) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [blocks]

/-- The matrix `turnUnit` is real. -/
theorem map_conj_turnUnit (P : orthogonalGroup (Fin N) ℝ) :
    GeneralLinearGroup.map (starRingEnd ℂ) (turnUnit n P) = turnUnit n P := by
  refine Units.ext ?_
  change (blocks N n ℂ (P.1.map (algebraMap ℝ ℂ), (lorentzForm n).map (algebraMap ℝ ℂ))).map
    (starRingEnd ℂ) = _
  rw [map_conj_blocks, LorentzMatrix.map_conj_map_ofReal, LorentzMatrix.map_conj_map_ofReal]
  rfl

/-- The conjugate of a one-parameter group. -/
theorem turnUnit_mul_exp_mul (P : orthogonalGroup (Fin N) ℝ)
    (X : Matrix (Fin (N + n)) (Fin (N + n)) ℂ) (t : ℝ) :
    (turnUnit n P).1 * (NormedSpace.exp (t • X)).map (starRingEnd ℂ) * (turnUnit n P).2 =
      NormedSpace.exp (t • ((turnUnit n P).1 * X.map (starRingEnd ℂ) * (turnUnit n P).2)) := by
  have h : (t • X).map (starRingEnd ℂ) = t • X.map (starRingEnd ℂ) := by
    ext i j
    simp
  rw [LorentzMatrix.exp_map_conj, h]
  refine (Matrix.exp_units_conj (turnUnit n P) _).symm.trans (congrArg NormedSpace.exp ?_)
  change (turnUnit n P).1 * _ * (turnUnit n P).2 = _
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- The last block of the conjugate of a matrix. -/
theorem lastBlock_turnUnit_mul (P : orthogonalGroup (Fin N) ℝ)
    (x : Matrix (Fin (N + n)) (Fin (N + n)) ℂ) :
    lastBlock N ((turnUnit n P).1 * x.map (starRingEnd ℂ) * (turnUnit n P).2) =
      (lorentzForm n).map (algebraMap ℝ ℂ) * (lastBlock N x).map (starRingEnd ℂ) *
        (lorentzForm n).map (algebraMap ℝ ℂ) :=
  lastBlock_blocks_mul_mul_blocks _ _ _

/-- The orthogonal matrix `P` **reverses time** in the group: conjugation by `P` and by the Lorentz
form maps the pairs of matrices of the elements to such pairs, its square is the identity, and it
fixes the elements over the identity. -/
structure IsTimeReversal (φ : K →* orthogonalGroup (Fin N) ℝ) (ρ : K →* orthogonalGroup (Fin n) ℝ)
    (P : orthogonalGroup (Fin N) ℝ) : Prop where
  /-- The conjugates of the matrices of an element are the matrices of an element. -/
  exists_eq : ∀ k, ∃ k', φ k' = P * φ k * P⁻¹ ∧
    (ρ k' : Matrix (Fin n) (Fin n) ℝ) = lorentzForm n * ρ k * lorentzForm n
  /-- The conjugation is an involution. -/
  commute_mul_self : ∀ k, Commute (P * P) (φ k)
  /-- The conjugation fixes the elements over the identity. -/
  commute : ∀ k, ρ k = 1 → Commute P (φ k)

/-- Conjugation by `turnUnit` of the matrix of an element. -/
theorem turnUnit_mul_point_mul {φ : K →* orthogonalGroup (Fin N) ℝ}
    {ρ : K →* orthogonalGroup (Fin n) ℝ} (P : orthogonalGroup (Fin N) ℝ) (k : K) :
    (turnUnit n P).1 * point (pair φ ρ) k * (turnUnit n P).2 =
      blocks N n ℂ ((P * φ k * P⁻¹ : orthogonalGroup (Fin N) ℝ).1.map (algebraMap ℝ ℂ),
        (lorentzForm n * ρ k * lorentzForm n).map (algebraMap ℝ ℂ)) := by
  rw [point_pair]
  change blocks N n ℂ _ * _ * blocks N n ℂ _ = _
  rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk]
  simp only [Matrix.map_mul, Submonoid.coe_mul]
  rfl

namespace IsTimeReversal

variable {φ : K →* orthogonalGroup (Fin N) ℝ} {ρ : K →* orthogonalGroup (Fin n) ℝ}
  {P : orthogonalGroup (Fin N) ℝ} (hP : IsTimeReversal φ ρ P)
include hP

/-- The hull is stable under conjugation by `turnUnit`. -/
theorem turnUnit_mul_mem {x : Matrix (Fin (N + n)) (Fin (N + n)) ℂ} (hx : x ∈ hull (pair φ ρ)) :
    (turnUnit n P).1 * x * (turnUnit n P).2 ∈ hull (pair φ ρ) :=
  fun p hp h => hx _ ((((isPolynomial_const _).mul isPolynomial_id).mul
    (isPolynomial_const _)).comp_mem hp) fun k => by
      obtain ⟨k', h1, h2⟩ := hP.exists_eq k
      rw [turnUnit_mul_point_mul, ← h1, ← h2, ← point_pair]
      exact h k'

/-- The square of `turnUnit` commutes with the matrices of the hull. -/
theorem commute_turnUnit_mul_self {x : Matrix (Fin (N + n)) (Fin (N + n)) ℂ}
    (hx : x ∈ hull (pair φ ρ)) : (turnUnit n P).1 * (turnUnit n P).1 * x =
      x * ((turnUnit n P).1 * (turnUnit n P).1) := by
  have h1 : (turnUnit n P).1 * (turnUnit n P).1 =
      blocks N n ℂ ((P.1 * P.1).map (algebraMap ℝ ℂ), 1) := by
    rw [Matrix.map_mul, ← LorentzMatrix.form_map_mul_form_map (lorentzForm_eq n)]
    exact (map_mul (blocks N n ℂ) _ _).symm
  have h2 : ∀ k, (turnUnit n P).1 * (turnUnit n P).1 * point (pair φ ρ) k =
      point (pair φ ρ) k * ((turnUnit n P).1 * (turnUnit n P).1) := fun k => by
    have h : P.1 * P.1 * (φ k).1 = (φ k).1 * (P.1 * P.1) :=
      congrArg Subtype.val (hP.commute_mul_self k)
    rw [h1, point_pair, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, ← Matrix.map_mul, h,
      Matrix.map_mul, one_mul, mul_one]
  ext i j
  exact sub_eq_zero.1 (hx (fun x => ((turnUnit n P).1 * (turnUnit n P).1 * x) i j -
    (x * ((turnUnit n P).1 * (turnUnit n P).1)) i j)
    (sub_mem ((isPolynomial_const _).mul isPolynomial_id i j)
      (isPolynomial_id.mul (isPolynomial_const _) i j)) fun k => sub_eq_zero.2
        (congrFun (congrFun (h2 k) i) j))

/-- The group of the hull is stable under `g ↦ R ḡ R⁻¹` for `R = turnUnit`. -/
theorem turnUnit_mul_map_conj_mul_mem {g : GL (Fin (N + n)) ℂ} (hg : g ∈ hullGroup (pair φ ρ)) :
    turnUnit n P * GeneralLinearGroup.map (starRingEnd ℂ) g * (turnUnit n P)⁻¹ ∈
      hullGroup (pair φ ρ) :=
  hP.turnUnit_mul_mem (map_conj_mem hg)

/-- The complex conjugation of the group of the hull that belongs to a reversal of time. -/
def conj : hullGroup (pair φ ρ) →* hullGroup (pair φ ρ) :=
  conjEnd (turnUnit n P) fun _ hg => hP.turnUnit_mul_map_conj_mul_mem hg

/-- The matrix of the complex conjugate of an element of the group of the hull. -/
theorem coe_conj (g : hullGroup (pair φ ρ)) :
    ((hP.conj g : GL (Fin (N + n)) ℂ) : Matrix (Fin (N + n)) (Fin (N + n)) ℂ) =
      (turnUnit n P).1 *
        ((g : GL (Fin (N + n)) ℂ) : Matrix (Fin (N + n)) (Fin (N + n)) ℂ).map (starRingEnd ℂ) *
          (turnUnit n P).2 :=
  rfl

/-- A reversal of time gives a complex conjugation. -/
theorem isConjugation_conj : IsConjugation hP.conj :=
  isConjugation_conjEnd _ _ fun g hg => Units.ext (by
    rw [map_conj_turnUnit]
    exact hP.commute_turnUnit_mul_self hg)

/-! ### The Lorentz group -/

/-- The Lorentz group of a reversal of time: the real points of the group of the hull whose last
block is the Wick rotation of an orthochronous Lorentz matrix. -/
def lorentzSubgroup : Subgroup (hullGroup (pair φ ρ)) :=
  (wickLorentzSubgroup n).comap (lastHom φ ρ) ⊓ hP.conj.eqLocus (MonoidHom.id _)

/-- The Lorentz group is closed. -/
theorem isClosed_lorentzSubgroup : IsClosed (hP.lorentzSubgroup : Set (hullGroup (pair φ ρ))) := by
  have h : (hP.lorentzSubgroup : Set (hullGroup (pair φ ρ))) =
      lastHom φ ρ ⁻¹' wickLorentzSubgroup n ∩ {g | (turnUnit n P).1 *
        ((g : GL (Fin (N + n)) ℂ) : Matrix (Fin (N + n)) (Fin (N + n)) ℂ).map (starRingEnd ℂ) *
          (turnUnit n P).2 = ((g : GL (Fin (N + n)) ℂ) : Matrix (Fin (N + n)) (Fin (N + n)) ℂ)} := by
    ext g
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => Subtype.ext (Units.ext h)⟩
    exact congrArg (fun g : hullGroup (pair φ ρ) =>
      ((g : GL (Fin (N + n)) ℂ) : Matrix (Fin (N + n)) (Fin (N + n)) ℂ)) h
  have hc : Continuous fun g : hullGroup (pair φ ρ) =>
      ((g : GL (Fin (N + n)) ℂ) : Matrix (Fin (N + n)) (Fin (N + n)) ℂ) :=
    Units.continuous_val.comp continuous_subtype_val
  rw [h]
  exact ((isClosed_wickLorentzSubgroup n).preimage (continuous_lastHom φ ρ)).inter
    (isClosed_eq ((continuous_const.mul (hc.matrix_map Complex.continuous_conj)).mul
      continuous_const) hc)

/-- The Lie algebra of the Lorentz group: the real points of the Lie algebra of the hull. -/
theorem mem_matrixLieAlgebra_lorentzSubgroup_iff (X : Matrix (Fin (N + n)) (Fin (N + n)) ℂ) :
    X ∈ matrixLieAlgebra (hP.lorentzSubgroup.map (hullGroup (pair φ ρ)).subtype) ↔
      X ∈ lieSet (hull (pair φ ρ)) ∧
        (turnUnit n P).1 * X.map (starRingEnd ℂ) * (turnUnit n P).2 = X := by
  rw [mem_matrixLieAlgebra_map_subtype_iff]
  constructor
  · intro h
    refine ⟨fun t => ?_, LorentzMatrix.eq_of_exp_smul_eq fun t => ?_⟩
    · obtain ⟨g, -, hg⟩ := h t
      exact hg ▸ g.2
    · obtain ⟨g, hg, hgt⟩ := h t
      have h1 := congrArg (fun g : hullGroup (pair φ ρ) =>
        ((g : GL (Fin (N + n)) ℂ) : Matrix (Fin (N + n)) (Fin (N + n)) ℂ)) hg.2
      rw [← turnUnit_mul_exp_mul, ← hgt]
      exact h1
  · rintro ⟨hX, hc⟩ t
    obtain ⟨g, hg⟩ := exists_coe_eq (σ := pair φ ρ) (hX t)
    refine ⟨g, ⟨?_, Subtype.ext (Units.ext ?_)⟩, hg⟩
    · have h2 : (lorentzForm n).map (algebraMap ℝ ℂ) * (lastBlock N X).map (starRingEnd ℂ) *
          (lorentzForm n).map (algebraMap ℝ ℂ) = lastBlock N X := by
        rw [← lastBlock_turnUnit_mul P, hc]
      have h1 := (mem_matrixLieAlgebra_wickLorentzSubgroup_iff (lastBlock N X)).2
        ⟨lastBlock_transpose hX, by
          rw [lorentzForm_mul_map_conj_mul] at h2
          rw [← wickRotation_inv_mul_mul_mul
            (((wickRotation n)⁻¹ * lastBlock N X * wickRotation n).map (starRingEnd ℂ)), h2]⟩
      rw [mem_matrixLieAlgebra_map_subtype_iff] at h1
      obtain ⟨g', hg', h3⟩ := h1 t
      have h4 : lastHom φ ρ g = g' := Subtype.ext (Units.ext (by
        rw [coe_lastHom, hg, lastBlock_exp hX, h3]))
      change lastHom φ ρ g ∈ wickLorentzSubgroup n
      rwa [h4]
    · rw [MonoidHom.id_apply, coe_conj, hg, turnUnit_mul_exp_mul, hc]

/-- The conjugate of a matrix of the Lie algebra of the hull is in this Lie algebra. -/
theorem turnUnit_mul_mem_lieSet {X : Matrix (Fin (N + n)) (Fin (N + n)) ℂ}
    (hX : X ∈ lieSet (hull (pair φ ρ))) :
    (turnUnit n P).1 * X.map (starRingEnd ℂ) * (turnUnit n P).2 ∈ lieSet (hull (pair φ ρ)) :=
  fun t => by
    rw [← turnUnit_mul_exp_mul]
    exact hP.turnUnit_mul_mem (map_conj_mem (hX t))

/-- The conjugation is an involution of the Lie algebra of the hull. -/
theorem turnUnit_mul_turnUnit_mul {X : Matrix (Fin (N + n)) (Fin (N + n)) ℂ}
    (hX : X ∈ lieSet (hull (pair φ ρ))) :
    (turnUnit n P).1 * ((turnUnit n P).1 * X.map (starRingEnd ℂ) * (turnUnit n P).2).map
      (starRingEnd ℂ) * (turnUnit n P).2 = X :=
  LorentzMatrix.eq_of_exp_smul_eq fun t => by
    obtain ⟨g, hg⟩ := exists_coe_eq (σ := pair φ ρ) (hX t)
    rw [← turnUnit_mul_exp_mul, ← turnUnit_mul_exp_mul, ← hg, ← hP.coe_conj, ← hP.coe_conj,
      hP.isConjugation_conj.1]

/-- The Lorentz group is a real form of the group of the hull. -/
theorem isRealForm_lorentzSubgroup : IsRealForm hP.lorentzSubgroup := by
  have hsmul : ∀ (a : ℂ) (X : Matrix (Fin (N + n)) (Fin (N + n)) ℂ),
      (turnUnit n P).1 * (a • X).map (starRingEnd ℂ) * (turnUnit n P).2 =
        starRingEnd ℂ a • ((turnUnit n P).1 * X.map (starRingEnd ℂ) * (turnUnit n P).2) := by
    intro a X
    have h : (a • X).map (starRingEnd ℂ) = starRingEnd ℂ a • X.map (starRingEnd ℂ) := by
      ext i j
      simp
    rw [h, Matrix.mul_smul, Matrix.smul_mul]
  have hadd : ∀ X Y : Matrix (Fin (N + n)) (Fin (N + n)) ℂ,
      (turnUnit n P).1 * (X + Y).map (starRingEnd ℂ) * (turnUnit n P).2 =
        (turnUnit n P).1 * X.map (starRingEnd ℂ) * (turnUnit n P).2 +
          (turnUnit n P).1 * Y.map (starRingEnd ℂ) * (turnUnit n P).2 := by
    intro X Y
    rw [Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul]
  refine ⟨hP.isClosed_lorentzSubgroup, fun X hX hIX => ?_, fun X => ?_⟩
  · rw [mem_matrixLieAlgebra_lorentzSubgroup_iff] at hX hIX
    have h1 := hIX.2
    rw [hsmul, hX.2, Complex.conj_I] at h1
    have h2 : (2 * Complex.I) • X = 0 := by
      rw [mul_smul, two_smul]
      nth_rw 1 [← h1]
      rw [neg_smul, neg_add_cancel]
    exact (smul_eq_zero.1 h2).resolve_left (by simp)
  · rw [mem_matrixLieAlgebra_hullGroup_iff]
    simp only [mem_matrixLieAlgebra_lorentzSubgroup_iff]
    constructor
    · intro hX
      have hc := hP.turnUnit_mul_mem_lieSet hX
      have hcc := hP.turnUnit_mul_turnUnit_mul hX
      refine ⟨(1 / 2 : ℂ) • X + (1 / 2 : ℂ) • _,
        ⟨add_mem_lieSet (smul_mem_lieSet _ hX) (smul_mem_lieSet _ hc), ?_⟩,
        (-Complex.I / 2 : ℂ) • X + (Complex.I / 2 : ℂ) • _,
        ⟨add_mem_lieSet (smul_mem_lieSet _ hX) (smul_mem_lieSet _ hc), ?_⟩, ?_⟩
      · rw [hadd, hsmul, hsmul, hcc, map_div₀, map_one, map_ofNat]
        exact add_comm _ _
      · rw [hadd, hsmul, hsmul, hcc, map_div₀, map_div₀, map_neg, Complex.conj_I, neg_neg,
          map_ofNat]
        exact add_comm _ _
      · have h : ∀ Y : Matrix (Fin (N + n)) (Fin (N + n)) ℂ, X = (1 / 2 : ℂ) • X + (1 / 2 : ℂ) • Y +
            Complex.I • ((-Complex.I / 2 : ℂ) • X + (Complex.I / 2 : ℂ) • Y) := fun Y => by
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          linear_combination ((1 / 2 : ℂ) * X i j - (1 / 2 : ℂ) * Y i j) * Complex.I_mul_I
        exact h _
    · rintro ⟨X₁, h₁, X₂, h₂, rfl⟩
      exact add_mem_lieSet h₁.1 (smul_mem_lieSet _ h₂.1)

/-- Every matrix of the identity component of the orthochronous Lorentz matrices comes from the
Lorentz group, if every skew-symmetric matrix is the last block of a matrix of the Lie algebra of
the hull. -/
theorem exists_mem_lorentzSubgroup (hJ : ∀ J : Matrix (Fin n) (Fin n) ℂ, Jᵀ = -J →
      ∃ Y ∈ lieSet (hull (pair φ ρ)), lastBlock N Y = J) {Λ : Matrix (Fin n) (Fin n) ℝ}
    (hΛ : Λ ∈ connectedComponentIn (orthochronousLorentz n) 1) :
    ∃ g ∈ hP.lorentzSubgroup,
      ((lastHom φ ρ g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = wickRotate n Λ := by
  have h := mem_closure_exp hΛ
  clear hΛ
  induction h using Submonoid.closure_induction with
  | mem Λ hΛ =>
    obtain ⟨X, hX, rfl⟩ := hΛ
    have hexp : ∀ t : ℝ, wickRotate n (NormedSpace.exp (t • X)) =
        NormedSpace.exp (t • wickRotate n X) := fun t => by
      rw [wickRotate, map_exp_smul, wickRotate,
        LorentzMatrix.exp_smul_conj (LorentzMatrix.isUnit_wick (wickRotation_eq n))]
    obtain ⟨Y, hY, hYX⟩ := hJ (wickRotate n X) (LorentzMatrix.transpose_eq_neg_of_exp fun t => by
      rw [← hexp]
      exact wickRotate_mul_transpose (hX t))
    obtain ⟨X₁, h₁, X₂, h₂, h⟩ := (hP.isRealForm_lorentzSubgroup.2.2 Y).1
      ((mem_matrixLieAlgebra_hullGroup_iff _).2 hY)
    rw [mem_matrixLieAlgebra_lorentzSubgroup_iff] at h₁ h₂
    -- the last block of `X₂` is zero, since `wickRotate n X` is a real point
    have h3 : lastBlock N X₁ = wickRotate n X := by
      have e : wickRotate n X = lastBlock N X₁ + Complex.I • lastBlock N X₂ := by
        rw [← hYX, h]
        rfl
      have e₁ := lastBlock_turnUnit_mul P X₁
      have e₂ := lastBlock_turnUnit_mul P X₂
      rw [h₁.2] at e₁
      rw [h₂.2] at e₂
      have e' := lorentzForm_mul_map_conj_wickRotate_mul X
      have e'' : (Complex.I • lastBlock N X₂).map (starRingEnd ℂ) =
          -Complex.I • (lastBlock N X₂).map (starRingEnd ℂ) := by
        ext i j
        simp
      rw [e, Matrix.map_add _ (map_add _), e'', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, ← e₁, ← e₂, neg_smul] at e'
      have h0 : (2 : ℂ) • Complex.I • lastBlock N X₂ = 0 := by
        rw [two_smul]
        nth_rw 1 [← add_left_cancel e']
        rw [neg_add_cancel]
      rw [e, (smul_eq_zero.1 h0).resolve_left two_ne_zero, add_zero]
    obtain ⟨g, hg, hgt⟩ := (mem_matrixLieAlgebra_map_subtype_iff _ _).1
      ((hP.mem_matrixLieAlgebra_lorentzSubgroup_iff X₁).2 h₁) 1
    refine ⟨g, hg, ?_⟩
    rw [coe_lastHom, hgt, lastBlock_exp h₁.1, h3, ← hexp, one_smul]
  | one => exact ⟨1, Subgroup.one_mem _, by rw [map_one, wickRotate_one]; rfl⟩
  | mul Λ Λ' _ _ h h' =>
    obtain ⟨g, hg, h⟩ := h
    obtain ⟨g', hg', h'⟩ := h'
    exact ⟨g * g', mul_mem hg hg', by rw [wickRotate_mul, ← h, ← h', map_mul]; rfl⟩

/-- The conjugation fixes the matrices of the elements over the identity. -/
theorem turnUnit_mul_point_mul_eq {k : K} (hk : ρ k = 1) :
    (turnUnit n P).1 * point (pair φ ρ) k * (turnUnit n P).2 = point (pair φ ρ) k := by
  rw [turnUnit_mul_point_mul, (hP.commute k hk).eq, mul_inv_cancel_right, point_pair, hk,
    OneMemClass.coe_one, Matrix.mul_one, LorentzMatrix.form_mul_form (lorentzForm_eq n)]

/-- The real points of the hull over the identity are positive multiples of unitary matrices only
if they are unitary: the Hermitian logarithm `S` of `xᴴ x` is zero. -/
theorem conjTranspose_mul_self_eq_one [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (hφ : Continuous φ) (hρ : Continuous ρ) {x : Matrix (Fin (N + n)) (Fin (N + n)) ℂ}
    (hx : x ∈ hull (pair φ ρ)) (h1 : lastBlock N x = 1)
    (hc : (turnUnit n P).1 * x.map (starRingEnd ℂ) * (turnUnit n P).2 = x) : xᴴ * x = 1 := by
  have hRR : (turnUnit n P).2 * (turnUnit n P).1 = 1 := (turnUnit n P).inv_val
  have hmul : ∀ a b : Matrix (Fin (N + n)) (Fin (N + n)) ℂ,
      (turnUnit n P).1 * (a * b).map (starRingEnd ℂ) * (turnUnit n P).2 =
        (turnUnit n P).1 * a.map (starRingEnd ℂ) * (turnUnit n P).2 *
          ((turnUnit n P).1 * b.map (starRingEnd ℂ) * (turnUnit n P).2) := fun a b => by
    calc _ = (turnUnit n P).1 * a.map (starRingEnd ℂ) * 1 * b.map (starRingEnd ℂ) *
          (turnUnit n P).2 := by rw [Matrix.map_mul]; simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = _ := by rw [← hRR]; simp only [Matrix.mul_assoc]
  obtain ⟨S, hS, hSx⟩ := exists_isHermitian_exp_eq (IsUnit.of_mul_eq_one _ (mul_transpose hx))
  have hxx : xᴴ * x ∈ hull (pair φ ρ) := mul_mem' (conjTranspose_mem hx) hx
  have hS' : S ∈ lieSet (hull (pair φ ρ)) := exp_smul_mem_of_isHermitian hS (hSx ▸ hxx)
  have hb : lastBlock N S = 0 := by
    refine eq_zero_of_exp_eq_one (hS.submatrix _) ?_
    have h2 := lastBlock_exp hS' 1
    have h3 : lastBlock N xᴴ = (lastBlock N x)ᴴ := rfl
    rw [one_smul, one_smul, hSx, lastBlock_mul (conjTranspose_mem hx) hx, h3, h1,
      conjTranspose_one, mul_one] at h2
    exact h2.symm
  -- the matrix `i S` is real, so that it comes from the elements over the identity
  have hSc : S.map (starRingEnd ℂ) = -S := by
    have h2 : Sᵀ = -S := LorentzMatrix.transpose_eq_neg_of_exp fun t => mul_transpose (hS' t)
    ext i j
    exact (hS.apply j i).trans (congrFun (congrFun h2 i) j)
  have hY : Complex.I • S ∈ lieSet (hull (pair φ ρ)) := smul_mem_lieSet _ hS'
  have hYc : (Complex.I • S).map (starRingEnd ℂ) = Complex.I • S := by
    have h2 : (Complex.I • S).map (starRingEnd ℂ) = -Complex.I • S.map (starRingEnd ℂ) := by
      ext i j
      simp
    rw [h2, hSc, neg_smul, smul_neg, neg_neg]
  have hRY : (turnUnit n P).1 * (Complex.I • S) * (turnUnit n P).2 = Complex.I • S := by
    conv_lhs => rw [← hYc]
    refine LorentzMatrix.eq_of_exp_smul_eq fun t => ?_
    have h2 := LorentzMatrix.exp_smul_map_conj hYc t
    have h3 := LorentzMatrix.map_ofReal_map_re h2
    obtain ⟨k, hk⟩ := exists_eq_of_map_mem (continuous_pair hφ hρ) (h3.symm ▸ hY t)
    have h4 : point (pair φ ρ) k = NormedSpace.exp (t • Complex.I • S) := by rw [point, hk, h3]
    have h5 : ρ k = 1 := by
      refine Subtype.ext (Matrix.map_injective (algebraMap ℝ ℂ).injective ?_)
      have h6 : lastBlock N (Complex.I • S) = Complex.I • lastBlock N S := rfl
      change (ρ k).1.map (algebraMap ℝ ℂ) = (1 : Matrix (Fin n) (Fin n) ℝ).map (algebraMap ℝ ℂ)
      rw [← lastBlock_point φ ρ, h4, lastBlock_exp hY, h6, hb, smul_zero, smul_zero,
        NormedSpace.exp_zero, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← turnUnit_mul_exp_mul, h2, ← h4, hP.turnUnit_mul_point_mul_eq h5]
  have hRS : (turnUnit n P).1 * S.map (starRingEnd ℂ) * (turnUnit n P).2 = -S := by
    rw [Matrix.mul_smul, Matrix.smul_mul] at hRY
    rw [hSc, Matrix.mul_neg, Matrix.neg_mul, smul_right_injective _ Complex.I_ne_zero hRY]
  -- the positive matrix `xᴴ x` is a real point
  have hfix : (turnUnit n P).1 * (xᴴ * x).map (starRingEnd ℂ) * (turnUnit n P).2 = xᴴ * x := by
    have hR := congrArg (fun g : GL (Fin (N + n)) ℂ => g.1) (map_conj_turnUnit (n := n) P)
    have hR' := congrArg (fun g : GL (Fin (N + n)) ℂ => g.2) (map_conj_turnUnit (n := n) P)
    have hy : (turnUnit n P).1 * (x.map (starRingEnd ℂ)).map (starRingEnd ℂ) * (turnUnit n P).2 =
        x.map (starRingEnd ℂ) := by
      conv_rhs => rw [← hc, Matrix.map_mul, Matrix.map_mul]
      exact congrArg₂ (· * (x.map (starRingEnd ℂ)).map (starRingEnd ℂ) * ·) hR.symm hR'.symm
    have h2 := map_conj_mem hx
    have h3 := hmul (x.map (starRingEnd ℂ))ᵀ (x.map (starRingEnd ℂ))
    rw [transpose_mul h2, hy, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
      (turnUnit n P).val_inv] at h3
    have h4 : (turnUnit n P).1 * xᴴ.map (starRingEnd ℂ) * (turnUnit n P).2 = xᴴ := by
      calc (turnUnit n P).1 * xᴴ.map (starRingEnd ℂ) * (turnUnit n P).2
          = (turnUnit n P).1 * xᴴ.map (starRingEnd ℂ) * (turnUnit n P).2 *
            (x.map (starRingEnd ℂ) * (x.map (starRingEnd ℂ))ᵀ) := by
              rw [mul_transpose h2, Matrix.mul_one]
        _ = 1 * (x.map (starRingEnd ℂ))ᵀ := by
              rw [← Matrix.mul_assoc, h3]
              rfl
        _ = xᴴ := Matrix.one_mul _
    rw [hmul, h4, hc]
  have h2 := turnUnit_mul_exp_mul P S 1
  rw [one_smul, one_smul, hRS, hSx, hfix, ← hSx] at h2
  have h3 : S + S = 0 := by
    refine eq_zero_of_exp_eq_one (hS.add hS) ?_
    rw [Matrix.exp_add_of_commute _ _ (Commute.refl S)]
    nth_rw 1 [h2]
    exact LorentzMatrix.exp_neg_mul_exp S
  rw [← two_smul ℂ] at h3
  rw [← hSx, (smul_eq_zero.1 h3).resolve_left two_ne_zero, NormedSpace.exp_zero]

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

/-- The elements of the Lorentz group over the identity are the elements of the group over the
identity. -/
theorem lastHom_eq_one_iff (hφ : Continuous φ) (hρ : Continuous ρ) (g : hullGroup (pair φ ρ)) :
    g ∈ hP.lorentzSubgroup ∧ lastHom φ ρ g = 1 ↔ ∃ k, ρ k = 1 ∧ toHull (pair φ ρ) k = g := by
  constructor
  · rintro ⟨⟨-, hg⟩, h⟩
    set x := ((g : GL (Fin (N + n)) ℂ) : Matrix (Fin (N + n)) (Fin (N + n)) ℂ) with hx
    have hxm : x ∈ hull (pair φ ρ) := g.2
    have h1 : lastBlock N x = 1 := congrArg (fun g : complexOrthogonalGroup n =>
      ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) h
    have h2 := hP.conjTranspose_mul_self_eq_one hφ hρ hxm h1
      (congrArg (fun g : hullGroup (pair φ ρ) =>
        ((g : GL (Fin (N + n)) ℂ) : Matrix (Fin (N + n)) (Fin (N + n)) ℂ)) hg)
    have hr : x.map (starRingEnd ℂ) = x := by
      have h3 : xᴴ = xᵀ := by
        calc xᴴ = xᴴ * (x * xᵀ) := by rw [mul_transpose hxm, mul_one]
          _ = xᵀ := by rw [← Matrix.mul_assoc, h2, one_mul]
      exact Matrix.transpose_injective h3
    have h3 := LorentzMatrix.map_ofReal_map_re hr
    obtain ⟨k, hk⟩ := exists_eq_of_map_mem (continuous_pair hφ hρ) (h3.symm ▸ hxm)
    have h4 : point (pair φ ρ) k = x := by rw [point, hk, h3]
    refine ⟨k, Subtype.ext (Matrix.map_injective (algebraMap ℝ ℂ).injective ?_),
      Subtype.ext (Units.ext h4)⟩
    change (ρ k).1.map (algebraMap ℝ ℂ) = (1 : Matrix (Fin n) (Fin n) ℝ).map (algebraMap ℝ ℂ)
    rw [← lastBlock_point φ ρ, h4, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  · rintro ⟨k, hk, rfl⟩
    have h1 : lastHom φ ρ (toHull (pair φ ρ) k) = 1 := Subtype.ext (Units.ext (by
      change lastBlock N (point (pair φ ρ) k) = 1
      rw [lastBlock_point, hk, OneMemClass.coe_one, Matrix.map_one _ (map_zero _) (map_one _)]))
    refine ⟨⟨?_, Subtype.ext (Units.ext ?_)⟩, h1⟩
    · change lastHom φ ρ (toHull (pair φ ρ) k) ∈ wickLorentzSubgroup n
      rw [h1]
      exact one_mem _
    · rw [coe_conj]
      change (turnUnit n P).1 * (point (pair φ ρ) k).map (starRingEnd ℂ) * (turnUnit n P).2 =
        point (pair φ ρ) k
      rw [point_map_conj, hP.turnUnit_mul_point_mul_eq hk]

/-- The Lorentzian real form of a continuous homomorphism `ρ` from a compact group with a faithful
orthogonal representation `φ` that belongs to a reversal of time, if every skew-symmetric matrix is
the last block of a matrix of the Lie algebra of the hull. -/
def lorentzianRealForm (hφ : Continuous φ) (hφi : Function.Injective φ) (hρ : Continuous ρ)
    (hJ : ∀ J : Matrix (Fin n) (Fin n) ℂ, Jᵀ = -J →
      ∃ Y ∈ lieSet (hull (pair φ ρ)), lastBlock N Y = J) : LorentzianRealForm ρ where
  N := N + n
  complexGroup := ⟨hullGroup (pair φ ρ), isClosed_hullGroup _⟩
  smul_I_mem_matrixLieAlgebra := fun X hX => (mem_matrixLieAlgebra_hullGroup_iff _).2
    (smul_mem_lieSet _ ((mem_matrixLieAlgebra_hullGroup_iff _).1 hX))
  incl := toHull (pair φ ρ)
  isEmbedding_incl :=
    ((continuous_toHull (continuous_pair hφ hρ)).isClosedEmbedding
      (toHull_injective (pair_injective fun _ _ h _ => hφi h))).isEmbedding
  isRealForm_range_incl := isRealForm_range_toHull (continuous_pair hφ hρ)
  ρC := lastHom φ ρ
  isHolomorphic_ρC := ⟨Set.univ, lastBlock N, isOpen_univ,
    (LinearMap.toContinuousLinearMap (IsLinearMap.mk' (lastBlock N)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩)).differentiable.differentiableOn,
    fun _ => ⟨Set.mem_univ _, rfl⟩⟩
  ρC_incl := lastBlock_point φ ρ
  lorentzGroup := hP.lorentzSubgroup
  isRealForm_lorentzGroup := hP.isRealForm_lorentzSubgroup
  exists_isConjugation := ⟨hP.conj, hP.isConjugation_conj, fun _ hg => hg.2⟩
  exists_ρC_eq_wickRotate := fun _ hg => hg.1
  exists_mem_lorentzGroup := fun _ => hP.exists_mem_lorentzSubgroup hJ
  ρC_eq_one_iff := hP.lastHom_eq_one_iff hφ hρ
  isCompact_ker := by
    have h : {g | g ∈ hP.lorentzSubgroup ∧ lastHom φ ρ g = 1} =
        toHull (pair φ ρ) '' {k | ρ k = 1} := by
      ext g
      exact hP.lastHom_eq_one_iff hφ hρ g
    rw [h]
    exact (isClosed_eq hρ continuous_const).isCompact.image
      (continuous_toHull (continuous_pair hφ hρ))

end IsTimeReversal

end Reversal

end Checks.LorentzianForm
