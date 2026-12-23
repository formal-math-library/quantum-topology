import Canon.AlgebraicGeometry.Group.Reductive.CompletelyReducible
import Canon.LinearAlgebraicGroup.Basic

/-!
# The projection of a parabolic subgroup to its Levi subgroup

For a cocharacter `λ` of a linear algebraic group `L ≤ GL_n(k)` over an algebraically closed field,
`x ↦ lim_{t → 0} λ(t) x λ(t)⁻¹` is a homomorphism from the parabolic subgroup `P(λ)` to its Levi
subgroup `M(λ)`, the identity on `M(λ)`. The limit lies in `L` because `L` is closed: along
`t ↦ λ(t) x λ(t)⁻¹` every regular function is a polynomial in `t`.
-/

open Matrix Matrix.GeneralLinearGroup Topology Polynomial

noncomputable section

namespace ComplementaryLemmas

variable {n : Type*} {k : Type*} [Field k]

/-- The part of a matrix between basis vectors of equal weight: the other entries become zero. -/
def weightBlocks (w : n → ℤ) (A : Matrix n n k) : Matrix n n k :=
  Matrix.of fun i j => if w i = w j then A i j else 0

theorem weightBlocks_one [DecidableEq n] (w : n → ℤ) : weightBlocks w (1 : Matrix n n k) = 1 := by
  ext i j
  simp only [weightBlocks, of_apply, one_apply]
  split_ifs with h h' <;> simp_all

theorem diagonal_mul_weightBlocks [Fintype n] [DecidableEq n] (w : n → ℤ) (f : ℤ → k)
    (A : Matrix n n k) :
    diagonal (f ∘ w) * weightBlocks w A = weightBlocks w A * diagonal (f ∘ w) := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  simp only [weightBlocks, of_apply, Function.comp_apply]
  split_ifs with h
  · rw [h, mul_comm]
  · rw [mul_zero, zero_mul]

theorem weightBlocks_mul [Fintype n] (w : n → ℤ) {A B : Matrix n n k}
    (hA : A.BlockTriangular (-w)) (hB : B.BlockTriangular (-w)) :
    weightBlocks w (A * B) = weightBlocks w A * weightBlocks w B := by
  ext i j
  simp only [weightBlocks, of_apply, mul_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (h1.symm.trans h) h2
    · exact absurd (h.trans h2.symm) h1
    · rcases lt_or_gt_of_ne h1 with h3 | h3
      · rw [hA (by simpa using h3)]; simp
      · rw [hB (i := l) (j := j) (by simpa using h ▸ h3)]; simp
  · refine (Finset.sum_eq_zero fun l _ => ?_).symm
    split_ifs with h1 h2
    · exact absurd (h1.trans h2) h
    all_goals simp

namespace Cocharacter

variable [Fintype n] [DecidableEq n] [IsAlgClosed k] {L : Subgroup (GL n k)} (c : Cocharacter L)

/-- The limit `lim_{t → 0} λ(t) x λ(t)⁻¹` for `x ∈ P(λ)`: in a basis of weight vectors of `λ`, the
blocks of `x` between vectors of equal weight. -/
def limit : c.parabolic →* GL n k :=
  MonoidHom.toHomUnits
  { toFun x := c.conj * weightBlocks c.weight
      ((c.conj⁻¹ * (x : L) * c.conj : GL n k) : Matrix n n k) * (c.conj⁻¹ : GL n k)
    map_one' := by simp [weightBlocks_one]
    map_mul' x y := by
      have h : c.conj⁻¹ * (((x * y : c.parabolic) : L) : GL n k) * c.conj =
          (c.conj⁻¹ * ((x : L) : GL n k) * c.conj) * (c.conj⁻¹ * ((y : L) : GL n k) * c.conj) := by
        simp only [Subgroup.coe_mul]; group
      rw [h, Units.val_mul, weightBlocks_mul _ x.2 y.2]
      simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left] }

theorem coe_limit (x : c.parabolic) : (limit c x : Matrix n n k) =
    c.conj * weightBlocks c.weight ((c.conj⁻¹ * (x : L) * c.conj : GL n k) : Matrix n n k) *
      (c.conj⁻¹ : GL n k) := rfl

/-- The matrix of `t ↦ λ(t) x λ(t)⁻¹` in the basis of weight vectors, with polynomial entries. -/
def conjPolynomial (x : L) : Matrix n n k[X] :=
  Matrix.of fun i j => if c.weight i < c.weight j then 0 else
    C (((c.conj⁻¹ * (x : GL n k) * c.conj : GL n k) : Matrix n n k) i j) *
      X ^ (c.weight i - c.weight j).toNat

theorem conjPolynomial_eval_zero (x : L) : (conjPolynomial c x).map (eval 0) =
    weightBlocks c.weight ((c.conj⁻¹ * (x : GL n k) * c.conj : GL n k) : Matrix n n k) := by
  ext i j
  simp only [conjPolynomial, weightBlocks, map_apply, of_apply]
  rcases lt_trichotomy (c.weight i) (c.weight j) with h | h | h
  · simp [h, h.ne]
  · simp [h]
  · have h0 : (c.weight i - c.weight j).toNat ≠ 0 := by omega
    simp [h.not_gt, h.ne', h0]

theorem conjPolynomial_eval (x : c.parabolic) (t : kˣ) :
    (conjPolynomial c (x : L)).map (eval (t : k)) = ((diagonalPow c.weight t *
      (c.conj⁻¹ * (x : L) * c.conj) * (diagonalPow c.weight t)⁻¹ : GL n k) : Matrix n n k) := by
  have hinv : (((diagonalPow c.weight t)⁻¹ : GL n k) : Matrix n n k) =
      diagonal fun i => (((t ^ c.weight i)⁻¹ : kˣ) : k) := rfl
  ext i j
  rw [Units.val_mul, Units.val_mul _ (c.conj⁻¹ * ((x : L) : GL n k) * c.conj), hinv,
    coe_diagonalPow, mul_diagonal, diagonal_mul]
  simp only [conjPolynomial, map_apply, of_apply]
  split_ifs with h
  · have h0 := x.2 (i := i) (j := j) (by simpa using h)
    rw [h0]; simp
  · rw [eval_mul, eval_C, eval_pow, eval_X]
    have h1 : (t : k) ^ (c.weight i - c.weight j).toNat =
        ((t ^ c.weight i : kˣ) : k) * (((t ^ c.weight j)⁻¹ : kˣ) : k) := by
      rw [← Units.val_mul, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg, ← Units.val_pow_eq_pow_val,
        ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [h1]; ring

theorem det_limit (x : c.parabolic) :
    (limit c x : Matrix n n k).det = (((x : L) : GL n k) : Matrix n n k).det := by
  have hA : ((c.conj⁻¹ * ((x : L) : GL n k) * c.conj : GL n k) : Matrix n n k).det =
      (((x : L) : GL n k) : Matrix n n k).det := by
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_right_comm, ← det_mul, Units.inv_mul,
      det_one, one_mul]
  have hev : ∀ a : k, (conjPolynomial c (x : L)).det.eval a =
      ((conjPolynomial c (x : L)).map (eval a)).det := fun a =>
    (evalRingHom a).map_det (conjPolynomial c (x : L))
  have hC : (conjPolynomial c (x : L)).det = C (((x : L) : GL n k) : Matrix n n k).det := by
    refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : k)).infinite_compl.mono ?_)
    intro a ha
    change eval a _ = eval a _
    rw [eval_C, hev, ← Units.val_mk0 ha, conjPolynomial_eval, ← hA, Units.val_mul, Units.val_mul,
      det_mul, det_mul, mul_right_comm, ← det_mul, Units.mul_inv, det_one, one_mul]
  rw [coe_limit, ← conjPolynomial_eval_zero, det_mul, det_mul, mul_right_comm, ← det_mul,
    Units.mul_inv, det_one, one_mul, ← hev, hC, eval_C]

/-- The element `λ(t)` of `L`. -/
def value (t : kˣ) : L := ⟨c.conj * diagonalPow c.weight t * c.conj⁻¹, c.mem t⟩

/-- Along `t ↦ λ(t) x λ(t)⁻¹` a regular function is a polynomial in `t`, whose value at `0` is the
value of the function at the limit. -/
theorem exists_polynomial (x : c.parabolic) {f : GL n k → k}
    (hf : f ∈ LinearAlgebraicGroup.regularFunctions n k) : ∃ p : k[X],
      p.eval 0 = f (limit c x) ∧
        ∀ t : kˣ, p.eval (t : k) = f ((value c t * x * (value c t)⁻¹ : L) : GL n k) := by
  have hval : ∀ t : kˣ, ((value c t * x * (value c t)⁻¹ : L) : GL n k) =
      c.conj * (diagonalPow c.weight t * (c.conj⁻¹ * (x : L) * c.conj) *
        (diagonalPow c.weight t)⁻¹) * c.conj⁻¹ := fun t => by
    simp only [value, Subgroup.coe_mul, Subgroup.coe_inv]; group
  have hev : ∀ a : k, ∀ M : Matrix n n k[X],
      ((c.conj : Matrix n n k).map C * M *
        ((c.conj⁻¹ : GL n k) : Matrix n n k).map C).map (eval a) =
          (c.conj : Matrix n n k) * M.map (eval a) * ((c.conj⁻¹ : GL n k) : Matrix n n k) := by
    intro a M
    have h1 : ∀ N : Matrix n n k[X], N.map (eval a) = (evalRingHom a).mapMatrix N := fun N => rfl
    rw [h1, map_mul, map_mul, ← h1, ← h1, ← h1]
    congr 2
    · ext i j; simp
    · ext i j; simp
  simp only [hval]
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨p, rfl⟩ | hf
    · refine ⟨((c.conj : Matrix n n k).map C * conjPolynomial c (x : L) *
        ((c.conj⁻¹ : GL n k) : Matrix n n k).map C) p.1 p.2, ?_, fun t => ?_⟩
      · have := congrFun (congrFun (hev 0 (conjPolynomial c (x : L))) p.1) p.2
        rw [conjPolynomial_eval_zero] at this
        exact this
      · have := congrFun (congrFun (hev t (conjPolynomial c (x : L))) p.1) p.2
        rw [conjPolynomial_eval] at this
        exact this
    · rw [Set.mem_singleton_iff.1 hf]
      refine ⟨C (((x : L) : GL n k) : Matrix n n k).det⁻¹, ?_, fun t => ?_⟩
      · exact eval_C.trans (congrArg _ (det_limit c x).symm)
      · have h : ∀ g y : GL n k, GeneralLinearGroup.det (g * y * g⁻¹) =
            GeneralLinearGroup.det y := fun g y => by
          rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
        have h2 := h c.conj⁻¹ ((x : L) : GL n k)
        rw [inv_inv] at h2
        refine eval_C.trans (congrArg _ ?_)
        rw [← val_det_apply, ← val_det_apply, h, h, h2]
  | algebraMap r => exact ⟨C r, by simp, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, hp, hp'⟩ := hf
    obtain ⟨q, hq, hq'⟩ := hg
    exact ⟨p + q, by simp [hp, hq], fun t => by simp [hp', hq']⟩
  | mul f g _ _ hf hg =>
    obtain ⟨p, hp, hp'⟩ := hf
    obtain ⟨q, hq, hq'⟩ := hg
    exact ⟨p * q, by simp [hp, hq], fun t => by simp [hp', hq']⟩

/-- The limit lies in `L`, since `L` is Zariski closed. -/
theorem limit_mem (hL : IsClosed[LinearAlgebraicGroup.zariskiTopology n k] (L : Set (GL n k)))
    (x : c.parabolic) : limit c x ∈ L := by
  obtain ⟨S, hS⟩ := (AlgebraicSet.isClosed_iff _ _).1 hL
  change limit c x ∈ (L : Set (GL n k))
  rw [hS]
  intro f hf
  obtain ⟨p, hp, hp'⟩ := exists_polynomial c x f.2
  have h0 : p = 0 := by
    refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : k)).infinite_compl.mono ?_)
    intro a ha
    change eval a _ = eval a _
    have hm : ((value c (Units.mk0 a ha) * x * (value c (Units.mk0 a ha))⁻¹ : L) : GL n k) ∈
        (L : Set (GL n k)) := Subtype.property _
    rw [hS] at hm
    rw [eval_zero, ← Units.val_mk0 ha, hp']
    exact hm f hf
  rw [← hp, h0, eval_zero]

/-- The projection `P(λ) → M(λ)`, `x ↦ lim_{t → 0} λ(t) x λ(t)⁻¹`, of the parabolic subgroup `P(λ)`
of a cocharacter `λ` of a linear algebraic group `L ≤ GL_n(k)` to its Levi subgroup `M(λ)`. It is the
identity on `M(λ)`, and its kernel is the unipotent radical of `P(λ)` when `L` is reductive.

See more: agkrrv-restricted-variation p.51 -/
def leviProjection (hL : IsClosed[LinearAlgebraicGroup.zariskiTopology n k] (L : Set (GL n k))) :
    c.parabolic →* c.levi :=
  ((limit c).codRestrict L (limit_mem c hL)).codRestrict c.levi fun x => by
    refine Subgroup.mem_centralizer_iff.2 ?_
    rintro _ ⟨t, rfl⟩
    apply Subtype.ext
    apply Units.ext
    have h := diagonal_mul_weightBlocks c.weight (fun m => ((t ^ m : kˣ) : k))
      ((c.conj⁻¹ * (x : L) * c.conj : GL n k) : Matrix n n k)
    change ((c.conj * diagonalPow c.weight t * c.conj⁻¹ : GL n k) : Matrix n n k) * limit c x =
      limit c x * ((c.conj * diagonalPow c.weight t * c.conj⁻¹ : GL n k) : Matrix n n k)
    have hd : (diagonalPow c.weight t : Matrix n n k) =
      diagonal ((fun m => ((t ^ m : kˣ) : k)) ∘ c.weight) := coe_diagonalPow _ _
    rw [coe_limit, Units.val_mul, Units.val_mul, hd]
    simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]
    rw [← Matrix.mul_assoc (diagonal _) (weightBlocks _ _), h, Matrix.mul_assoc]

end Cocharacter

end ComplementaryLemmas
