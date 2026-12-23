import Canon.Algebra.Star.PositiveTrace
import Canon.Algebra.Star.TracialState
import Canon.Subfactor.ConditionalExpectation
import Mathlib.Algebra.Star.Prod
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Tests for faithful tracial states

The normalised trace of `M_n(ℂ)` is one and, on `ℂ`, the identity is the only one; the
unnormalised trace of `M₂(ℂ)` is not, a vector state of `M₂(ℂ)` and a weighted diagonal one are
no traces, and the first
coordinate of `ℂ × ℂ` is a tracial state that is not faithful; a faithful tracial state is
positive, faithful and Hermitian. On a von Neumann algebra it is the faithful tracial state
of `Subfactor.IsFaithfulTracialState`, the Hermitian law following there from positivity.
-/

namespace LinearMap.TracialStateSanity

open scoped ComplexOrder ComplexConjugate Matrix

/-- A faithful tracial state is a positive trace normalised at the unit. -/
theorem isFaithfulTracialState_iff {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {τ : A →ₗ[ℂ] ℂ} : IsFaithfulTracialState τ ↔ τ 1 = 1 ∧ IsPositiveTrace τ := by
  constructor
  · rintro ⟨h1, ht, hs, hp⟩
    exact ⟨h1, ⟨ht, hs, fun a ha => ht a (star a) ▸ hp a ha⟩⟩
  · rintro ⟨h1, ht, hs, hp⟩
    exact ⟨h1, ht, hs, fun a ha => (ht (star a) a).symm ▸ hp a ha⟩

/-- The normalised trace of a nonzero full matrix algebra is a faithful tracial state. -/
theorem normalizedTrace (n : ℕ) [NeZero n] :
    IsFaithfulTracialState ((n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ) := by
  have hn : (0 : ℂ) < (n : ℂ)⁻¹ := by
    have h : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n)))
    simpa using Complex.zero_lt_real.2 h
  refine isFaithfulTracialState_iff.2 ⟨?_, ⟨fun a b => ?_, fun a => ?_, fun a ha => ?_⟩⟩
  · simp
  · simp [Matrix.trace_mul_comm a b]
  · simp [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  · simp only [LinearMap.smul_apply, Matrix.traceLinearMap_apply, smul_eq_mul]
    exact mul_pos hn (lt_of_le_of_ne (Matrix.posSemidef_self_mul_conjTranspose a).trace_nonneg
      fun h => ha (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp h.symm))

/-- On `ℂ` the faithful tracial states are the identity alone. -/
theorem complex_iff (τ : ℂ →ₗ[ℂ] ℂ) : IsFaithfulTracialState τ ↔ τ = LinearMap.id := by
  refine ⟨fun h => LinearMap.ext_ring (by simpa using h.1), ?_⟩
  rintro rfl
  refine isFaithfulTracialState_iff.2 ⟨rfl, ⟨fun a b => mul_comm a b, fun a => rfl, fun a ha => ?_⟩⟩
  rw [LinearMap.id_apply, Complex.star_def, Complex.mul_conj]
  exact_mod_cast Complex.normSq_pos.mpr ha

/-- The unnormalised trace of `M₂(ℂ)` is not a state. -/
theorem not_trace : ¬ IsFaithfulTracialState (Matrix.traceLinearMap (Fin 2) ℂ ℂ) := fun h => by
  have := h.1
  norm_num at this

/-- The vector state `M ↦ M₀₀` of `M₂(ℂ)` is not a trace. -/
theorem not_vectorState :
    ¬ IsFaithfulTracialState (Matrix.entryLinearMap ℂ ℂ (0 : Fin 2) (0 : Fin 2)) := fun h => by
  have := h.2.1 !![0, 1; 0, 0] !![0, 0; 1, 0]
  simp at this

/-- The state `a ↦ a₀₀ / 3 + 2 a₁₁ / 3` of `M₂(ℂ)` is Hermitian, positive and faithful, and no
trace. -/
theorem not_weightedDiagonal :
    ¬ IsFaithfulTracialState ((3 : ℂ)⁻¹ • Matrix.entryLinearMap ℂ ℂ (0 : Fin 2) (0 : Fin 2) +
      (2 / 3 : ℂ) • Matrix.entryLinearMap ℂ ℂ (1 : Fin 2) (1 : Fin 2)) := fun h => by
  have := h.2.1 !![0, 1; 0, 0] !![0, 0; 1, 0]
  simp at this
  norm_num at this

/-- The first coordinate of `ℂ × ℂ` is a tracial state that is not faithful. -/
theorem not_fst : ¬ IsFaithfulTracialState (LinearMap.fst ℂ ℂ ℂ) := fun h => by
  have := h.2.2.2 (0, 1) (by simp)
  simp at this

/-- A functional on the operators restricts to a faithful tracial state of the `*`-algebra of a
von Neumann algebra exactly when it is one in the sense of
`Subfactor.IsFaithfulTracialState`. -/
theorem subfactor_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (σ : (H →L[ℂ] H) → ℂ) :
    Subfactor.IsFaithfulTracialState M σ ↔
      ∃ τ : M.toStarSubalgebra →ₗ[ℂ] ℂ, IsFaithfulTracialState τ ∧ ∀ x, σ x.1 = τ x := by
  constructor
  · rintro ⟨hadd, hsmul, h1, htr, hpos⟩
    let τ : M.toStarSubalgebra →ₗ[ℂ] ℂ :=
      { toFun := fun x => σ x.1
        map_add' := fun x y => hadd _ x.2 _ y.2
        map_smul' := fun c x => hsmul c _ x.2 }
    have him : ∀ b : M.toStarSubalgebra, (τ (star b * b)).im = 0 := fun b => by
      rcases eq_or_ne b 0 with rfl | hb
      · simp
      · obtain ⟨r, -, hr⟩ := hpos b.1 b.2 fun h => hb (Subtype.ext h)
        rw [show τ (star b * b) = r from hr, Complex.ofReal_im]
    refine ⟨τ, isFaithfulTracialState_iff.2 ⟨h1, ⟨fun a b => htr _ a.2 _ b.2, fun a => ?_, fun a ha => ?_⟩⟩,
      fun _ => rfl⟩
    · have e1 := him (a + 1)
      have e2 := him (a + Complex.I • 1)
      have e0 := him a
      have h1' : τ 1 = 1 := h1
      simp only [star_add, star_smul, star_one, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one, map_add, map_smul, smul_eq_mul, Complex.add_im, Complex.mul_im, h1'] at e1 e2
      simp at e1 e2
      apply Complex.ext <;> simp <;> linarith
    · obtain ⟨r, hr, hτ⟩ := hpos a.1 a.2 fun h => ha (Subtype.ext h)
      rw [show τ (a * star a) = σ (star a.1 * a.1) from htr _ a.2 _ (star a).2, hτ]
      exact_mod_cast hr
  · rintro ⟨τ, hτ, hσ⟩
    refine ⟨fun x hx y hy => ?_, fun c x hx => ?_, ?_, fun x hx y hy => ?_, fun x hx h0 => ?_⟩
    · exact (hσ (⟨x, hx⟩ + ⟨y, hy⟩)).trans ((map_add τ _ _).trans (by rw [← hσ ⟨x, hx⟩, ← hσ ⟨y, hy⟩]))
    · exact (hσ (c • ⟨x, hx⟩)).trans ((map_smul τ _ _).trans (by rw [← hσ ⟨x, hx⟩, smul_eq_mul]))
    · exact (hσ 1).trans hτ.1
    · exact (hσ (⟨x, hx⟩ * ⟨y, hy⟩)).trans ((hτ.2.1 _ _).trans (hσ (⟨y, hy⟩ * ⟨x, hx⟩)).symm)
    · let a : M.toStarSubalgebra := ⟨x, hx⟩
      have hp : 0 < τ (star a * a) := hτ.2.2.2 a fun h => h0 (congrArg Subtype.val h)
      obtain ⟨hre, him⟩ := Complex.lt_def.1 hp
      exact ⟨_, hre, (hσ (star a * a)).trans (Complex.ext rfl (by simpa using him.symm))⟩

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {τ : A →ₗ[ℂ] ℂ}

/-- It is normalised, nonnegative on every `star a * a` and faithful, in the usual left form. -/
theorem positive_and_faithful (h : IsFaithfulTracialState τ) :
    τ 1 = 1 ∧ (∀ a b, τ (a * b) = τ (b * a)) ∧ ∀ a, 0 ≤ (τ (star a * a)).re ∧
      (τ (star a * a)).im = 0 ∧ (τ (star a * a) = 0 → a = 0) := by
  refine ⟨h.1, h.2.1, fun a => ?_⟩
  by_cases ha : a = 0
  · simp [ha]
  have hp : 0 < τ (star a * a) := h.2.2.2 a ha
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 hp.le
  exact ⟨hre, him.symm, fun h0 => absurd h0 hp.ne'⟩

/-- It sends adjoints to conjugates. -/
theorem map_star (h : IsFaithfulTracialState τ) (a : A) : τ (star a) = conj (τ a) :=
  h.2.2.1 a

/-- The star of the algebra is then conjugate-linear, though the definition does not ask it. -/
theorem star_smul_of (h : IsFaithfulTracialState τ) (c : ℂ) (a : A) :
    star (c • a) = conj c • star a := by
  have key : ∀ x, τ (x * star (c • a)) = conj c * τ (x * star a) := fun x => by
    rw [← star_star x, ← star_mul, ← star_mul, map_star h, map_star h, smul_mul_assoc, map_smul,
      smul_eq_mul, map_mul]
  refine sub_eq_zero.1 (((positive_and_faithful h).2.2 _).2.2 ?_)
  rw [mul_sub, mul_smul_comm, map_sub, key, map_smul, smul_eq_mul, sub_self]

end LinearMap.TracialStateSanity
