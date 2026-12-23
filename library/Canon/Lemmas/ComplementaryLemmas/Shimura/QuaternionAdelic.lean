import Canon.Lemmas.ComplementaryLemmas.Shimura.FiniteAdeleComponents
import Canon.Lemmas.ComplementaryLemmas.Shimura.QuaternionSplit

/-!
# Quaternions over the finite adeles away from a prime

If `-1` is a sum of two squares of `ℓ`-adic integers for every prime `ℓ` other than `p`, then the
quaternions over the finite adeles away from `p` are the matrices of size two over them.
-/

noncomputable section

open CategoryTheory AlgebraicGroup IsDedekindDomain ComplementaryLemmas.FiniteAdeles
open scoped Quaternion

namespace ComplementaryLemmas.QuaternionGroup

section Idempotent

variable {R M : Type*} [CommRing R] [Ring M] [Algebra R M] {e : R} (he : e * e = e) {m m' : M}

include he

theorem idempotent_mul (h : e • (m * m') = e • (1 : M)) :
    (e • m + (1 - e) • 1) * (e • m' + (1 - e) • 1) = 1 := by
  have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h1 : (1 - e) * (1 - e) = 1 - e := by rw [sub_mul, one_mul, h0, sub_zero]
  rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, he, h, h0, mul_comm (1 - e) e, h0, h1, zero_smul, zero_smul, add_zero,
    zero_add, mul_one, ← add_smul, add_sub_cancel, one_smul]

/-- A unit of the part of an algebra on which an idempotent `e` is one, extended by one. -/
def idempotentUnit (h : e • (m * m') = e • (1 : M)) (h' : e • (m' * m) = e • (1 : M)) : Mˣ :=
  ⟨e • m + (1 - e) • 1, e • m' + (1 - e) • 1, idempotent_mul he h, idempotent_mul he h'⟩

end Idempotent

section Ring

variable {R : Type*} [CommRing R] {α β ε : R} (he : ε * ε = ε)
  (he' : ε * (α ^ 2 + β ^ 2 + 1) = 0)

include he he'

/-- The matrix of a unit of the quaternions over a ring in which `α² + β² = -1` after
multiplication by an idempotent `ε`. -/
theorem exists_generalLinear (y : ℍ[R]ˣ) : ∃ z : GL (Fin 2) R, ∀ (K : Type) [Field K]
    (π : R →+* K), π ε = 1 → z.1.map π = toMatrix (π α) (π β) (map π y.1) := by
  refine ⟨idempotentUnit he (m := toMatrix α β y.1) (m' := toMatrix α β y⁻¹.1) ?_ ?_,
    fun K _ π h => ?_⟩
  · rw [← smul_toMatrix_mul he', Units.mul_inv, toMatrix_one]
  · rw [← smul_toMatrix_mul he', Units.inv_mul, toMatrix_one]
  · rw [toMatrix_map]
    ext i j
    simp [idempotentUnit, h]

/-- The quaternion of an invertible matrix over a ring in which `α² + β² = -1` after multiplication
by an idempotent `ε`. -/
theorem exists_quaternionUnit {c : R} (hc : 2 * c = 1) (z : GL (Fin 2) R) :
    ∃ y : ℍ[R]ˣ, ∀ (K : Type) [Field K] (π : R →+* K), π ε = 1 →
      map π y.1 = ofMatrix (π α) (π β) (π c) (z.1.map π) := by
  refine ⟨idempotentUnit he (m := ofMatrix α β c z.1) (m' := ofMatrix α β c z⁻¹.1) ?_ ?_,
    fun K _ π h => ?_⟩
  · rw [← smul_ofMatrix_mul he' hc, Units.mul_inv, ofMatrix_one hc]
  · rw [← smul_ofMatrix_mul he' hc, Units.inv_mul, ofMatrix_one hc]
  · rw [ofMatrix_map]
    ext <;> simp [idempotentUnit, h]

end Ring

variable {p : ℕ}

/-- Families of units of the quaternions. -/
theorem isAdelicFamily_units (x : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ℍ[ℚ_[ℓ]]ˣ) :
    IsAdelicFamily (units ℚ) p x ↔ ∃ y : ℍ[FiniteAdeleRing ℤ ℚ]ˣ,
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p), Units.map (map (component ℓ)) y = x ℓ hℓ :=
  Iff.rfl

/-- Families of invertible matrices. -/
theorem isAdelicFamily_generalLinearFin
    (z : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → GL (Fin 2) ℚ_[ℓ]) :
    IsAdelicFamily (generalLinearFin 2) p z ↔ ∃ y : GL (Fin 2) (FiniteAdeleRing ℤ ℚ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p),
        Matrix.GeneralLinearGroup.map (component ℓ) y = z ℓ hℓ :=
  Iff.rfl

variable {a b : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℤ_[ℓ]}

theorem isAdelicFamily_iff (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → a ℓ ^ 2 + b ℓ ^ 2 = -1)
    (x : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ℍ[ℚ_[ℓ]]ˣ)
    (z : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → GL (Fin 2) ℚ_[ℓ])
    (hz : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p),
      (z ℓ hℓ).1 = toMatrix (a ℓ : ℚ_[ℓ]) (b ℓ) (x ℓ hℓ).1) :
    IsAdelicFamily (units ℚ) p x ↔ IsAdelicFamily (generalLinearFin 2) p z := by
  have h0 (x : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℤ_[ℓ]) :=
    exists_component_eq (fun ℓ _ => x ℓ) (.of_forall fun ℓ _ => PadicInt.norm_le_one _)
  obtain ⟨α, hα⟩ := h0 a
  obtain ⟨β, hβ⟩ := h0 b
  obtain ⟨ε, hε⟩ := h0 fun ℓ _ => if ℓ = p then 0 else 1
  have he : ε * ε = ε := ext_component fun ℓ _ => by
    rw [map_mul, hε]
    split_ifs <;> simp
  have he' : ε * (α ^ 2 + β ^ 2 + 1) = 0 := ext_component fun ℓ _ => by
    rw [map_mul, map_add, map_add, map_pow, map_pow, hε, hα, hβ, map_one, map_zero]
    split_ifs with hℓ
    · simp
    · have h1 := congrArg (Subtype.val : ℤ_[ℓ] → ℚ_[ℓ]) (h ℓ hℓ)
      push_cast at h1
      rw [h1]
      simp
  have h2 : (2 : FiniteAdeleRing ℤ ℚ) * algebraMap ℚ _ (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) 2, ← map_mul]
    norm_num
  have hε' (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) : component ℓ ε = 1 := by
    rw [hε, if_neg hℓ, PadicInt.coe_one]
  rw [isAdelicFamily_units, isAdelicFamily_generalLinearFin]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨y', h3⟩ := exists_generalLinear he he' y
    refine ⟨y', fun ℓ _ hℓ => Units.ext ((h3 ℚ_[ℓ] (component ℓ) (hε' ℓ hℓ)).trans ?_)⟩
    rw [hz, ← hy ℓ hℓ, hα, hβ]
    rfl
  · rintro ⟨y, hy⟩
    obtain ⟨y', h3⟩ := exists_quaternionUnit he he' h2 y
    refine ⟨y', fun ℓ _ hℓ => Units.ext ((h3 ℚ_[ℓ] (component ℓ) (hε' ℓ hℓ)).trans ?_)⟩
    have h4 : y.1.map (component ℓ) = (z ℓ hℓ).1 := congrArg Units.val (hy ℓ hℓ)
    have h5 : 2 * component ℓ (algebraMap ℚ _ (1 / 2)) = 1 := by
      rw [← map_ofNat (component ℓ) 2, ← map_mul, h2, map_one]
    have h6 : 1 * ((a ℓ : ℚ_[ℓ]) ^ 2 + (b ℓ : ℚ_[ℓ]) ^ 2 + 1) = 0 := by
      rw [← PadicInt.coe_pow, ← PadicInt.coe_pow, ← PadicInt.coe_add, h ℓ hℓ]
      simp
    rw [h4, hz, hα, hβ]
    simpa using smul_ofMatrix_toMatrix h6 h5 (x ℓ hℓ).1

end ComplementaryLemmas.QuaternionGroup
