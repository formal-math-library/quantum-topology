/-
Tests for the coefficient ring of the Homfly skein theory.
-/
import Canon.Homfly.CoefficientRing
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `Homfly.IsCoefficientRing`

* There is a coefficient ring, and any two receive each other by a unique map.
* The universal property: units `a`, `b`, `c` of any ring for which every `c^r - c^-r` is
  invertible are the images of `x`, `v`, `s` by exactly one homomorphism.
* Every `s^r - s^-r` is a unit, `x`, `v`, `s` satisfy no relation, and `v + 1` is not invertible.
* An involution inverts the three variables, and a trivial loop has exactly one value.
* A field of rational functions and the rationals with `x = v = s = 1` are no coefficient rings.
-/

noncomputable section

namespace Homfly.CoefficientRingSanity

open MvPolynomial

/-- The monoid that is inverted. -/
abbrev denominators : Submonoid (MvPolynomial (Fin 3) ℤ) :=
  Submonoid.closure (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℤ) ∪
    Set.range fun r : ℕ => (X 2 : MvPolynomial (Fin 3) ℤ) ^ (2 * (r + 1)) - 1)

/-- A variable in the localisation, as a unit. -/
def variableUnit (i : Fin 3) : (Localization denominators)ˣ :=
  (IsLocalization.map_units (Localization denominators)
    (⟨X i, Submonoid.subset_closure (Or.inl ⟨i, rfl⟩)⟩ : denominators)).unit

/-- The localisation is a coefficient ring. -/
theorem isCoefficientRing_localization :
    IsCoefficientRing (variableUnit 0) (variableUnit 1) (variableUnit 2) := by
  have e : eval₂Hom (Int.castRingHom (Localization denominators))
      ![((variableUnit 0 : (Localization denominators)ˣ) : Localization denominators),
        ((variableUnit 1 : (Localization denominators)ˣ) : Localization denominators),
        ((variableUnit 2 : (Localization denominators)ˣ) : Localization denominators)] =
      algebraMap (MvPolynomial (Fin 3) ℤ) (Localization denominators) := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
    fin_cases i <;> simp [variableUnit]
  unfold IsCoefficientRing
  let A : Algebra (MvPolynomial (Fin 3) ℤ) (Localization denominators) :=
    (eval₂Hom (Int.castRingHom (Localization denominators))
      ![((variableUnit 0 : (Localization denominators)ˣ) : Localization denominators),
        ((variableUnit 1 : (Localization denominators)ˣ) : Localization denominators),
        ((variableUnit 2 : (Localization denominators)ˣ) : Localization denominators)]).toAlgebra
  have hA : A = OreLocalization.instAlgebra :=
    Algebra.algebra_ext _ _ fun p => RingHom.congr_fun e p
  show @IsLocalization _ _ denominators (Localization denominators) _ A
  rw [hA]
  infer_instance

/-- There is a coefficient ring. -/
theorem exists_isCoefficientRing :
    ∃ (R : Type) (_ : CommRing R) (x v s : Rˣ), IsCoefficientRing x v s :=
  ⟨_, inferInstance, _, _, _, isCoefficientRing_localization⟩

/-- The map from the polynomials sends `X₀`, `X₁`, `X₂` to `x`, `v`, `s`. -/
theorem eval₂Hom_apply_X {R : Type*} [CommRing R] (x v s : R) :
    eval₂Hom (Int.castRingHom R) ![x, v, s] (X 0) = x ∧
      eval₂Hom (Int.castRingHom R) ![x, v, s] (X 1) = v ∧
        eval₂Hom (Int.castRingHom R) ![x, v, s] (X 2) = s := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

variable {R : Type*} [CommRing R] {x v s : Rˣ}

/-- Every `s^r - s^-r`, `r ≥ 1`, is a unit. -/
theorem isUnit_pow_sub (h : IsCoefficientRing x v s) {r : ℕ} (hr : 0 < r) :
    IsUnit ((s : R) ^ r - (↑s⁻¹ : R) ^ r) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  let _ : Algebra (MvPolynomial (Fin 3) ℤ) R :=
    (eval₂Hom (Int.castRingHom R) ![(x : R), (v : R), (s : R)]).toAlgebra
  have : IsLocalization denominators R := h
  have h1 : IsUnit (eval₂Hom (Int.castRingHom R) ![(x : R), (v : R), (s : R)]
      (X 2 ^ (2 * (m + 1)) - 1)) :=
    IsLocalization.map_units R
      (⟨_, Submonoid.subset_closure (Or.inr ⟨m, rfl⟩)⟩ : denominators)
  rw [map_sub, map_pow, map_one, (eval₂Hom_apply_X _ _ _).2.2] at h1
  have h2 : ((s : R) ^ (2 * (m + 1)) - 1) * (↑s⁻¹ : R) ^ (m + 1) =
      (s : R) ^ (m + 1) - (↑s⁻¹ : R) ^ (m + 1) := by
    rw [two_mul, pow_add, sub_mul, one_mul, mul_assoc, ← mul_pow, Units.mul_inv, one_pow,
      mul_one]
  exact h2 ▸ h1.mul (s⁻¹.isUnit.pow _)

/-- Units of any ring for which every `c^r - c^-r` is invertible are the images of `x`, `v`, `s`
by exactly one homomorphism. -/
theorem existsUnique_ringHom (h : IsCoefficientRing x v s) {S : Type*} [CommRing S] (a b c : Sˣ)
    (hc : ∀ r : ℕ, 0 < r → IsUnit ((c : S) ^ r - (↑c⁻¹ : S) ^ r)) :
    ∃! φ : R →+* S, φ x = a ∧ φ v = b ∧ φ s = c := by
  let _ : Algebra (MvPolynomial (Fin 3) ℤ) R :=
    (eval₂Hom (Int.castRingHom R) ![(x : R), (v : R), (s : R)]).toAlgebra
  have : IsLocalization denominators R := h
  let g : MvPolynomial (Fin 3) ℤ →+* S :=
    eval₂Hom (Int.castRingHom S) ![(a : S), (b : S), (c : S)]
  have hg : ∀ p : denominators, IsUnit (g p) := by
    rintro ⟨p, hp⟩
    change IsUnit (g p)
    induction hp using Submonoid.closure_induction with
    | mem p hp =>
      rcases hp with ⟨i, rfl⟩ | ⟨m, rfl⟩
      · fin_cases i <;> simp [g, a.isUnit, b.isUnit, c.isUnit]
      · have e : g (X 2 ^ (2 * (m + 1)) - 1) =
            ((c : S) ^ (m + 1) - (↑c⁻¹ : S) ^ (m + 1)) * (c : S) ^ (m + 1) := by
          rw [map_sub, map_pow, map_one, (eval₂Hom_apply_X _ _ _).2.2, sub_mul,
            ← mul_pow (↑c⁻¹ : S), Units.inv_mul, one_pow, ← pow_add, two_mul]
        rw [e]
        exact (hc _ m.succ_pos).mul (c.isUnit.pow _)
    | one => simp
    | mul p q _ _ hp hq => simpa using hp.mul hq
  have e0 : algebraMap (MvPolynomial (Fin 3) ℤ) R (X 0) = (x : R) := (eval₂Hom_apply_X _ _ _).1
  have e1 : algebraMap (MvPolynomial (Fin 3) ℤ) R (X 1) = (v : R) := (eval₂Hom_apply_X _ _ _).2.1
  have e2 : algebraMap (MvPolynomial (Fin 3) ℤ) R (X 2) = (s : R) := (eval₂Hom_apply_X _ _ _).2.2
  have g0 : g (X 0) = a := (eval₂Hom_apply_X _ _ _).1
  have g1 : g (X 1) = b := (eval₂Hom_apply_X _ _ _).2.1
  have g2 : g (X 2) = c := (eval₂Hom_apply_X _ _ _).2.2
  refine ⟨IsLocalization.lift hg, ⟨?_, ?_, ?_⟩, fun ψ ⟨h0, h1, h2⟩ => ?_⟩
  · rw [← e0, IsLocalization.lift_eq, g0]
  · rw [← e1, IsLocalization.lift_eq, g1]
  · rw [← e2, IsLocalization.lift_eq, g2]
  · refine IsLocalization.ringHom_ext denominators ?_
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.lift_eq]
    fin_cases i
    · exact (congrArg ψ e0).trans (h0.trans g0.symm)
    · exact (congrArg ψ e1).trans (h1.trans g1.symm)
    · exact (congrArg ψ e2).trans (h2.trans g2.symm)

/-- Two coefficient rings receive each other by maps that match the three variables, in one way. -/
theorem existsUnique_ringHom_coefficientRing (h : IsCoefficientRing x v s) {S : Type*}
    [CommRing S] {a b c : Sˣ} (h' : IsCoefficientRing a b c) :
    ∃! φ : R →+* S, φ x = a ∧ φ v = b ∧ φ s = c :=
  existsUnique_ringHom h a b c fun _ hr => isUnit_pow_sub h' hr

/-- There is an involution of the coefficient ring that inverts `x`, `v` and `s`; it sends
`s - s^-1` to its negative. -/
theorem exists_involution (h : IsCoefficientRing x v s) :
    ∃ φ : R →+* R, φ.comp φ = RingHom.id R ∧ φ x = ↑x⁻¹ ∧ φ v = ↑v⁻¹ ∧ φ s = ↑s⁻¹ ∧
      φ (s - ↑s⁻¹) = -(s - ↑s⁻¹) := by
  obtain ⟨φ, ⟨hx, hv, hs⟩, -⟩ := existsUnique_ringHom h x⁻¹ v⁻¹ s⁻¹ fun r hr => by
    simpa using (isUnit_pow_sub h hr).neg
  have hφ : ∀ {u : Rˣ}, φ u = ↑u⁻¹ → φ ↑u⁻¹ = u := fun {u} hu =>
    Units.mul_inv_eq_one.1 <| (congrArg (φ ↑u⁻¹ * ·) hu.symm).trans <| by
      rw [← map_mul, u.inv_mul, map_one]
  refine ⟨φ, (existsUnique_ringHom_coefficientRing h h).unique ⟨?_, ?_, ?_⟩ ⟨rfl, rfl, rfl⟩,
    hx, hv, hs, ?_⟩
  · rw [RingHom.comp_apply, hx, hφ hx]
  · rw [RingHom.comp_apply, hv, hφ hv]
  · rw [RingHom.comp_apply, hs, hφ hs]
  · rw [map_sub, hs, hφ hs, neg_sub]

/-- The value of a trivial loop: exactly one element has `v^-1 - v` as its product with
`s - s^-1`. -/
theorem existsUnique_loop (h : IsCoefficientRing x v s) :
    ∃! δ : R, δ * (s - ↑s⁻¹) = ↑v⁻¹ - v := by
  obtain ⟨u, hu⟩ : IsUnit ((s : R) - ↑s⁻¹) := by simpa using isUnit_pow_sub h one_pos
  rw [← hu]
  exact ⟨(↑v⁻¹ - v) * ↑u⁻¹, u.inv_mul_cancel_right _, fun δ hδ => (u.eq_mul_inv_iff_mul_eq).2 hδ⟩

/-- `x`, `v` and `s` satisfy no polynomial relation. -/
theorem eval₂Hom_injective (h : IsCoefficientRing x v s) :
    Function.Injective (eval₂Hom (Int.castRingHom R) ![(x : R), (v : R), (s : R)]) := by
  let _ : Algebra (MvPolynomial (Fin 3) ℤ) R :=
    (eval₂Hom (Int.castRingHom R) ![(x : R), (v : R), (s : R)]).toAlgebra
  have : IsLocalization denominators R := h
  refine IsLocalization.injective R (M := denominators) ?_
  rw [Submonoid.closure_le]
  rintro P (⟨i, rfl⟩ | ⟨r, rfl⟩) <;> refine mem_nonZeroDivisors_of_ne_zero ?_
  · exact X_ne_zero i
  · intro h0
    have h1 := congrArg (eval fun _ => (0 : ℤ)) h0
    simp at h1

/-- The unit `-1` of the rationals. -/
def minusOne : ℚˣ := -1

/-- The unit `2` of the rationals. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- `v + 1` is not invertible: only the `s^r - s^-r` and the variables are. -/
theorem not_isUnit_v_add_one (h : IsCoefficientRing x v s) : ¬ IsUnit ((v : R) + 1) := by
  obtain ⟨φ, ⟨-, hv, -⟩, -⟩ := existsUnique_ringHom h (1 : ℚˣ) minusOne two fun r hr =>
    isUnit_iff_ne_zero.2 <| by
      have h2 : (2 : ℚ)⁻¹ ^ r < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hr.ne'
      have h3 : (1 : ℚ) < 2 ^ r := one_lt_pow₀ (by norm_num) hr.ne'
      simp only [two, Units.val_mk0, Units.val_inv_eq_inv_val]
      linarith
  intro hu
  simpa [map_add, hv, minusOne] using hu.map φ

/-- The rationals with `x = v = s = 1` are no coefficient ring. -/
theorem not_isCoefficientRing_one : ¬ IsCoefficientRing (1 : ℚˣ) 1 1 := fun h => by
  simpa using isUnit_pow_sub h (r := 1) one_pos

/-- A field is no coefficient ring, whatever its three units are. -/
theorem not_isCoefficientRing_field {K : Type*} [Field K] (a b c : Kˣ) :
    ¬ IsCoefficientRing a b c := fun h => by
  refine not_isUnit_v_add_one h (isUnit_iff_ne_zero.2 fun h0 => ?_)
  have h1 : eval₂Hom (Int.castRingHom K) ![(a : K), (b : K), (c : K)] (X 1 + 1) =
      eval₂Hom (Int.castRingHom K) ![(a : K), (b : K), (c : K)] 0 := by
    simpa using h0
  have h2 := congrArg (eval fun _ => (0 : ℤ)) (eval₂Hom_injective h h1)
  simp at h2

end Homfly.CoefficientRingSanity

end
