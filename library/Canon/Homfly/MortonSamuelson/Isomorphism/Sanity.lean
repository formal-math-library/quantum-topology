/-
Tests for the isomorphism of Morton and Samuelson.
-/
import Canon.Homfly.MortonSamuelson.Isomorphism
import Canon.Homfly.MortonSamuelson.Sanity
import Canon.Lemmas.Homfly.FramedSkein.Spanning.CoefficientRing

/-!
# Tests for `Homfly.TorusAlgebra.mortonSamuelsonIso`

* It takes `P_x` to `w_x`, commutes with the actions of `SL₂(ℤ)`, and an element has class `n`
  exactly when its image has degree `n`.
* It is the only algebra homomorphism with these values on the `P_x`, and the only one with values
  `c_d w_x` for scalars `c_d` with `c₁ ≠ 0` which depend on the greatest common divisor `d`; followed
  by a matrix of `SL₂(ℤ)` other than the identity it is another map.
* No isomorphism has these values if `s` is a root of unity.
* Over the ring of the source it restricts to an isomorphism from the skein algebra with these
  coefficients to the algebra which the `w_x` generate.
* The curve winding twice along a slope has the value `((s + s⁻¹) w_(2x) + (s - s⁻¹) w_x²) / 2`.
* The commutators of the elliptic Hall algebra give those of curves on the torus.
-/

noncomputable section

namespace Homfly.TorusAlgebra

open EllipticHall Matrix

variable {K : Type} [Field K]
  [Algebra (MvPolynomial (Fin 2) ℚ) K] [FaithfulSMul (MvPolynomial (Fin 2) ℚ) K]
  (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
  (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1))

/-- Every `x ≠ 0` has its `P_x`, which goes to the renormalised generator `w_x`. -/
theorem mortonSamuelsonIso_slopePowerSum {x : ℤ × ℤ} (hx : x ≠ 0) :
    ∃! P : TorusAlgebra v s, IsSlopePowerSum v s x P ∧
      mortonSamuelsonIso s v hs hv P = DiagonalAlgebra.w s ⟨x, hx⟩ := by
  have := SkeinStructure.charZero_of_algebra_mvPolynomial K
  obtain ⟨⟨P, hP⟩, h⟩ := (FurtherTheory.existsUnique_algEquiv_w_of_pow_ne_one (v := v)
    (SkeinStructure.pow_two_mul_ne_one fun _ =>
      SkeinStructure.zpow_parameter_ne_one hs)).choose_spec.1.1 x hx
  exact ⟨P, ⟨hP, h P hP⟩, fun Q hQ => hQ.1.unique v s hP⟩

/-- An element `P_x` goes to the renormalised generator `w_x`. -/
theorem IsSlopePowerSum.mortonSamuelsonIso_eq {x : ℤ × ℤ} {P : TorusAlgebra v s}
    (hP : IsSlopePowerSum v s x P) :
    mortonSamuelsonIso s v hs hv P = DiagonalAlgebra.w s ⟨x, ne_zero_of_isSlopePowerSum hP⟩ := by
  obtain ⟨Q, hQ, -⟩ := mortonSamuelsonIso_slopePowerSum s v hs hv (ne_zero_of_isSlopePowerSum hP)
  exact (congrArg (mortonSamuelsonIso s v hs hv) (hP.unique v s hQ.1)).trans hQ.2

/-- **A matrix may be applied before or after.** -/
theorem mortonSamuelsonIso_mappingClassMap (γ : SpecialLinearGroup (Fin 2) ℤ)
    (P : TorusAlgebra v s) : mortonSamuelsonIso s v hs hv (mappingClassMap _ _ _ γ P) =
      DiagonalAlgebra.slAction s γ (mortonSamuelsonIso s v hs hv P) :=
  have := SkeinStructure.charZero_of_algebra_mvPolynomial K
  (FurtherTheory.existsUnique_algEquiv_w_of_pow_ne_one (v := v)
    (SkeinStructure.pow_two_mul_ne_one fun _ =>
      SkeinStructure.zpow_parameter_ne_one hs)).choose_spec.1.2.1 γ P

/-- The image of `P` has degree `n` exactly when `P` is a combination of links of class `n`. -/
theorem mortonSamuelsonIso_mem_gradedPiece_iff (n : ℤ × ℤ) (P : TorusAlgebra v s) :
    mortonSamuelsonIso s v hs hv P ∈ DiagonalAlgebra.gradedPiece s n ↔
      P ∈ gradedPiece v s n := by
  have := SkeinStructure.charZero_of_algebra_mvPolynomial K
  rw [← (FurtherTheory.existsUnique_algEquiv_w_of_pow_ne_one (v := v)
    (SkeinStructure.pow_two_mul_ne_one fun _ =>
      SkeinStructure.zpow_parameter_ne_one hs)).choose_spec.1.2.2 n]
  exact ⟨fun ⟨Q, hQ, e⟩ => (mortonSamuelsonIso s v hs hv).injective e ▸ hQ, fun hP => ⟨P, hP, rfl⟩⟩

/-- **It is the only algebra homomorphism sending every `P_x` to `w_x`.** -/
theorem eq_mortonSamuelsonIso (Ψ : TorusAlgebra v s →ₐ[K] DiagonalAlgebra s)
    (hΨ : ∀ (x : ℤ × ℤ) (hx : x ≠ 0) (P : TorusAlgebra v s), IsSlopePowerSum v s x P →
      Ψ P = DiagonalAlgebra.w s ⟨x, hx⟩) : Ψ = mortonSamuelsonIso s v hs hv := by
  have := SkeinStructure.charZero_of_algebra_mvPolynomial K
  have hs' : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := fun n hn => SkeinStructure.zpow_parameter_ne_one hs hn
  have h : AlgHom.equalizer Ψ (mortonSamuelsonIso s v hs hv : TorusAlgebra v s →ₐ[K] _) = ⊤ :=
    eq_top_of_isSlopePowerSum_mem (SkeinStructure.pow_two_mul_ne_one hs') fun x P hP =>
      (hΨ x _ P hP).trans (hP.mortonSamuelsonIso_eq s v hs hv).symm
  exact AlgHom.ext fun P => (h.ge trivial : P ∈ AlgHom.equalizer _ _)

/-- Followed by the action of a matrix it stays the same for the identity matrix alone. -/
theorem mortonSamuelsonIso_trans_slAction_iff (γ : SpecialLinearGroup (Fin 2) ℤ) :
    (mortonSamuelsonIso s v hs hv).trans (DiagonalAlgebra.slAction s γ) =
      mortonSamuelsonIso s v hs hv ↔ γ = 1 := by
  have hs' : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := fun n hn => SkeinStructure.zpow_parameter_ne_one hs hn
  refine ⟨fun h => ?_, fun h => AlgEquiv.ext fun P => ?_⟩
  · have e : ∀ x : Index, moveVec γ x = x := fun x => by
      obtain ⟨P, hP, -⟩ := mortonSamuelsonIso_slopePowerSum s v hs hv x.2
      have h1 := DFunLike.congr_fun h P
      rw [AlgEquiv.trans_apply, hP.2, DiagonalAlgebra.slAction_w] at h1
      exact congrArg Subtype.val ((DiagonalAlgebra.w_injective_of_ne_zero s fun n hn =>
        qDiff_ne_zero s hs' (by omega)).1 h1)
    have e1 := e ⟨(1, 0), by decide⟩
    have e2 := e ⟨(0, 1), by decide⟩
    simp only [moveVec, mul_one, mul_zero, add_zero, zero_add, Prod.mk.injEq] at e1 e2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e1, e2]
  · rw [AlgEquiv.trans_apply, ← mortonSamuelsonIso_mappingClassMap, h, mappingClassMap_one]

/-- The commutator of the curves along the two axes goes to `(s - s⁻¹) w_(1,1)`. -/
theorem mortonSamuelsonIso_commutator {P Q : TorusAlgebra v s}
    (hP : IsSlopePowerSum v s (1, 0) P) (hQ : IsSlopePowerSum v s (0, 1) Q) :
    mortonSamuelsonIso s v hs hv (P * Q - Q * P) =
      ((s : K) - (s : K)⁻¹) • DiagonalAlgebra.w s ⟨(1, 1), by decide⟩ := by
  rw [map_sub, map_mul, map_mul, hP.mortonSamuelsonIso_eq s v hs hv,
    hQ.mortonSamuelsonIso_eq s v hs hv]
  exact DiagonalAlgebra.w_commutator_basic s

/-- **The value of a curve that is no `P_x`.**  The curve winding twice along the slope `x`, with
one positive crossing, goes to `((s + s⁻¹) w_(2x) + (s - s⁻¹) w_x²) / 2`. -/
theorem two_smul_mortonSamuelsonIso_winding (γ : SpecialLinearGroup (Fin 2) ℤ) {x y : Index}
    (hx : (x : ℤ × ℤ) = (γ 0 0, γ 1 0)) (hy : (y : ℤ × ℤ) = (2 * γ 0 0, 2 * γ 1 0)) :
    (2 : K) • mortonSamuelsonIso s v hs hv
        (decorate _ _ _ γ (FramedAnnulus.closure _ _ _ [((0 : Fin (2 - 1)), true)])) =
      ((s : K) + ↑s⁻¹) • DiagonalAlgebra.w s y +
        ((s : K) - ↑s⁻¹) • (DiagonalAlgebra.w s x * DiagonalAlgebra.w s x) := by
  have hs' : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := fun n hn => SkeinStructure.zpow_parameter_ne_one hs hn
  have hj := SkeinStructure.pow_two_mul_ne_one hs'
  obtain ⟨x, hx0⟩ := x
  obtain ⟨y, hy0⟩ := y
  have h1 : IsSlopePowerSum v s x (decorate _ _ _ γ (FramedAnnulus.powerSum v s 1)) :=
    ⟨fun j h _ => hj j h, γ, 1, one_pos, by simpa using hx, rfl⟩
  have h2 : IsSlopePowerSum v s y (decorate _ _ _ γ (FramedAnnulus.powerSum v s 2)) :=
    ⟨fun j h _ => hj j h, γ, 2, two_pos, by simpa using hy, rfl⟩
  have hc : (s : K) + ↑s⁻¹ ≠ 0 := fun h => by
    refine hj 2 two_pos ?_
    have h3 : (s : K) * s = -1 := by
      have h4 := congrArg (fun a => a * (s : K)) h
      simp only [add_mul, zero_mul, Units.inv_mul] at h4
      exact eq_neg_of_add_eq_zero_left h4
    rw [show (s : K) ^ (2 * 2) = s * s * (s * s) by ring, h3]
    norm_num
  have h := congrArg (fun a => mortonSamuelsonIso s v hs hv (decorate _ _ _ γ a))
    (FramedAnnulus.powerSum_two_recursion v s hc)
  simp only [map_smul, map_sub] at h
  rw [← h1.mortonSamuelsonIso_eq s v hs hv, ← h2.mortonSamuelsonIso_eq s v hs hv, ← map_mul]
  erw [h, ← (decorate_mul _ _ _ γ _ _).2, sub_add_cancel]

end Homfly.TorusAlgebra

namespace Supplements.MortonSamuelson

open Homfly Homfly.TorusAlgebra EllipticHall Matrix
open scoped Manifold

/-- No map takes a `P_x` to every `w_x` if `s` is a root of unity: some `x` has no `P_x`. -/
theorem not_forall_exists_isSlopePowerSum {K : Type} [Field K] (v s : Kˣ) {j : ℕ} (hj : 0 < j)
    (h : (s : K) ^ (2 * j) = 1) (Φ : TorusAlgebra v s → DiagonalAlgebra s) :
    ¬ ∀ x : Index, ∃ P, IsSlopePowerSum v s x P ∧ Φ P = DiagonalAlgebra.w s x := fun H => by
  obtain ⟨P, hP, -⟩ := H ⟨(j, 0), by simp [Prod.ext_iff, hj.ne']⟩
  exact hP.1 j hj (by simp) h

variable {K : Type} [Field K]
  [Algebra (MvPolynomial (Fin 2) ℚ) K] [FaithfulSMul (MvPolynomial (Fin 2) ℚ) K]
  (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
  (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1))

/-- **The renormalisation is forced.**  A homomorphism which multiplies every `w_x` by a scalar that
depends on the greatest common divisor alone, not zero at `1`, is the isomorphism.  So neither
`q^(1/2) = -s⁻¹`, which gives `(-1)^d w_x`, nor `q^(1/2) = s`, which gives `-w_x`, will do. -/
theorem eq_mortonSamuelsonIso_of_smul (Ψ : TorusAlgebra v s →ₐ[K] DiagonalAlgebra s) (c : ℕ → K)
    (hc : c 1 ≠ 0) (hΨ : ∀ (x : ℤ × ℤ) (hx : x ≠ 0) (P : TorusAlgebra v s),
      IsSlopePowerSum v s x P → Ψ P = c (Int.gcd x.1 x.2) • DiagonalAlgebra.w s ⟨x, hx⟩) :
    Ψ = mortonSamuelsonIso s v hs hv := by
  have hs' : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := fun n hn => SkeinStructure.zpow_parameter_ne_one hs hn
  have key : ∀ k : ℕ, 0 < k → c k = c 1 * c 1 := fun k hk => by
    have hk0 : ((0, (k : ℤ)) : ℤ × ℤ) ≠ 0 := fun h => hk.ne' (by simpa using h)
    obtain ⟨P, ⟨hP, eP⟩, -⟩ := mortonSamuelsonIso_slopePowerSum s v hs hv (x := (1, 0)) (by simp)
    obtain ⟨Q, ⟨hQ, eQ⟩, -⟩ := mortonSamuelsonIso_slopePowerSum s v hs hv (x := (-1, k)) (by simp)
    obtain ⟨S, ⟨hS, eS⟩, -⟩ := mortonSamuelsonIso_slopePowerSum s v hs hv hk0
    have h := (hP.commutator hs' hQ).2 S (by simpa using hS)
    have h1 := congrArg Ψ h
    have h2 := congrArg (mortonSamuelsonIso s v hs hv) h
    rw [map_sub, map_mul, map_mul, map_smul] at h1 h2
    rw [hΨ _ (by simp) P hP, hΨ _ (by simp) Q hQ, hΨ _ hk0 S hS] at h1
    rw [eP, eQ, eS] at h2
    have hg : Int.gcd 0 (k : ℤ) = k := by simp
    simp only [Int.gcd_one_left, Int.neg_gcd, hg, smul_mul_smul_comm, ← smul_sub, h2] at h1
    rw [smul_comm, ← sub_eq_zero, ← smul_sub, ← sub_smul, smul_smul, smul_eq_zero] at h1
    obtain ⟨φ, hφ, -⟩ := DiagonalAlgebra.exists_representation_w s fun n hn =>
      qDiff_ne_zero s hs' (by omega)
    refine (sub_eq_zero.1 ((mul_eq_zero.1 (h1.resolve_right fun h0 => ?_)).resolve_left ?_)).symm
    · exact torusShift_ne_zero s _ ((hφ _).symm.trans ((congrArg φ h0).trans (map_zero φ)))
    · simpa [qDiff] using qDiff_ne_zero s hs' (show (k : ℤ) ≠ 0 by omega)
  have h1 : c 1 = 1 := mul_left_cancel₀ hc (by rw [mul_one, ← key 1 one_pos])
  refine eq_mortonSamuelsonIso s v hs hv Ψ fun x hx P hP => ?_
  rw [hΨ x hx P hP, key _ (show 0 < Int.gcd x.1 x.2 from deg_pos hx), h1, mul_one, one_smul]

/-- **The ring of the source.**  Let `A` be a subring of `K` which contains the rational numbers,
`v`, `s`, their inverses and the inverses of all `s^k - s^(-k)`.  The isomorphism restricts to one
from the skein algebra with coefficients in `A` to the algebra over `A` which the `w_x` generate. -/
theorem exists_algHom_mortonSamuelsonIso (A : Subring K) (hA : ∀ k : ℕ, (k : K)⁻¹ ∈ A)
    (hv₁ : (v : K) ∈ A) (hs₁ : (s : K) ∈ A) (hs₂ : (↑s⁻¹ : K) ∈ A)
    (hk : ∀ k : ℕ, ((s : K) ^ k - (↑s⁻¹ : K) ^ k)⁻¹ ∈ A) {a z δ : A} (ha : (a : K) = ↑v⁻¹)
    (hz : (z : K) = s - ↑s⁻¹) (hδ : (δ : K) = (↑v⁻¹ - v) / (s - ↑s⁻¹)) :
    ∃ F : FramedSkeinAlgebra Surface.torusOrientation a z δ →ₐ[A] DiagonalAlgebra s,
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × Circle) × ℝ)
        (hb : Skein.IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b),
        F (FramedSkein.mk _ _ _ _ b hb) =
          mortonSamuelsonIso s v hs hv (FramedSkein.mk _ _ _ _ b hb)) ∧
      Function.Injective F ∧ F.range = Algebra.adjoin A (Set.range (DiagonalAlgebra.w s)) := by
  have := SkeinStructure.charZero_of_algebra_mvPolynomial K
  have hs' : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := fun n hn => SkeinStructure.zpow_parameter_ne_one hs hn
  obtain ⟨E, hE, hinj, hrange⟩ := Supplements.exists_algHom_slopePowerSum
    (SkeinStructure.pow_two_mul_ne_one hs') A hA hv₁ hs₁ hs₂ hk ha hz hδ
  let Φ : TorusAlgebra v s →ₐ[A] DiagonalAlgebra s :=
    (mortonSamuelsonIso s v hs hv : TorusAlgebra v s →ₐ[K] DiagonalAlgebra s).restrictScalars A
  refine ⟨Φ.comp E, fun n b hb => congrArg Φ (hE n b hb),
    (mortonSamuelsonIso s v hs hv).injective.comp hinj, ?_⟩
  rw [AlgHom.range_comp, hrange, AlgHom.map_adjoin]
  refine congrArg _ (Set.ext fun y => ⟨?_, ?_⟩)
  · rintro ⟨P, ⟨x, hP⟩, rfl⟩
    exact ⟨_, (hP.mortonSamuelsonIso_eq s v hs hv).symm⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨P, ⟨hP, h⟩, -⟩ := mortonSamuelsonIso_slopePowerSum s v hs hv x.2
    exact ⟨P, ⟨x, hP⟩, h⟩

end Supplements.MortonSamuelson

end
