/-
Commuting isometries of hyperbolic 3-space.
-/
import Canon.Lemmas.DehnSurgeryCompleteness.AxisIsometry
import Canon.Lemmas.Hyperbolic.CentralCovolume
import Canon.Lemmas.Hyperbolic.CommutingPair

/-!
# Commuting isometries of hyperbolic 3-space

Two commuting isometries of hyperbolic 3-space keep the heights over some point at infinity, or they
keep a geodesic, and their squares are translations along it with rotations about it: the square of
one of them, if it is not the identity, is a Möbius transformation with one or two fixed points at
infinity, and the other one permutes these points.

## Main result

* `ComparisonTheorems.CompleteEnd.exists_forall_t_eq_or_axial`
-/

open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups

namespace ComparisonTheorems.CompleteEnd

/-- An isometry that commutes with a nontrivial map `z ↦ exp u * z` keeps the vertical geodesic. -/
theorem apply_z_eq_zero_of_commute {u : ℂ} (hu : Complex.exp u ≠ 1)
    {f : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hf : Commute f (moebius (affineMatrix u 0)))
    {p : UpperHalfSpace} (hp : p.z = 0) : (f p).z = 0 := by
  have h1 : affineMatrix u 0 • f p = f (affineMatrix u 0 • p) := (DFunLike.congr_fun hf.eq p).symm
  have h2 := cosh_dist_affineMatrix_smul u (f p)
  rw [h1, f.dist_eq, cosh_dist_affineMatrix_smul, hp, map_zero, zero_div, mul_zero, zero_add,
    add_right_inj, div_left_inj' (by positivity), right_eq_add, mul_eq_zero, div_eq_zero_iff,
    Complex.normSq_eq_zero, Complex.normSq_eq_zero, sub_eq_zero] at h2
  exact (h2.resolve_left hu).resolve_right (pow_pos (f p).t_pos 2).ne'

/-- The square of an isometry that keeps the vertical geodesic is a translation along this geodesic
with a rotation about it. -/
theorem exists_apply_apply_eq_axial {f : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hf : ∀ p : UpperHalfSpace, p.z = 0 → (f p).z = 0) : ∃ L, ∀ p, f (f p) = axial L p := by
  obtain ⟨-, ε, hεε, hε, -⟩ := exists_apply_axial_eq hf
  obtain ⟨K, hK⟩ := exists_moebius_eq_mul_self f
  obtain ⟨L, rfl⟩ := exists_eq_affineMatrix_of_commute (u := 1) one_pos K (by
    rw [← hK]
    refine IsometryEquiv.ext fun p => ?_
    have h1 : f (f (axial 1 p)) = axial 1 (f (f p)) := by rw [hε, hε, hεε]
    rw [axial_eq_affineMatrix_smul, axial_eq_affineMatrix_smul] at h1
    exact h1.symm)
  exact ⟨L, fun p => (DFunLike.congr_fun hK p).trans (axial_eq_affineMatrix_smul L p).symm⟩

/-- **Commuting isometries.** Two commuting isometries keep the heights over some point at infinity,
or their squares are translations along some geodesic with rotations about it. -/
theorem exists_forall_t_eq_or_axial {a b : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hab : Commute a b) :
    ∃ k : SL(2, ℂ), (∀ f ∈ ({a, b} : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)), ∀ q,
      (k⁻¹ • f q).t = (k⁻¹ • q).t) ∨
        ∀ f ∈ ({a, b} : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)), ∃ L, ∀ p,
          f (f (k • p)) = k • axial L p := by
  by_cases h : ∀ f ∈ ({a, b} : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)), f * f = 1
  · refine ⟨1, Or.inr fun f hf => ⟨0, fun p => ?_⟩⟩
    simp only [axial_eq_affineMatrix_smul, affineMatrix_zero_zero, one_smul]
    exact DFunLike.congr_fun (h f hf) p
  push Not at h
  obtain ⟨c, hc, hc1⟩ := h
  have hcf : ∀ f ∈ ({a, b} : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)), Commute f (c * c) := by
    rintro f (rfl | rfl) <;> rcases hc with rfl | rfl
    exacts [(Commute.refl _).mul_right (Commute.refl _), hab.mul_right hab,
      hab.symm.mul_right hab.symm, (Commute.refl _).mul_right (Commute.refl _)]
  obtain ⟨B, hB⟩ := exists_moebius_eq_mul_self c
  rw [hB] at hc1 hcf
  have hconj : ∀ {A : SL(2, ℂ)} {T f : UpperHalfSpace ≃ᵢ UpperHalfSpace},
      moebius B = moebius A * T * (moebius A)⁻¹ → Commute f (moebius B) →
        Commute ((moebius A)⁻¹ * f * moebius A) T := fun hA hf => conj_mul_eq_of_mul_eq hA hf
  by_cases htr : (B : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 ∨
      (B : Matrix (Fin 2) (Fin 2) ℂ).trace = -2
  · obtain ⟨A, hA⟩ := (exists_moebius_eq_conj_translation_iff B).2 ⟨hc1, htr⟩
    rw [moebius_affineMatrix_zero_one] at hA
    refine ⟨A, Or.inl fun f hf q => ?_⟩
    have h1 := apply_t_eq_of_commute_translation (hconj hA (hcf f hf)).eq (A⁻¹ • q)
    rw [← map_inv] at h1
    change (A⁻¹ • f (A • A⁻¹ • q)).t = _ at h1
    rwa [smul_inv_smul] at h1
  · obtain ⟨u, hu, A, hA⟩ : ∃ u, Complex.exp u ≠ 1 ∧ ∃ A,
        moebius B = moebius A * moebius (affineMatrix u 0) * (moebius A)⁻¹ := by
      by_cases hre : (B : Matrix (Fin 2) (Fin 2) ℂ).trace.im = 0 ∧
          |(B : Matrix (Fin 2) (Fin 2) ℂ).trace.re| ≤ 2
      · obtain ⟨θ, hθ, hA⟩ := (exists_moebius_eq_conj_rotation_iff B).2 ⟨hre.1,
          hre.2.lt_of_ne fun h2 => htr (((abs_eq zero_le_two).1 h2).imp
            (fun h3 => Complex.ext h3 hre.1) fun h3 => Complex.ext (by simpa using h3)
              (by simpa using hre.1))⟩
        exact ⟨_, hθ, hA⟩
      · obtain ⟨u, hu, hA⟩ := (exists_moebius_eq_conj_dilation_iff B).2 hre
        refine ⟨u, fun h1 => hu.ne' ?_, hA⟩
        rw [← Real.exp_eq_one_iff, ← Complex.norm_exp, h1, norm_one]
    refine ⟨A, Or.inr fun f hf => ?_⟩
    obtain ⟨L, hL⟩ := exists_apply_apply_eq_axial fun p hp =>
      apply_z_eq_zero_of_commute hu (hconj hA (hcf f hf)) hp
    refine ⟨L, fun p => ?_⟩
    rw [← hL, ← map_inv]
    show _ = A • A⁻¹ • f (A • A⁻¹ • f (A • p))
    rw [smul_inv_smul, smul_inv_smul]

end ComparisonTheorems.CompleteEnd
