/-
Isometries of hyperbolic 3-space that keep a geodesic.
-/
import Canon.Hyperbolic.ComplexLength
import Canon.Lemmas.Hyperbolic.CuspTubeLift
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Hyperbolic.ThickTriangulation.Frames

/-!
# Isometries that keep a geodesic

An isometry of hyperbolic 3-space that maps a geodesic onto itself normalises the group of the
translations along the geodesic and the rotations about it, which is a copy of `ℂ`. It acts on this
copy by one of the maps `c`, `conj c`, `-c` and `-conj c`, and in the first case it lies in the
group.

## Main result

* `ComparisonTheorems.CompleteEnd.exists_apply_axial_eq`
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Hyperbolic.ThickTriangulation
open scoped MatrixGroups ComplexConjugate

noncomputable section

namespace ComparisonTheorems.CompleteEnd

/-- A matrix that maps the vertical geodesic into itself is diagonal or antidiagonal. -/
theorem isAxial_of_forall_smul_z_eq_zero {A : SL(2, ℂ)}
    (h : ∀ p : UpperHalfSpace, p.z = 0 → (A • p).z = 0) : IsAxial A := by
  have ht : ∀ t : ℝ, 0 < t →
      A 0 1 * conj (A 1 1) + A 0 0 * conj (A 1 0) * (t : ℂ) ^ 2 = 0 := fun t ht => by
    have h1 := h (UpperHalfSpace.mk 0 t ht) rfl
    rw [smul_z_eq, div_eq_zero_iff, Complex.ofReal_eq_zero] at h1
    refine h1.elim (fun h1 => by simpa using h1) fun h1 => absurd h1 fun h2 => ?_
    have h3 := (A • UpperHalfSpace.mk 0 t ht).t_pos
    rw [smul_t_eq, h2, div_zero] at h3
    exact h3.false
  have h1 := ht 1 one_pos
  have h2 := ht 2 two_pos
  have hac : A 0 0 * A 1 0 = 0 := by
    have h3 : A 0 0 * conj (A 1 0) = 0 := by
      push_cast at h1 h2
      linear_combination (h2 - h1) / 3
    simpa using h3
  have hbd : A 0 1 * A 1 1 = 0 := by
    have h3 : A 0 1 * conj (A 1 1) = 0 := by
      have h4 : A 0 0 * conj (A 1 0) = 0 := by simpa using hac
      rw [h4] at h1
      simpa using h1
    simpa using h3
  have hd := HalfSpaceAux.det_entries A
  rcases mul_eq_zero.1 hac with h3 | h3
  · refine Or.inr ⟨h3, (mul_eq_zero.1 hbd).resolve_left fun h4 => ?_⟩
    rw [h3, h4] at hd
    simp at hd
  · refine Or.inl ⟨(mul_eq_zero.1 hbd).resolve_right fun h4 => ?_, h3⟩
    rw [h3, h4] at hd
    simp at hd

/-- A matrix that maps the vertical geodesic onto itself is a translation along this geodesic with a
rotation about it, or it inverts all such isometries. -/
theorem exists_smul_eq_axial_or {A : SL(2, ℂ)} (h : IsAxial A) :
    (∃ L, ∀ p : UpperHalfSpace, A • p = axial L p) ∨
      ∀ (c : ℂ) (p : UpperHalfSpace), A • axial c p = axial (-c) (A • p) := by
  have hd := HalfSpaceAux.det_entries A
  rcases h with ⟨h01, h10⟩ | ⟨h00, h11⟩
  · rw [h01, zero_mul, sub_zero] at hd
    have h0 : A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
    refine Or.inl ⟨2 * Complex.log (A 0 0), fun p => ?_⟩
    rw [axial_eq_affineMatrix_smul]
    congr 1
    refine Jorgensen.ext_two ?_ ?_ ?_ ?_
    · show _ = Complex.exp (2 * Complex.log (A 0 0) / 2)
      rw [mul_div_cancel_left₀ _ two_ne_zero, Complex.exp_log h0]
    · show _ = 0 * Complex.exp _
      rw [h01, zero_mul]
    · exact h10
    · show _ = Complex.exp (-(2 * Complex.log (A 0 0) / 2))
      rw [mul_div_cancel_left₀ _ two_ne_zero, Complex.exp_neg, Complex.exp_log h0,
        eq_inv_of_mul_eq_one_right hd]
  · refine Or.inr fun c p => ?_
    rw [axial_eq_affineMatrix_smul, axial_eq_affineMatrix_smul, ← mul_smul, ← mul_smul]
    congr 1
    refine Subtype.ext ?_
    rw [mul_affineMatrix_coe, affineMatrix_mul_coe, h00, h11]
    simp [mul_comm, neg_div]

/-- **Isometries that keep a geodesic.** An isometry that maps the vertical geodesic onto itself
keeps the ratio of the modulus of the complex coordinate to the height, which is a function of the
distance from this geodesic. It conjugates the translations along the geodesic and the rotations
about it by a linear involution of `ℂ`. Either the fixed points of this involution lie on a line, or
the isometry is itself such a translation with a rotation. -/
theorem exists_apply_axial_eq {f : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hf : ∀ p : UpperHalfSpace, p.z = 0 → (f p).z = 0) :
    (∀ p, radius (f p) = radius p) ∧ ∃ ε : ℂ →L[ℝ] ℂ, (∀ c, ε (ε c) = c) ∧
      (∀ c p, f (axial c p) = axial (ε c) (f p)) ∧
      ((∃ L, ∀ p, f p = axial L p) ∨ ∃ w : ℂ, ∀ c, ε c = c → ∃ x : ℝ, c = x * w) := by
  have hcomm : ∀ (L c : ℂ) (p : UpperHalfSpace), axial L (axial c p) = axial c (axial L p) :=
    fun L c p => UpperHalfSpace.ext (mul_left_comm _ _ _) (mul_left_comm _ _ _)
  have hr : ∀ c p, reflection (axial c p) = axial (conj c) (reflection p) := fun c p =>
    UpperHalfSpace.ext (by
      show conj (Complex.exp c * p.z) = Complex.exp (conj c) * conj p.z
      rw [map_mul, Complex.exp_conj]) (by
      show Real.exp c.re * p.t = Real.exp (conj c).re * p.t
      rw [Complex.conj_re])
  have hrr : ∀ p, radius (reflection p) = radius p := fun p => by
    rw [radius, reflection_apply_z, reflection_apply_t, Complex.norm_conj, radius]
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection f
  · have hA : IsAxial A := isAxial_of_forall_smul_z_eq_zero hf
    refine ⟨radius_smul_of_isAxial hA, ?_⟩
    rcases exists_smul_eq_axial_or hA with ⟨L, hL⟩ | h
    · refine ⟨ContinuousLinearMap.id ℝ ℂ, fun c => rfl, fun c p => ?_, Or.inl ⟨L, hL⟩⟩
      exact (hL _).trans ((hcomm L c p).trans (congrArg (axial c) (hL p).symm))
    · refine ⟨-ContinuousLinearMap.id ℝ ℂ, fun c => neg_neg c, h, Or.inr ⟨0, fun c hc => ⟨0, ?_⟩⟩⟩
      rw [mul_zero]
      exact neg_eq_self.1 hc
  · have hA : IsAxial A := isAxial_of_forall_smul_z_eq_zero fun p hp => by
      have h := hf (reflection p) (by rw [reflection_apply_z, hp, map_zero])
      have h2 : reflection (reflection p) = p := congrArg (· p) reflection_mul_reflection
      rwa [IsometryEquiv.mul_apply, h2] at h
    refine ⟨fun p => (radius_smul_of_isAxial hA _).trans (hrr p), ?_⟩
    rcases exists_smul_eq_axial_or hA with ⟨L, hL⟩ | h
    · refine ⟨Complex.conjCLE, Complex.conj_conj, fun c p => ?_, Or.inr ⟨1, fun c hc => ?_⟩⟩
      · exact (congrArg (A • ·) (hr c p)).trans
          ((hL _).trans ((hcomm L _ _).trans (congrArg (axial _) (hL _).symm)))
      · obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.1 hc
        exact ⟨x, by rw [hx, mul_one]⟩
    · refine ⟨-Complex.conjCLE, fun c => ?_, fun c p => ?_, Or.inr ⟨Complex.I, fun c hc => ?_⟩⟩
      · simp
      · exact (congrArg (A • ·) (hr c p)).trans (h _ _)
      · refine ⟨c.im, Complex.ext ?_ (by simp)⟩
        have h1 := congrArg Complex.re hc
        simp at h1
        simpa using self_eq_neg.1 h1.symm

end ComparisonTheorems.CompleteEnd
