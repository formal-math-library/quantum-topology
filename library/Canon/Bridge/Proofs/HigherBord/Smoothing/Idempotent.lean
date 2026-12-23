import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A smooth retraction onto the idempotents

In a Banach algebra the idempotents have an open neighbourhood with a smooth retraction onto
them: an element `A` for which `(2A - 1)²` has a square root `R` near `1` is sent to
`(1 + (2A - 1) R⁻¹) / 2`.  Idempotent operators at distance less than one have ranges of the
same dimension.

## Main results

* `HigherBord.exists_idempotentRetraction`
* `HigherBord.injOn_range_of_idempotent`, `HigherBord.finrank_range_eq_of_idempotent`
-/

open Set Filter
open scoped ContDiff Topology

namespace HigherBord

section Algebra

variable (R : Type*) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Near `1`, squaring has a smooth inverse, and the square root so defined commutes with
everything that commutes with its square. -/
theorem exists_smoothSqrt :
    ∃ (T : Set R) (root : R → R), IsOpen T ∧ (1 : R) ∈ T ∧ root 1 = 1 ∧ ContDiffOn ℝ ∞ root T ∧
      ∀ y ∈ T, root y * root y = y ∧ IsUnit (root y) ∧ ∀ c, Commute c y → Commute c (root y) := by
  let sq : R → R := fun x ↦ x * x
  have hsq : ContDiff ℝ ∞ sq := contDiff_id.mul contDiff_id
  let e : R ≃L[ℝ] R := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  have hd : HasFDerivAt sq (e : R →L[ℝ] R) 1 := by
    refine ((hasFDerivAt_id (𝕜 := ℝ) (1 : R)).mul' (hasFDerivAt_id (1 : R))).congr_fderiv ?_
    ext x
    simp [e, two_smul]
  let G : OpenPartialHomeomorph R R := hsq.contDiffAt.toOpenPartialHomeomorph sq hd (by simp)
  have hG : ∀ x, G x = sq x := fun x ↦ rfl
  have h1 : (1 : R) ∈ G.source := hsq.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hG1 : G 1 = 1 := by rw [hG]; exact mul_one _
  have hsymm1 : G.symm 1 = 1 := by
    conv_lhs => rw [← hG1]
    exact G.left_inv h1
  -- where the derivative and the root are invertible
  let S : Set R := {x | fderiv ℝ sq x ∈ range ((↑) : (R ≃L[ℝ] R) → R →L[ℝ] R) ∧ IsUnit x}
  have hS : IsOpen S :=
    (ContinuousLinearEquiv.isOpen.preimage (hsq.continuous_fderiv (by simp))).inter Units.isOpen
  have h1S : (1 : R) ∈ S := ⟨⟨e, hd.fderiv.symm⟩, isUnit_one⟩
  let T : Set R := G.target ∩ G.symm ⁻¹' S
  have hT : IsOpen T := G.isOpen_inter_preimage_symm hS
  refine ⟨T, G.symm, hT, ⟨hG1 ▸ G.map_source h1, ?_⟩,
      hsymm1, fun y hy ↦ ?_, fun y hy ↦ ⟨?_, ?_, ?_⟩⟩
  · show G.symm 1 ∈ S
    rw [hsymm1]
    exact h1S
  · obtain ⟨A, hA⟩ := hy.2.1
    refine (G.contDiffAt_symm (f₀' := A) hy.1 ?_ hsq.contDiffAt).contDiffWithinAt
    rw [hA]
    exact (hsq.differentiable (by simp) _).hasFDerivAt
  · exact G.right_inv hy.1
  · exact hy.2.2
  · intro c hc
    set r := G.symm y with hr
    have hry : r * r = y := G.right_inv hy.1
    -- a small multiple of `c` added to `1` conjugates the root to a root
    have hu : ContinuousAt (fun t : ℝ ↦ (1 + t • c) * r * Ring.inverse (1 + t • c)) 0 := by
      refine ((by fun_prop : Continuous fun t : ℝ ↦ (1 + t • c) * r).continuousAt).mul ?_
      refine ContinuousAt.comp (g := Ring.inverse) ?_ (by fun_prop)
      simpa using (NormedRing.inverse_continuousAt (1 : Rˣ))
    have h0 : (1 + (0 : ℝ) • c) * r * Ring.inverse (1 + (0 : ℝ) • c) = r := by simp
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (1 + t • c) ∧
        (1 + t • c) * r * Ring.inverse (1 + t • c) ∈ G.source := by
      refine Eventually.and ?_ (hu.eventually_mem (G.open_source.mem_nhds ?_))
      · exact (by fun_prop : Continuous fun t : ℝ ↦ 1 + t • c).continuousAt.eventually_mem
          (Units.isOpen.mem_nhds (by simp))
      · rw [h0]
        exact G.map_target hy.1
    obtain ⟨ε, hε, hεev⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨hu', hsrc⟩ := hεev (y := ε / 2) (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    set u := 1 + (ε / 2) • c with hu_def
    have huy : Commute u y := (Commute.one_left y).add_left (hc.smul_left _)
    have heq : u * r * Ring.inverse u = r := by
      refine G.injOn hsrc (G.map_target hy.1) ?_
      rw [hG, hG]
      show u * r * Ring.inverse u * (u * r * Ring.inverse u) = r * r
      rw [show u * r * Ring.inverse u * (u * r * Ring.inverse u) =
        u * r * (Ring.inverse u * u) * r * Ring.inverse u by simp only [mul_assoc],
        Ring.inverse_mul_cancel _ hu', mul_one, mul_assoc u r r, hry, huy.eq, mul_assoc,
        Ring.mul_inverse_cancel _ hu', mul_one]
    have hur : u * r = r * u := by
      calc u * r = u * r * (Ring.inverse u * u) := by rw [Ring.inverse_mul_cancel _ hu', mul_one]
        _ = u * r * Ring.inverse u * u := by simp only [mul_assoc]
        _ = r * u := by rw [heq]
    have : (ε / 2) • (c * r - r * c) = 0 := by
      rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm, sub_eq_zero]
      have := hur
      rw [hu_def, add_mul, mul_add, one_mul, mul_one] at this
      exact add_left_cancel this
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (half_pos hε).ne')

/-- The idempotents of a Banach algebra have an open neighbourhood with a smooth retraction onto
them. -/
theorem exists_idempotentRetraction :
    ∃ (O : Set R) (Q : R → R), IsOpen O ∧ ContDiffOn ℝ ∞ Q O ∧
      (∀ A ∈ O, IsIdempotentElem (Q A)) ∧ ∀ P, IsIdempotentElem P → P ∈ O ∧ Q P = P := by
  obtain ⟨T, root, hT, h1T, hroot1, hroot, hT'⟩ := exists_smoothSqrt R
  let X : R → R := fun A ↦ (2 : ℝ) • A - 1
  have hX : ContDiff ℝ ∞ X := (contDiff_id.const_smul (2 : ℝ)).sub contDiff_const
  have hXX : ContDiff ℝ ∞ fun A ↦ X A * X A := hX.mul hX
  let O : Set R := (fun A ↦ X A * X A) ⁻¹' T
  let Q : R → R := fun A ↦ (1 / 2 : ℝ) • (1 + X A * Ring.inverse (root (X A * X A)))
  refine ⟨O, Q, hT.preimage hXX.continuous, fun A hA ↦ ?_, fun A hA ↦ ?_, fun P hP ↦ ?_⟩
  · obtain ⟨u, hu⟩ := (hT' _ hA).2.1
    have hr : ContDiffAt ℝ ∞ (fun A ↦ root (X A * X A)) A :=
      ContDiffAt.comp (g := root) A (hroot.contDiffAt (hT.mem_nhds hA)) hXX.contDiffAt
    refine ((contDiffAt_const.add (hX.contDiffAt.mul
      (ContDiffAt.comp (g := Ring.inverse) A ?_ hr))).const_smul (1 / 2 : ℝ)).contDiffWithinAt
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  · obtain ⟨hsq, hunit, hcomm⟩ := hT' _ hA
    obtain ⟨u, hu⟩ := hunit
    set x := X A
    have hxu : Commute x (↑u⁻¹ : R) := by
      refine Commute.units_inv_right ?_
      rw [hu]
      exact hcomm x ((Commute.refl x).mul_right (Commute.refl x))
    have hs : x * ↑u⁻¹ * (x * ↑u⁻¹) = 1 := by
      have hu2 : x * x = ↑u * ↑u := by rw [hu, hsq]
      calc x * ↑u⁻¹ * (x * ↑u⁻¹) = x * (↑u⁻¹ * x) * ↑u⁻¹ := by simp only [mul_assoc]
        _ = x * (x * ↑u⁻¹) * ↑u⁻¹ := by rw [hxu.eq]
        _ = x * x * ↑u⁻¹ * ↑u⁻¹ := by simp only [mul_assoc]
        _ = 1 := by simp [hu2, mul_assoc]
    show Q A * Q A = Q A
    have hQ : Q A = (1 / 2 : ℝ) • (1 + x * ↑u⁻¹) := by
      show (1 / 2 : ℝ) • (1 + x * Ring.inverse (root (x * x))) = _
      rw [← hu, Ring.inverse_unit]
    rw [hQ, smul_mul_smul_comm,
      show (1 + x * ↑u⁻¹) * (1 + x * ↑u⁻¹) =
        1 + x * ↑u⁻¹ + (x * ↑u⁻¹ + x * ↑u⁻¹ * (x * ↑u⁻¹)) by
          simp only [add_mul, mul_add, one_mul, mul_one], hs]
    module
  · have h : X P * X P = 1 := by
      simp only [X, sub_mul, mul_sub, smul_mul_smul_comm, hP.eq, mul_one, one_mul]
      module
    refine ⟨show X P * X P ∈ T from h ▸ h1T, ?_⟩
    show (1 / 2 : ℝ) • (1 + X P * Ring.inverse (root (X P * X P))) = P
    rw [h, hroot1, Ring.inverse_one, mul_one]
    simp only [X]
    module

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An idempotent operator is injective on the range of one at distance less than one from it. -/
theorem injOn_range_of_idempotent {P Q : E →L[ℝ] E} (hQ : IsIdempotentElem Q)
    (h : ‖P - Q‖ < 1) : InjOn P (range Q) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  set v := Q (x - y) with hv
  have hQv : Q v = v := by
    conv_rhs => rw [hv, ← hQ.eq]
    rfl
  have hPv : P v = 0 := by rw [hv, map_sub, map_sub, sub_eq_zero]; exact hxy
  have hle : ‖v‖ ≤ ‖P - Q‖ * ‖v‖ := by
    have := (P - Q).le_opNorm v
    simpa [hQv, hPv] using this
  have : v = 0 := by
    by_contra hne
    exact absurd hle (not_le.2 (mul_lt_of_lt_one_left (norm_pos_iff.2 hne) h))
  rw [hv, map_sub, sub_eq_zero] at this
  exact this

/-- Idempotent operators at distance less than one have ranges of the same dimension. -/
theorem finrank_range_eq_of_idempotent [FiniteDimensional ℝ E] {P Q : E →L[ℝ] E}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (h : ‖P - Q‖ < 1) :
    Module.finrank ℝ (LinearMap.range P.toLinearMap) =
      Module.finrank ℝ (LinearMap.range Q.toLinearMap) := by
  have key : ∀ {P Q : E →L[ℝ] E}, IsIdempotentElem Q → ‖P - Q‖ < 1 →
      Module.finrank ℝ (LinearMap.range Q.toLinearMap) ≤
        Module.finrank ℝ (LinearMap.range P.toLinearMap) := by
    intro P Q hQ h
    let f : LinearMap.range Q.toLinearMap →ₗ[ℝ] LinearMap.range P.toLinearMap :=
      (P.toLinearMap.comp (LinearMap.range Q.toLinearMap).subtype).codRestrict _
        fun x ↦ LinearMap.mem_range_self _ _
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun x y hxy ↦ ?_
    exact Subtype.ext (injOn_range_of_idempotent hQ h x.2 y.2 (congrArg Subtype.val hxy))
  exact le_antisymm (key hP (by rwa [norm_sub_rev])) (key hQ h)

end HigherBord
