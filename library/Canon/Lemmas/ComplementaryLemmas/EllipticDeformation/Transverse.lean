import Canon.Lemmas.ComplementaryLemmas.EllipticDeformation.NilpotentHensel
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# A direction transverse to the changes of variables

The Weierstrass curves `deform W x` with parameter `x` deform `W` in a direction which, where the
discriminant is invertible, complements the directions of the changes of variables. So over a
local ring with residue field `k` and nilpotent maximal ideal, every curve with the same elliptic
reduction as `W` is one of these curves after a change of variables which is the identity over `k`,
with exactly one parameter and one change of variables.

## Main results

* `ComplementaryLemmas.EllipticDeformation.existsUnique_deform`
-/

open MvPolynomial WeierstrassCurve

namespace ComplementaryLemmas.EllipticDeformation

variable {R A : Type*} [CommRing R] [CommRing A]

/-- The deformation of a Weierstrass curve with parameter `x`. -/
def deform (W : WeierstrassCurve R) (x : R) : WeierstrassCurve R where
  a₁ := W.a₁ + x * W.a₃
  a₂ := W.a₂ + x * W.a₄
  a₃ := W.a₃
  a₄ := W.a₄ + x * (W.a₃ ^ 2 + 6 * W.a₆)
  a₆ := W.a₆ + x * W.b₈

theorem map_deform (f : R →+* A) (W : WeierstrassCurve R) (x : R) :
    (deform W x).map f = deform (W.map f) (f x) := by
  ext <;> simp [deform, map_ofNat]

theorem deform_zero (W : WeierstrassCurve R) : deform W 0 = W := by
  ext <;> simp [deform]

/-- The differences between the coefficients of `D` and those of the curve obtained from `W` by a
change of variables, without denominators. -/
def difference (D W : WeierstrassCurve R) (u r s t : R) : Fin 5 → R :=
  ![D.a₁ * u - (W.a₁ + 2 * s),
    D.a₂ * u ^ 2 - (W.a₂ - s * W.a₁ + 3 * r - s ^ 2),
    D.a₃ * u ^ 3 - (W.a₃ + r * W.a₁ + 2 * t),
    D.a₄ * u ^ 4 - (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t),
    D.a₆ * u ^ 6 - (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁)]

theorem map_difference (f : R →+* A) (D W : WeierstrassCurve R) (u r s t : R) (j : Fin 5) :
    f (difference D W u r s t j) =
      difference (D.map f) (W.map f) (f u) (f r) (f s) (f t) j := by
  fin_cases j <;> simp [difference, map_ofNat]

theorem smul_eq_iff (D W : WeierstrassCurve R) (c : VariableChange R) :
    c • W = D ↔ ∀ j, difference D W c.u c.r c.s c.t j = 0 := by
  have h (n : ℕ) (x y : R) : (c.u⁻¹ : Rˣ) ^ n * y = x ↔ x * c.u ^ n - y = 0 := by
    rw [sub_eq_zero, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow,
      Units.inv_mul_eq_iff_eq_mul, mul_comm, eq_comm]
  have h1 := h 1 D.a₁ (W.a₁ + 2 * c.s)
  rw [pow_one, pow_one] at h1
  rw [WeierstrassCurve.ext_iff, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, h1, h, h, h, h]
  simp [Fin.forall_fin_succ, difference]

/-- The equations for a change of variables with scaling factor `1 + X 0` and a parameter `X 4`
to carry the deformation of `W` to `D`. -/
noncomputable def equations (D W : WeierstrassCurve R) : Fin 5 → MvPolynomial (Fin 5) R :=
  difference (D.map C) (deform (W.map C) (X 4)) (1 + X 0) (X 1) (X 2) (X 3)

theorem map_equations (f : R →+* A) (D W : WeierstrassCurve R) (j : Fin 5) :
    MvPolynomial.map f (equations D W j) = equations (D.map f) (W.map f) j := by
  have h (V : WeierstrassCurve R) : (V.map C).map (MvPolynomial.map (σ := Fin 5) f) =
      (V.map f).map C := by
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;> exact map_C f _
  simp [equations, map_difference, map_deform, h]

theorem eval_equations (D W : WeierstrassCurve R) (z : Fin 5 → R) (j : Fin 5) :
    eval z (equations D W j) =
      difference D (deform W (z 4)) (1 + z 0) (z 1) (z 2) (z 3) j := by
  have h (V : WeierstrassCurve R) : (V.map C).map (eval z) = V := by
    ext <;> exact eval_C _
  simp [equations, map_difference, map_deform, h]

/-- The directions of the four parameters of a change of variables and the direction of the
deformation have the discriminant as their determinant. -/
theorem det_equations (W : WeierstrassCurve R) :
    (Matrix.of fun j i => eval 0 (pderiv i (equations W W j))).det = W.Δ := by
  have h : (Matrix.of fun j i => eval 0 (pderiv i (equations W W j))) =
      !![W.a₁, 0, -2, 0, -W.a₃; W.a₂ * 2, -3, W.a₁, 0, -W.a₄; W.a₃ * 3, -W.a₁, 0, -2, 0;
        W.a₄ * 4, -(W.a₂ * 2), W.a₃, W.a₁, -(W.a₃ ^ 2 + 6 * W.a₆);
        W.a₆ * 6, -W.a₄, 0, W.a₃, -W.b₈] := by
    ext j i
    fin_cases j <;> fin_cases i <;> simp [equations, difference, deform, map_ofNat]
  rw [h, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem isUnit_det_equations (r : R →+* A) [IsLocalHom r] {D W : WeierstrassCurve R}
    (h : D.map r = W.map r) [(W.map r).IsElliptic] :
    IsUnit (Matrix.of fun j i => eval 0 (pderiv i (equations D W j))).det := by
  refine isUnit_of_map_unit r _ ?_
  have h1 (P : MvPolynomial (Fin 5) R) : r (eval 0 P) = eval 0 (MvPolynomial.map r P) := by
    rw [eval_map, ← eval₂_id, eval₂_comp_left]
    congr 1
    exact funext fun _ => r.map_zero
  have h2 : r.mapMatrix (Matrix.of fun j i => eval 0 (pderiv i (equations D W j))) =
      Matrix.of fun j i => eval 0 (pderiv i (equations (W.map r) (W.map r) j)) := by
    ext j i
    refine (h1 _).trans ?_
    rw [← pderiv_map, map_equations, h, Matrix.of_apply]
  rw [RingHom.map_det, h2, det_equations]
  exact (W.map r).isUnit_Δ

/-- **Exactly one parameter and one change of variables.** Along a local homomorphism with nilpotent
kernel, every Weierstrass curve with the same elliptic image as `W` is obtained from one of the
deformations of `W`, for exactly one parameter in the kernel, by a change of variables with trivial
image, which is unique too. -/
theorem existsUnique_deform (r : R →+* A) [IsLocalHom r] (hm : IsNilpotent (RingHom.ker r))
    {D W : WeierstrassCurve R} (h : D.map r = W.map r) [(W.map r).IsElliptic] :
    ∃! q : R × VariableChange R, r q.1 = 0 ∧ q.2.map r = 1 ∧ q.2 • deform W q.1 = D := by
  have h0 (j : Fin 5) : eval 0 (equations D W j) ∈ RingHom.ker r := by
    have h1 : difference (W.map r) (W.map r) 1 0 0 0 j = 0 :=
      (smul_eq_iff (W.map r) (W.map r) 1).1 (one_smul _ _) j
    rw [RingHom.mem_ker, eval_equations, map_difference, map_deform, h]
    simpa [deform_zero] using h1
  obtain ⟨z, ⟨hz, hzG⟩, huniq⟩ := existsUnique_zero hm h0 (isUnit_det_equations r h)
  simp only [RingHom.mem_ker, eval_equations] at hz hzG huniq
  have hu : IsUnit (1 + z 0) := isUnit_of_map_unit r _ (by simp [hz])
  refine ⟨(z 4, ⟨hu.unit, z 1, z 2, z 3⟩), ⟨hz 4, ?_, (smul_eq_iff _ _ _).2 hzG⟩,
    fun ⟨x, c⟩ ⟨h1, h2, h3⟩ => ?_⟩
  · ext <;> simp [VariableChange.map, VariableChange.one_def, hz]
  · have h4 := huniq ![c.u - 1, c.r, c.s, c.t, x] ⟨fun i => ?_, fun j => ?_⟩
    · subst h4
      ext <;> simp
    · have h5 := VariableChange.ext_iff.1 h2
      simp only [VariableChange.map_u, VariableChange.map_r, VariableChange.map_s,
        VariableChange.map_t, VariableChange.one_def, Units.ext_iff, Units.coe_map] at h5
      fin_cases i
      · simpa [sub_eq_zero] using h5.1
      · exact h5.2.1
      · exact h5.2.2.1
      · exact h5.2.2.2
      · exact h1
    · have h5 := (smul_eq_iff _ _ _).1 h3 j
      rwa [← add_sub_cancel 1 (c.u : R)] at h5

end ComplementaryLemmas.EllipticDeformation
