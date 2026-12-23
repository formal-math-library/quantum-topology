/-
Tests of `LieGroup.gaugeTransform`: the unit and the product of the gauge group, constant gauge
transformations, the classical formula for groups of units, and examples with `ℝˣ` on the line
and with the non-zero quaternions on the plane.
-/
import Canon.Gauge.LieGaugeTransform
import Canon.Lemmas.Gauge.LieGaugeTransform

/-!
# Tests for the gauge transformation of a connection

For every Lie group `G`: the unit of the gauge group acts trivially, `A^1 = A`; the gauge group
acts on the right, `A^(g h) = (A^g)^h`, so that `(A^g)^(g⁻¹) = A`; a constant gauge transformation
acts by the adjoint action alone; the difference of two connections transforms by the adjoint
action, the term `g⁻¹ dg` being the same for both.

For the group of units of a complete normed algebra `R`, whose Lie algebra is `R`, the
transformation is the classical `A^g = g⁻¹ A g + g⁻¹ dg` with the products of `R`.

Examples: with `G = ℝˣ` on the line, the exponential adds `dx` to every connection; with the
non-zero quaternions on the plane and `g (s, t) = 1 + i + s j + t k`, the transform of `j ds` is
computed at the origin, where both the adjoint action and the term `g⁻¹ dg` contribute and
`g` commutes neither with the connection nor with its own derivative.
-/

namespace LieGroup.GaugeTransformSanity

open scoped Manifold ContDiff Quaternion

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M]

/-- The gauge transformation in terms of the derivatives of the maps `h ↦ a * h * b` of the
group: `A^g v = d(h ↦ g⁻¹ h g)₁ (A v) + d(h ↦ g⁻¹ h)_g (dg v)`. -/
theorem gaugeTransform_apply_eq (A : ∀ x : M, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)
    (g : C^∞⟮J, M; I, G⟯) (x : M) (v : TangentSpace J x) :
    (gaugeTransform I J A g x v : E) =
      mulMulDeriv I (g x)⁻¹ (g x) 1 (A x v) +
        mulMulDeriv I (g x)⁻¹ 1 (g x) (mfderiv J I g x v) := by
  show @id E (mfderiv I I (fun h : G => (g x)⁻¹ * h * g x) 1 (A x v)) +
    @id E (mfderiv I I (fun h : G => (g x)⁻¹ * h) (g x) (mfderiv J I g x v)) = _
  rw [mfderiv_const_mul]
  rfl

/-- The unit of the gauge group acts trivially: `A^1 = A`. -/
theorem gaugeTransform_one (A : ∀ x : M, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) :
    gaugeTransform I J A 1 = A := by
  funext x
  ext v
  have hc : mfderiv J I (⇑(1 : C^∞⟮J, M; I, G⟯)) x = 0 := by
    have : (⇑(1 : C^∞⟮J, M; I, G⟯)) = fun _ : M => (1 : G) := rfl
    rw [this, mfderiv_const]
  have h1 : ((1 : C^∞⟮J, M; I, G⟯) x) = 1 := rfl
  refine (gaugeTransform_apply_eq A 1 x v).trans ?_
  rw [hc, h1, inv_one, mulMulDeriv_one_one]
  exact add_zero _

/-- A constant gauge transformation acts through the adjoint action alone: for the constant map
with value `a`, `A^a = Ad a⁻¹ ∘ A`, where `Ad a⁻¹` is the derivative at the identity of the
conjugation `h ↦ a⁻¹ * h * a`. -/
theorem gaugeTransform_const (A : ∀ x : M, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (a : G)
    (x : M) (v : TangentSpace J x) :
    gaugeTransform I J A (ContMDiffMap.const a) x v =
      mfderiv I I (fun h : G => a⁻¹ * h * a) 1 (A x v) := by
  have hc : mfderiv J I (⇑(ContMDiffMap.const a : C^∞⟮J, M; I, G⟯)) x = 0 := by
    have : (⇑(ContMDiffMap.const a : C^∞⟮J, M; I, G⟯)) = fun _ : M => a := rfl
    rw [this, mfderiv_const]
  have hx : (ContMDiffMap.const a : C^∞⟮J, M; I, G⟯) x = a := rfl
  refine (gaugeTransform_apply_eq A _ x v).trans ?_
  rw [hc, hx]
  show mulMulDeriv I a⁻¹ a 1 (A x v) + mulMulDeriv I a⁻¹ 1 a 0 = _
  rw [map_zero, add_zero]
  rfl

/-- The gauge group acts on the right: `A^(g h) = (A^g)^h`. -/
theorem gaugeTransform_mul (A : ∀ x : M, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)
    (g h : C^∞⟮J, M; I, G⟯) :
    gaugeTransform I J A (g * h) = gaugeTransform I J (gaugeTransform I J A g) h := by
  funext x
  ext v
  have hg : MDifferentiableAt J I g x := g.contMDiff.mdifferentiableAt (by simp)
  have hh : MDifferentiableAt J I h x := h.contMDiff.mdifferentiableAt (by simp)
  have hgh : (⇑(g * h) : M → G) = fun y => g y * h y := rfl
  refine (gaugeTransform_apply_eq A (g * h) x v).trans ?_
  refine Eq.trans ?_ (gaugeTransform_apply_eq (gaugeTransform I J A g) h x v).symm
  rw [gaugeTransform_apply_eq A g x v, hgh, mfderiv_mul_apply' hg hh v]
  beta_reduce
  rw [map_add, map_add]
  have c1 : mulMulDeriv I (h x)⁻¹ (h x) 1 (mulMulDeriv I (g x)⁻¹ (g x) 1 (A x v)) =
      mulMulDeriv I ((h x)⁻¹ * (g x)⁻¹) (g x * h x) 1 (A x v) :=
    congrArg (fun L : E →L[ℝ] E => L (A x v))
      (mulMulDeriv_comp (I := I) (h x)⁻¹ (h x) (g x)⁻¹ (g x) 1 1 (by simp))
  have c2 : mulMulDeriv I (h x)⁻¹ (h x) 1 (mulMulDeriv I (g x)⁻¹ 1 (g x) (mfderiv J I g x v)) =
      mulMulDeriv I ((h x)⁻¹ * (g x)⁻¹) (1 * h x) (g x) (mfderiv J I g x v) :=
    congrArg (fun L : E →L[ℝ] E => L (mfderiv J I g x v))
      (mulMulDeriv_comp (I := I) (h x)⁻¹ (h x) (g x)⁻¹ 1 (g x) 1 (by simp))
  have c2' : mulMulDeriv I ((h x)⁻¹ * (g x)⁻¹) 1 (g x * h x)
      (mulMulDeriv I 1 (h x) (g x) (mfderiv J I g x v)) =
      mulMulDeriv I ((h x)⁻¹ * (g x)⁻¹ * 1) (h x * 1) (g x) (mfderiv J I g x v) :=
    congrArg (fun L : E →L[ℝ] E => L (mfderiv J I g x v))
      (mulMulDeriv_comp (I := I) ((h x)⁻¹ * (g x)⁻¹) 1 1 (h x) (g x) (g x * h x) (by simp))
  have c3 : mulMulDeriv I ((h x)⁻¹ * (g x)⁻¹) 1 (g x * h x)
      (mulMulDeriv I (g x) 1 (h x) (mfderiv J I h x v)) =
      mulMulDeriv I ((h x)⁻¹ * (g x)⁻¹ * g x) (1 * 1) (h x) (mfderiv J I h x v) :=
    congrArg (fun L : E →L[ℝ] E => L (mfderiv J I h x v))
      (mulMulDeriv_comp (I := I) ((h x)⁻¹ * (g x)⁻¹) 1 (g x) 1 (h x) (g x * h x) (by simp))
  rw [mul_inv_rev, c1, c2, c2', c3, add_assoc]
  simp only [mul_one, one_mul, inv_mul_cancel_right]
  rfl

/-- Gauge transformations are invertible: transforming by `g` and then by `g⁻¹` gives the
connection back. -/
theorem gaugeTransform_gaugeTransform_inv
    (A : ∀ x : M, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (g : C^∞⟮J, M; I, G⟯) :
    gaugeTransform I J (gaugeTransform I J A g) g⁻¹ = A := by
  rw [← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]

/-- The difference of two connections transforms by the adjoint action alone: the term
`g⁻¹ dg` cancels. -/
theorem gaugeTransform_sub_apply (A A' : ∀ x : M, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)
    (g : C^∞⟮J, M; I, G⟯) (x : M) (v : TangentSpace J x) :
    gaugeTransform I J A g x v - gaugeTransform I J A' g x v =
      mfderiv I I (fun h : G => (g x)⁻¹ * h * g x) 1 (A x v - A' x v) := by
  refine (congrArg₂ (fun a b : E => a - b) (gaugeTransform_apply_eq A g x v)
    (gaugeTransform_apply_eq A' g x v)).trans ?_
  rw [add_sub_add_right_eq_sub]
  exact ((mulMulDeriv I (g x)⁻¹ (g x) 1).map_sub (A x v) (A' x v)).symm

section Units

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- For the group of units of a complete normed algebra `R`, a group of matrices for instance,
whose Lie algebra is `R`, the gauge transformation is the classical
`A^g = g⁻¹ A g + g⁻¹ dg`: the products are those of `R` and `dg` is the derivative of `g` as a
map to `R`. -/
theorem gaugeTransform_units_apply (A : ∀ x : M, TangentSpace J x →L[ℝ] R)
    (g : C^∞⟮J, M; 𝓘(ℝ, R), Rˣ⟯) (x : M) (v : TangentSpace J x) :
    (gaugeTransform 𝓘(ℝ, R) J A g x v : R) =
      (((g x)⁻¹ : Rˣ) : R) * A x v * (g x : R) +
        (((g x)⁻¹ : Rˣ) : R) * NormedSpace.fromTangentSpace _
          (mfderiv J 𝓘(ℝ, R) (fun y => (g y : R)) x v) := by
  have hg : MDifferentiableAt J 𝓘(ℝ, R) g x := g.contMDiff.mdifferentiableAt (by simp)
  have e1 : @id R (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (fun h : Rˣ => (g x)⁻¹ * h * g x) 1 (A x v)) =
      (((g x)⁻¹ : Rˣ) : R) * A x v * (g x : R) :=
    Units.mfderiv_mul_mul_apply (𝕜 := ℝ) (g x)⁻¹ (g x) 1 (A x v)
  have e2 : @id R (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (fun h : Rˣ => (g x)⁻¹ * h) (g x)
      (mfderiv J 𝓘(ℝ, R) g x v)) = (((g x)⁻¹ : Rˣ) : R) * NormedSpace.fromTangentSpace _
        (mfderiv J 𝓘(ℝ, R) (fun y => (g y : R)) x v) :=
    (Units.mfderiv_mul_left_apply (𝕜 := ℝ) (g x)⁻¹ (g x) (mfderiv J 𝓘(ℝ, R) g x v)).trans
      (congrArg (fun r : R => (((g x)⁻¹ : Rˣ) : R) * r) (Units.mfderiv_val_comp_apply hg v))
  exact congrArg₂ (fun a b : R => a + b) e1 e2

end Units

/-- An abelian example: on the real line, with the group `ℝˣ`, the gauge transformation by the
exponential adds the form `dx` to every connection, `A^g = A + g⁻¹ dg = A + dx`. -/
theorem gaugeTransform_expUnits (A : ℝ → ℝ →L[ℝ] ℝ) (x v : ℝ) :
    (gaugeTransform 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) A expUnits x v : ℝ) = A x v + v := by
  refine (gaugeTransform_units_apply (J := 𝓘(ℝ, ℝ)) A expUnits x v).trans ?_
  have h : NormedSpace.fromTangentSpace _
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y => ((expUnits y : ℝˣ) : ℝ)) x v) = Real.exp x * v :=
    (Units.mfderiv_val_comp_apply (expUnits.contMDiff.mdifferentiableAt (by simp)) v).symm.trans
      (mfderiv_expUnits x v)
  rw [h, expUnits_inv_val, expUnits_val]
  have key : ∀ e y w : ℝ, e ≠ 0 → e⁻¹ * y * e + e⁻¹ * (e * w) = y + w := by
    intro e y w he
    field_simp
  exact key _ _ _ (Real.exp_ne_zero x)

/-- A non-abelian example on a surface: on the plane, with the group `ℍˣ` of non-zero
quaternions, the gauge transformation of the connection `j ds` by `g (s, t) = 1 + i + s j + t k`
has at the origin the value `a (j - 3 k) / 2 + b (j + k) / 2` on the vector `(a, b)`:
there `g = 1 + i`, `g⁻¹ j g = -k`, and `g⁻¹ dg (a, b) = (1 - i) (a j + b k) / 2`. -/
theorem gaugeTransform_quaternionPlane (a b : ℝ) :
    (gaugeTransform 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) quaternionForm quaternionPlane 0 (a, b) : ℍ[ℝ]) =
      Quaternion.ofFour 0 0 ((a + b) / 2) ((b - 3 * a) / 2) := by
  refine (gaugeTransform_units_apply (J := 𝓘(ℝ, ℝ × ℝ)) quaternionForm quaternionPlane 0
    (a, b)).trans ?_
  have h : NormedSpace.fromTangentSpace _ (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ])
      (fun y => ((quaternionPlane y : (ℍ[ℝ])ˣ) : ℍ[ℝ])) 0 (a, b)) = Quaternion.ofFour 0 0 a b :=
    (Units.mfderiv_val_comp_apply (quaternionPlane.contMDiff.mdifferentiableAt (by simp))
      (a, b)).symm.trans (mfderiv_quaternionPlane 0 (a, b))
  rw [h, quaternionPlane_zero_inv_val, quaternionPlane_val]
  have key : ∀ q : ℍ[ℝ], q = Quaternion.ofFour 0 0 a 0 →
      Quaternion.ofFour (1 / 2) (-1 / 2) 0 0 * q * Quaternion.ofFour 1 1 0 0 +
        Quaternion.ofFour (1 / 2) (-1 / 2) 0 0 * Quaternion.ofFour 0 0 a b =
      Quaternion.ofFour 0 0 ((a + b) / 2) ((b - 3 * a) / 2) := by
    rintro q rfl
    ext <;> simp <;> ring
  exact key _ (quaternionForm_apply 0 (a, b))

end

end LieGroup.GaugeTransformSanity
