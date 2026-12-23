import Canon.Geometry.Manifold.LieGroup.DressingAction
import Canon.Algebra.Lie.Bialgebra.Dressing
import Canon.Lemmas.Manifold.GeneralLinearTwoTwist
import Canon.Lemmas.Manifold.TranslationAtOne
import Canon.Lemmas.Manifold.UnitsTranslation

/-!
# Tests for the dressing action of a Lie group with a classical twist

The vector fields of a tensor `r`, which need not come from a twist:

* For `r = x ⊗ y` the vector field of `ξ` is `ξ(x) y^r + ξ(y) x^l`; the field is additive in `r`,
  vanishes for `r = 0` and is linear in `ξ`.
* At the identity its value is `r₊(ξ) - r₋(ξ)`, the contraction of `r + r²¹` with `ξ`.
* In a commutative group the field of `ξ` is the invariant vector field of `r₊(ξ) - r₋(ξ)`.
* In the group of units of a complete normed algebra the field is `g ↦ r₊(ξ) g - g r₋(ξ)` with
  the products of the algebra; for `r = x ⊗ y` it is `g ↦ ξ(x) y g + ξ(y) g x`.
* In the unit quaternions, with `ξ` the real part: for `r = 1 ⊗ i` the field has the value `k`
  at `j`, and for `r = i ⊗ 1` the value `-k`.

The dressing action of `c` and a classical twist `t`:

* At the identity the field of `ξ` has the value `2 (ξ ⊗ id)(c)`, so that `ξ ↦` its value at the
  identity is a bijection from the dual of the Lie algebra to the Lie algebra when `2 ≠ 0`; the
  action is linear in `ξ`.
* In a commutative group the field of `ξ` is the invariant vector field of `2 (ξ ⊗ id)(c)`: the
  twist drops out.
* The pair `(r₊(ξ), r₋(ξ))` is the value of `HopfAlgebra.dressingEmbedding` at `r = t + c`.
* `GL₁ = 𝕜ˣ` with `c = a (1 ⊗ 1)`, `a ≠ 0`, and `t = 0`: the field of `ξ` is `g ↦ 2 a ξ(1) g`.
* The torus `(ℝ × ℝ)ˣ` with `c = e₁ ⊗ e₁ + e₂ ⊗ e₂` and the twist `t = e₁ ⊗ e₂ - e₂ ⊗ e₁`: the
  field of the first coordinate is `g ↦ (2 g₁, 0)`.
* `GL₂(ℝ)` with `c = ½ Σ E_ij ⊗ E_ji` and the standard twist `t = ½ (E₁₀ ⊗ E₀₁ - E₀₁ ⊗ E₁₀)`: the
  coordinate `E₁₀*` acts by `g ↦ E₀₁ g`, the coordinate `E₀₁*` by `g ↦ g E₁₀` and a diagonal
  coordinate `E_ii*` by `g ↦ ½ (E_ii g + g E_ii)`.
-/

namespace LieGroup

open scoped Manifold TensorProduct Quaternion

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*} [TopologicalSpace H] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H} {G : Type*}
  [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- For `r = x ⊗ y` the vector field of `ξ` is `ξ(x) y^r + ξ(y) x^l`: the first leg of
`r` is contracted for the right-invariant part and the second leg for the left-invariant part,
which enters with the sign of `r₋`. -/
theorem rMatrixVectorField_tmul (x y : GroupLieAlgebra I G)
    (ξ : Module.Dual 𝕜 (GroupLieAlgebra I G)) (h : G) :
    rMatrixVectorField (x ⊗ₜ[𝕜] y) ξ h =
      ξ x • leftRightAdjointVectorFields.right y h + ξ y • mulInvariantVectorField x h := by
  have e1 : TensorProduct.lid 𝕜 _ (ξ.rTensor _ (x ⊗ₜ[𝕜] y)) = ξ x • y := by simp
  have e2 : TensorProduct.rid 𝕜 _ (ξ.lTensor _ (x ⊗ₜ[𝕜] y)) = ξ y • x := by simp
  have a1 : leftRightAdjointVectorFields.right (ξ x • y) h =
      ξ x • leftRightAdjointVectorFields.right y h :=
    map_smul _ _ _
  have a2 : mulInvariantVectorField (-(ξ y • x)) h = -(ξ y • mulInvariantVectorField x h) :=
    (map_neg (mfderiv I I (fun a : G => h * a) 1) (ξ y • x)).trans
      (congrArg Neg.neg (map_smul (mfderiv I I (fun a : G => h * a) 1) (ξ y) x))
  rw [rMatrixVectorField, e1, e2, a1, a2, sub_neg_eq_add]

/-- The vector fields of `r = 0` vanish. -/
theorem rMatrixVectorField_zero (ξ : Module.Dual 𝕜 (GroupLieAlgebra I G)) (h : G) :
    rMatrixVectorField (0 : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G) ξ h = 0 := by
  have a1 : leftRightAdjointVectorFields.right (0 : GroupLieAlgebra I G) h = 0 := map_zero _
  have a2 : mulInvariantVectorField (-(0 : GroupLieAlgebra I G)) h = 0 :=
    (congrArg (fun w => mulInvariantVectorField w h) neg_zero).trans
      (map_zero (mfderiv I I (fun a : G => h * a) 1))
  simp only [rMatrixVectorField, map_zero, a1, a2, sub_zero]

/-- The vector field is additive in `r`. -/
theorem rMatrixVectorField_add (r r' : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G)
    (ξ : Module.Dual 𝕜 (GroupLieAlgebra I G)) (h : G) :
    rMatrixVectorField (r + r') ξ h = rMatrixVectorField r ξ h + rMatrixVectorField r' ξ h := by
  have a1 : ∀ u v : GroupLieAlgebra I G, leftRightAdjointVectorFields.right (u + v) h =
      leftRightAdjointVectorFields.right u h + leftRightAdjointVectorFields.right v h :=
    fun u v => map_add _ u v
  have a2 : ∀ u v : GroupLieAlgebra I G, mulInvariantVectorField (-(u + v)) h =
      mulInvariantVectorField (-u) h + mulInvariantVectorField (-v) h := fun u v =>
    (congrArg (fun w => mulInvariantVectorField w h) (neg_add u v)).trans
      (map_add (mfderiv I I (fun a : G => h * a) 1) (-u) (-v))
  simp only [rMatrixVectorField, map_add, a1, a2]
  abel

/-- The vector field is additive in the linear form. -/
theorem rMatrixVectorField_dual_add (r : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G)
    (ξ η : Module.Dual 𝕜 (GroupLieAlgebra I G)) (h : G) :
    rMatrixVectorField r (ξ + η) h = rMatrixVectorField r ξ h + rMatrixVectorField r η h := by
  induction r using TensorProduct.induction_on with
  | zero => simp only [rMatrixVectorField_zero, add_zero]
  | tmul x y =>
    simp only [rMatrixVectorField_tmul, LinearMap.add_apply, add_smul]
    abel
  | add r r' hr hr' =>
    simp only [rMatrixVectorField_add, hr, hr']
    abel

/-- The vector field is homogeneous in the linear form. -/
theorem rMatrixVectorField_dual_smul (r : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G)
    (a : 𝕜) (ξ : Module.Dual 𝕜 (GroupLieAlgebra I G)) (h : G) :
    rMatrixVectorField r (a • ξ) h = a • rMatrixVectorField r ξ h := by
  induction r using TensorProduct.induction_on with
  | zero => simp only [rMatrixVectorField_zero, smul_zero]
  | tmul x y =>
    simp only [rMatrixVectorField_tmul, LinearMap.smul_apply, smul_eq_mul, mul_smul, smul_add]
  | add r r' hr hr' => simp only [rMatrixVectorField_add, hr, hr', smul_add]

/-- At the identity the vector field of `ξ` for `r = x ⊗ y` has the value
`ξ(x) y + ξ(y) x`, the element `r₊(ξ) - r₋(ξ)` of the Lie algebra. -/
theorem rMatrixVectorField_tmul_one (x y : GroupLieAlgebra I G)
    (ξ : Module.Dual 𝕜 (GroupLieAlgebra I G)) :
    rMatrixVectorField (x ⊗ₜ[𝕜] y) ξ (1 : G) = ξ x • y + ξ y • x := by
  rw [rMatrixVectorField_tmul]
  exact congrArg₂ (fun u v : E => ξ x • u + ξ y • v) (mfderiv_mul_one_apply y)
    (mfderiv_one_mul_apply x)

/-- At the identity the vector field of `ξ` has the value `r₊(ξ) - r₋(ξ)`, which is the
contraction of the first leg of `r + r²¹` with `ξ`. -/
theorem rMatrixVectorField_one (r : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G)
    (ξ : Module.Dual 𝕜 (GroupLieAlgebra I G)) :
    rMatrixVectorField r ξ (1 : G) =
      TensorProduct.lid 𝕜 _ (ξ.rTensor _ (r + TensorProduct.comm 𝕜 _ _ r)) := by
  induction r using TensorProduct.induction_on with
  | zero => simp only [rMatrixVectorField_zero, map_zero, add_zero]
  | tmul x y =>
    rw [rMatrixVectorField_tmul_one]
    simp
  | add r r' hr hr' =>
    rw [rMatrixVectorField_add, hr, hr']
    simp only [map_add]
    abel

/-- For `r = t + c` with `c` symmetric and `t` antisymmetric, the vector field of `ξ`
has at the identity the value `2 (ξ ⊗ id)(c)`: the map `r₊ - r₋` is the one induced by `2c`. -/
theorem rMatrixVectorField_add_one_of_comm
    {c t : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G}
    (hc : TensorProduct.comm 𝕜 _ _ c = c) (ht : TensorProduct.comm 𝕜 _ _ t = -t)
    (ξ : Module.Dual 𝕜 (GroupLieAlgebra I G)) :
    rMatrixVectorField (t + c) ξ (1 : G) = (2 : 𝕜) • TensorProduct.lid 𝕜 _ (ξ.rTensor _ c) := by
  have e : t + c + TensorProduct.comm 𝕜 _ _ (t + c) = c + c := by
    rw [map_add, hc, ht]
    abel
  rw [rMatrixVectorField_one, e, map_add, map_add, two_smul]

/-- In a commutative group the vector field of `ξ` is the invariant vector field of
`r₊(ξ) - r₋(ξ)`. -/
theorem rMatrixVectorField_eq_mulInvariantVectorField_of_comm {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [CommGroup G] (r : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G)
    (ξ : Module.Dual 𝕜 (GroupLieAlgebra I G)) (h : G) :
    rMatrixVectorField r ξ h = mulInvariantVectorField
      (TensorProduct.lid 𝕜 _ (ξ.rTensor _ (r + TensorProduct.comm 𝕜 _ _ r))) h := by
  have hadd : ∀ u v : GroupLieAlgebra I G, mulInvariantVectorField (u + v) h =
      mulInvariantVectorField u h + mulInvariantVectorField v h := fun u v =>
    map_add (mfderiv I I (fun a : G => h * a) 1) u v
  have hsmul : ∀ (a : 𝕜) (u : GroupLieAlgebra I G), mulInvariantVectorField (a • u) h =
      a • mulInvariantVectorField u h := fun a u =>
    map_smul (mfderiv I I (fun a : G => h * a) 1) a u
  induction r using TensorProduct.induction_on with
  | zero =>
    rw [rMatrixVectorField_zero]
    simp only [map_zero, add_zero]
    exact (map_zero (mfderiv I I (fun a : G => h * a) 1)).symm
  | tmul x y =>
    have e : TensorProduct.lid 𝕜 _ (ξ.rTensor _
        (x ⊗ₜ[𝕜] y + TensorProduct.comm 𝕜 _ _ (x ⊗ₜ[𝕜] y))) = ξ x • y + ξ y • x := by simp
    rw [rMatrixVectorField_tmul, e, hadd, hsmul, hsmul]
    exact congrArg (fun u : TangentSpace I h => ξ x • u + ξ y • mulInvariantVectorField x h)
      (mfderiv_mul_comm_apply h y)
  | add r r' hr hr' =>
    rw [rMatrixVectorField_add, hr, hr', ← hadd]
    simp only [map_add]
    congr 1
    abel

end General

section Twist

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*} [TopologicalSpace H] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness 𝕜 3) G]

/-- At the identity the dressing vector field of `ξ` has the value `2 (ξ ⊗ id)(c)`, whatever the
twist: the map `r₊ - r₋` is the one induced by `2c`. -/
theorem dressingVectorField_one {c t : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G}
    (ht : LieAlgebra.IsClassicalTwist 𝕜 c t) (ξ : Module.Dual 𝕜 (GroupLieAlgebra I G)) :
    dressingVectorField c t ht ξ (1 : G) = (2 : 𝕜) • TensorProduct.lid 𝕜 _ (ξ.rTensor _ c) :=
  rMatrixVectorField_add_one_of_comm ht.comm_eq ht.comm_eq_neg ξ

/-- When `2 ≠ 0`, sending a linear form to the value at the identity of its dressing vector field
is a bijection from the dual of the Lie algebra to the Lie algebra, the isomorphism induced by
`2c`: in particular the dressing action is free at the identity. -/
theorem dressingVectorField_bijective_one {c t : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G}
    (ht : LieAlgebra.IsClassicalTwist 𝕜 c t) (h2 : (2 : 𝕜) ≠ 0) :
    Function.Bijective fun ξ : Module.Dual 𝕜 (GroupLieAlgebra I G) =>
      dressingVectorField c t ht ξ (1 : G) := by
  have h : (fun ξ : Module.Dual 𝕜 (GroupLieAlgebra I G) => dressingVectorField c t ht ξ (1 : G)) =
      (fun x : GroupLieAlgebra I G => (2 : 𝕜) • x) ∘
        fun ξ : Module.Dual 𝕜 (GroupLieAlgebra I G) => TensorProduct.lid 𝕜 _ (ξ.rTensor _ c) :=
    funext fun ξ => dressingVectorField_one ht ξ
  rw [h]
  exact (MulAction.bijective₀ h2).comp ht.bijective

/-- The dressing vector fields of `c` and `t` are the vector fields of `r = c + t`. -/
theorem dressingVectorField_eq_rMatrixVectorField
    {c t : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G} (ht : LieAlgebra.IsClassicalTwist 𝕜 c t)
    (ξ : Module.Dual 𝕜 (GroupLieAlgebra I G)) :
    dressingVectorField c t ht ξ = rMatrixVectorField (c + t) ξ :=
  congrArg (fun r => rMatrixVectorField r ξ) (add_comm t c)

/-- The dressing action is additive in the linear form. -/
theorem dressingVectorField_dual_add {c t : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G}
    (ht : LieAlgebra.IsClassicalTwist 𝕜 c t) (ξ η : Module.Dual 𝕜 (GroupLieAlgebra I G)) (h : G) :
    dressingVectorField c t ht (ξ + η) h =
      dressingVectorField c t ht ξ h + dressingVectorField c t ht η h :=
  rMatrixVectorField_dual_add (t + c) ξ η h

/-- The dressing action is homogeneous in the linear form. -/
theorem dressingVectorField_dual_smul {c t : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G}
    (ht : LieAlgebra.IsClassicalTwist 𝕜 c t) (a : 𝕜) (ξ : Module.Dual 𝕜 (GroupLieAlgebra I G))
    (h : G) : dressingVectorField c t ht (a • ξ) h = a • dressingVectorField c t ht ξ h :=
  rMatrixVectorField_dual_smul (t + c) a ξ h

/-- The two elements `r₊(ξ)` and `r₋(ξ)` of the dressing action are the components of the
dressing embedding `HopfAlgebra.dressingEmbedding` of the Lie bialgebra library at `r = t + c`. -/
theorem dressingVectorField_eq_dressingEmbedding
    {c t : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G} (ht : LieAlgebra.IsClassicalTwist 𝕜 c t)
    (ξ : Module.Dual 𝕜 (GroupLieAlgebra I G)) (h : G) :
    dressingVectorField c t ht ξ h =
      leftRightAdjointVectorFields.right (HopfAlgebra.dressingEmbedding (t + c) ξ).1 h -
        mulInvariantVectorField (HopfAlgebra.dressingEmbedding (t + c) ξ).2 h :=
  rfl

/-- In a commutative group the dressing vector field of `ξ` is the invariant vector field of
`2 (ξ ⊗ id)(c)`: the twist drops out. -/
theorem dressingVectorField_of_comm {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
    [CommGroup G] [LieGroup I (minSmoothness 𝕜 3) G]
    {c t : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G} (ht : LieAlgebra.IsClassicalTwist 𝕜 c t)
    (ξ : Module.Dual 𝕜 (GroupLieAlgebra I G)) (h : G) :
    dressingVectorField c t ht ξ h =
      mulInvariantVectorField ((2 : 𝕜) • TensorProduct.lid 𝕜 _ (ξ.rTensor _ c)) h := by
  have e : t + c + TensorProduct.comm 𝕜 _ _ (t + c) = c + c := by
    rw [map_add, ht.comm_eq, ht.comm_eq_neg]
    abel
  have e' : TensorProduct.lid 𝕜 _ (ξ.rTensor _ (c + c)) =
      (2 : 𝕜) • TensorProduct.lid 𝕜 _ (ξ.rTensor _ c) := by
    rw [map_add, map_add, two_smul]
  exact (rMatrixVectorField_eq_mulInvariantVectorField_of_comm (t + c) ξ h).trans (by rw [e, e'])

end Twist

section Units

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {R : Type*} [NormedRing R] [CompleteSpace R]
  [NormedAlgebra 𝕜 R]

/-- In the group of units of a complete normed algebra, for instance a general linear group, the
vector field of `ξ` for `r = x ⊗ y` is `g ↦ ξ(x) y g + ξ(y) g x`: here `r₊(ξ) = ξ(x) y`
multiplies on the left and `r₋(ξ) = -ξ(y) x` on the right. -/
theorem rMatrixVectorField_units_tmul (x y : R) (ξ : Module.Dual 𝕜 R) (g : Rˣ) :
    (rMatrixVectorField (I := 𝓘(𝕜, R)) (G := Rˣ) (x ⊗ₜ[𝕜] y) ξ g : R) =
      ξ x • (y * (g : R)) + ξ y • ((g : R) * x) :=
  (rMatrixVectorField_tmul (I := 𝓘(𝕜, R)) (G := Rˣ) x y ξ g).trans
    (congrArg₂ (fun u v : R => ξ x • u + ξ y • v) (Units.mfderiv_mul_right_apply g 1 y)
      (Units.mfderiv_mul_left_apply g 1 x))

/-- In the group of units of a complete normed algebra the vector field of `ξ` for a tensor `r`
is `g ↦ (ξ ⊗ id)(r) g - g (-(id ⊗ ξ)(r))`, with the products of the algebra. -/
theorem rMatrixVectorField_units_apply (r : R ⊗[𝕜] R) (ξ : Module.Dual 𝕜 R) (g : Rˣ) :
    (rMatrixVectorField (I := 𝓘(𝕜, R)) (G := Rˣ) r ξ g : R) =
      TensorProduct.lid 𝕜 R (ξ.rTensor R r) * (g : R) -
        (g : R) * -TensorProduct.rid 𝕜 R (ξ.lTensor R r) :=
  congrArg₂ (fun u v : R => u - v)
    (Units.mfderiv_mul_right_apply g 1 (TensorProduct.lid 𝕜 R (ξ.rTensor R r)))
    (Units.mfderiv_mul_left_apply g 1 (-TensorProduct.rid 𝕜 R (ξ.lTensor R r)))

/-- In the group of units of a complete normed algebra, for instance a general linear group, the
dressing vector field of `ξ` is `g ↦ r₊(ξ) g - g r₋(ξ)` with the products of the algebra, where
`r₊(ξ) = (ξ ⊗ id)(t + c)` and `r₋(ξ) = -(id ⊗ ξ)(t + c)`: the first multiplies on the left and
the second on the right. -/
theorem dressingVectorField_units {c t : R ⊗[𝕜] R}
    (ht : LieAlgebra.IsClassicalTwist (L := GroupLieAlgebra 𝓘(𝕜, R) Rˣ) 𝕜 c t)
    (ξ : Module.Dual 𝕜 R) (g : Rˣ) :
    (dressingVectorField (I := 𝓘(𝕜, R)) (G := Rˣ) c t ht ξ g : R) =
      TensorProduct.lid 𝕜 R (ξ.rTensor R (t + c)) * (g : R) -
        (g : R) * -TensorProduct.rid 𝕜 R (ξ.lTensor R (t + c)) :=
  rMatrixVectorField_units_apply (t + c) ξ g

/-- The datum of the source on the multiplicative group `GL₁ = 𝕜ˣ`: for `a ≠ 0` the element
`c = a (1 ⊗ 1)` is nondegenerate, invariant and symmetric, and `t = 0` is a classical twist for
it. -/
theorem isClassicalTwist_units_self [CompleteSpace 𝕜] {a : 𝕜} (ha : a ≠ 0) :
    LieAlgebra.IsClassicalTwist (L := GroupLieAlgebra 𝓘(𝕜, 𝕜) 𝕜ˣ) 𝕜
      (a • ((1 : 𝕜) ⊗ₜ[𝕜] (1 : 𝕜))) 0 :=
  Units.isClassicalTwist_self ha

/-- The dressing action of `GL₁ = 𝕜ˣ` for `c = a (1 ⊗ 1)` and the twist `t = 0`: the dressing
vector field of `ξ` is `g ↦ 2 a ξ(1) g`. -/
theorem dressingVectorField_units_self [CompleteSpace 𝕜] {a : 𝕜} (ha : a ≠ 0)
    (ξ : Module.Dual 𝕜 𝕜) (g : 𝕜ˣ) :
    (dressingVectorField (I := 𝓘(𝕜, 𝕜)) (G := 𝕜ˣ) (a • ((1 : 𝕜) ⊗ₜ[𝕜] (1 : 𝕜))) 0
      (isClassicalTwist_units_self ha) ξ g : 𝕜) = 2 * a * ξ 1 * (g : 𝕜) := by
  have e : (0 + a • ((1 : 𝕜) ⊗ₜ[𝕜] (1 : 𝕜)) : 𝕜 ⊗[𝕜] 𝕜) = a ⊗ₜ[𝕜] (1 : 𝕜) := by
    rw [zero_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hξ : ξ a = a * ξ 1 := by
    have := ξ.map_smul a 1
    rwa [smul_eq_mul, mul_one, smul_eq_mul] at this
  have key : ξ a • (1 * (g : 𝕜)) + ξ 1 • ((g : 𝕜) * a) = 2 * a * ξ 1 * (g : 𝕜) := by
    rw [hξ, smul_eq_mul, smul_eq_mul]
    ring
  exact (congrArg (fun r : 𝕜 ⊗[𝕜] 𝕜 =>
    (rMatrixVectorField (I := 𝓘(𝕜, 𝕜)) (G := 𝕜ˣ) r ξ g : 𝕜)) e).trans
      ((rMatrixVectorField_units_tmul a 1 ξ g).trans key)

end Units

section Torus

/-- The datum of the source on the split torus `(ℝ × ℝ)ˣ` of rank two, whose Lie algebra `ℝ × ℝ`
is abelian, with `e₁ = (1, 0)` and `e₂ = (0, 1)`: the element `c = e₁ ⊗ e₁ + e₂ ⊗ e₂` is
nondegenerate, invariant and symmetric, and `t = e₁ ⊗ e₂ - e₂ ⊗ e₁` is a classical twist for
it. -/
theorem isClassicalTwist_torus :
    LieAlgebra.IsClassicalTwist (L := GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)ˣ) ℝ
      (((1 : ℝ), (0 : ℝ)) ⊗ₜ[ℝ] ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) ⊗ₜ[ℝ] ((0 : ℝ), (1 : ℝ)))
      (((1 : ℝ), (0 : ℝ)) ⊗ₜ[ℝ] ((0 : ℝ), (1 : ℝ)) -
        ((0 : ℝ), (1 : ℝ)) ⊗ₜ[ℝ] ((1 : ℝ), (0 : ℝ))) :=
  Units.isClassicalTwist_prod

/-- The dressing action of the torus `(ℝ × ℝ)ˣ` for `c = e₁ ⊗ e₁ + e₂ ⊗ e₂` and the twist
`t = e₁ ⊗ e₂ - e₂ ⊗ e₁`: for the first coordinate `ξ` one has `r₊(ξ) = e₁ + e₂` and
`r₋(ξ) = e₂ - e₁`, and the dressing vector field of `ξ` is `g ↦ (2 g₁, 0)`. -/
theorem dressingVectorField_torus (g : (ℝ × ℝ)ˣ) :
    (dressingVectorField (I := 𝓘(ℝ, ℝ × ℝ)) (G := (ℝ × ℝ)ˣ)
      (((1 : ℝ), (0 : ℝ)) ⊗ₜ[ℝ] ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) ⊗ₜ[ℝ] ((0 : ℝ), (1 : ℝ)))
      (((1 : ℝ), (0 : ℝ)) ⊗ₜ[ℝ] ((0 : ℝ), (1 : ℝ)) -
        ((0 : ℝ), (1 : ℝ)) ⊗ₜ[ℝ] ((1 : ℝ), (0 : ℝ)))
      isClassicalTwist_torus (LinearMap.fst ℝ ℝ ℝ) g : ℝ × ℝ) = (2 * (g : ℝ × ℝ).1, 0) := by
  refine (dressingVectorField_units isClassicalTwist_torus (LinearMap.fst ℝ ℝ ℝ) g).trans ?_
  refine Prod.ext ?_ ?_
  · simp
    ring
  · simp

end Torus

section GeneralLinear

open Matrix

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [local instance 1100] UniformSpace.toTopologicalSpace PseudoMetricSpace.toUniformSpace

/-- Half the Casimir element of the trace form of the real `2 × 2` matrices:
`c = ½ Σ E_ij ⊗ E_ji`, with `E_ij` the matrix units for the indices `0` and `1`. -/
noncomputable def generalLinearTwoCasimir :
    Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (single 0 0 1 ⊗ₜ[ℝ] single 0 0 1 + single 1 1 1 ⊗ₜ[ℝ] single 1 1 1 +
    single 0 1 1 ⊗ₜ[ℝ] single 1 0 1 + single 1 0 1 ⊗ₜ[ℝ] single 0 1 1)

/-- The standard twist of the real `2 × 2` matrices: `t = ½ (E₁₀ ⊗ E₀₁ - E₀₁ ⊗ E₁₀)`. -/
noncomputable def generalLinearTwoTwist :
    Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (single 1 0 1 ⊗ₜ[ℝ] single 0 1 1 - single 0 1 1 ⊗ₜ[ℝ] single 1 0 1)

/-- The datum of the source on `GL₂(ℝ)`, the group of units of the real `2 × 2` matrices: half
the Casimir element `c` of the trace form is nondegenerate, invariant and symmetric, and the
standard twist `t` is a classical twist for it; `r = t + c` is the standard r-matrix
`½ (E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁) + E₁₀ ⊗ E₀₁`. -/
theorem isClassicalTwist_generalLinear_two :
    LieAlgebra.IsClassicalTwist (L := GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ) ℝ generalLinearTwoCasimir generalLinearTwoTwist :=
  isClassicalTwist_gl2

/-- The vector field of a linear form `ξ` on `GL₂(ℝ)` for the standard r-matrix `r = t + c`: one
has `r₊(ξ) = ½ ξ(E₀₀) E₀₀ + ½ ξ(E₁₁) E₁₁ + ξ(E₁₀) E₀₁`, upper triangular, and
`r₋(ξ) = -(½ ξ(E₀₀) E₀₀ + ½ ξ(E₁₁) E₁₁ + ξ(E₀₁) E₁₀)`, lower triangular, and the field is
`g ↦ r₊(ξ) g - g r₋(ξ)`. -/
theorem rMatrixVectorField_generalLinear_two
    (ξ : Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ)) (g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
    (rMatrixVectorField (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
      (generalLinearTwoTwist + generalLinearTwoCasimir) ξ g : Matrix (Fin 2) (Fin 2) ℝ) =
      ((1 / 2 * ξ (single 0 0 1)) • single 0 0 (1 : ℝ) +
          (1 / 2 * ξ (single 1 1 1)) • single 1 1 (1 : ℝ) + ξ (single 1 0 1) • single 0 1 (1 : ℝ)) *
          (g : Matrix (Fin 2) (Fin 2) ℝ) +
        (g : Matrix (Fin 2) (Fin 2) ℝ) * ((1 / 2 * ξ (single 0 0 1)) • single 0 0 (1 : ℝ) +
          (1 / 2 * ξ (single 1 1 1)) • single 1 1 (1 : ℝ) +
            ξ (single 0 1 1) • single 1 0 (1 : ℝ)) := by
  refine (rMatrixVectorField_units_apply (𝕜 := ℝ)
    (generalLinearTwoTwist + generalLinearTwoCasimir) ξ g).trans ?_
  have e : generalLinearTwoTwist + generalLinearTwoCasimir = gl2Casimir + gl2Twist :=
    add_comm _ _
  rw [e, lid_rTensor_gl2Casimir_add_gl2Twist, rid_lTensor_gl2Casimir_add_gl2Twist, mul_neg,
    sub_neg_eq_add]
  rfl

/-- In the dressing action of `GL₂(ℝ)` for the standard twist, the coordinate `E₁₀*`, the lower
left entry, acts by `g ↦ E₀₁ g`: a left translation by an upper triangular element. -/
theorem dressingVectorField_generalLinear_two_lower (g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
    (dressingVectorField (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
      generalLinearTwoCasimir generalLinearTwoTwist isClassicalTwist_generalLinear_two
      (Matrix.entryLinearMap ℝ ℝ 1 0) g : Matrix (Fin 2) (Fin 2) ℝ) =
      single 0 1 1 * (g : Matrix (Fin 2) (Fin 2) ℝ) := by
  have key : ((1 / 2 * Matrix.entryLinearMap ℝ ℝ 1 0 (single 0 0 1)) • single 0 0 (1 : ℝ) +
      (1 / 2 * Matrix.entryLinearMap ℝ ℝ 1 0 (single 1 1 1)) • single 1 1 (1 : ℝ) +
        Matrix.entryLinearMap ℝ ℝ 1 0 (single 1 0 1) • single 0 1 (1 : ℝ)) *
        (g : Matrix (Fin 2) (Fin 2) ℝ) +
      (g : Matrix (Fin 2) (Fin 2) ℝ) *
        ((1 / 2 * Matrix.entryLinearMap ℝ ℝ 1 0 (single 0 0 1)) • single 0 0 (1 : ℝ) +
          (1 / 2 * Matrix.entryLinearMap ℝ ℝ 1 0 (single 1 1 1)) • single 1 1 (1 : ℝ) +
            Matrix.entryLinearMap ℝ ℝ 1 0 (single 0 1 1) • single 1 0 (1 : ℝ)) =
      single 0 1 1 * (g : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp
  exact (rMatrixVectorField_generalLinear_two (Matrix.entryLinearMap ℝ ℝ 1 0) g).trans key

/-- In the dressing action of `GL₂(ℝ)` for the standard twist, the coordinate `E₀₁*`, the upper
right entry, acts by `g ↦ g E₁₀`: a right translation by a lower triangular element. -/
theorem dressingVectorField_generalLinear_two_upper (g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
    (dressingVectorField (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
      generalLinearTwoCasimir generalLinearTwoTwist isClassicalTwist_generalLinear_two
      (Matrix.entryLinearMap ℝ ℝ 0 1) g : Matrix (Fin 2) (Fin 2) ℝ) =
      (g : Matrix (Fin 2) (Fin 2) ℝ) * single 1 0 1 := by
  have key : ((1 / 2 * Matrix.entryLinearMap ℝ ℝ 0 1 (single 0 0 1)) • single 0 0 (1 : ℝ) +
      (1 / 2 * Matrix.entryLinearMap ℝ ℝ 0 1 (single 1 1 1)) • single 1 1 (1 : ℝ) +
        Matrix.entryLinearMap ℝ ℝ 0 1 (single 1 0 1) • single 0 1 (1 : ℝ)) *
        (g : Matrix (Fin 2) (Fin 2) ℝ) +
      (g : Matrix (Fin 2) (Fin 2) ℝ) *
        ((1 / 2 * Matrix.entryLinearMap ℝ ℝ 0 1 (single 0 0 1)) • single 0 0 (1 : ℝ) +
          (1 / 2 * Matrix.entryLinearMap ℝ ℝ 0 1 (single 1 1 1)) • single 1 1 (1 : ℝ) +
            Matrix.entryLinearMap ℝ ℝ 0 1 (single 0 1 1) • single 1 0 (1 : ℝ)) =
      (g : Matrix (Fin 2) (Fin 2) ℝ) * single 1 0 1 := by
    simp
  exact (rMatrixVectorField_generalLinear_two (Matrix.entryLinearMap ℝ ℝ 0 1) g).trans key

/-- In the dressing action of `GL₂(ℝ)` for the standard twist, a diagonal coordinate `E_ii*`
acts by `g ↦ ½ (E_ii g + g E_ii)`: the diagonal part of `r` is that of `c` alone and acts on
both sides. -/
theorem dressingVectorField_generalLinear_two_diagonal (i : Fin 2)
    (g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
    (dressingVectorField (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
      generalLinearTwoCasimir generalLinearTwoTwist isClassicalTwist_generalLinear_two
      (Matrix.entryLinearMap ℝ ℝ i i) g : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 / 2 : ℝ) • (single i i 1 * (g : Matrix (Fin 2) (Fin 2) ℝ) +
        (g : Matrix (Fin 2) (Fin 2) ℝ) * single i i 1) := by
  have key : ((1 / 2 * Matrix.entryLinearMap ℝ ℝ i i (single 0 0 1)) • single 0 0 (1 : ℝ) +
      (1 / 2 * Matrix.entryLinearMap ℝ ℝ i i (single 1 1 1)) • single 1 1 (1 : ℝ) +
        Matrix.entryLinearMap ℝ ℝ i i (single 1 0 1) • single 0 1 (1 : ℝ)) *
        (g : Matrix (Fin 2) (Fin 2) ℝ) +
      (g : Matrix (Fin 2) (Fin 2) ℝ) *
        ((1 / 2 * Matrix.entryLinearMap ℝ ℝ i i (single 0 0 1)) • single 0 0 (1 : ℝ) +
          (1 / 2 * Matrix.entryLinearMap ℝ ℝ i i (single 1 1 1)) • single 1 1 (1 : ℝ) +
            Matrix.entryLinearMap ℝ ℝ i i (single 0 1 1) • single 1 0 (1 : ℝ)) =
      (1 / 2 : ℝ) • (single i i 1 * (g : Matrix (Fin 2) (Fin 2) ℝ) +
        (g : Matrix (Fin 2) (Fin 2) ℝ) * single i i 1) := by
    have e : ∀ j : Fin 2, (single j j (2⁻¹ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        (2⁻¹ : ℝ) • single j j 1 := fun j => by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    fin_cases i
    · simp
      rw [e, Matrix.smul_mul, Matrix.mul_smul]
    · simp
      rw [e, Matrix.smul_mul, Matrix.mul_smul]
  exact (rMatrixVectorField_generalLinear_two (Matrix.entryLinearMap ℝ ℝ i i) g).trans key

end GeneralLinear

section Quaternion

/-- In the unit quaternions, for `r = 1 ⊗ i` and the real part `ξ`, the vector field of
`ξ` has the value `ξ(1) i j + ξ(i) j = k` at `j`. -/
theorem rMatrixVectorField_quaternion :
    (rMatrixVectorField (I := 𝓘(ℝ, ℍ[ℝ])) (G := (ℍ[ℝ])ˣ)
      ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] (Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0])
      (QuaternionAlgebra.reₗ (-1) 0 (-1)) Quaternion.unitJ : ℍ[ℝ]) =
      (Quaternion.equivTuple ℝ).symm ![0, 0, 0, 1] := by
  have key : (1 : ℝ) • ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0] *
      ((Quaternion.unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ])) +
      (0 : ℝ) • (((Quaternion.unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) * 1) =
      (Quaternion.equivTuple ℝ).symm ![0, 0, 0, 1] := by
    rw [Quaternion.i_mul_unitJ, one_smul, zero_smul, add_zero]
  exact (rMatrixVectorField_units_tmul (𝕜 := ℝ) (1 : ℍ[ℝ])
    ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0]) (QuaternionAlgebra.reₗ (-1) 0 (-1))
    Quaternion.unitJ).trans key

/-- In the unit quaternions, for `r = i ⊗ 1` and the real part `ξ`, the vector field of
`ξ` has the value `ξ(i) j + ξ(1) j i = -k` at `j`: the two legs of `r` do not play the same
role. -/
theorem rMatrixVectorField_quaternion_flip :
    (rMatrixVectorField (I := 𝓘(ℝ, ℍ[ℝ])) (G := (ℍ[ℝ])ˣ)
      ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0] ⊗ₜ[ℝ] (1 : ℍ[ℝ]))
      (QuaternionAlgebra.reₗ (-1) 0 (-1)) Quaternion.unitJ : ℍ[ℝ]) =
      (Quaternion.equivTuple ℝ).symm ![0, 0, 0, -1] := by
  have key : (0 : ℝ) • (1 * ((Quaternion.unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ])) +
      (1 : ℝ) • (((Quaternion.unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) *
        (Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0]) =
      (Quaternion.equivTuple ℝ).symm ![0, 0, 0, -1] := by
    rw [Quaternion.unitJ_mul_i, one_smul, zero_smul, zero_add]
  exact (rMatrixVectorField_units_tmul (𝕜 := ℝ) ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0])
    (1 : ℍ[ℝ]) (QuaternionAlgebra.reₗ (-1) 0 (-1)) Quaternion.unitJ).trans key

end Quaternion

end LieGroup
