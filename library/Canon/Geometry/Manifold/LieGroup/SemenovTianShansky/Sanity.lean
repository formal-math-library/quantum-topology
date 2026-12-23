import Canon.Geometry.Manifold.LieGroup.SemenovTianShansky
import Canon.AlgebraicTopology.FactorizationHomology.CharacterStack
import Canon.Lemmas.LinearAlgebra.TensorHalves
import Canon.Lemmas.Manifold.GeneralLinearTwoTwist
import Canon.Lemmas.Manifold.TranslationAtOne
import Canon.Lemmas.Manifold.UnitJProducts

/-!
# Tests for the Semenov-Tian-Shansky bivector of a Lie group

* The linear maps `leftInvariantAt h`, `rightInvariantAt h` and `adjointAt h` give the values at
  `h` of the left-invariant, right-invariant and adjoint vector fields.
* The bivector `ρ^{ad,ad} + t^{r,l} - t^{l,r}` of a tensor `r`: for `r = x ⊗ y` it is
  `½ (x^ad ⊗ y^ad - y^ad ⊗ x^ad) + ½ (x^r ⊗ y^l + y^r ⊗ x^l) - ½ (x^l ⊗ y^r + y^l ⊗ x^r)`; it is
  additive in `r`, and the two halves of `r` are `TensorProduct.antisymmPart` and
  `TensorProduct.symmPart`. For a symmetric `r` it is `r^{r,l} - r^{l,r}` and for an
  antisymmetric `r` it is `r^{ad,ad}`, so that `π_STS = π_{STS,φ} + ρ^ad`. In the group of units
  of a complete normed algebra its pairing with two linear forms is computed from
  `x^r(g) = x g`, `x^l(g) = g x`, `x^ad(g) = x g - g x`; two values in the unit quaternions at
  `j` fix the signs and the places of the labels.
* The Semenov-Tian-Shansky bivector of a classical r-matrix is antisymmetric, vanishes at the
  identity, and vanishes on a commutative group.
* In `GL₂(ℝ)` the standard r-matrix `r = ½ (E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁) + E₁₀ ⊗ E₀₁`, the indices
  being `0` and `1`, is a classical r-matrix: it solves the classical Yang–Baxter equation, its
  symmetric part is `½ Σ E_ij ⊗ E_ji` and its antisymmetric part `½ (E₁₀ ⊗ E₀₁ - E₀₁ ⊗ E₁₀)` is
  a classical twist for it. The brackets of the entries of `g` for `π_STS` are
  `{g₀₁, g₁₀} = g₁₁ (g₁₁ - g₀₀)`, `{g₀₀, g₀₁} = -g₀₁ g₁₁` and `{g₀₀, g₁₁} = 0`.
* The zero tensor is not a classical r-matrix: its symmetric part is degenerate.
-/

namespace LieGroup

open scoped Manifold TensorProduct Quaternion

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*} [TopologicalSpace H] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H} {G : Type*}
  [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The linear map `leftInvariantAt h` sends `x` to the value at `h` of its left-invariant vector
field. -/
theorem leftInvariantAt_apply (h : G) (x : GroupLieAlgebra I G) :
    leftInvariantAt h x = mulInvariantVectorField x h :=
  rfl

/-- The linear map `rightInvariantAt h` sends `x` to the value at `h` of its right-invariant
vector field. -/
theorem rightInvariantAt_apply (h : G) (x : GroupLieAlgebra I G) :
    rightInvariantAt h x = leftRightAdjointVectorFields.right x h :=
  rfl

/-- The linear map `adjointAt h` sends `x` to the value at `h` of its adjoint vector field. -/
theorem adjointAt_apply (h : G) (x : GroupLieAlgebra I G) :
    adjointAt h x = leftRightAdjointVectorFields.adjoint x h :=
  rfl

/-- The adjoint vector fields are the differences `x^r - x^l`, as linear maps. -/
theorem adjointAt_eq_sub (h : G) :
    (adjointAt h : GroupLieAlgebra I G →ₗ[𝕜] TangentSpace I h) =
      rightInvariantAt h - leftInvariantAt h :=
  rfl

variable [Invertible (2 : 𝕜)]

/-- For `r = x ⊗ y`, with `ρ = ½ (x ⊗ y - y ⊗ x)` and `t = ½ (x ⊗ y + y ⊗ x)`, the
Semenov-Tian-Shansky bivector is
`½ (x^ad ⊗ y^ad - y^ad ⊗ x^ad) + ½ (x^r ⊗ y^l + y^r ⊗ x^l) - ½ (x^l ⊗ y^r + y^l ⊗ x^r)`. -/
theorem rMatrixBivector_tmul (x y : GroupLieAlgebra I G) (h : G) :
    rMatrixBivector (x ⊗ₜ[𝕜] y) h =
      (⅟2 : 𝕜) • (leftRightAdjointVectorFields.adjoint x h ⊗ₜ[𝕜]
            leftRightAdjointVectorFields.adjoint y h -
          leftRightAdjointVectorFields.adjoint y h ⊗ₜ[𝕜]
            leftRightAdjointVectorFields.adjoint x h) +
      ((⅟2 : 𝕜) • (leftRightAdjointVectorFields.right x h ⊗ₜ[𝕜] mulInvariantVectorField y h +
          leftRightAdjointVectorFields.right y h ⊗ₜ[𝕜] mulInvariantVectorField x h) -
        (⅟2 : 𝕜) • (mulInvariantVectorField x h ⊗ₜ[𝕜] leftRightAdjointVectorFields.right y h +
          mulInvariantVectorField y h ⊗ₜ[𝕜] leftRightAdjointVectorFields.right x h)) := by
  simp only [rMatrixBivector, TensorProduct.comm_tmul, map_smul, map_add, map_sub,
    TensorProduct.map_tmul]
  rfl

/-- The Semenov-Tian-Shansky bivector is additive in `r`. -/
theorem rMatrixBivector_add (r r' : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G)
    (h : G) :
    rMatrixBivector (r + r') h =
      rMatrixBivector r h + rMatrixBivector r' h := by
  simp only [rMatrixBivector, map_add, smul_add, add_sub_add_comm]
  abel

/-- The antisymmetric and the symmetric part of `r` in the Semenov-Tian-Shansky bivector are the
parts `TensorProduct.antisymmPart` and `TensorProduct.symmPart` of the library. -/
theorem rMatrixBivector_eq_antisymmPart_symmPart
    (r : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G) (h : G) :
    rMatrixBivector r h =
      TensorProduct.map (adjointAt h) (adjointAt h) (TensorProduct.antisymmPart r) +
        (TensorProduct.map (rightInvariantAt h) (leftInvariantAt h) (TensorProduct.symmPart r) -
          TensorProduct.map (leftInvariantAt h) (rightInvariantAt h)
            (TensorProduct.symmPart r)) :=
  rfl

/-- For a symmetric `r`, where `ρ = 0` and `t = r`, the Semenov-Tian-Shansky bivector is
`r^{r,l} - r^{l,r}`: this is the bivector `π_{STS,φ}` of the quasi-Poisson structure. -/
theorem rMatrixBivector_of_comm_eq
    {r : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G} (hr : TensorProduct.comm 𝕜 _ _ r = r)
    (h : G) :
    rMatrixBivector r h =
      TensorProduct.map (rightInvariantAt h) (leftInvariantAt h) r -
        TensorProduct.map (leftInvariantAt h) (rightInvariantAt h) r := by
  have e : (⅟2 : 𝕜) • (r + r) = r := by
    rw [← two_smul 𝕜 r, smul_smul, invOf_mul_self, one_smul]
  rw [rMatrixBivector, hr, sub_self, smul_zero, map_zero, zero_add, e]

/-- For an antisymmetric `r`, where `ρ = r` and `t = 0`, the Semenov-Tian-Shansky bivector is
`r^{ad,ad}`, the image of `r` under the infinitesimal conjugation action. -/
theorem rMatrixBivector_of_comm_eq_neg
    {r : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G} (hr : TensorProduct.comm 𝕜 _ _ r = -r)
    (h : G) :
    rMatrixBivector r h = TensorProduct.map (adjointAt h) (adjointAt h) r := by
  have e : (⅟2 : 𝕜) • (r - -r) = r := by
    rw [sub_neg_eq_add, ← two_smul 𝕜 r, smul_smul, invOf_mul_self, one_smul]
  rw [rMatrixBivector, hr, e, add_neg_cancel, smul_zero, map_zero, map_zero, sub_zero,
    add_zero]

/-- The Semenov-Tian-Shansky bivector is antisymmetric: the flip of the two factors changes its
sign. -/
theorem comm_rMatrixBivector (r : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G)
    (h : G) :
    TensorProduct.comm 𝕜 _ _ (rMatrixBivector r h) =
      -rMatrixBivector r h := by
  have e1 : TensorProduct.comm 𝕜 _ _ ((⅟2 : 𝕜) • (r - TensorProduct.comm 𝕜 _ _ r)) =
      -((⅟2 : 𝕜) • (r - TensorProduct.comm 𝕜 _ _ r)) := by
    rw [map_smul, map_sub, TensorProduct.comm_comm, ← smul_neg, neg_sub]
  have e2 : TensorProduct.comm 𝕜 _ _ ((⅟2 : 𝕜) • (r + TensorProduct.comm 𝕜 _ _ r)) =
      (⅟2 : 𝕜) • (r + TensorProduct.comm 𝕜 _ _ r) := by
    rw [map_smul, map_add, TensorProduct.comm_comm, add_comm]
  simp only [rMatrixBivector, map_add, map_sub, ← TensorProduct.map_comm, e1, e2,
    map_neg]
  abel

/-- The Semenov-Tian-Shansky bivector vanishes at the identity: there the adjoint vector fields
vanish and the left- and the right-invariant vector field of `x` both have the value `x`. -/
theorem rMatrixBivector_one (r : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G) :
    rMatrixBivector r (1 : G) = 0 := by
  have hRL : (rightInvariantAt (1 : G) : GroupLieAlgebra I G →ₗ[𝕜] TangentSpace I (1 : G)) =
      leftInvariantAt (1 : G) :=
    LinearMap.ext fun x => (mfderiv_mul_one_apply x).trans (mfderiv_one_mul_apply x).symm
  have hA : (adjointAt (1 : G) : GroupLieAlgebra I G →ₗ[𝕜] TangentSpace I (1 : G)) = 0 := by
    rw [adjointAt_eq_sub, hRL, sub_self]
  rw [rMatrixBivector, hA, hRL, sub_self, add_zero, TensorProduct.map_zero_left,
    LinearMap.zero_apply]

/-- In a commutative group the Semenov-Tian-Shansky bivector vanishes. -/
theorem rMatrixBivector_eq_zero_of_comm {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [CommGroup G] (r : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G)
    (h : G) :
    rMatrixBivector r h = 0 := by
  have hRL : (rightInvariantAt h : GroupLieAlgebra I G →ₗ[𝕜] TangentSpace I h) =
      leftInvariantAt h :=
    LinearMap.ext fun x => mfderiv_mul_comm_apply h x
  have hA : (adjointAt h : GroupLieAlgebra I G →ₗ[𝕜] TangentSpace I h) = 0 := by
    rw [adjointAt_eq_sub, hRL, sub_self]
  rw [rMatrixBivector, hA, hRL, sub_self, add_zero, TensorProduct.map_zero_left,
    LinearMap.zero_apply]

end General

section Units

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Invertible (2 : 𝕜)] {R : Type*} [NormedRing R]
  [CompleteSpace R] [NormedAlgebra 𝕜 R]

/-- In the group of units of a complete normed algebra, for instance a general linear group, the
pairing of the Semenov-Tian-Shansky bivector of `r = x ⊗ y` at `g` with two linear forms `ξ` and
`η`, which is the Poisson bracket at `g` of the functions `ξ` and `η`: here `x^r(g) = x g`,
`x^l(g) = g x` and `x^ad(g) = x g - g x`. -/
theorem rMatrixBivector_units_tmul (x y : R) (ξ η : Module.Dual 𝕜 R) (g : Rˣ) :
    TensorProduct.dualDistrib 𝕜 R R (ξ ⊗ₜ[𝕜] η)
        (rMatrixBivector (I := 𝓘(𝕜, R)) (G := Rˣ) (x ⊗ₜ[𝕜] y) g) =
      ⅟2 * (ξ (x * g - g * x) * η (y * g - g * y) - ξ (y * g - g * y) * η (x * g - g * x)) +
        (⅟2 * (ξ (x * g) * η (g * y) + ξ (y * g) * η (g * x)) -
          ⅟2 * (ξ (g * x) * η (y * g) + ξ (g * y) * η (x * g))) := by
  have hR : ∀ z : R, rightInvariantAt (I := 𝓘(𝕜, R)) (G := Rˣ) g z = z * (g : R) := fun z =>
    Units.mfderiv_mul_right_apply g 1 z
  have hL : ∀ z : R, leftInvariantAt (I := 𝓘(𝕜, R)) (G := Rˣ) g z = (g : R) * z := fun z =>
    Units.mfderiv_mul_left_apply g 1 z
  have hA : ∀ z : R, adjointAt (I := 𝓘(𝕜, R)) (G := Rˣ) g z = z * (g : R) - (g : R) * z :=
    fun z => congrArg₂ (fun a b : R => a - b) (hR z) (hL z)
  exact (map_add _ _ _).trans (congrArg₂ (fun a b : 𝕜 => a + b)
    (TensorProduct.dualDistrib_map_half_sub _ _ ξ η (hA x) (hA y) (hA x) (hA y))
    ((map_sub _ _ _).trans (congrArg₂ (fun a b : 𝕜 => a - b)
      (TensorProduct.dualDistrib_map_half_add _ _ ξ η (hR x) (hR y) (hL x) (hL y))
      (TensorProduct.dualDistrib_map_half_add _ _ ξ η (hL x) (hL y) (hR x) (hR y)))))

end Units

section Quaternion

/-- The left- and right-invariant and the adjoint vector fields of the unit quaternions at `j`:
their values are `j z`, `z j` and `z j - j z`. -/
theorem invariantAt_unitJ (z : ℍ[ℝ]) :
    rightInvariantAt (I := 𝓘(ℝ, ℍ[ℝ])) (G := (ℍ[ℝ])ˣ) Quaternion.unitJ z =
        z * ((Quaternion.unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) ∧
      leftInvariantAt (I := 𝓘(ℝ, ℍ[ℝ])) (G := (ℍ[ℝ])ˣ) Quaternion.unitJ z =
        ((Quaternion.unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) * z ∧
      adjointAt (I := 𝓘(ℝ, ℍ[ℝ])) (G := (ℍ[ℝ])ˣ) Quaternion.unitJ z =
        z * ((Quaternion.unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) - ((Quaternion.unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) * z :=
  ⟨Units.mfderiv_mul_right_apply Quaternion.unitJ 1 z,
    Units.mfderiv_mul_left_apply Quaternion.unitJ 1 z,
    congrArg₂ (fun a b : ℍ[ℝ] => a - b) (Units.mfderiv_mul_right_apply Quaternion.unitJ 1 z)
      (Units.mfderiv_mul_left_apply Quaternion.unitJ 1 z)⟩

/-- In the unit quaternions, for `r = 1 ⊗ i`, the Semenov-Tian-Shansky bivector at `j` pairs to
`1` with the coordinates of `k` and of `j`: as `1^ad = 0`, only `t^{r,l} - t^{l,r}` contributes,
and the bivector is `k ⊗ j - j ⊗ k`. -/
theorem rMatrixBivector_quaternion :
    TensorProduct.dualDistrib ℝ ℍ[ℝ] ℍ[ℝ]
        ((QuaternionAlgebra.imKₗ (-1) 0 (-1)) ⊗ₜ[ℝ] (QuaternionAlgebra.imJₗ (-1) 0 (-1)))
        (rMatrixBivector (I := 𝓘(ℝ, ℍ[ℝ])) (G := (ℍ[ℝ])ˣ)
          ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] (Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0]) Quaternion.unitJ) =
      1 := by
  have r1 := (invariantAt_unitJ 1).1.trans Quaternion.one_mul_unitJ
  have l1 := (invariantAt_unitJ 1).2.1.trans Quaternion.unitJ_mul_one
  have a1 := (invariantAt_unitJ 1).2.2.trans Quaternion.one_mul_unitJ_sub
  have ri := (invariantAt_unitJ ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0])).1.trans
    Quaternion.i_mul_unitJ
  have li := (invariantAt_unitJ ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0])).2.1.trans
    Quaternion.unitJ_mul_i
  have ai := (invariantAt_unitJ ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0])).2.2.trans
    Quaternion.i_mul_unitJ_sub
  have key : (⅟2 : ℝ) * (0 * 0 - 2 * 0) + (⅟2 * (0 * 0 + 1 * 1) - ⅟2 * (0 * 0 + -1 * 1)) = 1 := by
    rw [invOf_eq_inv]
    norm_num
  exact ((map_add _ _ _).trans (congrArg₂ (fun a b : ℝ => a + b)
    (TensorProduct.dualDistrib_map_half_sub _ _ _ _ a1 ai a1 ai)
    ((map_sub _ _ _).trans (congrArg₂ (fun a b : ℝ => a - b)
      (TensorProduct.dualDistrib_map_half_add _ _ _ _ r1 ri l1 li)
      (TensorProduct.dualDistrib_map_half_add _ _ _ _ l1 li r1 ri))))).trans key

/-- In the unit quaternions, for `r = i ⊗ k`, the Semenov-Tian-Shansky bivector at `j` pairs to
`2` with the coordinates of `i` and of `k`: here `i^ad = 2k` and `k^ad = -2i` at `j`, the part
`ρ^{ad,ad}` is `2 (i ⊗ k - k ⊗ i)`, and `t^{r,l}` and `t^{l,r}` cancel. -/
theorem rMatrixBivector_quaternion_adjoint :
    TensorProduct.dualDistrib ℝ ℍ[ℝ] ℍ[ℝ]
        ((QuaternionAlgebra.imIₗ (-1) 0 (-1)) ⊗ₜ[ℝ] (QuaternionAlgebra.imKₗ (-1) 0 (-1)))
        (rMatrixBivector (I := 𝓘(ℝ, ℍ[ℝ])) (G := (ℍ[ℝ])ˣ)
          ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0] ⊗ₜ[ℝ]
            (Quaternion.equivTuple ℝ).symm ![0, 0, 0, 1]) Quaternion.unitJ) =
      2 := by
  have ri := (invariantAt_unitJ ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0])).1.trans
    Quaternion.i_mul_unitJ
  have li := (invariantAt_unitJ ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0])).2.1.trans
    Quaternion.unitJ_mul_i
  have ai := (invariantAt_unitJ ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0])).2.2.trans
    Quaternion.i_mul_unitJ_sub
  have rk := (invariantAt_unitJ ((Quaternion.equivTuple ℝ).symm ![0, 0, 0, 1])).1.trans
    Quaternion.k_mul_unitJ
  have lk := (invariantAt_unitJ ((Quaternion.equivTuple ℝ).symm ![0, 0, 0, 1])).2.1.trans
    Quaternion.unitJ_mul_k
  have ak := (invariantAt_unitJ ((Quaternion.equivTuple ℝ).symm ![0, 0, 0, 1])).2.2.trans
    Quaternion.k_mul_unitJ_sub
  have key : (⅟2 : ℝ) * (0 * 0 - -2 * 2) + (⅟2 * (0 * 0 + -1 * -1) - ⅟2 * (0 * 0 + 1 * 1)) =
      2 := by
    rw [invOf_eq_inv]
    norm_num
  exact ((map_add _ _ _).trans (congrArg₂ (fun a b : ℝ => a + b)
    (TensorProduct.dualDistrib_map_half_sub _ _ _ _ ai ak ai ak)
    ((map_sub _ _ _).trans (congrArg₂ (fun a b : ℝ => a - b)
      (TensorProduct.dualDistrib_map_half_add _ _ _ _ ri rk li lk)
      (TensorProduct.dualDistrib_map_half_add _ _ _ _ li lk ri rk))))).trans key

end Quaternion

section Notion

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Invertible (2 : 𝕜)] {H : Type*}
  [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {I : ModelWithCorners 𝕜 E H}

/-- The Semenov-Tian-Shansky bivector of a classical r-matrix is antisymmetric: the flip of the
two factors changes its sign. -/
theorem comm_semenovTianShanskyBivector {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [LieGroup I (minSmoothness 𝕜 3) G]
    {r : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G}
    (hr : LieAlgebra.IsClassicalYangBaxter 𝕜 r)
    (ht : LieAlgebra.IsClassicalTwist 𝕜 ((⅟2 : 𝕜) • (r + TensorProduct.comm 𝕜 _ _ r))
      ((⅟2 : 𝕜) • (r - TensorProduct.comm 𝕜 _ _ r))) (h : G) :
    TensorProduct.comm 𝕜 _ _ (semenovTianShanskyBivector r hr ht h) =
      -semenovTianShanskyBivector r hr ht h :=
  comm_rMatrixBivector r h

/-- The Semenov-Tian-Shansky bivector of a classical r-matrix vanishes at the identity. -/
theorem semenovTianShanskyBivector_one {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [LieGroup I (minSmoothness 𝕜 3) G]
    {r : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G}
    (hr : LieAlgebra.IsClassicalYangBaxter 𝕜 r)
    (ht : LieAlgebra.IsClassicalTwist 𝕜 ((⅟2 : 𝕜) • (r + TensorProduct.comm 𝕜 _ _ r))
      ((⅟2 : 𝕜) • (r - TensorProduct.comm 𝕜 _ _ r))) :
    semenovTianShanskyBivector r hr ht (1 : G) = 0 :=
  rMatrixBivector_one r

/-- On a commutative Lie group the Semenov-Tian-Shansky bivector of a classical r-matrix
vanishes. -/
theorem semenovTianShanskyBivector_eq_zero_of_comm {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [CommGroup G] [LieGroup I (minSmoothness 𝕜 3) G]
    {r : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G}
    (hr : LieAlgebra.IsClassicalYangBaxter 𝕜 r)
    (ht : LieAlgebra.IsClassicalTwist 𝕜 ((⅟2 : 𝕜) • (r + TensorProduct.comm 𝕜 _ _ r))
      ((⅟2 : 𝕜) • (r - TensorProduct.comm 𝕜 _ _ r))) (h : G) :
    semenovTianShanskyBivector r hr ht h = 0 :=
  rMatrixBivector_eq_zero_of_comm r h

/-- The zero tensor on the Lie algebra of `ℝˣ` is not a classical r-matrix: its symmetric part
is zero, which is degenerate, so that the hypothesis on the two parts fails. -/
theorem not_isClassicalTwist_parts_zero :
    ¬ LieAlgebra.IsClassicalTwist (L := GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) ℝ
      ((⅟2 : ℝ) • ((0 : ℝ ⊗[ℝ] ℝ) + TensorProduct.comm ℝ _ _ 0))
      ((⅟2 : ℝ) • ((0 : ℝ ⊗[ℝ] ℝ) - TensorProduct.comm ℝ _ _ 0)) := by
  intro h
  have e : ((⅟2 : ℝ) • ((0 : ℝ ⊗[ℝ] ℝ) + TensorProduct.comm ℝ ℝ ℝ 0)) = 0 := by simp
  have hval : ∀ ξ : Module.Dual ℝ ℝ, TensorProduct.lid ℝ ℝ
      (ξ.rTensor ℝ ((⅟2 : ℝ) • ((0 : ℝ ⊗[ℝ] ℝ) + TensorProduct.comm ℝ ℝ ℝ 0))) = 0 := fun ξ => by
    rw [e]
    simp
  have h1 : (0 : Module.Dual ℝ ℝ) = LinearMap.id :=
    h.bijective.1 ((hval 0).trans (hval LinearMap.id).symm)
  have h2 : (0 : ℝ) = 1 := congrArg (fun f : Module.Dual ℝ ℝ => f 1) h1
  exact zero_ne_one h2

end Notion

section GeneralLinear

open Matrix

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [local instance 1100] UniformSpace.toTopologicalSpace PseudoMetricSpace.toUniformSpace

/-- The standard r-matrix of the real `2 × 2` matrices, with `E_ij` the matrix units for the
indices `0` and `1`: `r = ½ (E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁) + E₁₀ ⊗ E₀₁`. -/
noncomputable def generalLinearTwoRMatrix :
    Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (single 0 0 1 ⊗ₜ[ℝ] single 0 0 1 + single 1 1 1 ⊗ₜ[ℝ] single 1 1 1) +
    single 1 0 1 ⊗ₜ[ℝ] single 0 1 1

/-- In `GL₂(ℝ)` the standard r-matrix solves the classical Yang–Baxter equation. -/
theorem isClassicalYangBaxter_generalLinear_two :
    LieAlgebra.IsClassicalYangBaxter (L := GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ) ℝ generalLinearTwoRMatrix :=
  isClassicalYangBaxter_gl2

/-- The symmetric part of the standard r-matrix of `GL₂(ℝ)` is `½ Σ E_ij ⊗ E_ji`, half the
Casimir element of the trace form. -/
theorem half_add_comm_generalLinear_two :
    (⅟2 : ℝ) • (generalLinearTwoRMatrix + TensorProduct.comm ℝ _ _ generalLinearTwoRMatrix) =
      (1 / 2 : ℝ) • (single 0 0 1 ⊗ₜ[ℝ] single 0 0 1 + single 1 1 1 ⊗ₜ[ℝ] single 1 1 1 +
        single 0 1 1 ⊗ₜ[ℝ] single 1 0 1 + single 1 0 1 ⊗ₜ[ℝ] single 0 1 1) :=
  half_gl2RMatrix_add_comm

/-- The antisymmetric part of the standard r-matrix of `GL₂(ℝ)` is
`½ (E₁₀ ⊗ E₀₁ - E₀₁ ⊗ E₁₀)`. -/
theorem half_sub_comm_generalLinear_two :
    (⅟2 : ℝ) • (generalLinearTwoRMatrix - TensorProduct.comm ℝ _ _ generalLinearTwoRMatrix) =
      (1 / 2 : ℝ) • (single 1 0 1 ⊗ₜ[ℝ] single 0 1 1 - single 0 1 1 ⊗ₜ[ℝ] single 1 0 1) :=
  half_gl2RMatrix_sub_comm

/-- The antisymmetric part of the standard r-matrix of `GL₂(ℝ)` is a classical twist for its
symmetric part: with the Yang–Baxter equation, the standard r-matrix is a classical r-matrix. -/
theorem isClassicalTwist_generalLinear_two_parts :
    LieAlgebra.IsClassicalTwist (L := GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ) ℝ
      ((⅟2 : ℝ) • (generalLinearTwoRMatrix + TensorProduct.comm ℝ _ _ generalLinearTwoRMatrix))
      ((⅟2 : ℝ) • (generalLinearTwoRMatrix - TensorProduct.comm ℝ _ _ generalLinearTwoRMatrix)) :=
  isClassicalTwist_gl2_parts

/-- The pairing of the bivector of the standard r-matrix of `GL₂(ℝ)` with two linear forms,
computed term by term from the three pure tensors of `r`. -/
theorem rMatrixBivector_generalLinear_two
    (ξ η : Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ)) (g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
    TensorProduct.dualDistrib ℝ (Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)
        (ξ ⊗ₜ[ℝ] η)
        (rMatrixBivector (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
          (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) generalLinearTwoRMatrix g) =
      TensorProduct.dualDistrib ℝ (Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)
          (ξ ⊗ₜ[ℝ] η)
          (rMatrixBivector (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
            (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
            (((1 / 2 : ℝ) • single 0 0 1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ] single 0 0 1) g) +
        TensorProduct.dualDistrib ℝ (Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)
          (ξ ⊗ₜ[ℝ] η)
          (rMatrixBivector (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
            (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
            (((1 / 2 : ℝ) • single 1 1 1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ] single 1 1 1) g) +
        TensorProduct.dualDistrib ℝ (Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)
          (ξ ⊗ₜ[ℝ] η)
          (rMatrixBivector (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
            (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
            ((single 1 0 1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ] single 0 1 1) g) := by
  have e : generalLinearTwoRMatrix =
      ((1 / 2 : ℝ) • single 0 0 1) ⊗ₜ[ℝ] single 0 0 1 +
        ((1 / 2 : ℝ) • single 1 1 1) ⊗ₜ[ℝ] single 1 1 1 + single 1 0 1 ⊗ₜ[ℝ] single 0 1 1 := by
    rw [generalLinearTwoRMatrix, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
  have e2 := congrArg (fun r => TensorProduct.dualDistrib ℝ (Matrix (Fin 2) (Fin 2) ℝ)
    (Matrix (Fin 2) (Fin 2) ℝ) (ξ ⊗ₜ[ℝ] η) (rMatrixBivector (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) r g)) e
  have hadd := fun a b : Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ =>
    (congrArg (TensorProduct.dualDistrib ℝ (Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)
      (ξ ⊗ₜ[ℝ] η)) (rMatrixBivector_add (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
        (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) a b g)).trans (map_add _ _ _)
  exact e2.trans ((hadd _ _).trans (congrArg₂ (fun a b : ℝ => a + b) (hadd _ _) rfl))

/-- For the standard r-matrix of `GL₂(ℝ)` the Semenov-Tian-Shansky bracket of the two off-diagonal
entries is `{g₀₁, g₁₀} = g₁₁ (g₁₁ - g₀₀)`: the pairing of `π_STS` at `g` with these coordinates. -/
theorem semenovTianShanskyBivector_generalLinear_two_offDiag
    (g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
    TensorProduct.dualDistrib ℝ (Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.entryLinearMap ℝ ℝ 0 1 ⊗ₜ[ℝ] Matrix.entryLinearMap ℝ ℝ 1 0)
        (semenovTianShanskyBivector (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
          (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) generalLinearTwoRMatrix
          isClassicalYangBaxter_generalLinear_two isClassicalTwist_generalLinear_two_parts g) =
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 *
        ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 - (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) := by
  refine (rMatrixBivector_generalLinear_two _ _ g).trans ?_
  rw [rMatrixBivector_units_tmul, rMatrixBivector_units_tmul, rMatrixBivector_units_tmul]
  simp [Matrix.mul_apply, Matrix.single_apply, invOf_eq_inv]
  ring

/-- For the standard r-matrix of `GL₂(ℝ)` the Semenov-Tian-Shansky bracket of the two entries of
the first row is `{g₀₀, g₀₁} = -g₀₁ g₁₁`. -/
theorem semenovTianShanskyBivector_generalLinear_two_row
    (g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
    TensorProduct.dualDistrib ℝ (Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.entryLinearMap ℝ ℝ 0 0 ⊗ₜ[ℝ] Matrix.entryLinearMap ℝ ℝ 0 1)
        (semenovTianShanskyBivector (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
          (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) generalLinearTwoRMatrix
          isClassicalYangBaxter_generalLinear_two isClassicalTwist_generalLinear_two_parts g) =
      -((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1) := by
  refine (rMatrixBivector_generalLinear_two _ _ g).trans ?_
  rw [rMatrixBivector_units_tmul, rMatrixBivector_units_tmul, rMatrixBivector_units_tmul]
  simp [Matrix.mul_apply, Matrix.single_apply, invOf_eq_inv]
  ring

/-- For the standard r-matrix of `GL₂(ℝ)` the two diagonal entries commute for the
Semenov-Tian-Shansky bracket: `{g₀₀, g₁₁} = 0`. -/
theorem semenovTianShanskyBivector_generalLinear_two_diag
    (g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
    TensorProduct.dualDistrib ℝ (Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.entryLinearMap ℝ ℝ 0 0 ⊗ₜ[ℝ] Matrix.entryLinearMap ℝ ℝ 1 1)
        (semenovTianShanskyBivector (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
          (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) generalLinearTwoRMatrix
          isClassicalYangBaxter_generalLinear_two isClassicalTwist_generalLinear_two_parts g) =
      0 := by
  refine (rMatrixBivector_generalLinear_two _ _ g).trans ?_
  rw [rMatrixBivector_units_tmul, rMatrixBivector_units_tmul, rMatrixBivector_units_tmul]
  simp [Matrix.mul_apply, Matrix.single_apply, invOf_eq_inv]
  ring

end GeneralLinear

end LieGroup
