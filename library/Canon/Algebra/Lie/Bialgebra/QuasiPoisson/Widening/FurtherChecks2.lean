import Canon.Algebra.Lie.Bialgebra.QuasiPoisson
import Canon.Algebra.Lie.Bialgebra.QuasiPoisson.Sanity

universe u

namespace HopfAlgebra

open TensorProduct

namespace AdInvariance

variable {K : Type u} [Field K] (G : CategoryTheory.Grp (CommAlgCat.{u} K)ᵒᵖ)

/-- A tangent vector is determined by its functional on `O(G)`.
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem toDual_injective : Function.Injective (TangentLieAlgebra.toDual K G) := by
  intro a b h
  exact Subtype.ext (congrArg WithConv.toConv h)

/-- `Σ F(f₁) ε(f₂) = F(f)` for a representation of `Δ f`.
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem sum_apply_counit {f : FunctionAlgebra K G} {ι : Type*}
    (𝓡 : Coalgebra.Repr K f ι) (F : FunctionAlgebra K G →ₗ[K] K) :
    ∑ i ∈ 𝓡.index, F (𝓡.left i) * Coalgebra.counit (R := K) (𝓡.right i) = F f := by
  simpa only [map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.id_apply,
    LinearMap.mul_apply', mul_one]
    using congrArg (TensorProduct.lift ((LinearMap.mul K K).compl₁₂ F LinearMap.id))
      (Coalgebra.sum_tmul_counit_eq 𝓡)

/-- `Σ ε(f₁) F(f₂) = F(f)` for a representation of `Δ f`.
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem sum_counit_apply {f : FunctionAlgebra K G} {ι : Type*}
    (𝓡 : Coalgebra.Repr K f ι) (F : FunctionAlgebra K G →ₗ[K] K) :
    ∑ i ∈ 𝓡.index, Coalgebra.counit (R := K) (𝓡.left i) * F (𝓡.right i) = F f := by
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg F (Coalgebra.sum_counit_smul 𝓡)

/-- The right-invariant field as a sum: `∂_X f = Σ X(f₁) f₂`.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem rightInvariantField_eq_sum {f : FunctionAlgebra K G} {ι : Type*}
    (𝓡 : Coalgebra.Repr K f ι) (X : TangentLieAlgebra K G) :
    rightInvariantField G X f =
      ∑ i ∈ 𝓡.index, TangentLieAlgebra.toDual K G X (𝓡.left i) • 𝓡.right i := by
  simp [rightInvariantField, coactionField, ← 𝓡.eq, map_sum]

/-- The left-invariant field as a sum: `∂'_X f = Σ X(f₂) f₁`.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem leftInvariantField_eq_sum {f : FunctionAlgebra K G} {ι : Type*}
    (𝓡 : Coalgebra.Repr K f ι) (X : TangentLieAlgebra K G) :
    leftInvariantField G X f =
      ∑ i ∈ 𝓡.index, TangentLieAlgebra.toDual K G X (𝓡.right i) • 𝓡.left i := by
  simp [leftInvariantField, coactionField, ← 𝓡.eq, map_sum]

/-- The value of `∂_X f` at the unit is `X(f)`.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem counit_rightInvariantField (X : TangentLieAlgebra K G) (f : FunctionAlgebra K G) :
    Coalgebra.counit (R := K) (rightInvariantField G X f) = TangentLieAlgebra.toDual K G X f := by
  rw [rightInvariantField_eq_sum G (Coalgebra.Repr.arbitrary K f), map_sum]
  simp only [map_smul, smul_eq_mul]
  exact sum_apply_counit G _ _

/-- The value of `∂'_X f` at the unit is `X(f)`.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem counit_leftInvariantField (X : TangentLieAlgebra K G) (f : FunctionAlgebra K G) :
    Coalgebra.counit (R := K) (leftInvariantField G X f) = TangentLieAlgebra.toDual K G X f := by
  rw [leftInvariantField_eq_sum G (Coalgebra.Repr.arbitrary K f), map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm (TangentLieAlgebra.toDual K G X _)]
  exact sum_counit_apply G _ _

/-- A tangent vector `x` applied to `∂_X f` is the convolution product `(X * x)(f)`.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem toDual_rightInvariantField (x X : TangentLieAlgebra K G) (f : FunctionAlgebra K G) :
    TangentLieAlgebra.toDual K G x (rightInvariantField G X f) =
      (X.1 * x.1) f := by
  rw [rightInvariantField_eq_sum G (Coalgebra.Repr.arbitrary K f), map_sum,
    (Coalgebra.Repr.arbitrary K f).convMul_apply]
  simp only [map_smul, smul_eq_mul]
  rfl

/-- A tangent vector `x` applied to `∂'_X f` is the convolution product `(x * X)(f)`.
Catalogue: qt-con-quasi-poisson-g-variety-g-sts. -/
theorem toDual_leftInvariantField (x X : TangentLieAlgebra K G) (f : FunctionAlgebra K G) :
    TangentLieAlgebra.toDual K G x (leftInvariantField G X f) =
      (x.1 * X.1) f := by
  rw [leftInvariantField_eq_sum G (Coalgebra.Repr.arbitrary K f), map_sum,
    (Coalgebra.Repr.arbitrary K f).convMul_apply]
  simp only [map_smul, smul_eq_mul, mul_comm (TangentLieAlgebra.toDual K G X _)]
  rfl

/-- The bracket of `𝔤` as functionals: `⁅x, a⁆ = x * a - a * x` in the convolution algebra.
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem toDual_lie (x a : TangentLieAlgebra K G) (f : FunctionAlgebra K G) :
    TangentLieAlgebra.toDual K G ⁅x, a⁆ f = (x.1 * a.1) f - (a.1 * x.1) f := rfl

/-- Evaluation of tangent vectors at a function `f`: `X ↦ X(f)`. -/
noncomputable abbrev ev (f : FunctionAlgebra K G) : TangentLieAlgebra K G →ₗ[K] K :=
  LinearMap.applyₗ f ∘ₗ TangentLieAlgebra.toDual K G

/-- `ev f X = X(f)`.
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem ev_apply (f : FunctionAlgebra K G) (X : TangentLieAlgebra K G) :
    ev G f X = TangentLieAlgebra.toDual K G X f := rfl

/-- Applying `x ∈ 𝔤` to the two sides of the identity that defines `IsAdInvariant G c` at
`(f, h)`, the difference is minus the value of `⁅x, c⁆` on `(f, h)`.
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem toDual_sub_eq_neg_lie (x : TangentLieAlgebra K G)
    (c : TangentLieAlgebra K G ⊗[K] TangentLieAlgebra K G) (f h : FunctionAlgebra K G) :
    TangentLieAlgebra.toDual K G x (TensorProduct.lift ((LinearMap.mul K _).compl₁₂
        ((rightInvariantField G).flip f) ((rightInvariantField G).flip h)) c) -
      TangentLieAlgebra.toDual K G x (TensorProduct.lift ((LinearMap.mul K _).compl₁₂
        ((leftInvariantField G).flip f) ((leftInvariantField G).flip h)) c) =
    -TensorProduct.lift ((LinearMap.mul K K).compl₁₂ (ev G f) (ev G h)) ⁅x, c⁆ := by
  have hx : ∀ p q : FunctionAlgebra K G, TangentLieAlgebra.toDual K G x (p * q) =
      Coalgebra.counit (R := K) p * TangentLieAlgebra.toDual K G x q +
        TangentLieAlgebra.toDual K G x p * Coalgebra.counit (R := K) q := x.2
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
      LinearMap.mul_apply', LieModule.lie_tmul_right, map_add, ev_apply, hx,
      counit_rightInvariantField, counit_leftInvariantField, toDual_rightInvariantField,
      toDual_leftInvariantField, toDual_lie]
    ring
  | add p q hp hq =>
    simp only [map_add, lie_add] at hp hq ⊢
    linear_combination hp + hq

/-- Contracting the second factor of `t ∈ 𝔤 ⊗ 𝔤` at `h` and evaluating at `f` gives the value
of `t` on `(f, h)`.
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem toDual_rid_lTensor (h f : FunctionAlgebra K G)
    (t : TangentLieAlgebra K G ⊗[K] TangentLieAlgebra K G) :
    TangentLieAlgebra.toDual K G (TensorProduct.rid K _ ((ev G h).lTensor _ t)) f =
      TensorProduct.lift ((LinearMap.mul K K).compl₁₂ (ev G f) (ev G h)) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, LinearMap.smul_apply,
      TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply', ev_apply,
      smul_eq_mul]
    ring
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

/-- Over a field, `u ∈ M ⊗ 𝔤` vanishes once its contractions with all evaluations `X ↦ X(h)`
vanish.
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem eq_zero_of_lTensor (M : Type*) [AddCommGroup M] [Module K M]
    (u : M ⊗[K] TangentLieAlgebra K G)
    (hu : ∀ h, TensorProduct.rid K M ((ev G h).lTensor M u) = 0) : u = 0 := by
  let b := Module.Free.chooseBasis K M
  let e : M ⊗[K] TangentLieAlgebra K G ≃ₗ[K] (_ →₀ TangentLieAlgebra K G) :=
    (LinearEquiv.rTensor _ b.repr).trans (finsuppScalarLeft K _ _)
  have key : ∀ v h i, TangentLieAlgebra.toDual K G (e v i) h =
      b.repr (TensorProduct.rid K M ((ev G h).lTensor M v)) i := by
    intro v h i
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul m y =>
      simp [e, finsuppScalarLeft_apply_tmul_apply, ev_apply, mul_comm]
    | add p q hp hq =>
      simp only [map_add, Finsupp.add_apply, LinearMap.add_apply, hp, hq]
  have he : e u = 0 := by
    ext i
    apply toDual_injective G
    ext h
    rw [key, hu, map_zero]
    simp
  simpa using congrArg e.symm he

end AdInvariance

/-- Group invariance implies Lie algebra invariance: over a field `K`, if `c ∈ 𝔤 ⊗ 𝔤` is
`Ad(G)`-invariant (`IsAdInvariant G c`), then `⁅x, c⁆ = 0` for every `x ∈ 𝔤`, for any affine
group `G` (no smoothness, connectedness or characteristic asked). So the group-level
predicate implies the infinitesimal clause of `LieAlgebra.IsInvariantPairing`.
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem lie_eq_zero_of_isAdInvariant {K : Type u} [Field K]
    (G : CategoryTheory.Grp (CommAlgCat.{u} K)ᵒᵖ)
    (c : TangentLieAlgebra K G ⊗[K] TangentLieAlgebra K G) (h : HopfAlgebra.IsAdInvariant G c)
    (x : TangentLieAlgebra K G) : ⁅x, c⁆ = 0 := by
  have hp : ∀ f k : FunctionAlgebra K G, TensorProduct.lift
      ((LinearMap.mul K K).compl₁₂ (AdInvariance.ev G f) (AdInvariance.ev G k)) ⁅x, c⁆ = 0 := by
    intro f k
    have := AdInvariance.toDual_sub_eq_neg_lie G x c f k
    rw [h f k, sub_self] at this
    exact neg_eq_zero.mp this.symm
  refine AdInvariance.eq_zero_of_lTensor G _ _ fun k => ?_
  apply AdInvariance.toDual_injective G
  ext f
  rw [AdInvariance.toDual_rid_lTensor, hp, map_zero, LinearMap.zero_apply]

end HopfAlgebra

namespace QuasiPoissonSanity

open TensorProduct HopfAlgebra

/-- The Lie algebra of `𝔾_m` over `ℚ` is abelian: `⁅X, Y⁆ = 0`.
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem lie_Gm_eq_zero (X Y : TangentLieAlgebra ℚ Gm) : ⁅X, Y⁆ = 0 := by
  rw [tangent_eq X, tangent_eq Y, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- On `𝔾_m` over `ℚ`, `Ad(G)`-invariance of `c ∈ 𝔤 ⊗ 𝔤` is equivalent to `⁅x, c⁆ = 0` for all
`x ∈ 𝔤`: both hold for every `c`.
Catalogue: qt-def-classical-twist-triangular-solution-of-the-classical-yang-ba. -/
theorem isAdInvariant_Gm_iff (c : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm) :
    IsAdInvariant Gm c ↔ ∀ x : TangentLieAlgebra ℚ Gm, ⁅x, c⁆ = 0 := by
  refine ⟨fun h X => ?_, fun _ => isAdInvariant_Gm c⟩
  clear h
  induction c using TensorProduct.induction_on with
  | zero => exact lie_zero X
  | tmul a b => rw [LieModule.lie_tmul_right, lie_Gm_eq_zero, lie_Gm_eq_zero, zero_tmul,
      tmul_zero, add_zero]
  | add p q hp hq => rw [lie_add, hp, hq, add_zero]

end QuasiPoissonSanity
