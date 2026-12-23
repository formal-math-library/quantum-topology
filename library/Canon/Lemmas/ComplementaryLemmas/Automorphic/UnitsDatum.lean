import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Canon.NumberTheory.Automorphic.AutomorphicRepresentation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Lie algebra data of the group of units of a normed algebra

The units `Rˣ` of a complete normed algebra `R` form a Lie group with Lie algebra `R`. The
exponential series is its exponential map, and `X ∈ R` acts on the smooth functions by
`(X f)(g) = df_g(g X)`, the derivative of `f` along `t ↦ g exp tX`. For `R = End(ℝⁿ)` this is the
group `GL_n(ℝ)`.

## Main results

* `ComplementaryLemmas.unitsDeriv_commutator`: the commutator of the derivations of `X` and `Y` is the
  derivation of `X Y - Y X`.
* `ComplementaryLemmas.unitsDatum`: the Lie algebra data of `Rˣ`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

section Extend

variable {R : Type*} [NormedRing R]

/-- A function on the units, extended by zero to the algebra. -/
def unitsExtend (f : Rˣ → ℂ) : R → ℂ := Function.extend Units.val f 0

/-- The extension by zero agrees with the function on the units. -/
theorem unitsExtend_coe (f : Rˣ → ℂ) (u : Rˣ) : unitsExtend f u = f u :=
  Units.val_injective.extend_apply _ _ _

/-- The extension by zero is additive. -/
theorem unitsExtend_add (f g : Rˣ → ℂ) : unitsExtend (f + g) = unitsExtend f + unitsExtend g := by
  simp [unitsExtend, ← Function.extend_add]

/-- The extension by zero is homogeneous. -/
theorem unitsExtend_smul (c : ℂ) (f : Rˣ → ℂ) : unitsExtend (c • f) = c • unitsExtend f := by
  simp [unitsExtend, ← Function.extend_smul]

variable [CompleteSpace R]

/-- The units are a neighbourhood of each unit. -/
theorem range_val_mem_nhds (u : Rˣ) : Set.range (Units.val : Rˣ → R) ∈ nhds (u : R) :=
  Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨u, rfl⟩

variable [NormedAlgebra ℝ R]

/-- The extension of a smooth function on the units is smooth at the units. -/
theorem contDiffOn_unitsExtend {f : Rˣ → ℂ} (hf : ContMDiff 𝓘(ℝ, R) 𝓘(ℝ, ℂ) ∞ f) :
    ContDiffOn ℝ ∞ (unitsExtend f) (Set.range (Units.val : Rˣ → R)) := by
  have h := (hf.contMDiffOn (s := Set.univ)).comp
    (contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, R)) (n := ∞) Units.isOpenEmbedding_val)
    (Set.mapsTo_univ _ _)
  refine (contMDiffOn_iff_contDiffOn.1 h).congr ?_
  rintro _ ⟨u, rfl⟩
  rw [unitsExtend_coe, Function.comp_apply,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

/-- The extension by zero of a smooth function on the units is smooth at each unit. -/
theorem contDiffAt_unitsExtend {f : Rˣ → ℂ} (hf : ContMDiff 𝓘(ℝ, R) 𝓘(ℝ, ℂ) ∞ f) (u : Rˣ) :
    ContDiffAt ℝ ∞ (unitsExtend f) u :=
  (contDiffOn_unitsExtend hf).contDiffAt (range_val_mem_nhds u)

/-- The left-invariant derivation `f ↦ (g ↦ df_g(g X))` on functions on the units. -/
def unitsDeriv (X : R) (f : Rˣ → ℂ) (g : Rˣ) : ℂ := fderiv ℝ (unitsExtend f) g (g * X)

/-- The left-invariant derivation of a smooth function is smooth. -/
theorem contMDiff_unitsDeriv (X : R) {f : Rˣ → ℂ} (hf : ContMDiff 𝓘(ℝ, R) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff 𝓘(ℝ, R) 𝓘(ℝ, ℂ) ∞ (unitsDeriv X f) := by
  have h : ContDiffOn ℝ ∞ (fun x : R => fderiv ℝ (unitsExtend f) x (x * X))
      (Set.range (Units.val : Rˣ → R)) :=
    ((contDiffOn_unitsExtend hf).fderiv_of_isOpen Units.isOpenEmbedding_val.isOpen_range
      (by simp)).clm_apply (contDiffOn_id.mul contDiffOn_const)
  exact fun u => (h.contDiffAt (range_val_mem_nhds u)).contMDiffAt.comp u (Units.contMDiff_val u)

/-- The second derivative in the directions of two left-invariant vector fields. -/
theorem unitsDeriv_unitsDeriv (X Y : R) {f : Rˣ → ℂ} (hf : ContMDiff 𝓘(ℝ, R) 𝓘(ℝ, ℂ) ∞ f)
    (g : Rˣ) : unitsDeriv X (unitsDeriv Y f) g =
      fderiv ℝ (fderiv ℝ (unitsExtend f)) g (g * X) (g * Y) + unitsDeriv (X * Y) f g := by
  have h1 : unitsExtend (unitsDeriv Y f) =ᶠ[nhds (g : R)]
      fun x => fderiv ℝ (unitsExtend f) x (x * Y) := by
    filter_upwards [range_val_mem_nhds g] with x hx
    obtain ⟨u, rfl⟩ := hx
    exact unitsExtend_coe _ u
  have h2 : HasFDerivAt (fderiv ℝ (unitsExtend f)) (fderiv ℝ (fderiv ℝ (unitsExtend f)) g)
      (g : R) := (((contDiffAt_unitsExtend hf g).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt
  have h3 := h2.clm_apply ((ContinuousLinearMap.mul ℝ R).flip Y).hasFDerivAt
  rw [unitsDeriv, h1.fderiv_eq]
  refine (congrArg (fun L : R →L[ℝ] ℂ => L (g * X)) h3.fderiv).trans ?_
  rw [add_apply, add_comm]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply', unitsDeriv, mul_assoc]

/-- The commutator of two left-invariant derivations is the derivation of the commutator. -/
theorem unitsDeriv_commutator (X Y : R) {f : Rˣ → ℂ} (hf : ContMDiff 𝓘(ℝ, R) 𝓘(ℝ, ℂ) ∞ f)
    (g : Rˣ) : unitsDeriv (X * Y - Y * X) f g =
      unitsDeriv X (unitsDeriv Y f) g - unitsDeriv Y (unitsDeriv X f) g := by
  have h := (contDiffAt_unitsExtend hf g).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) (g * X) (g * Y)
  rw [unitsDeriv_unitsDeriv X Y hf, unitsDeriv_unitsDeriv Y X hf, h, add_sub_add_left_eq_sub]
  simp only [unitsDeriv, mul_sub, map_sub]

end Extend

section Exponential

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The exponential map of the units of a complete normed algebra. -/
def unitsExp (X : R) : Rˣ :=
  letI := NormedAlgebra.restrictScalars ℚ ℝ R
  (NormedSpace.isUnit_exp X).unit

/-- The exponential map is the exponential series. -/
theorem coe_unitsExp (X : R) : (unitsExp X : R) = NormedSpace.exp X := rfl

/-- The exponential is a homomorphism on every line through zero. -/
theorem unitsExp_add_smul (X : R) (s t : ℝ) :
    unitsExp ((s + t) • X) = unitsExp (s • X) * unitsExp (t • X) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ R
  refine Units.ext ?_
  rw [Units.val_mul, coe_unitsExp, coe_unitsExp, coe_unitsExp, add_smul]
  exact NormedSpace.exp_add_of_commute ((Commute.refl X).smul_left s |>.smul_right t)

/-- The line `t ↦ exp tX` has velocity `X` at `0`. -/
theorem hasDerivAt_unitsExp (X : R) :
    HasDerivAt (fun t : ℝ => (unitsExp (t • X) : R)) X 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h

/-- The exponential is continuous on every line through zero. -/
theorem continuous_unitsExp (X : R) : Continuous fun t : ℝ => unitsExp (t • X) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ R
  exact Units.isOpenEmbedding_val.isInducing.continuous_iff.2
    (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))

/-- The line `t ↦ exp tX` has velocity `X` at `0` as a curve in the units. -/
theorem hasMFDerivAt_unitsExp (X : R) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R) (fun t : ℝ => unitsExp (t • X)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight X) := by
  refine ⟨(continuous_unitsExp X).continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_coe, Set.range_id]
  exact (hasDerivAt_unitsExp X).hasFDerivAt.hasFDerivWithinAt

/-- The derivative of a smooth function along `t ↦ g exp tX`. -/
theorem hasDerivAt_unitsDeriv (X : R) {f : Rˣ → ℂ} (hf : ContMDiff 𝓘(ℝ, R) 𝓘(ℝ, ℂ) ∞ f) (g : Rˣ) :
    HasDerivAt (fun t : ℝ => f (g * unitsExp (t • X))) (unitsDeriv X f g) 0 := by
  have h0 : (g : R) = g * (unitsExp ((0 : ℝ) • X) : R) := by
    rw [coe_unitsExp, zero_smul, NormedSpace.exp_zero, mul_one]
  have hd := ((contDiffAt_unitsExtend hf g).differentiableAt (by simp)).hasFDerivAt
  refine (hd.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_unitsExp X).const_mul (g : R))
    h0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  exact (unitsExtend_coe f (g * unitsExp (t • X))).symm

end Exponential

attribute [local instance] LieRing.ofAssociativeRing

variable (R : Type*) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The left-invariant derivation of `X ∈ R` as an operator on the smooth functions on `Rˣ`. -/
def unitsDerivOp (X : R) : Module.End ℂ (smoothComplexFunctions 𝓘(ℝ, R) Rˣ) where
  toFun f := ⟨unitsDeriv X f.1, contMDiff_unitsDeriv X f.2⟩
  map_add' f g := Subtype.ext <| funext fun u => by
    have hd := fun f : smoothComplexFunctions 𝓘(ℝ, R) Rˣ =>
      (contDiffAt_unitsExtend f.2 u).differentiableAt (by simp)
    change fderiv ℝ (unitsExtend (f.1 + g.1)) u (u * X) = _
    rw [unitsExtend_add, fderiv_add (hd f) (hd g)]
    rfl
  map_smul' c f := Subtype.ext <| funext fun u => by
    change fderiv ℝ (unitsExtend (c • f.1)) u (u * X) = _
    rw [unitsExtend_smul, fderiv_const_smul ((contDiffAt_unitsExtend f.2 u).differentiableAt
      (by simp))]
    rfl

/-- The Lie algebra `R` of the units `Rˣ` of a complete normed algebra, with the exponential series
and the derivations `f ↦ (g ↦ df_g(g X))`. -/
def unitsDatum : LieGroup.LieAlgebraDatum 𝓘(ℝ, R) Rˣ where
  exp X := unitsExp (@id R X)
  exp_add X s t := unitsExp_add_smul (@id R X) s t
  hasMFDerivAt_exp X := hasMFDerivAt_unitsExp (@id R X)
  deriv :=
    { toFun := fun X => unitsDerivOp R (@id R X)
      map_add' := fun X Y => LinearMap.ext fun f => Subtype.ext <| funext fun u => by
        change fderiv ℝ (unitsExtend f.1) u (u * (@id R X + @id R Y)) = _
        rw [mul_add, map_add]
        rfl
      map_smul' := fun c X => LinearMap.ext fun f => Subtype.ext <| funext fun u => by
        change fderiv ℝ (unitsExtend f.1) u (u * (c • @id R X)) = _
        rw [mul_smul_comm, map_smul]
        rfl
      map_lie' := fun {X Y} => LinearMap.ext fun f => Subtype.ext <| funext fun u => by
        change unitsDeriv (@id R (⁅X, Y⁆ : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) f.1 u = _
        rw [Units.lie_eq_mul_sub_mul]
        exact unitsDeriv_commutator (@id R X) (@id R Y) f.2 u }
  hasDerivAt X f g := hasDerivAt_unitsDeriv (@id R X) f.2 g

variable {R}

/-- The adjoint action `X ↦ k X k⁻¹` of a subgroup of the units. -/
def unitsAd (K : Subgroup Rˣ) : K →* Module.End ℝ (GroupLieAlgebra 𝓘(ℝ, R) Rˣ) where
  toFun k :=
    { toFun := fun X => (((k : Rˣ) : R) * @id R X * ((k : Rˣ)⁻¹ : Rˣ) : R)
      map_add' := fun X Y => by
        change ((k : Rˣ) : R) * (@id R X + @id R Y) * ((k : Rˣ)⁻¹ : Rˣ) = _
        rw [mul_add, add_mul]
        rfl
      map_smul' := fun c X => by
        change ((k : Rˣ) : R) * (c • @id R X) * ((k : Rˣ)⁻¹ : Rˣ) = _
        rw [mul_smul_comm, smul_mul_assoc]
        rfl }
  map_one' := LinearMap.ext fun X => by
    change (1 : R) * @id R X * ((1 : Rˣ)⁻¹ : Rˣ) = @id R X
    simp
  map_mul' k l := LinearMap.ext fun X => by
    change (((k : Rˣ) * (l : Rˣ) : Rˣ) : R) * @id R X * (((k : Rˣ) * (l : Rˣ))⁻¹ : Rˣ) =
      ((k : Rˣ) : R) * (((l : Rˣ) : R) * @id R X * ((l : Rˣ)⁻¹ : Rˣ)) * ((k : Rˣ)⁻¹ : Rˣ)
    simp only [Units.val_mul, mul_inv_rev, mul_assoc]

/-- The exponential map carries the adjoint action to conjugation. -/
theorem unitsDatum_exp_ad (K : Subgroup Rˣ) (k : K) (X : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) (t : ℝ) :
    (unitsDatum R).exp (t • unitsAd K k X) = k * (unitsDatum R).exp (t • X) * (k : Rˣ)⁻¹ := by
  let := NormedAlgebra.restrictScalars ℚ ℝ R
  refine Units.ext ?_
  change NormedSpace.exp (t • (((k : Rˣ) : R) * @id R X * ((k : Rˣ)⁻¹ : Rˣ))) =
    ((k : Rˣ) : R) * NormedSpace.exp (t • @id R X) * ((k : Rˣ)⁻¹ : Rˣ)
  rw [← NormedSpace.exp_units_conj, mul_smul_comm, smul_mul_assoc]

end ComplementaryLemmas
