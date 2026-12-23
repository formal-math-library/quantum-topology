import Canon.Lemmas.ComplementaryLemmas.Automorphic.DegreeOne
import Canon.Lemmas.ComplementaryLemmas.Automorphic.LevelLift
import Canon.Lemmas.ComplementaryLemmas.Automorphic.SlashFunction

/-!
# Holomorphic forms of weight two as classes of degree one

Let `f` be a holomorphic function on the upper half plane, invariant in weight two under a group of
real matrices, and let `φ` be its smooth automorphic function of level `K`, which restricts to
`g ↦ (f ∣[2] g)(i)` on `GL₂(ℝ)`. With the complex-valued form `η` on the Lie algebra of `GL₂(ℝ)`
that is the holomorphic differential of the upper half plane at `i`, the cochain `X ↦ η(X) φ` is a
`(𝔤, K_∞)`-cocycle with trivial coefficients for every group `K_∞` of matrices `(a, b; -b, a)`. It
is no coboundary if the integral of `f` over a period is not zero.

## Main results

* `ComplementaryLemmas.slashLift`: the smooth automorphic function of `f`.
* `ComplementaryLemmas.isNonzeroClass_slashLift`: the cochain defines a nonzero class.
-/

open AutomorphicForm ModularForm UpperHalfPlane
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace ComplementaryLemmas

section Conformal

variable {k : PlaneEndˣ} (h0 : entry 0 0 k = entry 1 1 k) (h1 : entry 0 1 k = -entry 1 0 k)

include h0 h1

/-- The determinant of a matrix `(a, b; -b, a)` is `a² + b²`. -/
theorem abs_det_conformal : |(planeToGL k).det.val| = entry 1 1 k ^ 2 + entry 1 0 k ^ 2 := by
  rw [det_planeToGL, h0, h1, neg_mul, sub_neg_eq_add, ← sq, ← sq, abs_of_nonneg (by positivity)]

/-- The adjoint action of a matrix `(a, b; -b, a)` multiplies `η` by `(a + bi)/(a - bi)`. -/
theorem dzForm_conj (X : PlaneEnd) : dzForm (k * X * (k⁻¹ : PlaneEndˣ)) =
    dzForm X * (|(planeToGL k).det.val| * denom (planeToGL k) Complex.I ^ (-2 : ℤ)) := by
  have hN : denom (planeToGL k) Complex.I ≠ 0 := denom_ne_zero_of_im _ (by simp)
  set Y : PlaneEnd := k * X * (k⁻¹ : PlaneEndˣ) with hY
  have h : ∀ i j, entry i j (Y * k) = entry i j (k * X) := fun i j => by
    rw [hY, mul_assoc, Units.inv_mul, mul_one]
  have h00 := congrArg Complex.ofReal (h 0 0)
  have h01 := congrArg Complex.ofReal (h 0 1)
  have h10 := congrArg Complex.ofReal (h 1 0)
  have h11 := congrArg Complex.ofReal (h 1 1)
  simp only [entry_mul, h0, h1] at h00 h01 h10 h11
  push_cast at h00 h01 h10 h11
  have e : dzForm Y * denom (planeToGL k) Complex.I =
      dzForm X * (entry 1 1 k - entry 1 0 k * Complex.I) := by
    simp only [denom, planeToGL_apply, dzForm]
    linear_combination h01 + h10 + Complex.I * (h00 - h11) + (entry 1 0 k *
      (entry 0 0 Y - entry 1 1 Y) + entry 1 0 k * (entry 0 0 X - entry 1 1 X)) * Complex.I_sq
  rw [abs_det_conformal h0 h1, zpow_neg, ← mul_assoc, eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ hN),
    zpow_ofNat, sq, ← mul_assoc, e]
  simp only [denom, planeToGL_apply]
  push_cast
  linear_combination (-(entry 1 0 k : ℂ) ^ 2 * dzForm X) * Complex.I_sq

/-- A function of weight two at a product with a matrix `(a, b; -b, a)`. -/
theorem slash_mul_conformal (f : ℍ → ℂ) (g : PlaneEndˣ) :
    (f ∣[(2 : ℤ)] planeToGL (g * k)) I = (f ∣[(2 : ℤ)] planeToGL g) I *
      (|(planeToGL k).det.val| * denom (planeToGL k) Complex.I ^ (-2 : ℤ)) := by
  have hd : 0 < (planeToGL k).det.val := by
    refine lt_of_le_of_ne ?_ (planeToGL k).det.ne_zero.symm
    rw [det_planeToGL, h0, h1, neg_mul, sub_neg_eq_add]
    nlinarith [sq_nonneg (entry 1 1 (k : PlaneEnd)), sq_nonneg (entry 1 0 (k : PlaneEnd))]
  have hI : planeToGL k • I = I := by
    refine UpperHalfPlane.ext ?_
    rw [coe_smul_of_det_pos hd, coe_I, div_eq_iff (denom_ne_zero_of_im _ (by simp))]
    simp only [num, denom, planeToGL_apply, h0, h1]
    push_cast
    linear_combination (-(entry 1 0 k) : ℂ) * Complex.I_sq
  rw [map_mul, SlashAction.slash_mul, slash_apply, hI, σ, if_pos hd]
  rw [show (2 : ℤ) - 1 = 1 from rfl, zpow_one, mul_assoc]
  rfl

end Conformal

/-- The relation which makes `X ↦ η(X) f` closed for a function `f` of weight two. -/
theorem dzForm_commutator (X Y : PlaneEnd) : dzForm (X * Y - Y * X) =
    dzForm Y * (entry 0 0 X + entry 1 1 X - 2 * bottomForm X) -
      dzForm X * (entry 0 0 Y + entry 1 1 Y - 2 * bottomForm Y) := by
  simp only [dzForm, bottomForm, map_sub, entry_mul]
  push_cast
  linear_combination (2 * entry 1 0 X * (entry 0 0 Y - entry 1 1 Y) -
    2 * entry 1 0 Y * (entry 0 0 X - entry 1 1 X) : ℂ) * Complex.I_sq

section Unipotent

open Matrix.GeneralLinearGroup

/-- An operator on the plane is determined by its entries. -/
theorem plane_ext {A B : PlaneEnd} (h : ∀ i j, entry i j A = entry i j B) : A = B :=
  (Module.End.toContinuousLinearMap (Fin 2 → ℝ)).symm.injective
    (LinearMap.toMatrixAlgEquiv'.injective (Matrix.ext h))

/-- The operator with matrix `(0, 1; 0, 0)`. -/
def planeUpper : PlaneEnd :=
  Module.End.toContinuousLinearMap (Fin 2 → ℝ) (Matrix.toLin' !![0, 1; 0, 0])

/-- The entries of the operator with matrix `(0, 1; 0, 0)`. -/
theorem entry_planeUpper (i j : Fin 2) :
    entry i j planeUpper = (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  change LinearMap.toMatrix' (Matrix.toLin' !![(0 : ℝ), 1; 0, 0]) i j = _
  rw [LinearMap.toMatrix'_toLin']

/-- The operator with matrix `(1, t; 0, 1)`. -/
def planeShear (t : ℝ) : PlaneEndˣ := planeToGL.symm (upperRightHom t)

/-- The entries of the operator with matrix `(1, t; 0, 1)`. -/
theorem entry_planeShear (t : ℝ) (i j : Fin 2) :
    entry i j (planeShear t) = (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  rw [← planeToGL_apply, planeShear, MulEquiv.apply_symm_apply]
  rfl

/-- The derivative of a smooth function along `t ↦ (1, t; 0, 1)`. -/
theorem hasDerivAt_planeShear {ψ : PlaneEndˣ → ℂ}
    (hψ : ContMDiff 𝓘(ℝ, PlaneEnd) 𝓘(ℝ, ℂ) ∞ ψ) (t : ℝ) :
    HasDerivAt (fun s => ψ (planeShear s)) (unitsDeriv planeUpper ψ (planeShear t)) t := by
  have h1 : ∀ s : ℝ, (planeShear s : PlaneEnd) = 1 + s • planeUpper := fun s =>
    plane_ext fun i j => by
      rw [entry_planeShear, map_add, map_smul, entry_planeUpper]
      fin_cases i <;> fin_cases j <;> simp [entry]
  have h2 : (planeShear t : PlaneEnd) * planeUpper = planeUpper := plane_ext fun i j => by
    rw [entry_mul, entry_planeShear, entry_planeShear]
    simp only [entry_planeUpper]
    fin_cases i <;> fin_cases j <;> simp
  have h3 : HasDerivAt (fun s : ℝ => (planeShear s : PlaneEnd)) planeUpper t := by
    simp only [h1]
    simpa using ((hasDerivAt_id t).smul_const planeUpper).const_add 1
  have h4 := ((contDiffAt_unitsExtend hψ (planeShear t)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t h3
  rw [unitsDeriv, h2]
  exact h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (unitsExtend_coe ψ _).symm)

/-- The matrix `(1, t; 0, 1)` acts by translation by `t`. -/
theorem slash_planeShear (f : ℍ → ℂ) (k : ℤ) (t : ℝ) (τ : ℍ) :
    (f ∣[k] planeToGL (planeShear t)) τ = f (t +ᵥ τ) := by
  have h : upperRightHom t • τ = t +ᵥ τ := by
    ext
    simp [σ, num, denom, coe_smul, coe_vadd, add_comm]
  rw [planeShear, MulEquiv.apply_symm_apply, slash_apply, h]
  simp [σ, denom, val_det_apply]

end Unipotent

section Class

variable {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin] [IsTopologicalGroup Gfin]
  {Γ : Subgroup (PlaneEndˣ × Gfin)} {K : Subgroup Gfin} (hK : IsOpen (K : Set Gfin)) {f : ℍ → ℂ}
  (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {k : ℤ} (hΓ : ∀ γ ∈ Γ, γ.2 ∈ K → f ∣[k] planeToGL γ.1 = f)

include hΓ in
omit [TopologicalSpace Gfin] [IsTopologicalGroup Gfin] in
/-- The function `g ↦ (f ∣[k] g)(i)` is invariant under the group of `f`. -/
theorem slash_mul_invariant (γ : PlaneEndˣ × Gfin) (hγ : γ ∈ Γ) (hγK : γ.2 ∈ K) (x : PlaneEndˣ) :
    (f ∣[k] planeToGL (γ.1 * x)) I = (f ∣[k] planeToGL x) I := by
  rw [map_mul, SlashAction.slash_mul, hΓ γ hγ hγK]

/-- The smooth automorphic function of level `K` of a holomorphic function of weight `k`. -/
def slashLift : smoothAutomorphicFunctions 𝓘(ℝ, PlaneEnd) Γ K :=
  ⟨levelLift Γ K fun g => (f ∣[k] planeToGL g) I,
    levelLift_mem (slash_mul_invariant hΓ) hK (contMDiff_slash hf k)⟩

end Class

section Main

variable {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin] [IsTopologicalGroup Gfin]
  {Γ : Subgroup (PlaneEndˣ × Gfin)} {K : Subgroup Gfin} (hK : IsOpen (K : Set Gfin)) {f : ℍ → ℂ}
  (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
  (hΓ : ∀ γ ∈ Γ, γ.2 ∈ K → f ∣[(2 : ℤ)] planeToGL γ.1 = f)

/-- A matrix `(a, b; -b, a)` multiplies the function of a form of weight two by
`(a + bi)/(a - bi)`. -/
theorem rightTranslateRep_slashLift {Kinf : Subgroup PlaneEndˣ} (k : Kinf)
    (h0 : entry 0 0 (k : PlaneEndˣ) = entry 1 1 (k : PlaneEndˣ))
    (h1 : entry 0 1 (k : PlaneEndˣ) = -entry 1 0 (k : PlaneEndˣ)) :
    rightTranslateRep Kinf k (slashLift hK hf hΓ) =
      (|(planeToGL k).det.val| * denom (planeToGL k) Complex.I ^ (-2 : ℤ) : ℂ) •
        slashLift hK hf hΓ := by
  refine Subtype.ext <| funext fun g => ?_
  set φ : PlaneEndˣ → ℂ := fun g => (f ∣[(2 : ℤ)] planeToGL g) I with hφ
  change levelLift Γ K φ (g.1 * k, g.2 * 1) = _ * levelLift Γ K φ (g.1, g.2)
  rw [mul_one]
  rcases levelLift_slice (φ := φ) (slash_mul_invariant hΓ) g.2 with ⟨a, ha⟩ | h'
  · rw [ha, ha, ← mul_assoc a]
    simp only [hφ, slash_mul_conformal h0 h1]
    ring
  · rw [h', h', mul_zero]

/-- A holomorphic function of weight two with a nonzero integral over a period gives a nonzero class
of degree one with trivial coefficients. -/
theorem isNonzeroClass_slashLift {Kinf : Subgroup PlaneEndˣ}
    (hKinf : ∀ k ∈ Kinf, entry 0 0 (k : PlaneEnd) = entry 1 1 (k : PlaneEnd) ∧
      entry 0 1 (k : PlaneEnd) = -entry 1 0 (k : PlaneEnd))
    (𝔨 : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, PlaneEnd) PlaneEndˣ))
    (h𝔨 : ∀ X ∈ 𝔨, dzForm (@id PlaneEnd X) = 0)
    (b : GKAction (GroupLieAlgebra 𝓘(ℝ, PlaneEnd) PlaneEndˣ) Kinf (unitsAd Kinf) ℂ)
    (hbl : ∀ X, b.lie X = 0) (hbr : ∀ k, b.rep k = 1) {h : ℝ} {y : Gfin} (hy : y ∈ K)
    (hhy : (planeShear h, y) ∈ Γ) (hh : ∫ u in (0 : ℝ)..h, f (u +ᵥ I) ≠ 0)
    (F : GroupLieAlgebra 𝓘(ℝ, PlaneEnd) PlaneEndˣ [⋀^Fin 1]→ₗ[ℝ]
      TensorProduct ℂ (smoothAutomorphicFunctions 𝓘(ℝ, PlaneEnd) Γ K) ℂ)
    (hF : ∀ X, F ![X] = dzForm (@id PlaneEnd X) • slashLift hK hf hΓ ⊗ₜ[ℂ] (1 : ℂ)) :
    ((rightRegular (unitsDatum PlaneEnd) hK (unitsDatum_exp_ad Kinf)).tensor b).IsNonzeroClass
      𝔨 1 F := by
  set φ : PlaneEndˣ → ℂ := fun g => (f ∣[(2 : ℤ)] planeToGL g) I with hφ
  have hslice := levelLift_slice (φ := φ) (slash_mul_invariant hΓ)
  have hone := levelLift_one (φ := φ) (slash_mul_invariant hΓ)
  refine isNonzeroClass_one_trivial _ b hbl hbr 𝔨 (fun X => dzForm (@id PlaneEnd X)) _ F hF h𝔨
    (fun k X => ?_) (fun X Y => Subtype.ext <| funext fun g => ?_)
    fun ψ => ⟨planeUpper, fun he => hh ?_⟩
  · obtain ⟨h0, h1⟩ := hKinf k k.2
    change dzForm ((k : PlaneEndˣ) * @id PlaneEnd X * ((k : PlaneEndˣ)⁻¹ : PlaneEndˣ)) • _ =
      dzForm (@id PlaneEnd X) • rightTranslateRep Kinf k (slashLift hK hf hΓ)
    rw [dzForm_conj h0 h1, rightTranslateRep_slashLift hK hf hΓ k h0 h1, smul_smul]
  · have hd := fun X => hasDerivAt_rightDeriv (unitsDatum PlaneEnd) X (slashLift hK hf hΓ) g
    change dzForm (@id PlaneEnd (⁅X, Y⁆ : GroupLieAlgebra 𝓘(ℝ, PlaneEnd) PlaneEndˣ)) *
      levelLift Γ K φ (g.1, g.2) = dzForm (@id PlaneEnd Y) * rightDeriv (unitsDatum PlaneEnd) X
        (slashLift hK hf hΓ) g - dzForm (@id PlaneEnd X) * rightDeriv (unitsDatum PlaneEnd) Y
        (slashLift hK hf hΓ) g
    rw [Units.lie_eq_mul_sub_mul]
    rcases hslice g.2 with ⟨a, ha⟩ | h'
    · obtain ⟨A, hA⟩ := exists_hasDerivAt_slash hf 2 (a * g.1)
      have h1 := fun X => (hd X).unique ((hA (@id PlaneEnd X)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => (ha _).trans (congrArg φ (mul_assoc _ _ _).symm)))
      rw [h1, h1, ha, dzForm_commutator]
      simp only [hφ]
      push_cast
      ring
    · have h1 := fun X => (hd X).unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => h' _))
      rw [h1, h1, h', mul_zero, mul_zero, mul_zero, sub_zero]
  · have hs : ∀ t, φ (planeShear t) = f (t +ᵥ I) := fun t => slash_planeShear f 2 t I
    have h1 : dzForm planeUpper = 1 := by simp [dzForm, entry_planeUpper]
    have h2 : ∀ t, HasDerivAt (fun s => ψ.1 (planeShear s, 1)) (φ (planeShear t)) t := fun t => by
      have h3 : dzForm planeUpper * levelLift Γ K φ (planeShear t, 1) =
        unitsDeriv planeUpper (fun x => ψ.1 (x, 1)) (planeShear t) :=
        congrFun (congrArg Subtype.val he) (planeShear t, 1)
      rw [h1, one_mul, hone] at h3
      rw [h3]
      exact hasDerivAt_planeShear (ψ.2.1 1) t
    have hc : Continuous fun t => φ (planeShear t) := continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_planeShear (contMDiff_slash hf 2) t).continuousAt
    simp only [← hs]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h2 t)
      (hc.intervalIntegrable _ _), sub_eq_zero]
    have h3 := ψ.2.2.2.1 _ hhy (1, y⁻¹)
    have h4 := ψ.2.2.2.2 _ (K.inv_mem hy) 1
    rw [one_mul] at h4
    rw [h4, Prod.mk_mul_mk, mul_one, mul_inv_cancel] at h3
    rw [h3, planeShear, AddChar.map_zero_eq_one, map_one]
    rfl

end Main

end ComplementaryLemmas
