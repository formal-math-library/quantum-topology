import Canon.Geometry.Manifold.AlmostComplex.Conical
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Topology.Algebra.Module.FiniteDimension

open CotangentSpace Bundle
open scoped ContDiff

namespace ConicalSanity

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- The standard metric on `ℝ` as a musical isomorphism `u ↦ (x ↦ u x)`. -/
noncomputable def stdFlat : ℝ ≃ₗ[ℝ] (ℝ →L[ℝ] ℝ) where
  toFun u := u • ContinuousLinearMap.id ℝ ℝ
  invFun f := f 1
  map_add' _ _ := by simp [add_smul]
  map_smul' _ _ := by simp [smul_smul]
  left_inv _ := by simp
  right_inv f := by ext; simp

/-- The cutoff `r₀ = 1`, `r₁ = 2`, `b(r) = smoothTransition (r - 1)`. -/
noncomputable def cutoff : ConicalCutoff where
  r₀ := 1
  r₁ := 2
  bump r := Real.smoothTransition (r - 1)
  r₀_pos := by norm_num
  r₀_lt_r₁ := one_lt_two
  bump_of_lt _ h := Real.smoothTransition.zero_of_nonpos (by linarith)
  bump_of_gt _ h := Real.smoothTransition.one_of_one_le (by linarith)
  contDiff_bump := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

/-- `|4 dx| = 4` for the standard metric. -/
theorem covectorNorm_stdFlat_four : covectorNorm stdFlat (stdFlat 4) = 4 := by
  rw [covectorNorm, LinearEquiv.symm_apply_apply]
  have h : (stdFlat 4) 4 = 4 * 4 := by norm_num [stdFlat]
  rw [h, Real.sqrt_mul_self (by norm_num)]

/-- Beyond `r₁` the conical weight is `|ξ|`. -/
theorem conicalWeight_of_gt (c : ConicalCutoff) (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ)) (ξ : V →L[ℝ] ℝ)
    (h : c.r₁ < covectorNorm j₀ ξ) : conicalWeight c 1 j₀ ξ = covectorNorm j₀ ξ := by
  rw [conicalWeight, c.bump_of_gt _ h, mul_one, Real.rpow_one]

/-- `J_Sas² = -1`.
Catalogue: rt-def-sasaki-almost-complex-structure. -/
theorem sasakiJ_mul_self (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ)) : sasakiJ j₀ * sasakiJ j₀ = -1 :=
  LinearMap.ext fun U ↦ Prod.ext (by simp) (by simp)

/-- `g_Sas((u, α), (u, α)) = g(u, u) + g*(α, α)`: the Sasaki metric is `g ⊕ g*`.
Catalogue: rt-def-sasaki-almost-complex-structure. -/
theorem sasakiMetric_apply_self (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ)) (U : V × (V →L[ℝ] ℝ)) :
    sasakiMetric j₀ U U = j₀ U.1 U.1 + U.2 (j₀.symm U.2) := by
  simp [sasakiMetric, add_comm]

/-- For a positive definite metric, `g_Sas` is positive definite (`J_Sas` is `ω`-compatible).
Catalogue: rt-def-sasaki-almost-complex-structure. -/
theorem sasakiMetric_pos (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ)) (hpos : ∀ u, u ≠ 0 → 0 < j₀ u u)
    (U : V × (V →L[ℝ] ℝ)) (hU : U ≠ 0) : 0 < sasakiMetric j₀ U U := by
  have key : ∀ u, 0 ≤ j₀ u u := fun u ↦ by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · exact (hpos u hu).le
  have h2 : U.2 (j₀.symm U.2) = j₀ (j₀.symm U.2) (j₀.symm U.2) := by simp
  rw [sasakiMetric_apply_self, h2]
  rcases eq_or_ne U.1 0 with h1 | h1
  · have h3 : j₀.symm U.2 ≠ 0 := fun h ↦ hU (Prod.ext h1 (j₀.symm.map_eq_zero_iff.1 h))
    linarith [hpos _ h3, key U.1]
  · linarith [hpos _ h1, key (j₀.symm U.2)]

/-- `|b|²_{g_w} = w · |b|²`: horizontal vectors have `g_w`-length `w^{1/2}` times their length.
Catalogue: rt-def-deformed-compatible-almost-complex-structures-j-w. -/
theorem deformedMetric_horizontal (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ)) (w : ℝ) (u : V) :
    deformedMetric j₀ w (u, 0) (u, 0) = w * j₀ u u := by
  simp [deformedMetric]

/-- `|f|²_{g_w} = w⁻¹ · |f|²`: vertical vectors have `g_w`-length `w^{-1/2}` times their length.
Catalogue: rt-def-deformed-compatible-almost-complex-structures-j-w. -/
theorem deformedMetric_vertical (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ)) (w : ℝ) (α : V →L[ℝ] ℝ) :
    deformedMetric j₀ w (0, α) (0, α) = w⁻¹ * α (j₀.symm α) := by
  simp [deformedMetric]

/-- `J_w` with `w ≡ 1` is the Sasaki structure.
Catalogue: rt-def-deformed-compatible-almost-complex-structures-j-w. -/
theorem deformedJ_one (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ)) : deformedJ j₀ 1 = sasakiJ j₀ :=
  LinearMap.ext fun U ↦ by simp

/-- In the complex structure of `(T_b ⊕ T_f, J_w)`, `i` acts as `J_w`.
Catalogue: rt-def-deformed-compatible-almost-complex-structures-j-w. -/
theorem I_smul_deformedComplexStructure (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ)) {w : ℝ} (hw : w ≠ 0)
    (U : V × (V →L[ℝ] ℝ)) :
    Complex.I • @id (WithComplexStructure (deformedComplexStructure j₀ w hw)) U =
      @id (WithComplexStructure (deformedComplexStructure j₀ w hw)) (deformedJ j₀ w U) := by
  change (Complex.lift (A := Module.End ℝ (V × (V →L[ℝ] ℝ))) (deformedComplexStructure j₀ w hw)
    Complex.I) U = deformedJ j₀ w U
  simp [deformedComplexStructure]

section Global

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- On `T*X`, `ω(b, J_w(p) b) = w(p) · g(b, b)` for horizontal `b` at `p`.
Catalogue: rt-def-deformed-compatible-almost-complex-structures-j-w. -/
theorem cotangentBundle_deformedJ_horizontal
    (g : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ))
    (w : TotalSpace (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x) → ℝ)
    (p : TotalSpace (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x))
    (u : TangentSpace I p.proj) :
    symplecticForm (u, 0) (CotangentBundle.deformedJ g w p (u, 0)) = w p * g p.proj u u := by
  simp [CotangentBundle.deformedJ]

/-- On `T*X`, `J_con(x, ξ) = J_w` with `w = |ξ|` where `|ξ| > r₁` (the conical region).
Catalogue: rt-def-conical-almost-complex-structure-j-con-conical-metric-g-con. -/
theorem cotangentBundle_conicalJ_of_gt (c : ConicalCutoff)
    (g : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ))
    (p : TotalSpace (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x))
    (h : c.r₁ < covectorNorm (g p.proj) p.2) :
    CotangentBundle.conicalJ c g p =
      CotangentSpace.deformedJ (g p.proj) (covectorNorm (g p.proj) p.2) := by
  rw [CotangentBundle.conicalJ, CotangentSpace.conicalJ, conicalWeight_of_gt c _ _ h]

end Global

/-- The conical weight is positive everywhere, including on the zero section (`0^0 = 1`).
Catalogue: rt-def-conical-almost-complex-structure-j-con-conical-metric-g-con. -/
theorem conicalWeight_pos (c : ConicalCutoff) (β : ℝ) (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ))
    (ξ : V →L[ℝ] ℝ) : 0 < conicalWeight c β j₀ ξ := by
  unfold conicalWeight
  rcases (Real.sqrt_nonneg (ξ (j₀.symm ξ))).eq_or_lt with h | h
  · rw [covectorNorm, ← h, c.bump_of_lt 0 c.r₀_pos, mul_zero, Real.rpow_zero]
    exact one_pos
  · exact Real.rpow_pos_of_pos h _

/-- Inside `|ξ| < r₀`, `J_con = J_Sas`.
Catalogue: rt-def-conical-almost-complex-structure-j-con-conical-metric-g-con. -/
theorem conicalJ_of_lt (c : ConicalCutoff) (j₀ : V ≃ₗ[ℝ] (V →L[ℝ] ℝ)) (ξ : V →L[ℝ] ℝ)
    (h : covectorNorm j₀ ξ < c.r₀) : conicalJ c j₀ ξ = sasakiJ j₀ := by
  rw [conicalJ, conicalWeight, c.bump_of_lt _ h, mul_zero, Real.rpow_zero, deformedJ_one]

/-- On `T*ℝ` at `ξ = 4 dx` (beyond `r₁ = 2`): `|∂_x|²_{g_con} = |ξ| = 4` and
`|dx|²_{g_con} = |ξ|⁻¹ = 1/4`, i.e. `|b|_{g_con} = |ξ|^{1/2}`, `|f|_{g_con} = |ξ|^{-1/2}`.
Catalogue: rt-def-conical-almost-complex-structure-j-con-conical-metric-g-con. -/
theorem conicalMetric_oracle :
    conicalMetric cutoff stdFlat (stdFlat 4) (1, 0) (1, 0) = 4 ∧
      conicalMetric cutoff stdFlat (stdFlat 4) (0, stdFlat 1) (0, stdFlat 1) = 1 / 4 := by
  have hw : conicalWeight cutoff 1 stdFlat (stdFlat 4) = 4 := by
    rw [conicalWeight_of_gt cutoff stdFlat _ (by rw [covectorNorm_stdFlat_four]; norm_num [cutoff]),
      covectorNorm_stdFlat_four]
  refine ⟨?_, ?_⟩
  · rw [conicalMetric, deformedMetric_horizontal, hw]
    norm_num [stdFlat]
  · rw [conicalMetric, deformedMetric_vertical, hw]
    norm_num [stdFlat]

section Canonical

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The identity `W → (W, J)`, real-linear for the restricted real structure. -/
noncomputable def realEquiv (J : {J : Module.End ℝ W // J * J = -1}) :
    W ≃ₗ[ℝ] WithComplexStructure J where
  toFun w := w
  invFun w := w
  map_add' _ _ := rfl
  map_smul' r w := by
    change r • w = (Complex.lift J (algebraMap ℝ ℂ r)) w
    simp
  left_inv _ := rfl
  right_inv _ := rfl

/-- `J = i ·` on `ℂ` viewed as a real plane. -/
noncomputable def mulI : {J : Module.End ℝ ℂ // J * J = -1} :=
  ⟨LinearMap.mulLeft ℝ Complex.I, LinearMap.ext fun z ↦ by
    simp [LinearMap.mulLeft_apply, ← mul_assoc]⟩

/-- A complex number as a vector of `(ℂ, i ·)`. -/
def toMulI : ℂ → WithComplexStructure mulI := id

/-- The complex structure of `(W, J)` makes `i` act as `J`: on `(ℂ, i ·)` it is the usual one.
Catalogue: rt-con-canonical-bundle-complex-manifold. -/
theorem smul_withComplexStructure_mulI (z w : ℂ) : z • toMulI w = toMulI (z * w) := by
  change (Complex.lift mulI z) w = z * w
  simp [mulI, LinearMap.mulLeft_apply, Complex.ext_iff]
  ring

/-- The canonical line of a finite-dimensional almost complex vector space is a complex line
(also in dimension `0`, where `κ = ℂ`).
Catalogue: rt-con-canonical-bundle-complex-manifold. -/
theorem finrank_canonicalLine [FiniteDimensional ℝ W] (J : {J : Module.End ℝ W // J * J = -1}) :
    Module.finrank ℂ (WithComplexStructure.canonicalLine J) = 1 := by
  have : Module.Finite ℝ (WithComplexStructure J) := Module.Finite.equiv (realEquiv J)
  have : Module.Finite ℂ (WithComplexStructure J) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  rw [Subspace.dual_finrank_eq, exteriorPower.finrank_eq, Nat.choose_self]

/-- The bicanonical line `κ^{⊗2}` is a complex line.
Catalogue: rt-con-canonical-bundle-complex-manifold. -/
theorem finrank_bicanonicalLine [FiniteDimensional ℝ W]
    (J : {J : Module.End ℝ W // J * J = -1}) :
    Module.finrank ℂ (WithComplexStructure.bicanonicalLine J) = 1 := by
  show Module.finrank ℂ (TensorProduct ℂ (WithComplexStructure.canonicalLine J)
    (WithComplexStructure.canonicalLine J)) = 1
  rw [Module.finrank_tensorProduct, finrank_canonicalLine]

/-- On `T*X` over a finite-dimensional model, each fibre of `κ` is a complex line.
Catalogue: rt-con-canonical-bundle-complex-manifold. -/
theorem finrank_cotangentBundle_canonicalLine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (g : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ))
    (w : TotalSpace (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x) → ℝ)
    (hw : ∀ p, 0 < w p)
    (p : TotalSpace (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)) :
    Module.finrank ℂ (CotangentBundle.canonicalLine g w hw p) = 1 := by
  have : FiniteDimensional ℝ (TangentSpace I p.proj × (TangentSpace I p.proj →L[ℝ] ℝ)) :=
    inferInstanceAs (FiniteDimensional ℝ (E × (E →L[ℝ] ℝ)))
  exact finrank_canonicalLine _

end Canonical

end ConicalSanity
