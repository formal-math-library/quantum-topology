/-
The model of a sphere spliced in, in both factors of a product of two Riemann spheres.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.SphereSumModel
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.JoinedProduct
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# A sphere on the diagonal of a product

In the product of two Riemann spheres the strip that goes once over the diagonal is the constant
strip with the diagonal sphere spliced in.  Multiplication by `-(z - a) (z + a)` carries the
operator of the first to that of the second, as in each factor, but at its two zeros it vanishes
altogether: it loses two dimensions there, and not one.

## Main definitions

* `FloerAnalysis.SphereSumSquare.Square`: the product of two Riemann spheres.
* `FloerAnalysis.SphereSumSquare.pointRep`, `FloerAnalysis.SphereSumSquare.sphereRep`: the two
  representatives.
* `FloerAnalysis.SphereSumSquare.twist`: the map between their bundles.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer
open FloerAnalysis.SphereSumModel hiding pointRep sphereRep twist twist_apply twist_zeros
  contDiff_twist bijective_twist fderivWithin_twist operator_twist sphereRep_frame_coframe
  sphereRep_complexStructure sphereRep_coframe_of_le contMDiffOn_pointRep contMDiffOn_sphereRep
  fderivWithin_twist_comp

noncomputable section

namespace FloerAnalysis.SphereSumSquare

attribute [local instance] SeidelSmith.instChartedSpaceJoined SeidelSmith.instIsManifoldJoined

/-- The product of two Riemann spheres, with charts in `ℂ^2`. -/
def Square : Type := Line × Line

instance : TopologicalSpace Square := inferInstanceAs (TopologicalSpace (Line × Line))

instance : ChartedSpace (Fin 2 → ℂ) Square :=
  inferInstanceAs (ChartedSpace (Fin (1 + 1) → ℂ) (Line × Line))

instance : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ Square :=
  inferInstanceAs (IsManifold 𝓘(ℝ, Fin (1 + 1) → ℂ) ∞ (Line × Line))

/-- The diagonal of the product. -/
def diagonal : C(Line, Square) := ⟨fun x => (x, x), Continuous.prodMk continuous_id continuous_id⟩

/-- The complex structure of the product. -/
def squareStructure : EndomorphismPath 𝓘(ℝ, Fin 2 → ℂ) Square :=
  fun _ _ => (Complex.I • ContinuousLinearMap.id ℝ (Fin 2 → ℂ) :
    (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ))

/-- The constant strip on the diagonal, with the standard frame. -/
def pointRep : StripRep 2 Square :=
  (fun _ => diagonal (finite 0), fun _ => ContinuousLinearMap.id ℝ _,
    fun _ => ContinuousLinearMap.id ℝ _, 0)

/-- The strip that goes once over the diagonal. -/
def sphereRep (a : ℝ) : StripRep 2 Square :=
  (fun q => diagonal (sphereMap q), fun q => frameScalar a q • ContinuousLinearMap.id ℝ _,
    fun q => (frameScalar a q)⁻¹ • ContinuousLinearMap.id ℝ _, 0)

/-- The map between the two bundles. -/
def twist (a : ℝ) (q : ℝ × ℝ) : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  (-(offset q ^ 2 - (a : ℂ) ^ 2)) • ContinuousLinearMap.id ℝ _

/-- A frame along a strip in the sphere, a multiple of the coordinate frame, gives one along its
diagonal. -/
theorem contMDiffOn_diagonal {f : ℝ × ℝ → Line} {c : ℝ × ℝ → ℂ}
    (h : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin 1 → ℂ)) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun a => (⟨f a.1, (c a.1 • a.2 : Fin 1 → ℂ)⟩ : TangentBundle 𝓘(ℝ, Fin 1 → ℂ) Line))
      (strip ×ˢ univ)) :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin 2 → ℂ)) 𝓘(ℝ, Fin 2 → ℂ).tangent ∞
      (fun a => (⟨diagonal (f a.1), (c a.1 • a.2 : Fin 2 → ℂ)⟩ :
        TangentBundle 𝓘(ℝ, Fin 2 → ℂ) Square)) (strip ×ˢ univ) := by
  have h' (i : Fin 2) := h.comp (s := strip ×ˢ univ)
    (g := fun a => (⟨f a.1, (c a.1 • a.2 : Fin 1 → ℂ)⟩ : TangentBundle 𝓘(ℝ, Fin 1 → ℂ) Line))
    (f := fun a : (ℝ × ℝ) × (Fin 2 → ℂ) => (a.1, fun _ : Fin 1 => a.2 i))
    (ContDiff.contMDiff (by fun_prop)).contMDiffOn fun a ha => ⟨ha.1, mem_univ _⟩
  refine ((SeidelSmith.contMDiff_toJoined (d := 1) (n := 1) (M := Line) (B := Line)
    ).contMDiff_tangentMap (m := ∞) le_rfl |>.comp_contMDiffOn
      (contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn ((h' 0).prodMk (h' 1)))).congr
    fun a _ => congrArg (Bundle.TotalSpace.mk (diagonal (f a.1))) (Eq.symm ?_)
  refine (DFunLike.congr_fun (SeidelSmith.hasMFDerivAt_toJoined (d := 1) (n := 1)
    (f a.1, f a.1)).mfderiv _).trans (funext fun i => ?_)
  fin_cases i <;> rfl

theorem contMDiffOn_pointRep :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin 2 → ℂ)) 𝓘(ℝ, Fin 2 → ℂ).tangent ∞
      (fun a => (⟨pointRep.map a.1, pointRep.frame a.1 a.2⟩ :
        TangentBundle 𝓘(ℝ, Fin 2 → ℂ) Square)) (strip ×ˢ univ) :=
  (contMDiffOn_diagonal (f := fun _ => finite 0) (c := 1)
    (SphereSumModel.contMDiffOn_pointRep.congr fun a _ => by simp)).congr fun a _ => by
      simp [pointRep, StripRep.map, StripRep.frame]

theorem contMDiffOn_sphereRep {a : ℝ} (ha : |a| ≤ 1 / 24) :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin 2 → ℂ)) 𝓘(ℝ, Fin 2 → ℂ).tangent ∞
      (fun b => (⟨(sphereRep a).map b.1, (sphereRep a).frame b.1 b.2⟩ :
        TangentBundle 𝓘(ℝ, Fin 2 → ℂ) Square)) (strip ×ˢ univ) :=
  contMDiffOn_diagonal (SphereSumModel.contMDiffOn_sphereRep ha)

theorem sphereRep_frame_coframe {a : ℝ} (ha : |a| ≤ 1 / 24) (q : ℝ × ℝ) :
    ((sphereRep a).frame q).comp ((sphereRep a).coframe q) = ContinuousLinearMap.id ℝ _ ∧
      ((sphereRep a).coframe q).comp ((sphereRep a).frame q) = ContinuousLinearMap.id ℝ _ := by
  constructor <;> ext w k <;>
    simp [sphereRep, StripRep.frame, StripRep.coframe, frameScalar_ne_zero ha q]

theorem sphereRep_coframe_of_le (a : ℝ) {q : ℝ × ℝ} (h : 1 / 4 ≤ ‖offset q‖) :
    (sphereRep a).coframe q = twist a q := by
  have h0 : offset q ≠ 0 := norm_pos_iff.1 (by linarith)
  show (frameScalar a q)⁻¹ • ContinuousLinearMap.id ℝ (Fin 2 → ℂ) = twist a q
  simp [frameScalar, h0, denominator_of_le a h, twist]

theorem sphereRep_complexStructure {a : ℝ} (ha : |a| ≤ 1 / 24) (q : ℝ × ℝ) (w : Fin 2 → ℂ) :
    (sphereRep a).coframe q (squareStructure q.1 ((sphereRep a).map q)
      ((sphereRep a).frame q w)) = Complex.I • w := by
  show (frameScalar a q)⁻¹ • (Complex.I • (frameScalar a q • w)) = Complex.I • w
  rw [smul_smul, smul_smul, mul_right_comm, inv_mul_cancel₀ (frameScalar_ne_zero ha q), one_mul]

theorem twist_apply (a : ℝ) (q : ℝ × ℝ) (w : Fin 2 → ℂ) :
    twist a q w = (-(offset q ^ 2 - (a : ℂ) ^ 2)) • w := rfl

theorem contDiff_twist (a : ℝ) : ContDiff ℝ ∞ (twist a) :=
  ((contDiff_offset.pow 2).sub contDiff_const).neg.smul contDiff_const

/-- At its two zeros the map between the bundles vanishes in both directions. -/
theorem twist_zeros (a : ℝ) (k : Fin 2) : twist a (zeros a k) = 0 := by
  ext w i
  fin_cases k <;> simp [twist_apply, offset_zeros a]

theorem bijective_twist {a : ℝ} {q : ℝ × ℝ} (hq : q ∉ range (zeros a)) :
    Function.Bijective (twist a q) := by
  have h : -(offset q ^ 2 - (a : ℂ) ^ 2) ≠ 0 := neg_ne_zero.2 (mt eq_zeros_of_twist_eq_zero hq)
  exact ⟨fun u w e => smul_right_injective _ h e,
    fun u => ⟨(-(offset q ^ 2 - (a : ℂ) ^ 2))⁻¹ • u, by rw [twist_apply, smul_smul,
      mul_inv_cancel₀ h, one_smul]⟩⟩

theorem fderivWithin_twist (a : ℝ) {q : ℝ × ℝ} (hq : q ∈ strip) (e : ℝ × ℝ) (w : Fin 2 → ℂ) :
    fderivWithin ℝ (twist a) strip q e w =
      (-(2 * offset q) * Complex.equivRealProd.symm e) • w := by
  have h := ((hasFDerivAt_twistScalar a q).hasFDerivWithinAt (s := strip)).smul_const
    (ContinuousLinearMap.id ℝ (Fin 2 → ℂ))
  show fderivWithin ℝ (fun x => (-(offset x ^ 2 - (a : ℂ) ^ 2)) •
    ContinuousLinearMap.id ℝ (Fin 2 → ℂ)) strip q e w = _
  rw [h.fderivWithin (((uniqueDiffOn_Icc (zero_lt_one' ℝ)).prod uniqueDiffOn_univ) q hq)]
  rfl

theorem operator_twist {a : ℝ} (ha : |a| ≤ 1 / 24) {ξ : ℝ × ℝ → Fin 2 → ℂ}
    (hξ : ξ ∈ stripSections 2) :
    (sphereRep a).operator squareStructure (fun q => twist a q (ξ q)) =
      fun q => twist a q (pointRep.operator squareStructure ξ q) := by
  funext q
  by_cases hq : q ∈ strip
  · have hd := ((hξ.1.2.1 q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h1 : pointRep.operator squareStructure ξ q = fderivWithin ℝ ξ strip q (1, 0) +
        Complex.I • fderivWithin ℝ ξ strip q (0, 1) := by
      simp only [StripRep.operator, if_pos hq]
      exact add_zero _
    have h2 : (sphereRep a).potential q = 0 := rfl
    have h3 : fderivWithin ℝ (fun x => (-(offset x ^ 2 - (a : ℂ) ^ 2)) • ξ x) strip q = _ :=
      ((hasFDerivAt_twistScalar a q).hasFDerivWithinAt.smul hd).fderivWithin
        (((uniqueDiffOn_Icc (zero_lt_one' ℝ)).prod uniqueDiffOn_univ) q hq)
    have e1 : Complex.equivRealProdCLM.symm ((1, 0) : ℝ × ℝ) = (1 : ℂ) := by
      apply Complex.ext <;> simp
    have e2 : Complex.equivRealProdCLM.symm ((0, 1) : ℝ × ℝ) = Complex.I := by
      apply Complex.ext <;> simp
    rw [h1]
    simp only [StripRep.operator, if_pos hq, sphereRep_complexStructure ha, h2,
      h3, twist_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply,
      ContinuousLinearEquiv.coe_coe, e1, e2, zero_apply, add_zero,
      smul_eq_mul, smul_add, smul_smul]
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(2 * offset q) * ξ q k) * Complex.I_mul_I
  · simp [StripRep.operator, hq]

end FloerAnalysis.SphereSumSquare
