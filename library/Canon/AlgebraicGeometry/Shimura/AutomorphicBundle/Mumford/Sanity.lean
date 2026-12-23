import Canon.AlgebraicGeometry.Shimura.AutomorphicBundle.Mumford
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Group.Matrix

noncomputable section

open scoped Manifold ContDiff ComplexConjugate MatrixGroups UpperHalfPlane

namespace LieGroup.MumfordSanity

open LieGroup
open UpperHalfPlane (denom denom_ne_zero coe_specialLinearGroup_apply)

/-- The quaternions `ℍ` over `ℝ` (`ℍ` itself is the upper half-plane here). -/
local notation "𝐇" => Quaternion ℝ

/-- The derivative at `1` of `h ↦ L h` on `ℂˣ`, `L` real-linear, is `L`. -/
theorem mfderiv_units_clm (L : ℂ →L[ℝ] ℂ) (X : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun h : ℂˣ => L h) 1 X = L X := by
  have hv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Units.val : ℂˣ → ℂ) 1 = ContinuousLinearMap.id ℝ ℂ :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ, ℂ)) (x := (1 : ℂˣ))
  have h := mfderiv_comp (x := (1 : ℂˣ)) (L.mdifferentiableAt (x := ((1 : ℂˣ) : ℂ)))
    ((Units.contMDiff_val (𝕜 := ℝ) (n := 1)).mdifferentiableAt one_ne_zero)
  rw [hv, L.mfderiv_eq] at h
  exact DFunLike.congr_fun h X

theorem mfderiv_units_mul (g : ℂˣ) (X : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun h : ℂˣ => ((g * h : ℂˣ) : ℂ)) 1 X = (g : ℂ) * X :=
  mfderiv_units_clm (ContinuousLinearMap.mul ℝ ℂ g) X

theorem mfderiv_units_conj_mul (g : ℂˣ) (X : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun h : ℂˣ => conj ((g * h : ℂˣ) : ℂ)) 1 X = conj ((g : ℂ) * X) :=
  mfderiv_units_clm (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.mul ℝ ℂ g)) X

/-- On an abelian group, `h ↦ a h a⁻¹` is the identity. -/
theorem conj_eq_id (a : ℂˣ) : (fun h : ℂˣ => a * h * a⁻¹) = id :=
  funext fun h => mul_inv_cancel_comm a h

/-- `c ↦ c·` from `ℂˣ` to `GL(ℂ)`. -/
def unitsMul : ℂˣ →* (ℂ →L[ℂ] ℂ)ˣ := Units.map (algebraMap ℂ (ℂ →L[ℂ] ℂ)).toMonoidHom

theorem unitsMul_smul (u : ℂˣ) (v : ℂ) : unitsMul u • v = (u : ℂ) * v := by
  rfl

theorem coe_unitsMul (u : ℂˣ) :
    (unitsMul u : ℂ →L[ℂ] ℂ) = (u : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
  rw [unitsMul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    Algebra.algebraMap_eq_smul_one]
  rfl

theorem contMDiff_unitsMul :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℂ] ℂ) ∞ fun c : ℂˣ => (unitsMul c : ℂ →L[ℂ] ℂ) :=
  ((algebraMapCLM ℂ (ℂ →L[ℂ] ℂ)).restrictScalars ℝ).contMDiff.comp Units.contMDiff_val

/-- The unit circle `S¹ ⊂ ℂˣ`, the maximal compact subgroup. -/
def circle : Subgroup ℂˣ := Circle.toUnits.range

/-- `λ(k) = k·` on `E = ℂ`, for `K ⊆ ℂˣ`. -/
def mulRep (K : Subgroup ℂˣ) : K →* (ℂ →L[ℂ] ℂ)ˣ := unitsMul.comp K.subtype

/-- The complex structure `J = i·` on `𝔤 = ℂ`. -/
def cxJ : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ Complex.I

/-- The derivative at `1` of `h ↦ L h` on `ℍˣ`, `L` real-linear, is `L`. -/
theorem mfderiv_quat_clm (L : 𝐇 →L[ℝ] 𝐇) :
    mfderiv 𝓘(ℝ, 𝐇) 𝓘(ℝ, 𝐇) (fun h : 𝐇ˣ => L h) 1 = L := by
  have hv : mfderiv 𝓘(ℝ, 𝐇) 𝓘(ℝ, 𝐇) (Units.val : 𝐇ˣ → 𝐇) 1 =
      ContinuousLinearMap.id ℝ 𝐇 :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ, 𝐇)) (x := (1 : 𝐇ˣ))
  have h := mfderiv_comp (x := (1 : 𝐇ˣ)) (L.mdifferentiableAt (x := ((1 : 𝐇ˣ) : 𝐇)))
    ((Units.contMDiff_val (𝕜 := ℝ) (n := 1)).mdifferentiableAt one_ne_zero)
  rw [hv, L.mfderiv_eq] at h
  exact h

/-- `d(h ↦ a h a⁻¹)_1` on `ℍˣ` is `X ↦ a X a⁻¹`. -/
theorem mfderiv_quat_conj (a : 𝐇ˣ) :
    mfderiv 𝓘(ℝ, 𝐇) 𝓘(ℝ, 𝐇) (fun h : 𝐇ˣ => a * h * a⁻¹) 1 =
      (ContinuousLinearMap.mul ℝ 𝐇 a).comp ((ContinuousLinearMap.mul ℝ 𝐇).flip ↑a⁻¹) := by
  set L := (ContinuousLinearMap.mul ℝ 𝐇 a).comp ((ContinuousLinearMap.mul ℝ 𝐇).flip ↑a⁻¹)
  have hf : MDifferentiableAt 𝓘(ℝ, 𝐇) 𝓘(ℝ, 𝐇) (fun h : 𝐇ˣ => a * h * a⁻¹) 1 :=
    (((contMDiff_const.mul contMDiff_id).mul contMDiff_const :
      ContMDiff 𝓘(ℝ, 𝐇) 𝓘(ℝ, 𝐇) 1 fun h : 𝐇ˣ => a * h * a⁻¹)).mdifferentiableAt
      one_ne_zero
  have hv : mfderiv 𝓘(ℝ, 𝐇) 𝓘(ℝ, 𝐇) (Units.val : 𝐇ˣ → 𝐇) 1 =
      ContinuousLinearMap.id ℝ 𝐇 :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ, 𝐇)) (x := (1 : 𝐇ˣ))
  have h := mfderiv_comp (x := (1 : 𝐇ˣ)) (g := (Units.val : 𝐇ˣ → 𝐇))
    ((Units.contMDiff_val (𝕜 := ℝ) (n := 1)).mdifferentiableAt one_ne_zero) hf
  have hc : (Units.val ∘ fun h : 𝐇ˣ => a * h * a⁻¹) = fun h : 𝐇ˣ => L h := by
    funext h
    simp only [Function.comp_apply, Units.val_mul, L, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, mul_assoc]
  rw [hc, mfderiv_quat_clm, mul_one, mul_inv_cancel, hv] at h
  exact h.symm

/-- The quaternion `a + b i + c j + d k`. -/
def quat (a b c d : ℝ) : 𝐇 := ⟨a, b, c, d⟩

@[simp] theorem quat_re (a b c d : ℝ) : (quat a b c d).re = a := rfl
@[simp] theorem quat_imI (a b c d : ℝ) : (quat a b c d).imI = b := rfl
@[simp] theorem quat_imJ (a b c d : ℝ) : (quat a b c d).imJ = c := rfl
@[simp] theorem quat_imK (a b c d : ℝ) : (quat a b c d).imK = d := rfl

theorem quat_i_ne_zero : quat 0 1 0 0 ≠ 0 := fun h => by
  simpa [Quaternion.imI_zero] using congrArg (fun q : 𝐇 => q.imI) h

theorem quat_one_add_i_ne_zero : quat 1 1 0 0 ≠ 0 := fun h => by
  simpa [Quaternion.re_zero] using congrArg (fun q : 𝐇 => q.re) h

/-- The basis `1, i, j, k` of `ℍ` over `ℝ`. -/
def quatBasis : Module.Basis (Fin 4) ℝ 𝐇 := QuaternionAlgebra.basisOneIJK (-1) 0 (-1)

theorem quatBasis_repr (q : 𝐇) : quatBasis.repr q = ![q.re, q.imI, q.imJ, q.imK] := rfl

theorem quatBasis_eq (n : Fin 4) :
    quatBasis n = ![quat 1 0 0 0, quat 0 1 0 0, quat 0 0 1 0, quat 0 0 0 1] n := by
  apply quatBasis.repr.injective
  ext m
  rw [Module.Basis.repr_self, quatBasis_repr]
  fin_cases n <;> fin_cases m <;> simp

/-- The trace of `X ↦ a X b` on `ℍ` is `4 Re(a) Re(b)`. -/
theorem trace_quat (a b : 𝐇) :
    LinearMap.trace ℝ 𝐇 ((ContinuousLinearMap.mul ℝ 𝐇 a).comp
      ((ContinuousLinearMap.mul ℝ 𝐇).flip b) : 𝐇 →L[ℝ] 𝐇) = 4 * a.re * b.re := by
  rw [LinearMap.trace_eq_matrix_trace ℝ quatBasis]
  simp only [Matrix.trace, Fin.sum_univ_four, Matrix.diag, LinearMap.toMatrix_apply,
    quatBasis_repr, quatBasis_eq]
  simp [Function.comp_apply, ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

/-- `X ↦ a (b X b') a'` is `X ↦ (ab) X (b'a')`. -/
theorem quat_sandwich_comp (a a' b b' : 𝐇) :
    ((ContinuousLinearMap.mul ℝ 𝐇 a).comp ((ContinuousLinearMap.mul ℝ 𝐇).flip a')).comp
      ((ContinuousLinearMap.mul ℝ 𝐇 b).comp ((ContinuousLinearMap.mul ℝ 𝐇).flip b')) =
      (ContinuousLinearMap.mul ℝ 𝐇 (a * b)).comp
        ((ContinuousLinearMap.mul ℝ 𝐇).flip (b' * a')) := by
  refine ContinuousLinearMap.ext fun X => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.flip_apply, mul_assoc]

/-- The stabilizer `SO(2)` of `i` in `SL(2, ℝ)`. -/
abbrev stabI : Subgroup SL(2, ℝ) := MulAction.stabilizer SL(2, ℝ) UpperHalfPlane.I

/-- `denom g z = c z + d` as a unit. -/
def denomUnit (g : SL(2, ℝ)) (z : ℍ) : ℂˣ :=
  Units.mk0 (denom (g : GL (Fin 2) ℝ) z) (denom_ne_zero _ z)

/-- The cocycle of `denom` on `SL(2, ℝ)`: `j(gh, z) = j(g, hz) j(h, z)`. -/
theorem denom_mul_SL (g h : SL(2, ℝ)) (z : ℍ) :
    denom ((g * h : SL(2, ℝ)) : GL (Fin 2) ℝ) z =
      denom (g : GL (Fin 2) ℝ) ((h • z : ℍ) : ℂ) * denom (h : GL (Fin 2) ℝ) z := by
  have hz := denom_ne_zero (h : GL (Fin 2) ℝ) z
  rw [coe_specialLinearGroup_apply]
  simp only [denom] at hz ⊢
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hz ⊢
  field_simp
  ring

/-- The real matrix entries of a pair in `SL(2, ℝ) × SL(2, ℝ)`. -/
def entries (q : SL(2, ℝ) × SL(2, ℝ)) : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) :=
  (fun i j => q.1 i j, fun i j => q.2 i j)

/-- `denom (gh) i`, in the entries of `(g, h)`. -/
def denomProdEntries (p : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)) : ℂ :=
  ((p.1 1 0 * p.2 0 0 + p.1 1 1 * p.2 1 0 : ℝ) : ℂ) * Complex.I +
    ((p.1 1 0 * p.2 0 1 + p.1 1 1 * p.2 1 1 : ℝ) : ℂ)

/-- `denom h i`, in the entries of `(g, h)`. -/
def denomSndEntries (p : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)) : ℂ :=
  ((p.2 1 0 : ℝ) : ℂ) * Complex.I + ((p.2 1 1 : ℝ) : ℂ)

theorem contDiff_denomProdEntries : ContDiff ℝ ∞ denomProdEntries := by
  have ha : ContDiff ℝ ∞ fun p : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) =>
      p.1 1 0 * p.2 0 0 + p.1 1 1 * p.2 1 0 := by fun_prop
  have hb : ContDiff ℝ ∞ fun p : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) =>
      p.1 1 0 * p.2 0 1 + p.1 1 1 * p.2 1 1 := by fun_prop
  exact ((Complex.ofRealCLM.contDiff.comp ha).mul contDiff_const).add
    (Complex.ofRealCLM.contDiff.comp hb)

theorem contDiff_denomSndEntries : ContDiff ℝ ∞ denomSndEntries := by
  have ha : ContDiff ℝ ∞ fun p : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) => p.2 1 0 := by
    fun_prop
  have hb : ContDiff ℝ ∞ fun p : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) => p.2 1 1 := by
    fun_prop
  exact ((Complex.ofRealCLM.contDiff.comp ha).mul contDiff_const).add
    (Complex.ofRealCLM.contDiff.comp hb)

theorem denomProdEntries_entries (q : SL(2, ℝ) × SL(2, ℝ)) :
    denomProdEntries (entries q) =
      denom ((q.1 * q.2 : SL(2, ℝ)) : GL (Fin 2) ℝ) UpperHalfPlane.I := by
  simp [denom, denomProdEntries, entries, Matrix.mul_apply, Fin.sum_univ_two]

theorem denomSndEntries_entries (q : SL(2, ℝ) × SL(2, ℝ)) :
    denomSndEntries (entries q) = denom (q.2 : GL (Fin 2) ℝ) UpperHalfPlane.I := by
  simp [denom, denomSndEntries, entries]

theorem denom_smul_eq_entries (q : SL(2, ℝ) × SL(2, ℝ)) :
    denom (q.1 : GL (Fin 2) ℝ) ((q.2 • UpperHalfPlane.I : ℍ) : ℂ) =
      denomProdEntries (entries q) / denomSndEntries (entries q) := by
  rw [denomProdEntries_entries, denomSndEntries_entries, denom_mul_SL,
    mul_div_cancel_right₀ _ (denom_ne_zero _ _)]

theorem contDiffAt_zpow_div {x : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)} (k : ℤ)
    (hu : denomProdEntries x ≠ 0) (hv : denomSndEntries x ≠ 0) :
    ContDiffAt ℝ ∞ (fun p => (denomProdEntries p / denomSndEntries p) ^ k) x := by
  have h : ContDiffAt ℝ ∞ (fun p => denomProdEntries p / denomSndEntries p) x :=
    (contDiff_denomProdEntries.contDiffAt.mul
      (contDiff_denomSndEntries.contDiffAt.inv hv)).congr_of_eventuallyEq
      (.of_forall fun p => div_eq_mul_inv _ _)
  have hne : denomProdEntries x / denomSndEntries x ≠ 0 := div_ne_zero hu hv
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact (h.pow n).congr_of_eventuallyEq (.of_forall fun p => zpow_natCast _ _)
  · exact ((h.pow n).inv (pow_ne_zero n hne)).congr_of_eventuallyEq
      (.of_forall fun p => by simp only [zpow_neg, zpow_natCast, Pi.inv_apply])

/-- If the matrix entries are smooth on a charted `SL(2, ℝ)`, so is `entries`. -/
theorem contMDiff_entries {H : Type*} [TopologicalSpace H] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {I : ModelWithCorners ℝ F H} [ChartedSpace H SL(2, ℝ)]
    (hent : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ fun g : SL(2, ℝ) => g i j) :
    ContMDiff (I.prod I) 𝓘(ℝ, (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)) ∞ entries :=
  ContMDiff.prodMk_space
    (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => (hent i j).comp contMDiff_fst)
    (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => (hent i j).comp contMDiff_snd)

section General

variable {H : Type*} [TopologicalSpace H] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {I : ModelWithCorners ℝ F H} {G : Type*} [Group G] {K : Subgroup G} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]

section Bundle

variable [TopologicalSpace G] [ChartedSpace H G]

/-- The automorphy factor `J ≡ 1` of the trivial representation. -/
def oneFactor : AutomorphyFactor I (1 : K →* (E →L[ℂ] E)ˣ) where
  toFun _ _ := 1
  cocycle _ _ _ := (mul_one 1).symm
  basepoint _ := rfl
  smooth := contMDiff_const

/-- For `λ` trivial, `G ×_K E` is the trivial bundle `D × E`, `[h, e] ↦ (hK, e)`.
Catalogue: nt-def-homogeneous-vector-bundle. -/
theorem trivialization_oneFactor (h : G) (e : E) :
    (oneFactor (I := I) (K := K) (E := E)).trivialization (HomogeneousVectorBundle.mk h e) =
      ((h : G ⧸ K), e) :=
  Prod.ext rfl (one_smul _ _)

end Bundle

/-- The projection sends `[h, e]` to `hK`.
Catalogue: nt-def-homogeneous-vector-bundle. -/
theorem proj_mk (ρ : K →* (E →L[ℂ] E)ˣ) (h : G) (e : E) :
    HomogeneousVectorBundle.proj (HomogeneousVectorBundle.mk (ρ := ρ) h e) = (h : G ⧸ K) :=
  rfl

/-- The defining relation: `[hk, e] = [h, λ(k) e]` for `k ∈ K`.
Catalogue: nt-def-homogeneous-vector-bundle. -/
theorem mk_mul_smul (ρ : K →* (E →L[ℂ] E)ˣ) (h : G) (k : K) (e : E) :
    HomogeneousVectorBundle.mk (ρ := ρ) (h * k) e = HomogeneousVectorBundle.mk h (ρ k • e) :=
  Quot.sound ⟨k⁻¹, Prod.ext (by rw [Subgroup.coe_inv, mul_inv_cancel_right])
    (by rw [inv_inv])⟩

/-- `[h, e]` is the class of `(h, e)` in the quotient of `G × E`.
Catalogue: nt-def-homogeneous-vector-bundle. -/
theorem mk_eq_quot_mk (ρ : K →* (E →L[ℂ] E)ˣ) (h : G) (e : E) :
    HomogeneousVectorBundle.mk (ρ := ρ) h e = Quot.mk _ (h, e) :=
  rfl

/-- The projection is the lift of `(h, e) ↦ hK` through the quotient.
Catalogue: nt-def-homogeneous-vector-bundle. -/
theorem proj_eq_quotLift (ρ : K →* (E →L[ℂ] E)ˣ) :
    (HomogeneousVectorBundle.proj : HomogeneousVectorBundle ρ → G ⧸ K) =
      Quot.lift (fun p : G × E => (p.1 : G ⧸ K))
        (fun _ _ hpq => congrArg HomogeneousVectorBundle.proj (Quot.sound hpq)) :=
  funext (Quot.ind fun _ => rfl)

/-- The `G`-action on `G ×_K E` covers the action on `D`: `π(g · p) = g · π(p)`.
Catalogue: nt-def-homogeneous-vector-bundle. -/
theorem proj_smul (ρ : K →* (E →L[ℂ] E)ˣ) (g : G) (p : HomogeneousVectorBundle ρ) :
    (g • p).proj = g • p.proj := by
  induction p using Quot.ind
  rfl

variable [TopologicalSpace G] [ChartedSpace H G]

/-- `J(1, x) = 1`.
Catalogue: nt-def-automorphy-factor. -/
theorem toFun_one {ρ : K →* (E →L[ℂ] E)ˣ} (J : AutomorphyFactor I ρ) (x : G ⧸ K) :
    J.toFun 1 x = 1 := by
  have h := J.cocycle 1 1 x
  rw [one_mul, one_smul] at h
  simpa using h

/-- By the cocycle condition, the value of `J` at a translate `h x₀` of the base point is
`J(g, hx₀) = J(gh, x₀) J(h, x₀)⁻¹`.
Catalogue: nt-def-automorphy-factor. -/
theorem toFun_smul_basepoint {ρ : K →* (E →L[ℂ] E)ˣ} (J : AutomorphyFactor I ρ) (g h : G) :
    J.toFun g (h • ((1 : G) : G ⧸ K)) = J.toFun (g * h) (1 : G) * (J.toFun h (1 : G))⁻¹ := by
  rw [J.cocycle, mul_inv_cancel_right]

/-- (3.5.1): in the trivialization `Φ_J`, `γ · (x, v) = (γx, J(γ, x) v)`.
Catalogue: nt-con-trivialization-j-associated-to-an-automorphy-factor. -/
theorem trivialization_smul {ρ : K →* (E →L[ℂ] E)ˣ} (J : AutomorphyFactor I ρ) (γ : G)
    (p : HomogeneousVectorBundle ρ) :
    J.trivialization (γ • p) = (γ • (J.trivialization p).1,
      J.toFun γ (J.trivialization p).1 • (J.trivialization p).2) := by
  induction p using Quot.ind with
  | mk p =>
    obtain ⟨g, v⟩ := p
    refine Prod.ext rfl ?_
    show J.toFun (γ * g) (1 : G) • v = J.toFun γ (g : G ⧸ K) • J.toFun g (1 : G) • v
    rw [J.cocycle, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, mul_smul]

variable {Hc Fc : Type*} [TopologicalSpace Hc] [NormedAddCommGroup Fc] [NormedSpace ℝ Fc]
  {Ic : ModelWithCorners ℝ Fc Hc} {Kc : Type*} [Group Kc] [TopologicalSpace Kc] [ChartedSpace Hc Kc]

/-- `k ↦ J₀(k, x₀)` is injective on `K` (`K ↪ K(ℂ)`).
Catalogue: nt-con-canonical-automorphy-factor-j-0. -/
theorem basepoint_injective (J₀ : ComplexAutomorphyFactor I K Ic Kc) {k k' : K}
    (h : J₀.toFun k (1 : G) = J₀.toFun k' (1 : G)) : k = k' :=
  J₀.injective (by rwa [J₀.basepoint, J₀.basepoint] at h)

end General

/-- With `Γ = K = 1` and `λ` trivial, smooth sections are the smooth functions.
Catalogue: nt-def-sections-of-a-homogeneous-vector-bundle-as-equivariant-funct. -/
theorem mem_smoothSections_bot (f : ℂˣ → ℂ) :
    f ∈ smoothSections 𝓘(ℝ, ℂ) ⊥ (1 : (⊥ : Subgroup ℂˣ) →* (ℂ →L[ℂ] ℂ)ˣ) ↔
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun γ hγ g k => ?_⟩⟩
  rw [Subgroup.mem_bot.1 hγ, Subgroup.mem_bot.1 k.2]
  simp

/-- For `K = S¹`, `λ(k) = k·`: `g ↦ g⁻¹` is a smooth section (`(gk)⁻¹ = k⁻¹ g⁻¹`).
Catalogue: nt-def-sections-of-a-homogeneous-vector-bundle-as-equivariant-funct. -/
theorem inv_mem_smoothSections :
    (fun g : ℂˣ => ((g⁻¹ : ℂˣ) : ℂ)) ∈ smoothSections 𝓘(ℝ, ℂ) ⊥ (mulRep circle) := by
  refine ⟨Units.contMDiff_val.comp (_root_.contMDiff_inv 𝓘(ℝ, ℂ) ∞), fun γ hγ g k => ?_⟩
  rw [Subgroup.mem_bot.1 hγ, mulRep, MonoidHom.comp_apply, unitsMul_smul]
  simp [mul_comm]

/-- On the abelian `ℂˣ`, `Ad = 1`, so `‖g‖ = tr(id_𝔤)` for every `g`.
Catalogue: nt-not-harish-chandra-norm-function. -/
theorem harishChandraNorm_units (g : ℂˣ) :
    harishChandraNorm 𝓘(ℝ, ℂ) (invMonoidHom : ℂˣ →* ℂˣ) g = LinearMap.trace ℝ ℂ LinearMap.id := by
  rw [harishChandraNorm, conj_eq_id, conj_eq_id, mfderiv_id]
  rfl

/-- `‖2‖_{ℂˣ} = dim_ℝ ℂ = 2`.
Catalogue: nt-not-harish-chandra-norm-function. -/
theorem harishChandraNorm_two :
    harishChandraNorm 𝓘(ℝ, ℂ) (invMonoidHom : ℂˣ →* ℂˣ) (Units.mk0 2 two_ne_zero) = 2 := by
  rw [harishChandraNorm_units, LinearMap.trace_id, Complex.finrank_real_complex, Nat.cast_ofNat]

/-- On the nonabelian `ℍˣ`: `‖g‖ = tr(Ad(θ(g⁻¹)) Ad(g)) = 4 Re(θ(g⁻¹) g) Re(g⁻¹ θ(g⁻¹)⁻¹)`.
Catalogue: nt-not-harish-chandra-norm-function. -/
theorem harishChandraNorm_quaternion (θ : 𝐇ˣ →* 𝐇ˣ) (g : 𝐇ˣ) :
    harishChandraNorm 𝓘(ℝ, 𝐇) θ g =
      4 * ((θ g⁻¹ * g : 𝐇ˣ) : 𝐇).re * ((g⁻¹ * (θ g⁻¹)⁻¹ : 𝐇ˣ) : 𝐇).re := by
  rw [harishChandraNorm, mfderiv_quat_conj, mfderiv_quat_conj]
  erw [quat_sandwich_comp]
  rw [trace_quat, Units.val_mul, Units.val_mul]

/-- `θ` trivial on `ℍˣ`: `‖i‖ = tr Ad(i) = 0` (`tr(Ad(i⁻¹) Ad(i)) = 4` if `θ` is dropped).
Catalogue: nt-not-harish-chandra-norm-function. -/
theorem harishChandraNorm_quaternion_i :
    harishChandraNorm 𝓘(ℝ, 𝐇) (1 : 𝐇ˣ →* 𝐇ˣ) (Units.mk0 (quat 0 1 0 0) quat_i_ne_zero) =
      0 := by
  rw [harishChandraNorm_quaternion]
  simp

/-- `θ = id` on `ℍˣ`: `‖1 + i‖ = tr(id) = 4` (`tr Ad((1 + i)²) = 0` with `θ(g)` for `θ(g⁻¹)`).
Catalogue: nt-not-harish-chandra-norm-function. -/
theorem harishChandraNorm_quaternion_one_add_i :
    harishChandraNorm 𝓘(ℝ, 𝐇) (MonoidHom.id 𝐇ˣ)
      (Units.mk0 (quat 1 1 0 0) quat_one_add_i_ne_zero) = 4 := by
  rw [harishChandraNorm_quaternion]
  simp [Quaternion.re_one]

/-- `z ↦ z` is a holomorphic section over `D = ℂˣ`: `X z + i (iX) z = gX - gX = 0`.
Catalogue: nt-def-holomorphic-section-via-cauchy-riemann-equations-for-an-auto. -/
theorem isHolomorphicSection_val :
    IsHolomorphicSection 𝓘(ℝ, ℂ) ⊥ (1 : (⊥ : Subgroup ℂˣ) →* (ℂ →L[ℂ] ℂ)ˣ) ⊤ cxJ
      (fun g : ℂˣ => (g : ℂ)) := by
  refine ⟨(mem_smoothSections_bot _).2 Units.contMDiff_val, fun X _ g => ?_⟩
  dsimp only
  rw [mfderiv_units_mul, mfderiv_units_mul]
  simp only [cxJ, LinearMap.mulLeft_apply, smul_eq_mul]
  linear_combination ((g : ℂ) * X) * Complex.I_mul_I

/-- `z ↦ z̄` is smooth but not holomorphic: at `g = 1`, `X = 1`, `V f = 1 + i · (-i) = 2`.
Catalogue: nt-def-holomorphic-section-via-cauchy-riemann-equations-for-an-auto. -/
theorem not_isHolomorphicSection_conj :
    ¬ IsHolomorphicSection 𝓘(ℝ, ℂ) ⊥ (1 : (⊥ : Subgroup ℂˣ) →* (ℂ →L[ℂ] ℂ)ˣ) ⊤ cxJ
      (fun g : ℂˣ => conj (g : ℂ)) := by
  rintro ⟨-, h⟩
  have := h 1 Submodule.mem_top 1
  dsimp only at this
  rw [mfderiv_units_conj_mul, mfderiv_units_conj_mul] at this
  simp only [cxJ, LinearMap.mulLeft_apply, smul_eq_mul] at this
  norm_num [Complex.conj_I] at this

/-- The constant `1` is a holomorphic automorphic form on `ℂˣ`.
Catalogue: nt-def-holomorphic-automorphic-form. -/
theorem isHolomorphicAutomorphicForm_one :
    IsHolomorphicAutomorphicForm 𝓘(ℝ, ℂ) (invMonoidHom : ℂˣ →* ℂˣ) ⊥
      (1 : (⊥ : Subgroup ℂˣ) →* (ℂ →L[ℂ] ℂ)ˣ) ⊤ cxJ (fun _ : ℂˣ => (1 : ℂ)) := by
  refine ⟨⟨(mem_smoothSections_bot _).2 contMDiff_const, fun X _ g => ?_⟩, 1, one_pos, 1, le_rfl,
    fun g => ?_⟩
  · simp
    show (0 : ℂ) + Complex.I • (0 : ℂ) = 0
    simp
  · rw [harishChandraNorm_units, LinearMap.trace_id, Complex.finrank_real_complex]
    norm_num

/-- `z ↦ z` is holomorphic but not of moderate growth (`‖·‖_{ℂˣ} ≡ 2`, `z` unbounded): not an
automorphic form.
Catalogue: nt-def-holomorphic-automorphic-form. -/
theorem not_isHolomorphicAutomorphicForm_val :
    ¬ IsHolomorphicAutomorphicForm 𝓘(ℝ, ℂ) (invMonoidHom : ℂˣ →* ℂˣ) ⊥
      (1 : (⊥ : Subgroup ℂˣ) →* (ℂ →L[ℂ] ℂ)ˣ) ⊤ cxJ (fun g : ℂˣ => (g : ℂ)) := by
  rintro ⟨-, C, hC, n, -, h⟩
  have hr : (0 : ℝ) < C * 2 ^ n + 1 := add_pos (mul_pos hC (pow_pos two_pos n)) one_pos
  have := h (Units.mk0 ((C * 2 ^ n + 1 : ℝ) : ℂ) (Complex.ofReal_ne_zero.2 hr.ne'))
  simp only [harishChandraNorm_units, LinearMap.trace_id, Complex.finrank_real_complex,
    Units.val_mk0, Complex.norm_real, Real.norm_of_nonneg hr.le, Nat.cast_ofNat] at this
  linarith

/-- `J(g, x) = g·` is an automorphy factor for `λ(k) = k·` on `ℂˣ/S¹`. -/
def mulFactor : AutomorphyFactor 𝓘(ℝ, ℂ) (mulRep circle) where
  toFun g _ := unitsMul g
  cocycle _ _ _ := map_mul _ _ _
  basepoint _ := rfl
  smooth := contMDiff_unitsMul.comp contMDiff_fst

/-- `Φ_J[g, v] = (gS¹, g v)` for `J(g, x) = g·`.
Catalogue: nt-con-trivialization-j-associated-to-an-automorphy-factor. -/
theorem trivialization_mulFactor (g : ℂˣ) (v : ℂ) :
    mulFactor.trivialization (HomogeneousVectorBundle.mk g v) = ((g : ℂˣ ⧸ circle), (g : ℂ) * v) :=
  Prod.ext rfl (unitsMul_smul g v)

/-- `J₀(g, x) = g ∈ ℂˣ = S¹(ℂ)`. -/
def circleJ₀ : ComplexAutomorphyFactor 𝓘(ℝ, ℂ) circle 𝓘(ℝ, ℂ) ℂˣ where
  ι := circle.subtype
  injective := Subtype.val_injective
  toFun g _ := g
  cocycle _ _ _ := rfl
  basepoint _ := rfl
  smooth := contMDiff_fst

/-- `λ_ℂ ∘ J₀` for `λ_ℂ(c) = c·` is `J(g, x) = g·`.
Catalogue: nt-con-canonical-automorphy-factor-j-0. -/
theorem toAutomorphyFactor_circleJ₀ (g : ℂˣ) (x : ℂˣ ⧸ circle) (v : ℂ) :
    (circleJ₀.toAutomorphyFactor unitsMul contMDiff_unitsMul).toFun g x • v = (g : ℂ) * v :=
  unitsMul_smul g v

section Weight

variable {H : Type*} [TopologicalSpace H] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {I : ModelWithCorners ℝ F H} [ChartedSpace H SL(2, ℝ)]

/-- `J(g, g' i) = (c (g' i) + d)^k` on `SL(2, ℝ) / SO(2)`, for `λ(κ) = j(κ, i)^k` and a charted
structure on `SL(2, ℝ)` with smooth matrix entries. -/
def weightFactor (hent : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ fun g : SL(2, ℝ) => g i j) (k : ℤ)
    (ρ : stabI →* (ℂ →L[ℂ] ℂ)ˣ)
    (hρ : ∀ κ : stabI, (ρ κ : ℂ →L[ℂ] ℂ) =
      denom ((κ : SL(2, ℝ)) : GL (Fin 2) ℝ) UpperHalfPlane.I ^ k • ContinuousLinearMap.id ℂ ℂ) :
    AutomorphyFactor I ρ where
  toFun g x :=
    unitsMul (denomUnit g (MulAction.ofQuotientStabilizer SL(2, ℝ) UpperHalfPlane.I x) ^ k)
  cocycle g g' x := by
    rw [MulAction.ofQuotientStabilizer_smul, ← map_mul, ← mul_zpow]
    congr 2
    ext
    simp only [denomUnit, Units.val_mk0, Units.val_mul, denom_mul_SL]
  basepoint κ := by
    ext1
    rw [coe_unitsMul, hρ, MulAction.ofQuotientStabilizer_mk, one_smul,
      Units.val_zpow_eq_zpow_val]
    rfl
  smooth := by
    have hfun : (fun q : SL(2, ℝ) × SL(2, ℝ) => (unitsMul (denomUnit q.1
        (MulAction.ofQuotientStabilizer SL(2, ℝ) UpperHalfPlane.I (q.2 : SL(2, ℝ) ⧸ stabI)) ^ k) :
          ℂ →L[ℂ] ℂ)) =
        ((algebraMapCLM ℂ (ℂ →L[ℂ] ℂ)).restrictScalars ℝ) ∘
          (fun p => (denomProdEntries p / denomSndEntries p) ^ k) ∘ entries := by
      funext q
      simp only [Function.comp_apply, coe_unitsMul, MulAction.ofQuotientStabilizer_mk,
        Units.val_zpow_eq_zpow_val, denomUnit, Units.val_mk0, denom_smul_eq_entries]
      rw [ContinuousLinearMap.coe_restrictScalars', algebraMapCLM_apply,
        Algebra.algebraMap_eq_smul_one]
      rfl
    rw [hfun]
    refine ((algebraMapCLM ℂ (ℂ →L[ℂ] ℂ)).restrictScalars ℝ).contMDiff.comp fun q => ?_
    refine ContDiffAt.comp_contMDiffAt (f := entries) ?_ ((contMDiff_entries hent) q)
    refine contDiffAt_zpow_div k ?_ ?_
    · rw [denomProdEntries_entries]
      exact denom_ne_zero _ _
    · rw [denomSndEntries_entries]
      exact denom_ne_zero _ _

/-- On `SL(2, ℝ) ⊃ SO(2) = Stab(i)`, `λ` the weight-`k` character, `(cτ + d)^k` is an
automorphy factor, `J(g, g' i) = j(g, g' i)^k`, for any charted structure with smooth entries.
Catalogue: nt-def-automorphy-factor. -/
theorem exists_weightFactor (hent : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ fun g : SL(2, ℝ) => g i j)
    (k : ℤ) (ρ : stabI →* (ℂ →L[ℂ] ℂ)ˣ)
    (hρ : ∀ κ : stabI, (ρ κ : ℂ →L[ℂ] ℂ) =
      denom ((κ : SL(2, ℝ)) : GL (Fin 2) ℝ) UpperHalfPlane.I ^ k • ContinuousLinearMap.id ℂ ℂ) :
    ∃ J : AutomorphyFactor I ρ, ∀ g g' : SL(2, ℝ),
      (J.toFun g (g' : SL(2, ℝ) ⧸ stabI) : ℂ →L[ℂ] ℂ) =
        denom (g : GL (Fin 2) ℝ) ((g' • UpperHalfPlane.I : ℍ) : ℂ) ^ k •
          ContinuousLinearMap.id ℂ ℂ :=
  ⟨weightFactor hent k ρ hρ, fun g g' => by
    simp only [weightFactor, coe_unitsMul, MulAction.ofQuotientStabilizer_mk,
      Units.val_zpow_eq_zpow_val, denomUnit, Units.val_mk0]⟩

end Weight

end LieGroup.MumfordSanity
