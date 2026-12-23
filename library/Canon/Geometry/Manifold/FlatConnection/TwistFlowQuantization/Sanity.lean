import Canon.Geometry.Manifold.FlatConnection.TwistFlowQuantization
import Canon.Lemmas.ComplementaryLemmas.PrequantumPlane
import Canon.Models.SymplecticPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section

namespace FlatConnection.TwistFlowQuantization.Sanity

open Manifold MeasureTheory VectorField
open scoped Manifold ContDiff Real Quaternion

/-- The unit quaternion `cos θ + i sin θ`. -/
def rotQ (θ : ℝ) : unitary ℍ[ℝ] :=
  ⟨show ℍ[ℝ] from ⟨Real.cos θ, Real.sin θ, 0, 0⟩, by
    rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star,
      Quaternion.normSq_def']
    simp⟩

/-- The representation of `ℤ` sending the generator to `cos θ + i sin θ`. -/
def rotRep (θ : ℝ) : Multiplicative ℤ →* unitary ℍ[ℝ] := zpowersHom _ (rotQ θ)

/-- The class of the generator of `ℤ`. -/
def gen : ConjClasses (Multiplicative ℤ) := ConjClasses.mk (Multiplicative.ofAdd 1)

/-- Degenerate: at the trivial representation every trace-angle function vanishes.
Catalogue: qt-def-trace-angle-function-on-the-su-2-moduli-space. -/
theorem traceAngleFunction_one {Γ : Type*} [Group Γ] (γ : ConjClasses Γ) :
    traceAngleFunction γ (CharacterVariety.repClass 1) = 0 := by
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective γ
  change Real.arccos (((1 : Γ →* unitary ℍ[ℝ]) a : unitary ℍ[ℝ]) : ℍ[ℝ]).re / π = 0
  simp

/-- Characterisation: if `ρ(γ) = cos θ + i sin θ` with `0 ≤ θ ≤ π`, then `F_γ(ρ) = θ/π`.
Catalogue: qt-def-trace-angle-function-on-the-su-2-moduli-space. -/
theorem traceAngleFunction_rotRep {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    traceAngleFunction gen (CharacterVariety.repClass (rotRep θ)) = θ / π := by
  change Real.arccos ((rotRep θ (Multiplicative.ofAdd 1) : unitary ℍ[ℝ]) : ℍ[ℝ]).re / π = θ / π
  rw [rotRep, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  change Real.arccos (Real.cos θ) / π = θ / π
  rw [Real.arccos_cos h0 h1]

section FlatForms

local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-- Degenerate: the trivial connection `a = 0` is flat.
Catalogue: qt-con-prequantum-line-bundle-of-a-prequantizable-symplectic-manifo. -/
theorem zero_mem_suTwoFlatForms {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] :
    (0 : suTwoForms (𝓡 2) S) ∈ suTwoFlatForms := by
  have h0 : ∀ (x : S) (v : TangentSpace (𝓡 2) x),
      ((0 : suTwoForms (𝓡 2) S) : (x : S) → TangentSpace (𝓡 2) x →L[ℝ] ℍ[ℝ]) x v = 0 :=
    fun _ _ => rfl
  have key : ∀ (Z : (x : S) → TangentSpace (𝓡 2) x) (x : S),
      mfderiv (𝓡 2) 𝓘(ℝ, ℍ[ℝ])
        (fun y => ((0 : suTwoForms (𝓡 2) S) : (x : S) → TangentSpace (𝓡 2) x →L[ℝ] ℍ[ℝ])
          y (Z y)) x = 0 :=
    fun _ _ => mfderiv_const
  intro X Y _ _ x
  rw [key Y x, key X x]
  simp only [h0]
  simp

/-- The quaternion `i`. -/
def quatI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`. -/
def quatJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- `v ↦ v₀ i + v₁ j`. -/
def formIJ : E² →L[ℝ] ℍ[ℝ] :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight quatI +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight quatJ

lemma formIJ_re (v : E²) : (formIJ v).re = 0 := by
  change v 0 * 0 + v 1 * 0 = 0
  ring

lemma formIJ_imI (v : E²) : (formIJ v).imI = v 0 := by
  change v 0 * 1 + v 1 * 0 = v 0
  ring

lemma formIJ_imJ (v : E²) : (formIJ v).imJ = v 1 := by
  change v 0 * 0 + v 1 * 1 = v 1
  ring

lemma formIJ_imK (v : E²) : (formIJ v).imK = 0 := by
  change v 0 * 0 + v 1 * 0 = 0
  ring

/-- The constant connection `a = i dx + j dy` on the plane. -/
def constIJ : suTwoForms (𝓡 2) E² :=
  ⟨fun _ => formIJ, And.intro
    (formIJ.contDiff.contMDiff.comp (contMDiff_snd_tangentBundle_modelSpace E² (𝓡 2)))
    (fun _ v => formIJ_re v)⟩

/-- A constant vector field on the plane is smooth. -/
lemma contMDiff_const_vectorField (c : E²) : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
    (fun x : E² => (⟨x, c⟩ : TangentBundle (𝓡 2) E²)) := by
  have h1 : ContMDiff (𝓡 2) 𝓘(ℝ, E² × E²) ∞ (fun x : E² => ((x, c) : E² × E²)) :=
    contMDiff_id.prodMk_space contMDiff_const
  rw [modelWithCornersSelf_prod] at h1
  exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h1

lemma formIJ_commutator_imK :
    (formIJ (EuclideanSpace.single 0 1) * formIJ (EuclideanSpace.single 1 1) -
      formIJ (EuclideanSpace.single 1 1) * formIJ (EuclideanSpace.single 0 1)).imK = 2 := by
  rw [Quaternion.imK_sub, Quaternion.imK_mul, Quaternion.imK_mul]
  simp only [formIJ_re, formIJ_imI, formIJ_imJ, formIJ_imK, PiLp.single_apply]
  norm_num

/-- Non-instance: `a = i dx + j dy` is closed (constant) but not flat: on `X = ∂ₓ`, `Y = ∂_y` the
curvature is `[a X, a Y] = ij − ji = 2k ≠ 0`.
Catalogue: qt-con-prequantum-line-bundle-of-a-prequantizable-symplectic-manifo. -/
theorem constIJ_not_mem_suTwoFlatForms : constIJ ∉ suTwoFlatForms := by
  intro h
  have h2 := h (fun _ => EuclideanSpace.single 0 1) (fun _ => EuclideanSpace.single 1 1)
    (contMDiff_const_vectorField _) (contMDiff_const_vectorField _) 0
  have key : ∀ c : E², mfderiv (𝓡 2) 𝓘(ℝ, ℍ[ℝ])
      (fun y : E² => (constIJ : ∀ x : E², TangentSpace (𝓡 2) x →L[ℝ] ℍ[ℝ]) y c) 0 = 0 :=
    fun _ => mfderiv_const
  beta_reduce at h2
  rw [key, key] at h2
  have h3 : (0 : ℍ[ℝ]) - 0 - formIJ (mlieBracket (𝓡 2)
      (fun _ => EuclideanSpace.single 0 1 : (x : E²) → TangentSpace (𝓡 2) x)
      (fun _ => EuclideanSpace.single 1 1 : (x : E²) → TangentSpace (𝓡 2) x) 0) +
      (formIJ (EuclideanSpace.single 0 1) * formIJ (EuclideanSpace.single 1 1) -
        formIJ (EuclideanSpace.single 1 1) * formIJ (EuclideanSpace.single 0 1)) = 0 := h2
  have h4 := congrArg (fun q : ℍ[ℝ] => q.imK) h3
  have h5 : ∀ w : TangentSpace (𝓡 2) (0 : E²), (formIJ w).imK = 0 := formIJ_imK
  rw [Quaternion.imK_add, Quaternion.imK_sub, Quaternion.imK_sub, h5,
    formIJ_commutator_imK] at h4
  norm_num at h4

end FlatForms

/-- Characterisation: `(1, 0)·(α, β, z) = (α + 2, β, e^{−iπβ} z)` is the same point of `L`.
Catalogue: qt-con-prequantum-bundle-over-the-torus-moduli-space. -/
theorem torusPrequantumBundle_translate (α β : ℝ) (z : ℂ) :
    (Quot.mk _ (α + 2, β, Complex.exp (-(π * Complex.I * β)) * z) : TorusPrequantumBundle) =
      Quot.mk _ (α, β, z) := by
  apply Eq.symm
  apply Quot.sound
  left
  refine ⟨1, 0, ?_⟩
  simp only [Int.cast_one, Int.cast_zero, Prod.mk.injEq]
  refine ⟨by ring, by ring, by congr 2; ring⟩

/-- Characterisation: the `ℤ/2` generator identifies `(α, β, z)` with `(−α, −β, z)`.
Catalogue: qt-con-prequantum-bundle-over-the-torus-moduli-space. -/
theorem torusPrequantumBundle_neg (α β : ℝ) (z : ℂ) :
    (Quot.mk _ (-α, -β, z) : TorusPrequantumBundle) = Quot.mk _ (α, β, z) := by
  apply Eq.symm
  apply Quot.sound
  right
  rfl

/-- Characterisation: the connection form is compatible with the `ℤ²` cocycle:
`A(α + 2m, β + 2n) = A(α, β) − d(iπ(αn − βm))`.
Catalogue: qt-con-prequantum-bundle-over-the-torus-moduli-space. -/
theorem torusConnectionForm_translate (m n : ℤ) (α β : ℝ) (v : ℝ × ℝ) :
    torusConnectionForm (α + 2 * m, β + 2 * n) v =
      torusConnectionForm (α, β) v - π * Complex.I * (n * v.1 - m * v.2) := by
  unfold torusConnectionForm
  push_cast
  ring

/-- Translation `x ↦ x + t`. -/
def transl : ℝ → ℝ → ℝ := fun t x => x + t

/-- The trivial lift of `transl` to the trivial line bundle. -/
def idT : Π (t : ℝ) (x : ℝ), (fun _ : ℝ => ℂ) (transl (-t) x) →ₗ[ℂ] (fun _ : ℝ => ℂ) x :=
  fun _ _ => LinearMap.id

/-- Characterisation: the pullback by the translation flow is `(Ψ^t s)(x) = s(x − t)`.
Catalogue: qt-con-pullback-operator-by-the-extended-twist-flow. -/
theorem flowPullback_transl (t : ℝ) (s : ℝ → ℂ) (x : ℝ) :
    flowPullback (L := fun _ : ℝ => ℂ) transl idT t s x = s (x - t) := by
  change s (x + -t) = s (x - t)
  rw [sub_eq_add_neg]

/-- Degenerate: the pullback by the stationary flow with trivial lift is the identity.
Catalogue: qt-con-pullback-operator-by-the-extended-twist-flow. -/
theorem flowPullback_stationary (t : ℝ) :
    flowPullback (L := fun _ : ℝ => ℂ) (fun _ x => x) (fun _ _ => LinearMap.id) t =
      LinearMap.id :=
  LinearMap.ext fun _ => rfl

/-- Characterisation: for the translation flow, `O(x²) = (x − ½)² + (x + ½)² = 2x² + ½`.
Catalogue: qt-con-parallel-transport-operator-o. -/
theorem curveOperator_transl_sq (x : ℝ) :
    curveOperator (L := fun _ : ℝ => ℂ) transl idT (fun y => (y : ℂ) ^ 2) x =
      2 * (x : ℂ) ^ 2 + 1 / 2 := by
  change ((x + -(1 / 2) : ℝ) : ℂ) ^ 2 + ((x + -(-(1 / 2)) : ℝ) : ℂ) ^ 2 = _
  push_cast
  ring

/-- Degenerate: the curve operator of the stationary flow with trivial lift is `2`.
Catalogue: qt-con-parallel-transport-operator-o. -/
theorem curveOperator_stationary :
    curveOperator (L := fun _ : ℝ => ℂ) (fun _ x => x) (fun _ _ => LinearMap.id) =
      (2 : ℂ) • LinearMap.id :=
  LinearMap.ext fun s => funext fun x => by
    change s x + s x = (2 : ℂ) * s x
    ring

/-- Characterisation (§1 formula): `(O s)(x) = s(x − ½) + s(x + ½)` for the translation flow.
Catalogue: qt-def-curve-operator-parallel-transport-operator-attached-to-a-cur. -/
theorem curveOperator_transl (s : ℝ → ℂ) (x : ℝ) :
    curveOperator (L := fun _ : ℝ => ℂ) transl idT s x = s (x - 1 / 2) + s (x + 1 / 2) := by
  change s (x + -(1 / 2)) + s (x + -(-(1 / 2))) = _
  rw [neg_neg, ← sub_eq_add_neg]

/-- `f = id`, `K = id` on the trivial line bundle: `Tr O = Vol(M, μ)`.
Catalogue: qt-def-flat-trace-of-an-operator-with-schwartz-kernel-supported-on. -/
theorem kernelTrace_id {M : Type*} [MeasurableSpace M] (μ : Measure M) :
    kernelTrace (L := fun _ : M => ℂ) μ id (fun _ => LinearMap.id) = (μ.real Set.univ : ℂ) := by
  unfold kernelTrace
  refine (integral_congr_ae (g := fun _ => (1 : ℂ))
    (Filter.Eventually.of_forall fun ρ => ?_)).trans ?_
  · exact (dif_pos (show id ρ = ρ from rfl)).trans ((LinearMap.trace_id ℂ ℂ).trans (by simp))
  · simp

/-- Degenerate: a fixed-point-free `f` (here `not` on `Bool`) has trace `0`.
Catalogue: qt-def-flat-trace-of-an-operator-with-schwartz-kernel-supported-on. -/
theorem kernelTrace_not (μ : Measure Bool) (K : Bool → ℂ →ₗ[ℂ] ℂ) :
    kernelTrace (L := fun _ : Bool => ℂ) μ (fun b => !b) K = 0 := by
  unfold kernelTrace
  refine (integral_congr_ae (g := fun _ => (0 : ℂ))
    (Filter.Eventually.of_forall fun ρ => ?_)).trans (integral_zero _ _)
  dsimp only
  rw [dif_neg (Bool.not_ne_self ρ)]

namespace Plane

open ComplementaryLemmas Complex
open Bundle (TotalSpace Trivial)

lemma form_eq {r : ℝ} (hr : r ≠ 0) (z v w : ℂ) :
    (Canon.Models.SymplecticPlane.form r hr).toFun z ![v, w] =
      r * FlatKahlerPlane.areaPair v w := by
  rw [Canon.Models.SymplecticPlane.form_apply, FlatKahlerPlane.areaPair_apply, mul_comm w.re]

/-- `ω = dx ∧ dy` as a symplectic form on `ℂ`. -/
def planeSymplectic : SymplecticForm 𝓘(ℝ, ℂ) ℂ := Canon.Models.SymplecticPlane.form 1 one_ne_zero

/-- `H_F = -c · i` when `dF_z(w) = c(z) Re w`. -/
lemma hvf_of {F : ℂ → ℝ} (c : ℂ → ℝ) (hF : ∀ z w, fderiv ℝ F z w = c z * w.re) :
    planeSymplectic.hamiltonianVectorField F =
      (fun z => ((c z : ℝ) : ℂ) * (-Complex.I) : (z : ℂ) → TangentSpace 𝓘(ℝ, ℂ) z) :=
  funext fun z => PrequantumPlane.hamiltonianVectorField_eq (form_eq one_ne_zero)
    (X := fun z => c z * (-Complex.I)) (fun z w => by
      rw [hF, FlatKahlerPlane.areaPair_apply]
      simp) z

lemma fderiv_re (z w : ℂ) : fderiv ℝ (fun z : ℂ => z.re) z w = w.re := by
  rw [show (fun z : ℂ => z.re) = ⇑Complex.reCLM from rfl, Complex.reCLM.fderiv,
    Complex.reCLM_apply]

lemma hvf_re (z : ℂ) :
    planeSymplectic.hamiltonianVectorField (fun z : ℂ => z.re) z = -Complex.I := by
  rw [hvf_of (fun _ => 1) fun z w => by rw [fderiv_re, one_mul], ofReal_one, one_mul]

lemma hasDerivAt_line (z c : ℂ) (t : ℝ) : HasDerivAt (fun s : ℝ => z + s * c) c t := by
  simpa using (((hasDerivAt_id t).ofReal_comp).mul_const c).const_add z

/-- On `(ℂ, dx ∧ dy)` the Hamiltonian flow of `x = Re` is `z ↦ z - t i`
(sign `ω(H_F, w) = dF(w)`).
Catalogue: qt-def-twist-flow-goldman-twist-flow. -/
theorem isHamiltonianFlow_re :
    IsHamiltonianFlow planeSymplectic (fun z : ℂ => z.re) (fun t z => z + t * (-Complex.I)) := by
  intro z
  refine ⟨by simp, ?_⟩
  intro t
  rw [hvf_re]
  exact hasMFDerivAt_iff_hasFDerivAt.2 (hasDerivAt_line z (-Complex.I) t)

/-- Non-instance: the stationary flow is not the Hamiltonian flow of `Re`.
Catalogue: qt-def-twist-flow-goldman-twist-flow. -/
theorem not_isHamiltonianFlow_stationary :
    ¬ IsHamiltonianFlow planeSymplectic (fun z : ℂ => z.re) (fun _ z => z) := by
  intro h
  have h0 := (h 0).2 0
  rw [hvf_re] at h0
  have h2 : HasFDerivAt (fun _ : ℝ => (0 : ℂ)) ((1 : ℝ →L[ℝ] ℝ).smulRight (-Complex.I)) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1 h0
  have h3 := congrArg (fun f : ℝ →L[ℝ] ℂ => f 1) (h2.unique (hasFDerivAt_const (0 : ℂ) (0 : ℝ)))
  change (1 : ℝ) • (-Complex.I) = 0 at h3
  rw [one_smul, neg_eq_zero] at h3
  exact Complex.I_ne_zero h3

/-- `j(z) = [ρ]`, `ρ(1) = e^{iθ}`, `θ = π/2 + arctan(Re z) ∈ (0, π)`. -/
def jArctan (z : ℂ) : CharacterVariety.HomQuotient (Multiplicative ℤ) (unitary ℍ[ℝ]) :=
  CharacterVariety.repClass (rotRep (π / 2 + Real.arctan z.re))

lemma traceAngle_jArctan (z : ℂ) :
    traceAngleFunction gen (jArctan z) = (π / 2 + Real.arctan z.re) / π :=
  traceAngleFunction_rotRep (by linarith [Real.neg_pi_div_two_lt_arctan z.re])
    (by linarith [Real.arctan_lt_pi_div_two z.re])

lemma fderiv_twist (z w : ℂ) :
    fderiv ℝ (fun p : ℂ => π⁻¹ • (π / 2 + Real.arctan p.re)) z w =
      π⁻¹ * (1 / (1 + z.re ^ 2)) * w.re := by
  have h := (((Real.hasDerivAt_arctan z.re).comp_hasFDerivAt z
    Complex.reCLM.hasFDerivAt).const_add (π / 2)).const_smul π⁻¹
  rw [HasFDerivAt.fderiv (f := fun p : ℂ => π⁻¹ • (π / 2 + Real.arctan p.re)) h]
  simp only [smul_apply, Complex.reCLM_apply, smul_eq_mul]
  ring

/-- With `j` as above, `F_γ ∘ j = ½ + arctan(x)/π` and its Hamiltonian flow is
`z ↦ z - t i/(π(1 + x²))`, `x = Re z` (the trace-angle normalisation `1/π`, and the sign
`ω(H_F, w) = dF(w)`).
Catalogue: qt-def-twist-flow-goldman-twist-flow. -/
theorem isHamiltonianFlow_traceAngle_arctan :
    IsHamiltonianFlow planeSymplectic (traceAngleFunction gen ∘ jArctan)
      (fun t z => z + t * (((π⁻¹ * (1 / (1 + z.re ^ 2)) : ℝ) : ℂ) * (-Complex.I))) := by
  have hF : traceAngleFunction gen ∘ jArctan = fun p : ℂ => π⁻¹ • (π / 2 + Real.arctan p.re) := by
    funext p
    rw [Function.comp_apply, traceAngle_jArctan, smul_eq_mul, div_eq_inv_mul]
  have hH := hvf_of (F := fun p : ℂ => π⁻¹ • (π / 2 + Real.arctan p.re))
    (fun z : ℂ => π⁻¹ * (1 / (1 + z.re ^ 2))) fun z w => by
    rw [fderiv_twist]
  have hre : ∀ (c : ℝ) (t : ℝ) (z : ℂ), (z + (t : ℂ) * ((c : ℂ) * (-Complex.I))).re = z.re :=
    fun c t z => by simp
  unfold IsHamiltonianFlow
  rw [hF, hH]
  refine fun z => ⟨by simp, ?_⟩
  intro t
  dsimp only
  rw [hre]
  exact hasMFDerivAt_iff_hasFDerivAt.2 (hasDerivAt_line z _ t)

section Lift

open FlatKahlerPlane PrequantumPlane

variable {r : ℝ} {F : ℂ → ℝ} {X : ℂ → ℂ} {sω : SymplecticForm 𝓘(ℝ, ℂ) ℂ}
  {Ω : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ}
  {P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) Ω}

/-- The flow of the vector field `X` is the Hamiltonian flow of `F` if `r dx ∧ dy` pairs `X` with
the vectors as `-dF` does. -/
lemma isHamiltonianFlow_of (hω : ∀ z v w : ℂ, sω.toFun z ![v, w] = r * areaPair v w)
    (hX : ∀ z w, r * areaPair (X z) w = -fderiv ℝ F z w) {φ : ℝ → ℂ → ℂ} (h0 : ∀ z, φ 0 z = z)
    (hφ : ∀ t z, HasDerivAt (fun s => φ s z) (X (φ t z)) t) :
    IsHamiltonianFlow sω (-F) φ := fun z => ⟨h0 z, fun t => by
  rw [hamiltonianVectorField_eq hω fun z w => by rw [hX, fderiv_neg, neg_apply]]
  exact hasMFDerivAt_iff_hasFDerivAt.2 (hφ t z)⟩

/-- Parallel transport along the flow `φ` of the vector field `X`, if the connection form is
constant along its orbits. -/
def transport (r : ℝ) (X : ℂ → ℂ) (φ : ℝ → ℂ → ℂ) (t : ℝ) (z : ℂ) :
    Trivial ℂ ℂ (φ (-t) z) →ₗ[ℂ] Trivial ℂ ℂ z :=
  exp (-(π * r * t * areaPair z (X z) : ℝ) * I) • LinearMap.id

/-- A Hamiltonian flow on the plane lifts to the line bundle when the connection form is constant
along its orbits. -/
lemma flowLift (hP : ∀ σ : ℂ → ℂ, ContDiff ℝ ∞ σ → ∀ z v : ℂ,
      P.cov σ z v = fderiv ℝ σ z v + potential r z v * σ z)
    (hω : ∀ z v w : ℂ, sω.toFun z ![v, w] = r * areaPair v w) (hF : ContDiff ℝ ∞ F)
    (hX : ∀ z w, r * areaPair (X z) w = -fderiv ℝ F z w) {φ : ℝ → ℂ → ℂ} (h0 : ∀ z, φ 0 z = z)
    (hadd : ∀ s t z, φ (s + t) z = φ t (φ s z))
    (hφ : ∀ t z, HasDerivAt (fun s => φ s z) (X (φ t z)) t)
    (hc : ∀ t z, areaPair (φ t z) (X (φ t z)) = areaPair z (X z)) :
    PrequantumFlowLift P (isHamiltonianFlow_of hω hX h0 hφ) (transport r X φ) where
  contMDiff := hF.contMDiff
  curvature_eq σ Y Z hσ hY hZ z := (P.curvature σ Y Z hσ hY hZ z).trans
    (congrArg (· • σ z) (curvature_apply hP hω z (Y z) (Z z)))
  norm_transport t z v := by
    show ‖exp (-(π * r * t * areaPair z (X z) : ℝ) * I) * (v : ℂ)‖ = ‖(v : ℂ)‖
    rw [← ofReal_neg, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  flowPullback_add s t := LinearMap.ext fun σ => funext fun z => by
    show exp (-(π * r * (s + t) * areaPair z (X z) : ℝ) * I) * (σ (φ (-(s + t)) z) : ℂ) =
      exp (-(π * r * s * areaPair z (X z) : ℝ) * I) *
        (exp (-(π * r * t * areaPair (φ (-s) z) (X (φ (-s) z)) : ℝ) * I) *
          (σ (φ (-t) (φ (-s) z)) : ℂ))
    rw [hc, ← hadd, neg_add, ← mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  hasDerivAt_flowPullback σ hσ z := by
    rw [hamiltonianVectorField_eq hω fun z w => by rw [hX, fderiv_neg, neg_apply]]
    have hσ' := Trivial.contMDiff_section_iff.1 hσ
    have h1 : HasDerivAt (fun t : ℝ => σ (φ (-t) z)) (fderiv ℝ σ z (-X z)) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => φ (-t) z) (-X z) 0 := by
        have := (hφ (-0) z).scomp_of_eq (0 : ℝ) (hasDerivAt_neg 0) rfl
        simpa [h0, Function.comp_def] using this
      exact (hσ'.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp [h0])
    have h3 : HasDerivAt (fun t : ℝ => exp (-(π * r * t * areaPair z (X z) : ℝ) * I))
        (-(π * r * areaPair z (X z) : ℝ) * I) 0 := by
      have h4 : HasDerivAt (fun t : ℝ => π * r * t * areaPair z (X z))
          (π * r * areaPair z (X z)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (π * r)).mul_const (areaPair z (X z))
      simpa using (h4.ofReal_comp.neg.mul_const I).cexp
    have h5 : (σ (φ (-0) z) : ℂ) = σ z := by rw [neg_zero, h0]
    refine (h3.mul h1).congr_deriv ?_
    rw [hP σ hσ' z (X z), potential_apply, h5]
    simp only [mul_zero, zero_mul, ofReal_zero, neg_zero, exp_zero, one_mul, map_neg]
    push_cast
    ring

/-- The translations along `u`, as a Hamiltonian flow lifted to the line bundle. -/
lemma translationLift {u : ℂ} (hP : ∀ σ : ℂ → ℂ, ContDiff ℝ ∞ σ → ∀ z v : ℂ,
      P.cov σ z v = fderiv ℝ σ z v + potential r z v * σ z)
    (hω : ∀ z v w : ℂ, sω.toFun z ![v, w] = r * areaPair v w) (hF : ContDiff ℝ ∞ F)
    (hu : ∀ z w, r * areaPair u w = -fderiv ℝ F z w) :
    ∃ h : IsHamiltonianFlow sω (-F) fun t z => z + t * u,
      PrequantumFlowLift P h (transport r (fun _ => u) fun t z => z + t * u) :=
  ⟨_, flowLift (X := fun _ => u) hP hω hF hu (fun z => by simp) (fun s t z => by push_cast; ring)
    (fun t z => by simpa using ((hasDerivAt_id t).ofReal_comp.mul_const u).const_add z)
    (fun t z => by simp [areaPair_apply]; ring)⟩

/-- The translations along `u` and `v` commute on sections up to the holonomy around the
parallelogram that they span. -/
lemma flowPullback_comm (r : ℝ) (u v : ℂ) (s t : ℝ) :
    flowPullback (fun t z => z + t * u) (transport r (fun _ => u) fun t z => z + t * u) s ∘ₗ
        flowPullback (fun t z => z + t * v) (transport r (fun _ => v) fun t z => z + t * v) t =
      exp (2 * π * r * s * t * areaPair u v * I) •
        (flowPullback (fun t z => z + t * v) (transport r (fun _ => v) fun t z => z + t * v) t ∘ₗ
          flowPullback (fun t z => z + t * u) (transport r (fun _ => u) fun t z => z + t * u)
            s) := by
  refine LinearMap.ext fun σ => funext fun z => ?_
  show exp (-(π * r * s * areaPair z u : ℝ) * I) * (exp (-(π * r * t *
      areaPair (z + (-s : ℝ) * u) v : ℝ) * I) * (σ (z + (-s : ℝ) * u + (-t : ℝ) * v) : ℂ)) =
    exp (2 * π * r * s * t * areaPair u v * I) * (exp (-(π * r * t * areaPair z v : ℝ) * I) *
      (exp (-(π * r * s * areaPair (z + (-t : ℝ) * v) u : ℝ) * I) *
        (σ (z + (-t : ℝ) * v + (-s : ℝ) * u) : ℂ)))
  rw [add_right_comm z, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add, ← exp_add]
  congr 2
  simp [areaPair_apply]
  ring

end Lift

variable {Ω : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ}
  {P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) Ω} {sω : SymplecticForm 𝓘(ℝ, ℂ) ℂ} {F : ℂ → ℝ}
  {flow : ℝ → ℂ → ℂ} {hflow : IsHamiltonianFlow sω (-F) flow}
  {T T' : Π t z, Trivial ℂ ℂ (flow (-t) z) →ₗ[ℂ] Trivial ℂ ℂ z}

open PrequantumPlane in
/-- Example, the moduli space of the torus in the coordinates `z = α + iβ`: for the symplectic form
`½ dα ∧ dβ` the flows `(α, β + 2t)` of `α` and `(α - 2t, β)` of `β` lift to the bundle with the
connection `2πi/4 (α dβ - β dα)`, and their operators on sections satisfy
`Ψₗᵗ Ψₘᵗ = exp (-4πit²) Ψₘᵗ Ψₗᵗ`. -/
theorem exists_flowLift_torus :
    ∃ (Ω : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ)
      (P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) Ω) (sω : SymplecticForm 𝓘(ℝ, ℂ) ℂ)
      (m l : ℝ → ℂ → ℂ) (hm : IsHamiltonianFlow sω (-fun z => z.re) m)
      (hl : IsHamiltonianFlow sω (-fun z => z.im) l)
      (Tm : Π t z, Trivial ℂ ℂ (m (-t) z) →ₗ[ℂ] Trivial ℂ ℂ z)
      (Tl : Π t z, Trivial ℂ ℂ (l (-t) z) →ₗ[ℂ] Trivial ℂ ℂ z),
      (∀ σ : ℂ → ℂ, ContDiff ℝ ∞ σ → ∀ z v : ℂ, P.cov σ z v =
        fderiv ℝ σ z v + torusConnectionForm (z.re, z.im) (v.re, v.im) * σ z) ∧
      (∀ z v w : ℂ, sω.toFun z ![v, w] = 1 / 2 * (v.re * w.im - v.im * w.re)) ∧
      (∀ t z, m t z = z + t * (2 * I)) ∧ (∀ t z, l t z = z + t * (-2)) ∧
      PrequantumFlowLift P hm Tm ∧ PrequantumFlowLift P hl Tl ∧
      ∀ t, flowPullback l Tl t ∘ₗ flowPullback m Tm t =
        Complex.exp (-(4 * π * I * t ^ 2)) • (flowPullback m Tm t ∘ₗ flowPullback l Tl t) := by
  have hr : (1 / 2 : ℝ) ≠ 0 := by norm_num
  obtain ⟨P, hP⟩ := exists_prequantum (1 / 2)
  obtain ⟨hm, hTm⟩ := translationLift (F := fun z : ℂ => z.re) (u := 2 * I) hP
    (form_eq hr) reCLM.contDiff fun z w => by
      rw [fderiv_re, FlatKahlerPlane.areaPair_apply]
      simp
  obtain ⟨hl, hTl⟩ := translationLift (F := fun z : ℂ => z.im) (u := -2) hP
    (form_eq hr) imCLM.contDiff fun z w => by
      rw [show (fun z : ℂ => z.im) = imCLM from rfl, imCLM.fderiv, FlatKahlerPlane.areaPair_apply]
      simp
  refine ⟨_, P, _, _, _, hm, hl, _, _, fun σ hσ z v => ?_, fun z v w => ?_, fun _ _ => rfl,
    fun _ _ => rfl, hTm, hTl, fun t => ?_⟩
  · rw [hP σ hσ z v, potential_apply, FlatKahlerPlane.areaPair_apply, torusConnectionForm]
    push_cast
    ring
  · rw [form_eq, FlatKahlerPlane.areaPair_apply]
  · refine (flowPullback_comm (1 / 2) (-2) (2 * I) t t).trans (congrArg (· • _) (congrArg _ ?_))
    rw [FlatKahlerPlane.areaPair_apply]
    simp
    ring

/-- Example: the flow of a trace-angle function. With `j` as above, the flow
`z ↦ z + t i/(π(1 + x²))` of `F_γ ∘ j` lifts to a prequantum bundle of `(ℂ, dx ∧ dy)`. -/
theorem exists_flowLift_traceAngle :
    ∃ (Ω : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ)
      (P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) Ω) (flow : ℝ → ℂ → ℂ)
      (hflow : IsHamiltonianFlow planeSymplectic (-(traceAngleFunction gen ∘ jArctan)) flow)
      (T : Π t z, Trivial ℂ ℂ (flow (-t) z) →ₗ[ℂ] Trivial ℂ ℂ z),
      (∀ t z, flow t z = z + t * ((π⁻¹ * (1 / (1 + z.re ^ 2)) : ℝ) * I)) ∧
      PrequantumFlowLift P hflow T := by
  have hF : traceAngleFunction gen ∘ jArctan = fun p : ℂ => π⁻¹ • (π / 2 + Real.arctan p.re) := by
    funext p
    rw [Function.comp_apply, traceAngle_jArctan, smul_eq_mul, div_eq_inv_mul]
  have hre : ∀ (c t : ℝ) (z : ℂ), (z + t * (c * I)).re = z.re := fun c t z => by simp
  obtain ⟨P, hP⟩ := PrequantumPlane.exists_prequantum 1
  rw [hF]
  refine ⟨_, P, _, _, _, fun _ _ => rfl, flowLift hP (form_eq one_ne_zero)
    (X := fun z => (π⁻¹ * (1 / (1 + z.re ^ 2)) : ℝ) * I) ?_ (fun z w => ?_) (fun z => by simp)
    (fun s t z => ?_) (fun t z => ?_) fun t z => ?_⟩
  · exact (contDiff_const.add (Real.contDiff_arctan.comp reCLM.contDiff)).const_smul π⁻¹
  · rw [fderiv_twist, FlatKahlerPlane.areaPair_apply, re_ofReal_mul, im_ofReal_mul, I_re, I_im]
    ring
  · rw [hre]
    push_cast
    ring
  · rw [hre]
    exact hasDerivAt_line z _ t
  · rw [hre]
    generalize π⁻¹ * (1 / (1 + z.re ^ 2)) = c
    simp [FlatKahlerPlane.areaPair_apply]

lemma contMDiff_one : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
    fun z => TotalSpace.mk' ℂ z ((fun _ => 1 : ℂ → ℂ) z : Trivial ℂ ℂ z) :=
  Trivial.contMDiff_section_iff.2 contDiff_const

lemma transport_zero (h : PrequantumFlowLift P hflow T) (z : ℂ) : (T 0 z (1 : ℂ) : ℂ) = 1 := by
  have h1 := congrFun (congrArg (· fun _ => (1 : ℂ)) (h.flowPullback_add 0 0)) z
  have h2 : (T 0 z (1 : ℂ) : ℂ) = T 0 z (T 0 (flow (-0) z) (1 : ℂ)) := by
    rw [add_zero] at h1
    exact h1
  have h3 : ∀ w : ℂ, (T 0 z w : ℂ) = 0 → w = 0 := fun w hw =>
    norm_eq_zero.1 ((h.norm_transport 0 z w).symm.trans (norm_eq_zero.2 hw))
  have h4 : (T 0 (flow (-0) z) (1 : ℂ) : ℂ) = 1 := (sub_eq_zero.1 (h3 (1 - _)
    ((map_sub (T 0 z) _ _).trans (sub_eq_zero.2 h2)))).symm
  rwa [show flow (-0) z = z by rw [neg_zero, (hflow z).1]] at h4

lemma transport_eq_mul {w z : ℂ} (A : Trivial ℂ ℂ w →ₗ[ℂ] Trivial ℂ ℂ z) (v : ℂ) :
    (A v : ℂ) = A (1 : ℂ) * v :=
  (congrArg A (mul_one v).symm).trans ((A.map_smul v (1 : ℂ)).trans (mul_comm v _))

lemma hasDerivAt_transport (h : PrequantumFlowLift P hflow T) (z : ℂ) (s : ℝ) :
    HasDerivAt (fun t => (T t z (1 : ℂ) : ℂ)) (T s z (1 : ℂ) * -P.cov (fun _ => (1 : ℂ))
      (flow (-s) z) (sω.hamiltonianVectorField (-F) (flow (-s) z))) s := by
  have h1 := (h.hasDerivAt_flowPullback _ contMDiff_one (flow (-s) z)).const_mul
    (T s z (1 : ℂ) : ℂ)
  have h2 : (fun t => (T t z (1 : ℂ) : ℂ)) =
      fun t => T s z (1 : ℂ) * T (t - s) (flow (-s) z) (1 : ℂ) := funext fun t => by
    have h3 := congrFun (congrArg (· fun _ => (1 : ℂ)) (h.flowPullback_add s (t - s))) z
    rw [add_sub_cancel] at h3
    exact h3.trans (transport_eq_mul _ _)
  rw [h2]
  exact HasDerivAt.comp_sub_const s s (by rwa [sub_self])

/-- **The lift is unique**: two lifts of the same flow are equal. -/
theorem flowLift_unique (h : PrequantumFlowLift P hflow T) (h' : PrequantumFlowLift P hflow T') :
    T = T' := by
  have h0 : ∀ t z, (T t z (1 : ℂ) : ℂ) ≠ 0 := fun t z h0 => one_ne_zero (α := ℂ)
    (norm_eq_zero.1 ((h.norm_transport t z (1 : ℂ)).symm.trans (norm_eq_zero.2 h0)))
  have h1 : ∀ z t, HasDerivAt (fun t => (T' t z (1 : ℂ) / T t z (1 : ℂ) : ℂ)) 0 t := fun z t =>
    ((hasDerivAt_transport h' z t).div (hasDerivAt_transport h z t) (h0 t z)).congr_deriv (by ring)
  refine funext fun t => funext fun z => LinearMap.ext fun v => ?_
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 z t).differentiableAt)
    (fun t => (h1 z t).deriv) t 0
  rw [transport_zero h, transport_zero h', div_one, div_eq_one_iff_eq (h0 t z)] at h2
  exact (transport_eq_mul _ _).trans ((congrArg (· * v) h2.symm).trans (transport_eq_mul _ _).symm)

lemma curvature_eq_of_flowLift (h : PrequantumFlowLift P hflow T) (z v w : ℂ) :
    (-(I * (Ω z v w : ℂ)) : ℂ) = 2 * π * I * sω.toFun z ![v, w] := by
  have hc : ∀ u : ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      fun x : ℂ => (⟨x, u⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) := fun u =>
    Trivial.contMDiff_vectorField_iff.2 contDiff_const
  have h1 := (P.curvature _ (fun _ => v) (fun _ => w) contMDiff_one (hc v) (hc w) z).symm.trans
    (h.curvature_eq _ (fun _ => v) (fun _ => w) contMDiff_one (hc v) (hc w) z)
  exact (mul_one _).symm.trans (h1.trans (mul_one _))

/-- Non-instance: a flat bundle prequantizes no symplectic form of the plane, so it carries no lift
of a Hamiltonian flow. -/
theorem not_flowLift_flat (P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) 0) :
    ¬ PrequantumFlowLift P hflow T := fun h =>
  one_ne_zero (α := ℂ) (sω.nondegenerate 0 (1 : ℂ) fun w => by
    have h1 := curvature_eq_of_flowLift h 0 1 w
    have h2 : (-(I * ((0 : ℝ) : ℂ)) : ℂ) = 2 * π * I * sω.toFun 0 ![(1 : ℂ), w] := h1
    simpa [Real.pi_ne_zero] using h2.symm)

/-- Non-instance: the function that is `1` on the line `x = 0` and `0` elsewhere generates no flow,
as it is not smooth. -/
theorem not_flowLift_indicator
    {hflow : IsHamiltonianFlow sω (-fun z => if z.re = 0 then 1 else 0) flow} :
    ¬ PrequantumFlowLift P hflow T := fun h => by
  have h1 : Continuous fun x : ℝ => if (x : ℂ).re = 0 then (1 : ℝ) else 0 :=
    h.contMDiff.continuous.comp continuous_ofReal
  have h2 := h1.ext_on (dense_compl_singleton (0 : ℝ)) continuous_const fun x hx => if_neg hx
  simpa using congrFun h2 0

lemma re_eq (z w : ℂ) :
    1 * FlatKahlerPlane.areaPair I w = -fderiv ℝ (reCLM : ℂ → ℝ) z w := by
  rw [reCLM.fderiv, FlatKahlerPlane.areaPair_apply]
  simp

/-- Characterisation: on `(ℂ, dx ∧ dy)` the flow of `x` lifts to the trivial bundle with the
connection `(ic/2) (x dy − y dx)` for `c = 2π` alone. -/
theorem exists_flowLift_re_iff (c : ℝ) :
    (∃ (Ω : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ)
      (P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) Ω) (sω : SymplecticForm 𝓘(ℝ, ℂ) ℂ)
      (flow : ℝ → ℂ → ℂ) (hflow : IsHamiltonianFlow sω (-fun z => z.re) flow)
      (T : Π t z, Trivial ℂ ℂ (flow (-t) z) →ₗ[ℂ] Trivial ℂ ℂ z),
      (∀ σ : ℂ → ℂ, ContDiff ℝ ∞ σ → ∀ z v : ℂ, P.cov σ z v =
        fderiv ℝ σ z v + c / 2 * I * (z.re * v.im - z.im * v.re) * σ z) ∧
      (∀ z v w : ℂ, sω.toFun z ![v, w] = v.re * w.im - v.im * w.re) ∧
      PrequantumFlowLift P hflow T) ↔ c = 2 * π := by
  have ha : ∀ z v : ℂ, PrequantumPlane.potential (c / (2 * π)) z v =
      c / 2 * I * (z.re * v.im - z.im * v.re) := fun z v => by
    have := Real.pi_ne_zero
    rw [PrequantumPlane.potential_apply, FlatKahlerPlane.areaPair_apply]
    push_cast
    field_simp
  constructor
  · rintro ⟨Ω, P, sω, flow, hflow, T, hP, hω, h⟩
    have h1 := (Checks.TrivialPrequantum.conditions_of_cov_eq P
      (a := PrequantumPlane.potential (c / (2 * π))) fun σ hσ z v => by rw [hP σ hσ, ha]).2.2 0 1 I
    rw [curvature_eq_of_flowLift h, hω, ContinuousLinearMap.fderiv, ha, ha] at h1
    have h2 := congrArg Complex.im h1
    simp at h2
    linarith
  · rintro rfl
    obtain ⟨P, hP⟩ := PrequantumPlane.exists_prequantum 1
    obtain ⟨h, hT⟩ := translationLift hP (form_eq one_ne_zero) reCLM.contDiff re_eq
    refine ⟨_, P, _, _, h, _, fun σ hσ z v => ?_, fun z v w => ?_, hT⟩
    · rw [hP σ hσ z v, PrequantumPlane.potential_apply, FlatKahlerPlane.areaPair_apply]
      push_cast
      ring
    · rw [form_eq, FlatKahlerPlane.areaPair_apply, one_mul]

/-- Characterisation: for the flow of `x` on `(ℂ, dx ∧ dy)` the curve operator multiplies the
constant section by `2 cos (πx / 2)`. -/
theorem curveOperator_flowLift_one
    {hflow : IsHamiltonianFlow (Canon.Models.SymplecticPlane.form 1 one_ne_zero)
      (-fun z : ℂ => z.re) fun t z => z + t * I}
    {T : Π (t : ℝ) (z : ℂ), Trivial ℂ ℂ (z + (-t : ℝ) * I) →ₗ[ℂ] Trivial ℂ ℂ z}
    (hP : ∀ σ : ℂ → ℂ, ContDiff ℝ ∞ σ → ∀ z v : ℂ, P.cov σ z v =
      fderiv ℝ σ z v + π * I * (z.re * v.im - z.im * v.re) * σ z)
    (h : PrequantumFlowLift P hflow T) (z : ℂ) :
    curveOperator (fun t z => z + t * I) T (fun _ => (1 : ℂ)) z =
      2 * Complex.cos (π * z.re / 2) := by
  obtain ⟨_, h'⟩ := translationLift (P := P) (fun σ hσ z v => by
    rw [hP σ hσ z v, PrequantumPlane.potential_apply, FlatKahlerPlane.areaPair_apply]
    push_cast
    ring) (form_eq one_ne_zero) reCLM.contDiff re_eq
  obtain rfl := flowLift_unique h h'
  show Complex.exp (-(π * 1 * (1 / 2) * FlatKahlerPlane.areaPair z I : ℝ) * I) * 1 +
    Complex.exp (-(π * 1 * (-(1 / 2)) * FlatKahlerPlane.areaPair z I : ℝ) * I) * 1 = _
  rw [Complex.two_cos, FlatKahlerPlane.areaPair_apply, add_comm]
  simp
  ring_nf

end Plane

end FlatConnection.TwistFlowQuantization.Sanity
