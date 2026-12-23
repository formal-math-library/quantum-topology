/-
The tubes of nearly isometric frames and their null-homotopic inclusions.
-/
import Canon.Lemmas.ChernSimons.Universal.FrameCalculus
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The tower of tubes of frames

The maps `F` with `‖F^* F - 1‖ < 1/2` form a tube of frames, invariant under unitary maps of the
source.  For two isometries `j`, `j'` of `K` into `K'` with orthogonal images and an isometric
frame `e` the path `cos t (j F) + sin t (j' e)` has Gram operator `cos² t F^* F + sin² t`, so it
stays in the tube and joins the inclusion by `j` to a constant.  The inclusion keeps the
connection form.

## Main definitions and results

* `frameTube V K`: the tube, `frameTube_le_frames`, `comp_mem_frameTube`.
* `halfLeft N`, `halfRight N`: the two halves of `ℂ^(N + N)`.
* `tubePath`: the path, `tubePath_mem_frameTube`.
* `frameForm_isometry_comp`: the form is kept.
-/

open ContinuousLinearMap
open scoped InnerProductSpace ContDiff

noncomputable section

namespace ChernSimons.Universal

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {K' : Type} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

variable (V K) in
/-- The tube of nearly isometric maps. -/
def frameTube : TopologicalSpace.Opens (V →L[ℂ] K) :=
  ⟨{F | ‖gram F - 1‖ < 1 / 2},
    isOpen_lt ((contDiff_gram.continuous.sub continuous_const).norm) continuous_const⟩

/-- Membership of the tube. -/
theorem mem_frameTube {F : V →L[ℂ] K} : F ∈ frameTube V K ↔ ‖gram F - 1‖ < 1 / 2 :=
  Iff.rfl

/-- The tube consists of frames. -/
theorem frameTube_le_frames : frameTube V K ≤ frames V K := fun F hF => by
  have h : ‖1 - gram F‖ < 1 := by
    rw [norm_sub_rev]
    exact (mem_frameTube.1 hF).trans (by norm_num)
  show IsUnit (gram F)
  simpa using isUnit_one_sub_of_norm_lt_one h

/-- An isometric map lies in the tube. -/
theorem mem_frameTube_of_gram_eq_one {F : V →L[ℂ] K} (hF : gram F = 1) : F ∈ frameTube V K := by
  rw [mem_frameTube, hF, sub_self, norm_zero]
  norm_num

/-- The tube is invariant under unitary maps of the source. -/
theorem comp_mem_frameTube {F : V →L[ℂ] K} (hF : F ∈ frameTube V K) {u : V →L[ℂ] V}
    (hu : u ∈ unitary (V →L[ℂ] V)) : F ∘L u ∈ frameTube V K := by
  have h : gram (F ∘L u) - 1 = star u * (gram F - 1) * u := by
    rw [gram_comp, mul_sub, sub_mul, mul_one, (Unitary.mem_iff.1 hu).1]
  rw [mem_frameTube, h, CStarRing.norm_mul_mem_unitary _ hu,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu)]
  exact hF

/-- The coordinate isometry along an injection of index sets. -/
def coordIsometry {M N : ℕ} (σ : Fin M ↪ Fin N) :
    EuclideanSpace ℂ (Fin M) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
  ((EuclideanSpace.basisFun (Fin M) ℂ).toBasis.constr ℂ
    fun i => EuclideanSpace.single (σ i) (1 : ℂ)).isometryOfOrthonormal
      (v := (EuclideanSpace.basisFun (Fin M) ℂ).toBasis)
      (by simp [(EuclideanSpace.basisFun (Fin M) ℂ).orthonormal])
      (by
        rw [orthonormal_iff_ite]
        intro i k
        simp [EuclideanSpace.inner_single_left, σ.injective.eq_iff])

/-- The coordinate isometry on a basis vector. -/
theorem coordIsometry_single {M N : ℕ} (σ : Fin M ↪ Fin N) (i : Fin M) :
    coordIsometry σ (EuclideanSpace.single i 1) = EuclideanSpace.single (σ i) 1 := by
  rw [← EuclideanSpace.basisFun_apply, ← OrthonormalBasis.coe_toBasis]
  exact Module.Basis.constr_basis _ _ _ i

/-- The first half `ℂ^N → ℂ^(N + N)`. -/
def halfLeft (N : ℕ) : EuclideanSpace ℂ (Fin N) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (N + N)) :=
  coordIsometry ⟨Fin.castAdd N, Fin.castAdd_injective N N⟩

/-- The second half `ℂ^N → ℂ^(N + N)`. -/
def halfRight (N : ℕ) : EuclideanSpace ℂ (Fin N) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (N + N)) :=
  coordIsometry ⟨Fin.natAdd N, Fin.natAdd_injective N N⟩

/-- The adjoint of an isometry is left inverse to it. -/
theorem adjoint_comp_self_of_isometry (j : K →ₗᵢ[ℂ] K') :
    adjoint j.toContinuousLinearMap ∘L j.toContinuousLinearMap = 1 :=
  (norm_map_iff_adjoint_comp_self _).1 j.norm_map

/-- The two halves have orthogonal images. -/
theorem adjoint_halfLeft_comp_halfRight (N : ℕ) :
    adjoint (halfLeft N).toContinuousLinearMap ∘L (halfRight N).toContinuousLinearMap = 0 := by
  refine ContinuousLinearMap.coe_inj.1
    ((EuclideanSpace.basisFun (Fin N) ℂ).toBasis.ext fun i => ?_)
  refine InnerProductSpace.ext_inner_left_basis (EuclideanSpace.basisFun (Fin N) ℂ).toBasis
    fun k => ?_
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap, halfLeft, halfRight, coordIsometry_single,
    zero_apply, inner_zero_right, EuclideanSpace.inner_single_left]
  simp [Fin.ext_iff]
  omega

/-- The path from the inclusion by `j` to the constant `j' e`. -/
def tubePath (j j' : K →L[ℂ] K') (e : V →L[ℂ] K) (z : (V →L[ℂ] K) × ℝ) : V →L[ℂ] K' :=
  Real.cos z.2 • (j ∘L z.1) + Real.sin z.2 • (j' ∘L e)

variable {j j' : K →L[ℂ] K'} {e : V →L[ℂ] K}

omit [CompleteSpace K] [CompleteSpace K'] [FiniteDimensional ℂ V] in
/-- The path is smooth. -/
theorem contDiff_tubePath (j j' : K →L[ℂ] K') (e : V →L[ℂ] K) :
    ContDiff ℝ ∞ (tubePath j j' e) :=
  ((Real.contDiff_cos.comp contDiff_snd).smul
      (((ContinuousLinearMap.compL ℂ V K K' j).restrictScalars ℝ).contDiff.comp contDiff_fst)).add
    ((Real.contDiff_sin.comp contDiff_snd).smul contDiff_const)

omit [CompleteSpace K] [CompleteSpace K'] [FiniteDimensional ℂ V] in
/-- The path starts at the inclusion. -/
theorem tubePath_zero (F : V →L[ℂ] K) : tubePath j j' e (F, 0) = j ∘L F := by
  simp [tubePath]

omit [CompleteSpace K] [CompleteSpace K'] [FiniteDimensional ℂ V] in
/-- The path ends at a constant. -/
theorem tubePath_pi_div_two (F : V →L[ℂ] K) :
    tubePath j j' e (F, Real.pi / 2) = j' ∘L e := by
  simp [tubePath]

/-- The Gram operator along the path. -/
theorem gram_tubePath (hj : adjoint j ∘L j = 1) (hj' : adjoint j' ∘L j' = 1)
    (ho : adjoint j ∘L j' = 0) (he : gram e = 1) (F : V →L[ℂ] K) (t : ℝ) :
    gram (tubePath j j' e (F, t)) = Real.cos t ^ 2 • gram F + Real.sin t ^ 2 • 1 := by
  have ho' : adjoint j' ∘L j = 0 := by
    simpa [adjoint_comp, adjoint_adjoint] using congrArg adjoint ho
  have hjF := gram_isometry_comp j hj F
  have hje := gram_isometry_comp j' hj' e
  have h1 : adjoint (j ∘L F) ∘L (j' ∘L e) = 0 := by
    rw [adjoint_comp, comp_assoc, ← comp_assoc (adjoint j), ho, zero_comp, comp_zero]
  have h2 : adjoint (j' ∘L e) ∘L (j ∘L F) = 0 := by
    rw [adjoint_comp, comp_assoc, ← comp_assoc (adjoint j'), ho', zero_comp, comp_zero]
  simp only [gram] at hjF hje he
  rw [he] at hje
  have ha : ∀ (r : ℝ) (A : V →L[ℂ] K'), adjoint (r • A) = r • adjoint A := fun r A => by
    rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
  have hl : ∀ (r : ℝ) (A : K' →L[ℂ] V) (B : V →L[ℂ] K'), (r • A) ∘L B = r • (A ∘L B) :=
    fun r A B => by ext; rfl
  have hr : ∀ (r : ℝ) (A : K' →L[ℂ] V) (B : V →L[ℂ] K'), A ∘L (r • B) = r • (A ∘L B) :=
    fun r A B => by ext; simp
  simp only [tubePath, gram, map_add, ha, add_comp, comp_add, hl, hr, h1, h2, smul_zero,
    add_zero, zero_add, smul_smul, ← pow_two, hjF, hje]

/-- The path stays in the tube. -/
theorem tubePath_mem_frameTube (hj : adjoint j ∘L j = 1) (hj' : adjoint j' ∘L j' = 1)
    (ho : adjoint j ∘L j' = 0) (he : gram e = 1) {F : V →L[ℂ] K} (hF : F ∈ frameTube V K)
    (t : ℝ) : tubePath j j' e (F, t) ∈ frameTube V K' := by
  have h : gram (tubePath j j' e (F, t)) - 1 = Real.cos t ^ 2 • (gram F - 1) := by
    rw [gram_tubePath hj hj' ho he, Real.sin_sq, sub_smul, one_smul, smul_sub]
    abel
  rw [mem_frameTube, h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.cos_sq_le_one t)).trans_lt hF

/-- An isometry maps the tube into the tube. -/
theorem isometry_comp_mem_frameTube (hj : adjoint j ∘L j = 1) {F : V →L[ℂ] K}
    (hF : F ∈ frameTube V K) : j ∘L F ∈ frameTube V K' := by
  rw [mem_frameTube, gram_isometry_comp j hj]
  exact hF

/-- An isometry of the Hilbert space keeps the connection form. -/
theorem frameForm_isometry_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : (V →L[ℂ] V) →L[ℝ] E) (hj : adjoint j ∘L j = 1) {F : V →L[ℂ] K} (hF : F ∈ frames V K)
    (v : V →L[ℂ] K) : frameForm p (j ∘L F) (j ∘L v) = frameForm p F v := by
  let L : (V →L[ℂ] K) →L[ℝ] (V →L[ℂ] K') :=
    (ContinuousLinearMap.compL ℂ V K K' j).restrictScalars ℝ
  have hjF : j ∘L F ∈ frames V K' := by
    show IsUnit (gram (j ∘L F))
    rw [gram_isometry_comp j hj]
    exact hF
  have h1 : HasFDerivAt (normalise ∘ L) ((fderiv ℝ normalise (L F)).comp L) F :=
    (((contDiffAt_normalise hjF).differentiableAt (by simp)).hasFDerivAt).comp F L.hasFDerivAt
  have h2 : HasFDerivAt (L ∘ normalise) (L.comp (fderiv ℝ normalise F)) F :=
    L.hasFDerivAt.comp F ((contDiffAt_normalise hF).differentiableAt (by simp)).hasFDerivAt
  have he : (normalise ∘ L) = L ∘ normalise := funext fun F' => normalise_isometry_comp j hj F'
  rw [he] at h1
  have h3 : fderiv ℝ normalise (j ∘L F) (j ∘L v) = j ∘L fderiv ℝ normalise F v :=
    DFunLike.congr_fun (h1.unique h2) v
  rw [frameForm, frameForm, h3, normalise_isometry_comp j hj, adjoint_comp, comp_assoc,
    ← comp_assoc (adjoint j), hj, one_def, id_comp]

end ChernSimons.Universal
