import Canon.Algebra.Central.Involution.SkewHermitian
import Mathlib.Algebra.QuaternionBasis
import Mathlib.Algebra.Star.Rat
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.TensorProduct.Maps

open Module Complex
open scoped TensorProduct

namespace SkewHermitianSanity

/-- `2` is an invertible symmetric element of `ℂ` with complex conjugation. -/
theorem two_mem_invertibleSelfAdjoint : (2 : ℂ) ∈ invertibleSelfAdjoint ℂ :=
  ⟨by simp [IsSelfAdjoint], isUnit_iff_ne_zero.2 two_ne_zero⟩

/-- `i` is invertible but not symmetric (`ī = -i`), so it is not in `ℂ_sym^×`. -/
theorem I_not_mem_invertibleSelfAdjoint : I ∉ invertibleSelfAdjoint ℂ := by
  rintro ⟨h, -⟩
  rw [IsSelfAdjoint, Complex.star_def, Complex.conj_I] at h
  have := congrArg Complex.im h
  norm_num at this

/-- `0` is symmetric but not invertible, so it is not in `ℂ_sym^×`. -/
theorem zero_not_mem_invertibleSelfAdjoint : (0 : ℂ) ∉ invertibleSelfAdjoint ℂ := by
  rintro ⟨-, h⟩
  exact not_isUnit_zero h

/-- Complex conjugation fixes the real scalars. -/
theorem conj_fixes_real : ∀ c : ℝ, star (algebraMap ℝ ℂ c) = algebraMap ℝ ℂ c := fun c => by
  simp [Complex.star_def]

/-- The image of a unit of `ℂ` in `(ℂ ⊗_ℝ ℝ)ˣ`. -/
noncomputable def toBaseChange (u : ℂˣ) : (ℂ ⊗[ℝ] ℝ)ˣ :=
  Units.map (Algebra.TensorProduct.includeLeft : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℝ).toMonoidHom u

/-- `i ∈ G(ℝ) = U(1)`: `i* = -i = i⁻¹` (fails if the involution is ignored or if `x* = x` is
required instead of `x* = x⁻¹`). -/
theorem I_mem_isometryGroup :
    toBaseChange (Units.mk0 I I_ne_zero) ∈ isometryGroup ℝ ℂ ℝ conj_fixes_real := by
  show MulOpposite.unop (involutionBaseChange ℝ ℂ ℝ conj_fixes_real _) = _
  simp [toBaseChange, involutionBaseChange, Algebra.TensorProduct.includeLeft_apply,
    Complex.star_def, Complex.inv_I]

/-- `2 ∉ G(ℝ)`: `2* = 2 ≠ 2⁻¹` (fails if `G` is all of `(B ⊗ R)ˣ`). -/
theorem two_not_mem_isometryGroup :
    toBaseChange (Units.mk0 2 two_ne_zero) ∉ isometryGroup ℝ ℂ ℝ conj_fixes_real := by
  intro h
  change MulOpposite.unop (involutionBaseChange ℝ ℂ ℝ conj_fixes_real _) = _ at h
  have := congrArg (Algebra.TensorProduct.rid ℝ ℝ ℂ) h
  norm_num [toBaseChange, involutionBaseChange, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.rid_tmul] at this
  rw [map_ofNat] at this
  norm_num at this

/-- The form `(v, w) ↦ Im(v̄ w) = v.re * w.im - v.im * w.re` on `ℂ` over `ℝ`. -/
noncomputable def imForm : LinearMap.BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ (fun v w => v.re * w.im - v.im * w.re)
    (fun v v' w => by simp; ring) (fun c v w => by simp; ring)
    (fun v w w' => by simp; ring) (fun c v w => by simp; ring)

theorem imForm_apply (v w : ℂ) : imForm v w = v.re * w.im - v.im * w.re := rfl

/-- The symmetric form `(v, w) ↦ Re(v̄ w)` on `ℂ` over `ℝ`. -/
noncomputable def reForm : LinearMap.BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ (fun v w => v.re * w.re + v.im * w.im)
    (fun v v' w => by simp; ring) (fun c v w => by simp; ring)
    (fun v w w' => by simp; ring) (fun c v w => by simp; ring)

/-- `Im(v̄ w)` makes `ℂ` a skew-Hermitian module over `(ℂ, conj)` (fails if `(b v, w) = (v, b w)`
is required without the involution, or if the form must be symmetric). -/
theorem exists_skewHermitianModule_im : ∃ ψ : SkewHermitianModule ℝ ℂ ℂ, ψ.form = imForm :=
  ⟨{ form := imForm
     finite := Module.Finite.self ℂ
     nondegenerate := ⟨fun x hx => by
        have h1 := hx 1
        have h2 := hx I
        simp [imForm_apply] at h1 h2
        apply Complex.ext <;> simp <;> linarith, fun y hy => by
        have h1 := hy 1
        have h2 := hy I
        simp [imForm_apply] at h1 h2
        apply Complex.ext <;> simp <;> linarith⟩
     isAlt := fun x => by rw [imForm_apply]; ring
     smul_left := fun b v w => by
        simp only [imForm_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        ring }, rfl⟩

/-- The zero form is not skew-Hermitian on `ℂ` (nondegeneracy). -/
theorem not_exists_skewHermitianModule_zero : ¬ ∃ ψ : SkewHermitianModule ℝ ℂ ℂ, ψ.form = 0 := by
  rintro ⟨ψ, h⟩
  exact one_ne_zero (ψ.nondegenerate.1 1 fun y => by simp [h])

/-- The symmetric, balanced, nondegenerate form `Re(v̄ w)` is not skew-Hermitian (not
alternating: `Re(1̄ · 1) = 1`). -/
theorem not_exists_skewHermitianModule_re : ¬ ∃ ψ : SkewHermitianModule ℝ ℂ ℂ, ψ.form = reForm := by
  rintro ⟨ψ, h⟩
  have := ψ.isAlt 1
  rw [h] at this
  simp [reForm] at this

/-- `(ℂ, Im(v̄ w))` is of Case A: multiplication by `i` is central in `End_ℂ(ℂ) = ℂ` and not
self-adjoint (its adjoint is multiplication by `-i`). -/
theorem isOfCase_A_im (ψ : SkewHermitianModule ℝ ℂ ℂ) (hψ : ψ.form = imForm) :
    ψ.IsOfCase .A := by
  simp only [SkewHermitianModule.IsOfCase, hψ]
  refine ⟨DistribSMul.toLinearMap ℝ ℂ I, Algebra.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · rw [SkewHermitianModule.endB, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨b, rfl⟩
    exact LinearMap.ext fun v => by simp [mul_left_comm]
  · refine (Subalgebra.mem_centralizer_iff ℝ).2 fun g hg => ?_
    rw [SetLike.mem_coe, SkewHermitianModule.endB, Subalgebra.mem_centralizer_iff] at hg
    exact (hg _ ⟨I, rfl⟩).symm
  · intro h
    have h' : ∀ x y, imForm (DistribSMul.toLinearMap ℝ ℂ I x) y =
        imForm x (DistribSMul.toLinearMap ℝ ℂ I y) := h
    have := h' 1 1
    simp [imForm_apply] at this
    norm_num at this

/-- `(ℂ, Im(v̄ w))` is not of Case C (its involution is of the second kind). -/
theorem not_isOfCase_C_im (ψ : SkewHermitianModule ℝ ℂ ℂ) (hψ : ψ.form = imForm) :
    ¬ ψ.IsOfCase .C := fun hC => by
  obtain ⟨z, hz, hn⟩ := isOfCase_A_im ψ hψ
  exact hn (hC.1 z hz)

/-- The standard symplectic form `ω((a, b), (c, d)) = a d - b c` on `ℚ²`. -/
noncomputable def omegaForm : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun v w => v.1 * w.2 - v.2 * w.1)
    (fun v v' w => by simp; ring) (fun c v w => by simp; ring)
    (fun v w w' => by simp; ring) (fun c v w => by simp; ring)

theorem omegaForm_apply (v w : ℚ × ℚ) : omegaForm v w = v.1 * w.2 - v.2 * w.1 := rfl

/-- The Siegel skew-Hermitian module: `V = ℚ²` over `B = ℚ` with the trivial (positive)
involution and the standard symplectic form `ω((a, b), (c, d)) = a d - b c` — Kottwitz's setting
`k = ℚ`, `B` simple with a positive involution, p. 374, at its smallest nonzero instance (the PEL
datum of the modular curve, isometry group `Sp_2 = SL_2`). Nondegenerate: `V ≠ 0`, `ω ≠ 0`.
 -/
noncomputable def omegaSkewHermitianModule : SkewHermitianModule ℚ ℚ (ℚ × ℚ) :=
  { form := omegaForm
    finite := inferInstance
    nondegenerate := ⟨fun x hx => by
       have h1 := hx (1, 0)
       have h2 := hx (0, 1)
       simp [omegaForm_apply] at h1 h2
       exact Prod.ext (show x.1 = 0 by linarith) (show x.2 = 0 by linarith), fun y hy => by
       have h1 := hy (1, 0)
       have h2 := hy (0, 1)
       simp [omegaForm_apply] at h1 h2
       exact Prod.ext (show y.1 = 0 by linarith) (show y.2 = 0 by linarith)⟩
    isAlt := fun x => by rw [omegaForm_apply]; ring
    smul_left := fun b v w => by simp [omegaForm_apply] }

/-- `(ℚ², ω)` is a skew-Hermitian module over `ℚ` with the trivial involution. -/
theorem exists_skewHermitianModule_omega :
    ∃ ψ : SkewHermitianModule ℚ ℚ (ℚ × ℚ), ψ.form = omegaForm :=
  ⟨omegaSkewHermitianModule, rfl⟩

/-- `(x, y) ↦ (y, 0)`. -/
noncomputable def nilN : Module.End ℚ (ℚ × ℚ) := LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ

/-- `(x, y) ↦ (0, x)`. -/
noncomputable def nilN' : Module.End ℚ (ℚ × ℚ) := LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ

/-- `(x, y) ↦ (x, -y)`. -/
noncomputable def diagD : Module.End ℚ (ℚ × ℚ) := LinearMap.prodMap LinearMap.id (-LinearMap.id)

theorem mem_endB_rat (f : Module.End ℚ (ℚ × ℚ)) : f ∈ SkewHermitianModule.endB ℚ ℚ (ℚ × ℚ) := by
  rw [SkewHermitianModule.endB, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨b, rfl⟩
  exact LinearMap.ext fun v => by simp

theorem end_apply_eq (f : Module.End ℚ (ℚ × ℚ)) (x y : ℚ) :
    f (x, y) = x • f (1, 0) + y • f (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  simp

/-- Central elements of `End(ℚ²)` are `ω`-self-adjoint (they are scalars). -/
theorem center_le_selfAdjoint_omega (z : Module.End ℚ (ℚ × ℚ))
    (hz : z ∈ Subalgebra.centralizer ℚ
      (SkewHermitianModule.endB ℚ ℚ (ℚ × ℚ) : Set (Module.End ℚ (ℚ × ℚ)))) :
    z ∈ LinearMap.selfAdjointSubmodule omegaForm := by
  rw [Subalgebra.mem_centralizer_iff] at hz
  have h1 : ((z (0, 1)).2, (0 : ℚ)) = z (1, 0) :=
    LinearMap.congr_fun (hz nilN (mem_endB_rat nilN)) (0, 1)
  have h2 : ((0 : ℚ), (z (1, 0)).1) = z (0, 1) :=
    LinearMap.congr_fun (hz nilN' (mem_endB_rat nilN')) (1, 0)
  have hp1 : (z (1, 0)).1 = (z (0, 1)).2 := (congrArg Prod.fst h1).symm
  have hp2 : (z (1, 0)).2 = 0 := (congrArg Prod.snd h1).symm
  have hq1 : (z (0, 1)).1 = 0 := (congrArg Prod.fst h2).symm
  show ∀ v w, omegaForm (z v) w = omegaForm v (z w)
  rintro ⟨a, b⟩ ⟨c, d⟩
  rw [end_apply_eq z a b, end_apply_eq z c d]
  simp only [omegaForm_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, hp2, hq1, hp1]
  ring

/-- `ω`-self-adjoint endomorphisms of `ℚ²` are scalars. -/
theorem selfAdjoint_omega_le (α : Module.End ℚ (ℚ × ℚ))
    (h : α ∈ LinearMap.selfAdjointSubmodule omegaForm) :
    α ∈ ℚ ∙ (1 : Module.End ℚ (ℚ × ℚ)) := by
  have h' : ∀ v w, omegaForm (α v) w = omegaForm v (α w) := h
  have e1 := h' (1, 0) (1, 0)
  have e2 := h' (0, 1) (0, 1)
  have e3 := h' (1, 0) (0, 1)
  simp [omegaForm_apply] at e1 e2 e3
  have hp2 : (α (1, 0)).2 = 0 := by linarith
  have hq1 : (α (0, 1)).1 = 0 := by linarith
  have hq2 : (α (0, 1)).2 = (α (1, 0)).1 := by linarith
  refine Submodule.mem_span_singleton.2 ⟨(α (1, 0)).1, LinearMap.ext fun v => ?_⟩
  obtain ⟨x, y⟩ := v
  rw [end_apply_eq α x y]
  ext <;> simp [hp2, hq1, hq2] <;> ring

theorem finrank_sym_omega_le :
    finrank ℚ ↥(Subalgebra.toSubmodule (SkewHermitianModule.endB ℚ ℚ (ℚ × ℚ)) ⊓
      LinearMap.selfAdjointSubmodule omegaForm) ≤ 1 :=
  calc _ ≤ finrank ℚ ↥(ℚ ∙ (1 : Module.End ℚ (ℚ × ℚ))) :=
        Submodule.finrank_mono fun α hα => selfAdjoint_omega_le α (Submodule.mem_inf.1 hα).2
    _ = 1 := finrank_span_singleton one_ne_zero

theorem finrank_skew_omega_ge :
    2 ≤ finrank ℚ ↥(Subalgebra.toSubmodule (SkewHermitianModule.endB ℚ ℚ (ℚ × ℚ)) ⊓
      LinearMap.skewAdjointSubmodule omegaForm) := by
  have hD : diagD ∈ Subalgebra.toSubmodule (SkewHermitianModule.endB ℚ ℚ (ℚ × ℚ)) ⊓
      LinearMap.skewAdjointSubmodule omegaForm := by
    refine Submodule.mem_inf.2 ⟨mem_endB_rat diagD, ?_⟩
    show ∀ x y, omegaForm (diagD x) y = (-omegaForm) x (diagD y)
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp only [omegaForm_apply, LinearMap.neg_apply, diagD, LinearMap.prodMap_apply,
      LinearMap.id_apply]
    ring
  have hN : nilN ∈ Subalgebra.toSubmodule (SkewHermitianModule.endB ℚ ℚ (ℚ × ℚ)) ⊓
      LinearMap.skewAdjointSubmodule omegaForm := by
    refine Submodule.mem_inf.2 ⟨mem_endB_rat nilN, ?_⟩
    show ∀ x y, omegaForm (nilN x) y = (-omegaForm) x (nilN y)
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp only [omegaForm_apply, LinearMap.neg_apply, nilN, LinearMap.comp_apply,
      LinearMap.inl_apply, LinearMap.snd_apply]
    ring
  have hli : LinearIndependent ℚ ![diagD, nilN] := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have a1 := congrArg Prod.fst (LinearMap.congr_fun h (1, 0))
    have a2 := congrArg Prod.fst (LinearMap.congr_fun h (0, 1))
    simp [diagD, nilN] at a1 a2
    exact ⟨by linarith, by linarith⟩
  calc 2 = finrank ℚ ↥(Submodule.span ℚ (Set.range ![diagD, nilN])) := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
    _ ≤ _ := Submodule.finrank_mono
        (Submodule.span_le.2 (Set.range_subset_iff.2 (Fin.forall_fin_two.2 ⟨hD, hN⟩)))

/-- `(ℚ², ω)` is of Case C: `End(ℚ²) = M_2(ℚ)` with the symplectic adjoint, `dim Sym = 1 <
dim Skew = 3` (fails if the inequality is the orthogonal one, i.e. Albert's label for `B`). -/
theorem isOfCase_C_omega (ψ : SkewHermitianModule ℚ ℚ (ℚ × ℚ)) (hψ : ψ.form = omegaForm) :
    ψ.IsOfCase .C := by
  simp only [SkewHermitianModule.IsOfCase]
  rw [hψ]
  exact ⟨fun z hz => center_le_selfAdjoint_omega z (Algebra.mem_inf.1 hz).2,
    lt_of_le_of_lt finrank_sym_omega_le (lt_of_lt_of_le one_lt_two finrank_skew_omega_ge)⟩

/-- `(ℚ², ω)` is not of Case D. -/
theorem not_isOfCase_D_omega (ψ : SkewHermitianModule ℚ ℚ (ℚ × ℚ)) (hψ : ψ.form = omegaForm) :
    ¬ ψ.IsOfCase .D := by
  simp only [SkewHermitianModule.IsOfCase]
  rw [hψ]
  rintro ⟨-, h, -⟩
  have := finrank_sym_omega_le
  have := finrank_skew_omega_ge
  omega

/-- `(ℚ², ω)` is not of Case A: the involution is trivial on the centre of `End(ℚ²)` (fails if
Case A only asks for a non-self-adjoint element of `End_B(V)`). -/
theorem not_isOfCase_A_omega (ψ : SkewHermitianModule ℚ ℚ (ℚ × ℚ)) (hψ : ψ.form = omegaForm) :
    ¬ ψ.IsOfCase .A := by
  simp only [SkewHermitianModule.IsOfCase, hψ]
  rintro ⟨z, hz, hn⟩
  exact hn (center_le_selfAdjoint_omega z (Algebra.mem_inf.1 hz).2)

/-- The zero module is of no case. -/
theorem not_isOfCase_punit (ψ : SkewHermitianModule ℚ ℚ PUnit) (c : PELCase) :
    ¬ ψ.IsOfCase c := by
  have : Subsingleton (Module.End ℚ PUnit) :=
    ⟨fun f g => LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  have hfr : ∀ S : Submodule ℚ (Module.End ℚ PUnit), finrank ℚ S = 0 := fun S => by
    have : Subsingleton S := ⟨fun a b => Subtype.ext (Subsingleton.elim (a : Module.End ℚ PUnit) b)⟩
    exact finrank_zero_of_subsingleton
  cases c
  · rintro ⟨z, -, hz⟩
    exact hz (by rw [Subsingleton.elim z 0]; exact Submodule.zero_mem _)
  · rintro ⟨-, h⟩
    rw [hfr, hfr] at h
    exact lt_irrefl 0 h
  · rintro ⟨-, h, -⟩
    rw [hfr, hfr] at h
    exact lt_irrefl 0 h

section Quaternion

open scoped Quaternion

/-- The quaternion `1`, given by its coordinates. -/
def quatOne : ℍ[ℚ] := ⟨1, 0, 0, 0⟩

/-- The quaternion `i`. -/
def quatI : ℍ[ℚ] := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`. -/
def quatJ : ℍ[ℚ] := ⟨0, 0, 1, 0⟩

/-- The quaternion `k`. -/
def quatK : ℍ[ℚ] := ⟨0, 0, 0, 1⟩

@[simp] theorem quatOne_re : quatOne.re = 1 := rfl
@[simp] theorem quatOne_imI : quatOne.imI = 0 := rfl
@[simp] theorem quatOne_imJ : quatOne.imJ = 0 := rfl
@[simp] theorem quatOne_imK : quatOne.imK = 0 := rfl
@[simp] theorem quatI_re : quatI.re = 0 := rfl
@[simp] theorem quatI_imI : quatI.imI = 1 := rfl
@[simp] theorem quatI_imJ : quatI.imJ = 0 := rfl
@[simp] theorem quatI_imK : quatI.imK = 0 := rfl
@[simp] theorem quatJ_re : quatJ.re = 0 := rfl
@[simp] theorem quatJ_imI : quatJ.imI = 0 := rfl
@[simp] theorem quatJ_imJ : quatJ.imJ = 1 := rfl
@[simp] theorem quatJ_imK : quatJ.imK = 0 := rfl
@[simp] theorem quatK_re : quatK.re = 0 := rfl
@[simp] theorem quatK_imI : quatK.imI = 0 := rfl
@[simp] theorem quatK_imJ : quatK.imJ = 0 := rfl
@[simp] theorem quatK_imK : quatK.imK = 1 := rfl

/-- The form `ψ(v, w) = 2 Im_i(v̄ w)` on `ℍ[ℚ]`, in coordinates (`quatForm_eq`). -/
noncomputable def quatForm : LinearMap.BilinForm ℚ ℍ[ℚ] :=
  LinearMap.mk₂ ℚ (fun v w => 2 * (v.re * w.imI - v.imI * w.re - v.imJ * w.imK + v.imK * w.imJ))
    (fun v v' w => by simp; ring) (fun c v w => by simp; ring)
    (fun v w w' => by simp; ring) (fun c v w => by simp; ring)

theorem quatForm_apply (v w : ℍ[ℚ]) :
    quatForm v w = 2 * (v.re * w.imI - v.imI * w.re - v.imJ * w.imK + v.imK * w.imJ) := rfl

theorem quatForm_eq (v w : ℍ[ℚ]) : quatForm v w = 2 * (star v * w).imI := by
  simp [quatForm_apply]; ring

/-- `V = ℍ[ℚ]` over `B = ℍ[ℚ]` with conjugation (Kottwitz's definite quaternion setting, a
positive involution) and `ψ(v, w) = 2 Im_i(v̄ w)`. -/
noncomputable def quatSkewHermitianModule : SkewHermitianModule ℚ ℍ[ℚ] ℍ[ℚ] :=
  { form := quatForm
    finite := Module.Finite.self _
    nondegenerate := ⟨fun x hx => by
       have h1 := hx quatOne
       have h2 := hx quatI
       have h3 := hx quatJ
       have h4 := hx quatK
       simp [quatForm_apply] at h1 h2 h3 h4
       apply Quaternion.ext <;> simp <;> linarith, fun y hy => by
       have h1 := hy quatOne
       have h2 := hy quatI
       have h3 := hy quatJ
       have h4 := hy quatK
       simp [quatForm_apply] at h1 h2 h3 h4
       apply Quaternion.ext <;> simp <;> linarith⟩
    isAlt := fun x => by rw [quatForm_apply]; ring
    smul_left := fun b v w => by simp only [quatForm_eq, smul_eq_mul, star_mul, mul_assoc] }

theorem mulRight_mem_endB_quat (q : ℍ[ℚ]) :
    LinearMap.mulRight ℚ q ∈ SkewHermitianModule.endB ℚ ℍ[ℚ] ℍ[ℚ] := by
  rw [SkewHermitianModule.endB, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨b, rfl⟩
  exact LinearMap.ext fun v => by simp [mul_assoc]

/-- `End_ℍ(ℍ)` consists of right multiplications. -/
theorem eq_mulRight_of_mem_endB_quat (f : Module.End ℚ ℍ[ℚ])
    (hf : f ∈ SkewHermitianModule.endB ℚ ℍ[ℚ] ℍ[ℚ]) : f = LinearMap.mulRight ℚ (f 1) := by
  rw [SkewHermitianModule.endB, Subalgebra.mem_centralizer_iff] at hf
  refine LinearMap.ext fun v => ?_
  have := LinearMap.congr_fun (hf _ ⟨v, rfl⟩) 1
  simpa using this.symm

/-- The `ψ`-adjoint of `x ↦ x q` is `x ↦ x (i q̄ i⁻¹)`: self-adjoint iff `Im_i q = 0`. -/
theorem mulRight_mem_selfAdjoint_quat {q : ℍ[ℚ]} (hq : q.imI = 0) :
    LinearMap.mulRight ℚ q ∈ LinearMap.selfAdjointSubmodule quatForm := by
  show ∀ v w, quatForm (v * q) w = quatForm v (w * q)
  intro v w
  simp [quatForm_apply, hq]
  ring

theorem imI_eq_zero_of_selfAdjoint_quat {q : ℍ[ℚ]}
    (h : LinearMap.mulRight ℚ q ∈ LinearMap.selfAdjointSubmodule quatForm) : q.imI = 0 := by
  have h' : ∀ v w, quatForm (v * q) w = quatForm v (w * q) := h
  have := h' quatOne quatOne
  simp [quatForm_apply] at this
  linarith

theorem mulRight_I_mem_skewAdjoint_quat :
    LinearMap.mulRight ℚ quatI ∈ LinearMap.skewAdjointSubmodule quatForm := by
  show ∀ v w, quatForm (v * quatI) w = (-quatForm) v (w * quatI)
  intro v w
  simp [quatForm_apply]
  ring

theorem eq_of_skewAdjoint_quat {q : ℍ[ℚ]}
    (h : LinearMap.mulRight ℚ q ∈ LinearMap.skewAdjointSubmodule quatForm) :
    q = q.imI • quatI := by
  have h' : ∀ v w, quatForm (v * q) w = (-quatForm) v (w * q) := h
  have e1 := h' quatOne quatI
  have e2 := h' quatOne quatJ
  have e3 := h' quatOne quatK
  simp [quatForm_apply] at e1 e2 e3
  apply Quaternion.ext <;> simp <;> linarith

/-- Central elements of `End_ℍ(ℍ)` are right multiplications by rationals. -/
theorem center_quat (z : Module.End ℚ ℍ[ℚ])
    (hz : z ∈ SkewHermitianModule.endB ℚ ℍ[ℚ] ℍ[ℚ] ⊓ Subalgebra.centralizer ℚ
      (SkewHermitianModule.endB ℚ ℍ[ℚ] ℍ[ℚ] : Set (Module.End ℚ ℍ[ℚ]))) :
    (z 1).imI = 0 ∧ (z 1).imJ = 0 ∧ (z 1).imK = 0 := by
  obtain ⟨hz1, hz2⟩ := Algebra.mem_inf.1 hz
  rw [Subalgebra.mem_centralizer_iff] at hz2
  have hi := LinearMap.congr_fun (hz2 _ (mulRight_mem_endB_quat quatI)) 1
  have hj := LinearMap.congr_fun (hz2 _ (mulRight_mem_endB_quat quatJ)) 1
  have hzq := eq_mulRight_of_mem_endB_quat z hz1
  simp only [Module.End.mul_apply, LinearMap.mulRight_apply, one_mul] at hi hj
  rw [hzq] at hi hj
  simp only [LinearMap.mulRight_apply] at hi hj
  have a1 := congrArg QuaternionAlgebra.imJ hi
  have a2 := congrArg QuaternionAlgebra.imK hi
  have a3 := congrArg QuaternionAlgebra.imI hj
  have a4 := congrArg QuaternionAlgebra.imK hj
  simp at a1 a2 a3 a4
  exact ⟨by linarith, by linarith, by linarith⟩

theorem finrank_center_quat :
    finrank ℚ ↥(SkewHermitianModule.endB ℚ ℍ[ℚ] ℍ[ℚ] ⊓ Subalgebra.centralizer ℚ
      (SkewHermitianModule.endB ℚ ℍ[ℚ] ℍ[ℚ] : Set (Module.End ℚ ℍ[ℚ]))) = 1 := by
  have hZ : SkewHermitianModule.endB ℚ ℍ[ℚ] ℍ[ℚ] ⊓ Subalgebra.centralizer ℚ
      (SkewHermitianModule.endB ℚ ℍ[ℚ] ℍ[ℚ] : Set (Module.End ℚ ℍ[ℚ])) = ⊥ := by
    refine le_antisymm (fun z hz => ?_) bot_le
    obtain ⟨h1, h2, h3⟩ := center_quat z hz
    refine Algebra.mem_bot.2 ⟨(z 1).re, LinearMap.ext fun v => ?_⟩
    rw [eq_mulRight_of_mem_endB_quat z (Algebra.mem_inf.1 hz).1]
    apply Quaternion.ext <;> simp [Module.algebraMap_end_apply, h1, h2, h3, mul_comm]
  rw [hZ, Subalgebra.finrank_bot]

/-- `x ↦ x`, `x ↦ x j`, `x ↦ x k`: a `ℚ`-basis of the `ψ`-self-adjoint part of `End_ℍ(ℍ)`. -/
noncomputable def symBasisQuat : Fin 3 → Module.End ℚ ℍ[ℚ] :=
  ![LinearMap.mulRight ℚ quatOne, LinearMap.mulRight ℚ quatJ, LinearMap.mulRight ℚ quatK]

theorem finrank_sym_quat :
    finrank ℚ ↥(Subalgebra.toSubmodule (SkewHermitianModule.endB ℚ ℍ[ℚ] ℍ[ℚ]) ⊓
      LinearMap.selfAdjointSubmodule quatForm) = 3 := by
  have hmem : ∀ i, symBasisQuat i ∈ Subalgebra.toSubmodule (SkewHermitianModule.endB ℚ ℍ[ℚ] ℍ[ℚ]) ⊓
      LinearMap.selfAdjointSubmodule quatForm := by
    intro i
    fin_cases i <;>
      exact Submodule.mem_inf.2 ⟨mulRight_mem_endB_quat _, mulRight_mem_selfAdjoint_quat rfl⟩
  have hli : LinearIndependent ℚ symBasisQuat := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have h := LinearMap.congr_fun hg quatOne
    have a0 := congrArg QuaternionAlgebra.re h
    have a2 := congrArg QuaternionAlgebra.imJ h
    have a3 := congrArg QuaternionAlgebra.imK h
    simp [Fin.sum_univ_three, symBasisQuat] at a0 a2 a3
    intro i
    fin_cases i
    exacts [a0, a2, a3]
  refine le_antisymm ?_ ?_
  · calc _ ≤ finrank ℚ ↥(Submodule.span ℚ (Set.range symBasisQuat)) := by
          refine Submodule.finrank_mono fun f hf => ?_
          obtain ⟨hf1, hf2⟩ := Submodule.mem_inf.1 hf
          have hq := eq_mulRight_of_mem_endB_quat f hf1
          rw [hq] at hf2 ⊢
          have hI := imI_eq_zero_of_selfAdjoint_quat hf2
          refine (Submodule.mem_span_range_iff_exists_fun ℚ).2
            ⟨![(f 1).re, (f 1).imJ, (f 1).imK], LinearMap.ext fun v => ?_⟩
          apply Quaternion.ext <;> simp [Fin.sum_univ_three, symBasisQuat, hI] <;> ring
      _ ≤ 3 := finrank_range_le_card (R := ℚ) symBasisQuat
  · calc 3 = finrank ℚ ↥(Submodule.span ℚ (Set.range symBasisQuat)) := by
          rw [finrank_span_eq_card hli, Fintype.card_fin]
      _ ≤ _ := Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hmem))

theorem finrank_skew_quat :
    finrank ℚ ↥(Subalgebra.toSubmodule (SkewHermitianModule.endB ℚ ℍ[ℚ] ℍ[ℚ]) ⊓
      LinearMap.skewAdjointSubmodule quatForm) = 1 := by
  have hne : LinearMap.mulRight ℚ quatI ≠ 0 := fun h => by
    have := congrArg QuaternionAlgebra.imI (LinearMap.congr_fun h quatOne)
    simp at this
  have heq : Subalgebra.toSubmodule (SkewHermitianModule.endB ℚ ℍ[ℚ] ℍ[ℚ]) ⊓
      LinearMap.skewAdjointSubmodule quatForm = ℚ ∙ LinearMap.mulRight ℚ quatI := by
    refine le_antisymm (fun f hf => ?_) ?_
    · obtain ⟨hf1, hf2⟩ := Submodule.mem_inf.1 hf
      have hq := eq_mulRight_of_mem_endB_quat f hf1
      rw [hq] at hf2 ⊢
      have hI := eq_of_skewAdjoint_quat hf2
      refine Submodule.mem_span_singleton.2 ⟨(f 1).imI, LinearMap.ext fun v => ?_⟩
      rw [LinearMap.mulRight_apply, hI]
      simp
    · exact (Submodule.span_singleton_le_iff_mem _ _).2
        (Submodule.mem_inf.2 ⟨mulRight_mem_endB_quat _, mulRight_I_mem_skewAdjoint_quat⟩)
  rw [heq, finrank_span_singleton hne]

/-- `(ℍ[ℚ], 2 Im_i(v̄ w))` is of Case D: `End_B(V) = ℍ[ℚ]ᵒᵖ` (right multiplications) with the
orthogonal involution `q ↦ i q̄ i⁻¹`, centre `ℚ`, `dim Sym = 3 > dim Skew = 1`, so `m = 2` is
even. -/
theorem isOfCase_D_quat (ψ : SkewHermitianModule ℚ ℍ[ℚ] ℍ[ℚ]) (hψ : ψ.form = quatForm) :
    ψ.IsOfCase .D := by
  simp only [SkewHermitianModule.IsOfCase]
  rw [hψ]
  have key : ∀ a b c : ℕ, a = 3 → b = 1 → c = 1 → b < a ∧ Even ((a - b) / c) := by
    rintro _ _ _ rfl rfl rfl
    exact ⟨by norm_num, by decide⟩
  refine ⟨fun z hz => ?_, key _ _ _ finrank_sym_quat finrank_skew_quat finrank_center_quat⟩
  rw [eq_mulRight_of_mem_endB_quat z (Algebra.mem_inf.1 hz).1]
  exact mulRight_mem_selfAdjoint_quat (center_quat z hz).1

/-- Case D is realised: `V = B = ℍ[ℚ]` with `ψ(v, w) = 2 Im_i(v̄ w)` is of Case D (fails if the
D branch is never satisfiable, e.g. `| .D => False`, or if its inequality is reversed). -/
theorem exists_isOfCase_D_quat : ∃ ψ : SkewHermitianModule ℚ ℍ[ℚ] ℍ[ℚ],
    (∀ v w, ψ.form v w = 2 * (star v * w).imI) ∧ ψ.IsOfCase .D :=
  ⟨quatSkewHermitianModule, quatForm_eq, isOfCase_D_quat _ rfl⟩

end Quaternion

/-- `(x, y) ↦ (y, x)`. -/
noncomputable def swapEnd : Module.End ℚ (ℚ × ℚ) := (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap

/-- `QuaternionAlgebra ℚ 1 0 1 ≅ M_2(ℚ)`: `i ↦ diag(1, -1)`, `j ↦ (x, y) ↦ (y, x)`, `k = i j`. -/
noncomputable def splitBasis : QuaternionAlgebra.Basis (Module.End ℚ (ℚ × ℚ)) (1 : ℚ) 0 1 where
  i := diagD
  i_mul_i := LinearMap.ext fun v => by simp [diagD]
  j := swapEnd
  j_mul_j := LinearMap.ext fun v => by simp [swapEnd]
  k := diagD * swapEnd
  i_mul_j := rfl
  j_mul_i := LinearMap.ext fun v => by simp [diagD, swapEnd]

/-- `ℚ²` as a module over the split quaternions through `splitBasis`. -/
noncomputable instance instModuleSplitQuaternion : Module (QuaternionAlgebra ℚ 1 0 1) (ℚ × ℚ) :=
  Module.compHom (ℚ × ℚ) splitBasis.liftHom.toRingHom

theorem split_smul_apply (b : QuaternionAlgebra ℚ 1 0 1) (v : ℚ × ℚ) :
    b • v = ((b.re + b.imI) * v.1 + (b.imJ + b.imK) * v.2,
      (b.imJ - b.imK) * v.1 + (b.re - b.imI) * v.2) := by
  show splitBasis.liftHom b v = _
  simp [QuaternionAlgebra.Basis.lift, splitBasis, diagD, swapEnd, Module.algebraMap_end_apply]
  refine Prod.ext ?_ ?_ <;> simp <;> ring

instance instIsScalarTowerSplitQuaternion :
    IsScalarTower ℚ (QuaternionAlgebra ℚ 1 0 1) (ℚ × ℚ) where
  smul_assoc r b v := by
    show splitBasis.liftHom (r • b) v = r • splitBasis.liftHom b v
    rw [map_smul]
    rfl

/-- `(ℚ², ω)` over the split quaternions with conjugation (the adjugate on `M_2(ℚ)`, a symplectic
involution): `ω(b v, w) = ω(v, b̄ w)`. Here `End_B(V) = ℚ` and `†` is trivial, orthogonal of
degree `m = 1`. -/
noncomputable def splitOmegaModule : SkewHermitianModule ℚ (QuaternionAlgebra ℚ 1 0 1) (ℚ × ℚ) :=
  { form := omegaForm
    finite := Module.Finite.of_restrictScalars_finite ℚ _ _
    nondegenerate := omegaSkewHermitianModule.nondegenerate
    isAlt := omegaSkewHermitianModule.isAlt
    smul_left := fun b v w => by
      rw [split_smul_apply, split_smul_apply]
      simp only [omegaForm_apply, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
        QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
      ring }

/-- `End_B(ℚ²) = ℚ` for the split quaternions: an endomorphism commuting with `i` and `j` is a
scalar. -/
theorem mem_bot_of_mem_endB_split (f : Module.End ℚ (ℚ × ℚ))
    (hf : f ∈ SkewHermitianModule.endB ℚ (QuaternionAlgebra ℚ 1 0 1) (ℚ × ℚ)) :
    f ∈ (⊥ : Subalgebra ℚ (Module.End ℚ (ℚ × ℚ))) := by
  rw [SkewHermitianModule.endB, Subalgebra.mem_centralizer_iff] at hf
  have hi := hf _ ⟨⟨0, 1, 0, 0⟩, rfl⟩
  have hj := hf _ ⟨⟨0, 0, 1, 0⟩, rfl⟩
  have e1 := LinearMap.congr_fun hi (1, 0)
  have e2 := LinearMap.congr_fun hi (0, 1)
  have e3 := LinearMap.congr_fun hj (1, 0)
  simp only [Module.End.mul_apply, DistribSMul.toLinearMap_apply, split_smul_apply] at e1 e2 e3
  have a1 := congrArg Prod.snd e1
  have a2 := congrArg Prod.fst e2
  have a3 := congrArg Prod.fst e3
  have a4 := congrArg Prod.snd e3
  norm_num at a1 a2 a3 a4
  rw [end_apply_eq f 0 (-1)] at a2
  simp at a2
  have hq : (f (1, 0)).2 = 0 := by linarith
  have hr : (f (0, 1)).1 = 0 := by linarith
  refine Algebra.mem_bot.2 ⟨(f (1, 0)).1, LinearMap.ext fun v => ?_⟩
  obtain ⟨x, y⟩ := v
  rw [Module.algebraMap_end_apply, end_apply_eq f x y]
  refine Prod.ext ?_ ?_ <;> simp [hq, hr, a4] <;> ring

/-- The split-quaternion module is not of Case D: `†` is trivial on `Z = ℚ` and
`dim Sym = 1 > dim Skew = 0`, but `m = 1` is odd (type B, no case). Fails without the evenness
clause of Case D. -/
theorem not_isOfCase_D_splitOmega : ¬ splitOmegaModule.IsOfCase .D := by
  have hZ : SkewHermitianModule.endB ℚ (QuaternionAlgebra ℚ 1 0 1) (ℚ × ℚ) ⊓
      Subalgebra.centralizer ℚ (SkewHermitianModule.endB ℚ (QuaternionAlgebra ℚ 1 0 1) (ℚ × ℚ) :
        Set (Module.End ℚ (ℚ × ℚ))) = ⊥ :=
    le_antisymm (fun z hz => mem_bot_of_mem_endB_split z (Algebra.mem_inf.1 hz).1) bot_le
  have hsym : finrank ℚ ↥(Subalgebra.toSubmodule
      (SkewHermitianModule.endB ℚ (QuaternionAlgebra ℚ 1 0 1) (ℚ × ℚ)) ⊓
        LinearMap.selfAdjointSubmodule splitOmegaModule.form) ≤ 1 :=
    calc _ ≤ finrank ℚ ↥(Subalgebra.toSubmodule (⊥ : Subalgebra ℚ (Module.End ℚ (ℚ × ℚ)))) :=
          Submodule.finrank_mono (inf_le_left.trans fun f hf => mem_bot_of_mem_endB_split f hf)
      _ = 1 := by rw [Subalgebra.finrank_toSubmodule, Subalgebra.finrank_bot]
  have key : ∀ a b : ℕ, a ≤ 1 → b < a → ¬ Even ((a - b) / 1) := by
    intro a b h1 h2
    rw [Nat.even_iff]
    omega
  simp only [SkewHermitianModule.IsOfCase]
  rintro ⟨-, hlt, hev⟩
  rw [hZ, Subalgebra.finrank_bot] at hev
  exact key _ _ hsym hlt hev

end SkewHermitianSanity
