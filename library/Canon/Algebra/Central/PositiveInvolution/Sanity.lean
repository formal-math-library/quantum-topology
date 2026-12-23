import Canon.Algebra.Central.PositiveInvolution
import Canon.Algebra.Central.Involution.Sanity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Complex

open Module Complex

namespace PositiveInvolutionSanity

/-- The standard hermitian form `(u, v) ↦ Re (ū v)` on `ℂ`, as a real bilinear form. -/
noncomputable def stdForm : LinearMap.BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ (fun u v => (star u * v).re)
    (fun u u' v => by simp [add_mul])
    (fun c u v => by simp [Complex.mul_re]; ring)
    (fun u v v' => by simp [mul_add])
    (fun c u v => by simp [Complex.mul_re]; ring)

/-- The symmetric real form `(u, v) ↦ Re (u v)` on `ℂ` (no conjugation). -/
noncomputable def mulForm : LinearMap.BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ (fun u v => (u * v).re)
    (fun u u' v => by simp [add_mul])
    (fun c u v => by simp [Complex.mul_re]; ring)
    (fun u v v' => by simp [mul_add])
    (fun c u v => by simp [Complex.mul_re]; ring)

lemma stdForm_apply (u v : ℂ) : stdForm u v = (star u * v).re := rfl

lemma mulForm_apply (u v : ℂ) : mulForm u v = (u * v).re := rfl

lemma re_star_mul_self (v : ℂ) : (star v * v).re = Complex.normSq v := by
  simp [Complex.mul_re, Complex.normSq_apply]

/-- `Re (ū v)` on `ℂ` is `ℂ`-balanced for complex conjugation. -/
theorem stdForm_isBalanced : stdForm.IsBalanced ℂ := by
  intro b u v
  simp only [stdForm_apply, smul_eq_mul, star_mul, star_star, mul_assoc]

/-- `Re (u v)` on `ℂ` is not `ℂ`-balanced for complex conjugation. -/
theorem not_mulForm_isBalanced : ¬ mulForm.IsBalanced ℂ := by
  intro h
  have := h I 1 I
  simp [mulForm_apply] at this
  norm_num at this

/-- `Re (ū v)` on `ℂ` is a positive-definite hermitian form for complex conjugation. -/
theorem stdForm_isPosDefHermitian : stdForm.IsPosDefHermitian ℂ := by
  refine ⟨⟨⟨fun u v => ?_⟩, stdForm_isBalanced⟩, fun v hv => ?_⟩
  · rw [stdForm_apply, stdForm_apply, ← Complex.conj_re, ← Complex.star_def, star_mul, star_star]
  · rw [stdForm_apply, re_star_mul_self]
    exact Complex.normSq_pos.mpr hv

/-- The symmetric form `Re (u v)` on `ℂ` is not hermitian over `(ℂ, conj)`. -/
theorem not_mulForm_isBalancedHermitian : ¬ mulForm.IsBalancedHermitian ℂ :=
  fun h => not_mulForm_isBalanced h.isBalanced

/-- On the zero module the zero form is a positive-definite hermitian form. -/
theorem zero_isPosDefHermitian_punit : (0 : LinearMap.BilinForm ℝ PUnit).IsPosDefHermitian ℂ :=
  ⟨⟨⟨fun _ _ => rfl⟩, fun _ _ _ => rfl⟩, fun v hv => absurd (Subsingleton.elim v 0) hv⟩

/-- The trivial involution of `ℚ` is positive: `Tr_{ℚ/ℚ}(b²) = b² > 0`. -/
theorem isPositiveInvolution_rat : IsPositiveInvolution ℚ ℚ := by
  refine ⟨fun c => star_trivial _, fun b hb => ?_⟩
  change 0 < Algebra.trace ℚ ℚ (star b * b)
  rw [Algebra.trace_self_apply, star_trivial]
  exact mul_self_pos.mpr hb

/-- Complex conjugation is a positive involution of `ℂ` over `ℝ`: `Tr(b̄ b) = 2|b|² > 0`. -/
theorem isPositiveInvolution_complex : IsPositiveInvolution ℝ ℂ := by
  refine ⟨fun c => by simp, fun b hb => ?_⟩
  change 0 < Algebra.trace ℝ ℂ (star b * b)
  rw [Algebra.trace_complex_apply, re_star_mul_self]
  exact mul_pos two_pos (Complex.normSq_pos.mpr hb)

/-- The trivial involution of `ℂ` over `ℝ` is not positive: `Tr(i · i) = -2`. -/
theorem not_isPositiveInvolution_complex_trivial :
    ¬ @IsPositiveInvolution ℝ ℂ _ _ _ _ starRingOfComm := by
  rintro ⟨_, h⟩
  have h' : 0 < Algebra.trace ℝ ℂ (I * I) := h I I_ne_zero
  rw [Algebra.trace_complex_apply] at h'
  simp at h'
  norm_num at h'

lemma finrank_center_rat : finrank ℚ (Subalgebra.center ℚ ℚ) = 1 := by
  rw [Subalgebra.center_eq_top]
  exact Subalgebra.topEquiv.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)

lemma finrank_center_complex : finrank ℝ (Subalgebra.center ℝ ℂ) = 2 := by
  rw [Subalgebra.center_eq_top]
  exact Subalgebra.topEquiv.toLinearEquiv.finrank_eq.trans Complex.finrank_real_complex

/-- `ℚ` as a module over itself has reduced dimension `1`. -/
theorem reducedDim_rat : Module.reducedDim ℚ ℚ ℚ = 1 := by
  simp [Module.reducedDim, finrank_center_rat]

/-- `ℚ²` over `ℚ` has reduced dimension `2`. -/
theorem reducedDim_rat_two : Module.reducedDim ℚ ℚ (Fin 2 → ℚ) = 2 := by
  simp [Module.reducedDim, finrank_center_rat]

/-- `ℂ` over `(ℂ/ℝ, conj)` has reduced dimension `1` (dimension over the centre `ℂ`, not `ℝ`). -/
theorem reducedDim_complex : Module.reducedDim ℝ ℂ ℂ = 1 := by
  simp [Module.reducedDim, finrank_center_complex, Complex.finrank_real_complex]

/-- `ℂ²` over `(ℂ/ℝ, conj)` has reduced dimension `2`. -/
theorem reducedDim_complex_two : Module.reducedDim ℝ ℂ (Fin 2 → ℂ) = 2 := by
  simp [Module.reducedDim, finrank_center_complex, Complex.finrank_real_complex,
    Module.finrank_pi_fintype]

/-- `(ℚ, id)` is of type (C) in Milne's labelling (the Siegel case), so `(ℚ, id)` acting on `ℚ`
or on `ℚ²` is neither of type (B) nor of type (D), whatever the parity of `m`. -/
theorem not_isOfAlbertTypeB_not_isOfAlbertTypeD_rat :
    ¬ IsOfAlbertTypeB ℚ ℚ ℚ ∧ ¬ IsOfAlbertTypeD ℚ ℚ ℚ ∧ ¬ IsOfAlbertTypeD ℚ ℚ (Fin 2 → ℚ) :=
  ⟨fun h => InvolutionSanity.rat_not_isOfAlbertType_BD_A.1 h.1,
    fun h => InvolutionSanity.rat_not_isOfAlbertType_BD_A.1 h.1,
    fun h => InvolutionSanity.rat_not_isOfAlbertType_BD_A.1 h.1⟩

open InvolutionSanity in
/-- The centre of Hamilton's quaternions over `ℝ` is `ℝ`. -/
lemma center_hamilton : Subalgebra.center ℝ Hamilton = ⊥ := by
  refine eq_bot_iff.2 fun z hz => ?_
  rw [Subalgebra.mem_center_iff] at hz
  have hi := hz ⟨0, 1, 0, 0⟩
  have hj := hz ⟨0, 0, 1, 0⟩
  simp only [QuaternionAlgebra.ext_iff, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] at hi hj
  refine Algebra.mem_bot.2 ⟨z.re, QuaternionAlgebra.ext ?_ ?_ ?_ ?_⟩ <;>
    simp [QuaternionAlgebra.algebraMap_eq] <;> linarith

open InvolutionSanity in
lemma finrank_center_hamilton : finrank ℝ (Subalgebra.center ℝ Hamilton) = 1 := by
  rw [center_hamilton, Subalgebra.finrank_bot]

lemma nat_sqrt_four : Nat.sqrt 4 = 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.sqrt_eq]

open InvolutionSanity in
/-- `ℍ` acting on itself has reduced dimension `2` (`dim_ℝ ℍ / [ℍ : ℝ]^{1/2} = 4 / 2`). -/
theorem reducedDim_hamilton : Module.reducedDim ℝ Hamilton Hamilton = 2 := by
  have h4 : finrank ℝ Hamilton = 4 := QuaternionAlgebra.finrank_eq_four _ _ _
  simp only [Module.reducedDim, finrank_center_hamilton, h4, Nat.div_one, nat_sqrt_four]

open InvolutionSanity in
/-- `(ℍ, canonical involution)` over `ℝ` is of Milne type (BD), and on `ℍ` (`m = 2`) of type (D);
it is not of type (B). -/
theorem isOfAlbertTypeD_hamilton :
    IsOfAlbertTypeD ℝ Hamilton Hamilton ∧ ¬ IsOfAlbertTypeB ℝ Hamilton Hamilton := by
  refine ⟨⟨quaternion_isOfAlbertType_BD, by rw [reducedDim_hamilton]; decide⟩, ?_⟩
  rintro ⟨_, h⟩
  rw [reducedDim_hamilton] at h
  exact Nat.not_odd_iff_even.2 even_two h

open InvolutionSanity in
/-- Degenerate case: `(ℍ, canonical involution)` acting on `V = 0` (`m = 0`) is of type (D). -/
theorem isOfAlbertTypeD_hamilton_zero : IsOfAlbertTypeD ℝ Hamilton PUnit :=
  ⟨quaternion_isOfAlbertType_BD, by
    simp [Module.reducedDim, Module.finrank_zero_of_subsingleton]⟩

/-- The symplectic involution `A ↦ adj A` of `M₂(ℝ)`, `!![a, b; c, d] ↦ !![d, -b; -c, a]`
(the adjoint involution of the alternating form `x₀ y₁ - x₁ y₀`). It is not Mathlib's instance
(the conjugate transpose), so it is supplied with `letI`. -/
@[instance_reducible]
def sympStar : StarRing (Matrix (Fin 2) (Fin 2) ℝ) where
  star A := !![A 1 1, -A 0 1; -A 1 0, A 0 0]
  star_involutive A := by ext i j; fin_cases i <;> fin_cases j <;> simp
  star_mul A B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  star_add A B := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

lemma finrank_center_matrix : finrank ℝ (Subalgebra.center ℝ (Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  rw [Algebra.IsCentral.center_eq_bot, Subalgebra.finrank_bot]

/-- In a 4-dimensional real algebra with involution whose symmetric elements are the
scalar multiples of `1` and which is spanned by symmetric and skew elements, the symmetric
elements have smaller dimension than the skew elements. -/
lemma finrank_sym_lt_skew {B : Type*} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B] [StarRing B]
    (hS : Submodule.span ℝ {x : B | star x = x} ≤ Submodule.span ℝ {1})
    (hST : Submodule.span ℝ {x : B | star x = x} ⊔ Submodule.span ℝ {x : B | star x = -x} = ⊤)
    (h4 : finrank ℝ B = 4) :
    finrank ℝ (Submodule.span ℝ {x : B | star x = x}) <
      finrank ℝ (Submodule.span ℝ {x : B | star x = -x}) := by
  have h1 : finrank ℝ (Submodule.span ℝ {x : B | star x = x}) ≤ 1 :=
    (Submodule.finrank_mono hS).trans ((finrank_span_le_card ({1} : Set B)).trans (by simp))
  have h := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℝ {x : B | star x = x})
    (Submodule.span ℝ {x : B | star x = -x})
  rw [hST, finrank_top, h4] at h
  omega

/-- `M₂(ℝ)` with the symplectic involution is of Milne type (BD): `σ` fixes the centre `ℝ`, and
`dim Sym = 1 < 3 = dim Skew`. -/
theorem matrix_sympStar_isOfAlbertType_BD :
    letI := sympStar
    IsOfAlbertType ℝ (Matrix (Fin 2) (Fin 2) ℝ) .BD := by
  have hsc : ∀ c : ℝ, (!![algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) c 1 1,
      -algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) c 0 1;
      -algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) c 1 0,
      algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) c 0 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) c := fun c => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]
  refine ⟨fun c => hsc c, fun z hz => ?_, fun e he hidem he0 => ?_⟩
  · obtain ⟨a, rfl⟩ := (Algebra.IsCentral.mem_center_iff ℝ).1 hz
    exact hsc a
  · obtain ⟨a, rfl⟩ := (Algebra.IsCentral.mem_center_iff ℝ).1 he
    have ha : a = 1 := by
      have h := hidem.eq
      rw [← map_mul] at h
      have h2 : a * a = a := (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ)).injective h
      rcases mul_eq_zero.1 (show a * (a - 1) = 0 by linear_combination h2) with h3 | h3
      · exact (he0 (by rw [h3, map_zero])).elim
      · linarith
    subst ha
    have key : ∀ U V : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ), V = ⊤ → U ⊓ V = U :=
      fun U V h => by rw [h, inf_top_eq]
    rw [map_one, key _ _ (LinearMap.range_eq_top.2 fun x => ⟨x, one_mul x⟩),
      key _ _ (LinearMap.range_eq_top.2 fun x => ⟨x, one_mul x⟩)]
    have h4 : finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ) = 4 := by simp [Module.finrank_matrix]
    refine @finrank_sym_lt_skew (Matrix (Fin 2) (Fin 2) ℝ) _ _ _ sympStar ?_ ?_ h4
    · refine (Submodule.span_le).2 fun x hx => ?_
      change !![x 1 1, -x 0 1; -x 1 0, x 0 0] = x at hx
      have h00 := congrFun (congrFun hx 0) 0
      have h01 := congrFun (congrFun hx 0) 1
      have h10 := congrFun (congrFun hx 1) 0
      simp at h00 h01 h10
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨x 0 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
    · refine eq_top_iff.2 fun x _ => ?_
      let s : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ * (x 0 0 + x 1 1)) • 1
      have hx : x = s + (x - s) := by abel
      rw [hx]
      refine Submodule.add_mem_sup (Submodule.subset_span ?_) (Submodule.subset_span ?_)
      · change !![s 1 1, -s 0 1; -s 1 0, s 0 0] = s
        ext i j; fin_cases i <;> fin_cases j <;> simp [s]
      · change !![(x - s) 1 1, -(x - s) 0 1; -(x - s) 1 0, (x - s) 0 0] = -(x - s)
        ext i j; fin_cases i <;> fin_cases j <;> simp [s] <;> ring

/-- `ℝ²` as a module over `M₂(ℝ)` has reduced dimension `1` (`dim ℝ² / [M₂(ℝ) : ℝ]^{1/2}`). -/
theorem reducedDim_matrix : Module.reducedDim ℝ (Matrix (Fin 2) (Fin 2) ℝ) (Fin 2 → ℝ) = 1 := by
  simp [Module.reducedDim, finrank_center_matrix, Module.finrank_matrix, nat_sqrt_four]

/-- `(M₂(ℝ), symplectic involution)` acting on `ℝ²` (`m = 1`) is of Albert type (B) and not of
type (D) (Milne, Remark 8.8: type (B) occurs). -/
theorem isOfAlbertTypeB_matrix_sympStar :
    letI := sympStar
    IsOfAlbertTypeB ℝ (Matrix (Fin 2) (Fin 2) ℝ) (Fin 2 → ℝ) ∧
      ¬ IsOfAlbertTypeD ℝ (Matrix (Fin 2) (Fin 2) ℝ) (Fin 2 → ℝ) := by
  refine ⟨⟨matrix_sympStar_isOfAlbertType_BD, by rw [reducedDim_matrix]; decide⟩, ?_⟩
  rintro ⟨_, h⟩
  rw [reducedDim_matrix] at h
  exact Nat.not_even_one h

/-- `(ℂ, conj)` over `ℝ` is of type (A). -/
theorem isOfAlbertType_complex_A : IsOfAlbertType ℝ ℂ .A := by
  refine ⟨fun c => by simp, fun e _ _ hse he => ⟨I, Subalgebra.mem_center_iff.2 fun w =>
    mul_comm _ _, ?_⟩⟩
  rw [star_mul', hse]
  intro h
  have : e * I = 0 := by
    have h2 : e * star I = e * I := h
    rw [Complex.star_def, Complex.conj_I] at h2
    linear_combination (-(1 : ℂ) / 2) * h2
  exact he (by simpa [I_ne_zero] using this)

/-- `(ℂ, conj)` acting on `ℂ` (reduced dimension `1`) is of type (Aodd). -/
theorem isOfAlbertTypeAOdd_complex : IsOfAlbertTypeAOdd ℝ ℂ ℂ :=
  ⟨isOfAlbertType_complex_A, by rw [reducedDim_complex]; decide⟩

/-- `(ℂ, conj)` acting on `ℂ` is not of type (Aeven). -/
theorem not_isOfAlbertTypeAEven_complex : ¬ IsOfAlbertTypeAEven ℝ ℂ ℂ := by
  rintro ⟨_, h⟩
  rw [reducedDim_complex] at h
  exact Nat.not_even_one h

/-- `(ℂ, conj)` acting on `ℂ²` (reduced dimension `2`) is of type (Aeven). -/
theorem isOfAlbertTypeAEven_complex_two : IsOfAlbertTypeAEven ℝ ℂ (Fin 2 → ℂ) :=
  ⟨isOfAlbertType_complex_A, by rw [reducedDim_complex_two]; decide⟩

/-- Degenerate case: `(ℂ, conj)` acting on `V = 0` (`m = 0`) is of type (Aeven). -/
theorem isOfAlbertTypeAEven_complex_zero : IsOfAlbertTypeAEven ℝ ℂ PUnit :=
  ⟨isOfAlbertType_complex_A, by simp [Module.reducedDim, Module.finrank_zero_of_subsingleton]⟩

end PositiveInvolutionSanity

namespace Given_33f53b73

namespace GivenExample

def target : Prop :=
    (∃ (k : Type)
      (V : Type)
      (B : Type)
      (inst3 : CommRing.{0} k)
      (inst4 : AddCommGroup.{0} V)
      (inst5 : _root_.Module.{0, 0} k V)
      (inst6 : Ring.{0} B)
      (inst7 : StarRing.{0} B)
      (inst8 : _root_.Module.{0, 0} B V)
      (ψ : LinearMap.BilinForm.{0, 0} k V),
      Nontrivial.{0} k ∧
      Nontrivial.{0} V ∧
      Nontrivial.{0} B ∧
      ψ ≠ 0 ∧
      (∃ (b : B) (u : V) (v : V), star b ≠ b ∧ ∀ (c : k), ψ (b • u) v ≠ c * ψ u v) ∧
      LinearMap.BilinForm.IsBalancedHermitian.{0, 0, 0} B ψ) ∧
    (∃ (k : Type)
      (V : Type)
      (B : Type)
      (inst3 : CommRing.{0} k)
      (inst4 : AddCommGroup.{0} V)
      (inst5 : _root_.Module.{0, 0} k V)
      (inst6 : Ring.{0} B)
      (inst7 : StarRing.{0} B)
      (inst8 : _root_.Module.{0, 0} B V)
      (ψ : LinearMap.BilinForm.{0, 0} k V),
      Nontrivial.{0} k ∧
      Nontrivial.{0} V ∧
      Nontrivial.{0} B ∧
      ¬ (LinearMap.BilinForm.IsBalancedHermitian.{0, 0, 0} B ψ))

end GivenExample

namespace GivenExample

namespace Sol

/-- The swap involution `(a, b) ↦ (b, a)` on the ring `ℤ × ℤ`, as a `StarRing` structure. -/
@[reducible] def swapStarRing : StarRing (ℤ × ℤ) where
  star := Prod.swap
  star_involutive := fun _ => rfl
  star_mul := fun a b => Prod.ext (mul_comm a.2 b.2) (mul_comm a.1 b.1)
  star_add := fun _ _ => rfl

theorem swapStar_apply (b : ℤ × ℤ) : @star (ℤ × ℤ) swapStarRing.toStar b = (b.2, b.1) := rfl

/-- The hyperbolic form `ψ u v = u.1 * v.2 + u.2 * v.1` on `ℤ × ℤ`. -/
def hyp : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun u v => u.1 * v.2 + u.2 * v.1)
    (fun u₁ u₂ v => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun u v₁ v₂ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem hyp_apply (u v : ℤ × ℤ) : hyp u v = u.1 * v.2 + u.2 * v.1 := rfl

/-- The non-symmetric form `φ u v = u.1 * v.2` on `ℤ × ℤ`. -/
def asym : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun u v => u.1 * v.2)
    (fun u₁ u₂ v => by simp only [Prod.fst_add]; ring)
    (fun c u v => by simp only [Prod.smul_fst, smul_eq_mul]; ring)
    (fun u v₁ v₂ => by simp only [Prod.snd_add]; ring)
    (fun c u v => by simp only [Prod.smul_snd, smul_eq_mul]; ring)

theorem asym_apply (u v : ℤ × ℤ) : asym u v = u.1 * v.2 := rfl

/-- The hyperbolic form is not the zero form. -/
theorem hyp_ne_zero : hyp ≠ 0 := by
  intro h
  have h1 : hyp (1, 0) (0, 1) = 1 := by rw [hyp_apply]; norm_num
  rw [h] at h1
  exact zero_ne_one h1

/-- The hyperbolic form is symmetric. -/
theorem hyp_isSymm : hyp.IsSymm :=
  ⟨fun u v => by rw [hyp_apply, hyp_apply]; ring⟩

/-- The hyperbolic form is balanced for the swap involution. -/
theorem hyp_isBalanced :
    @LinearMap.BilinForm.IsBalanced ℤ (ℤ × ℤ) (ℤ × ℤ) _ _ _ _ swapStarRing _ hyp := by
  intro b u v
  rw [hyp_apply, hyp_apply, swapStar_apply]
  simp only [smul_eq_mul, Prod.fst_mul, Prod.snd_mul]
  ring

/-- The hyperbolic form is balanced hermitian for the swap involution. -/
theorem hyp_isBalancedHermitian :
    @LinearMap.BilinForm.IsBalancedHermitian ℤ (ℤ × ℤ) (ℤ × ℤ) _ _ _ _ swapStarRing _ hyp :=
  @LinearMap.BilinForm.IsBalancedHermitian.mk ℤ (ℤ × ℤ) (ℤ × ℤ) _ _ _ _ swapStarRing _ hyp
    hyp_isSymm hyp_isBalanced

/-- The idempotent `(1, 0)` is not fixed by the swap involution. -/
theorem star_ne : @star (ℤ × ℤ) swapStarRing.toStar (1, 0) ≠ (1, 0) := by
  intro h
  rw [swapStar_apply] at h
  have h1 := congrArg Prod.fst h
  norm_num at h1

/-- `ψ (b • u) v` is not a multiple of `ψ u v` for `b = (1, 0)`, `u = (1, 1)`, `v = (-1, 1)`:
the former is `1`, the latter is `0`. -/
theorem hyp_smul_ne (c : ℤ) :
    hyp (((1, 0) : ℤ × ℤ) • ((1, 1) : ℤ × ℤ)) (-1, 1) ≠ c * hyp (1, 1) (-1, 1) := by
  intro h
  rw [hyp_apply, hyp_apply] at h
  norm_num at h

/-- The form `asym` is not symmetric. -/
theorem asym_not_isSymm : ¬ asym.IsSymm := by
  intro h
  have h1 := h.eq (1, 0) (0, 1)
  rw [asym_apply, asym_apply] at h1
  norm_num at h1

end Sol

theorem solution : GivenExample.target :=
  ⟨⟨ℤ, ℤ × ℤ, ℤ × ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
      Sol.swapStarRing, inferInstance, Sol.hyp, inferInstance, inferInstance, inferInstance,
      Sol.hyp_ne_zero, ⟨(1, 0), (1, 1), (-1, 1), Sol.star_ne, Sol.hyp_smul_ne⟩,
      Sol.hyp_isBalancedHermitian⟩,
    ⟨ℤ, ℤ × ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, Sol.asym, inferInstance, inferInstance, inferInstance,
      fun h => Sol.asym_not_isSymm h.isSymm⟩⟩

end GivenExample

end Given_33f53b73

