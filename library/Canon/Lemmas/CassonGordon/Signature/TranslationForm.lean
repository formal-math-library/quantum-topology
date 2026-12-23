/-
The signature of a rational form invariant under the translations of a finite abelian group.
-/
import Canon.Lemmas.CassonGordon.Signature.SignatureOn
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The signature of a translation invariant form

If a symmetric rational form has on the images of the points of a finite abelian group a Gram
matrix `k (y - x)`, then its signature on their span is the sum of the signs of the Fourier
values of `k`: for a character `ψ` the real vector `re ψ + im ψ` is an eigenvector.

## Main results

* `LinearMap.BilinForm.signatureOn_range_of_translation`.
-/

open Finset Module QuadraticMap

noncomputable section

namespace LinearMap.BilinForm

variable {I : Type*} [AddCommGroup I] [Fintype I]

/-- The real vector of a character. -/
def characterVector (ψ : AddChar I ℂ) : I → ℝ := fun x => (ψ x).re + (ψ x).im

/-- The sum of the values of a product of characters is real. -/
theorem im_sum_addChar (ψ : AddChar I ℂ) : (∑ x, ψ x).im = 0 := by
  classical
  rw [AddChar.sum_eq_ite]
  split_ifs <;> simp

/-- The vectors of two characters have inner product `|I|` or zero. -/
theorem sum_characterVector_mul [DecidableEq (AddChar I ℂ)] (ψ φ : AddChar I ℂ) :
    ∑ x, characterVector ψ x * characterVector φ x = if ψ = φ then (Fintype.card I : ℝ) else 0 := by
  classical
  have key : ∀ x, characterVector ψ x * characterVector φ x =
      ((ψ * φ⁻¹) x).re + ((ψ * φ) x).im := fun x => by
    rw [AddChar.mul_apply, AddChar.mul_apply, AddChar.inv_apply, AddChar.map_neg_eq_conj]
    simp [characterVector, Complex.mul_re, Complex.mul_im]
    ring
  simp only [key, sum_add_distrib]
  have h : ψ * φ⁻¹ = 0 ↔ ψ = φ := mul_inv_eq_one
  rw [← Complex.re_sum, ← Complex.im_sum, im_sum_addChar, add_zero, AddChar.sum_eq_ite,
    if_congr h rfl rfl]
  split_ifs <;> simp

/-- The vector of a character is an eigenvector of an even translation invariant matrix. -/
theorem sum_mul_characterVector {k : I → ℝ} (hk : ∀ z, k (-z) = k z) (ψ : AddChar I ℂ) (x : I) :
    ∑ y, k (y - x) * characterVector ψ y =
      (∑ z, (k z : ℂ) * ψ z).re * characterVector ψ x := by
  have him : (∑ z, (k z : ℂ) * ψ z).im = 0 := by
    have h : ∑ z, k z * (ψ z).im = ∑ z, -(k z * (ψ z).im) :=
      Fintype.sum_equiv (Equiv.neg I) _ _ fun z => by
        simp [hk, AddChar.map_neg_eq_conj]
    rw [sum_neg_distrib] at h
    simp only [Complex.im_sum, Complex.im_ofReal_mul]
    linarith
  have hmove : ∑ y, (k (y - x) : ℂ) * ψ y = (∑ z, (k z : ℂ) * ψ z) * ψ x := by
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => ?_
    rw [Equiv.subRight_apply, mul_assoc, ← AddChar.map_add_eq_mul, sub_add_cancel]
  have h1 := congrArg Complex.re hmove
  have h2 := congrArg Complex.im hmove
  simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.mul_re (∑ z, (k z : ℂ) * ψ z), Complex.mul_im (∑ z, (k z : ℂ) * ψ z), him,
    zero_mul, sub_zero, add_zero] at h1 h2
  simp only [characterVector, mul_add, sum_add_distrib, h1, h2, Complex.re_sum,
    Complex.re_ofReal_mul]

/-- **The signature of a translation invariant form** is the sum of the signs of its Fourier
values. -/
theorem signatureOn_range_of_translation {H : Type*} [AddCommGroup H] [Module ℚ H]
    [FiniteDimensional ℚ H] {B : LinearMap.BilinForm ℚ H} (hB : B.IsSymm) (p : (I → ℚ) →ₗ[ℚ] H)
    [DecidableEq I] {k : I → ℚ}
    (h : ∀ x y, B (p (Pi.single x 1)) (p (Pi.single y 1)) = k (y - x))
    {J : Type*} [Fintype J] (ψ : J → AddChar I ℂ) (hψ : Function.Injective ψ)
    (hcard : Fintype.card J = Fintype.card I) :
    B.signatureOn (LinearMap.range p) =
      ∑ s, ((SignType.sign (∑ z, (k z : ℂ) * ψ s z).re : SignType) : ℤ) := by
  classical
  let B' : LinearMap.BilinForm ℚ (I → ℚ) := B.compl₁₂ p p
  rw [signatureOn_eq_of_pullback B B' (p := p) (p' := LinearMap.id) rfl LinearMap.range_id
    fun x => rfl]
  let R : LinearMap.BilinForm ℝ (I → ℝ) :=
    Matrix.toBilin' (Matrix.of fun x y => (k (y - x) : ℝ))
  have hk : ∀ z, k (-z) = k z := fun z => by
    rw [← zero_sub, ← h, hB.eq, h, sub_zero]
  have hR : ∀ f g : I → ℝ, R f g = ∑ x, f x * ∑ y, (k (y - x) : ℝ) * g y := fun f g => by
    simp only [R, Matrix.toBilin'_apply, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  have hRs : R.IsSymm := ⟨fun f g => by
    simp only [hR, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← hk, neg_sub]
    ring⟩
  let up : (I → ℚ) →+ (I → ℝ) :=
    (Rat.castHom ℝ).toAddMonoidHom.compLeft I
  have hup : ∀ f x, up f x = (f x : ℝ) := fun f x => rfl
  have hB' : ∀ f, R (up f) (up f) = (B' f f : ℝ) := fun f => by
    have hf : p f = ∑ x, f x • p (Pi.single x 1) := by
      conv_lhs => rw [← Finset.univ_sum_single f, map_sum]
      exact sum_congr rfl fun x _ => by
        rw [← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
    show _ = ((B (p f) (p f) : ℚ) : ℝ)
    conv_rhs => rw [hf]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, h,
      hR, hup, Finset.mul_sum]
    push_cast
    rw [Finset.sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  -- the real form has the inertia of the rational one
  have htop : R.signatureOn ⊤ = B'.signatureOn ⊤ := by
    let F : (⊤ : Submodule ℚ (I → ℚ)) →+ (⊤ : Submodule ℝ (I → ℝ)) :=
      { toFun := fun f => ⟨up f.1, Submodule.mem_top⟩
        map_zero' := Subtype.ext (map_zero up)
        map_add' := fun f g => Subtype.ext (map_add up f.1 g.1) }
    have hspan : ∀ y, y ∈ Submodule.span ℝ (Set.range F) := fun y => by
      have hy : y = ∑ x, y.1 x • F ⟨Pi.single x 1, Submodule.mem_top⟩ := by
        refine Subtype.ext (funext fun z => ?_)
        simp [F, hup, Pi.single_apply, Finset.sum_apply, apply_ite (Rat.cast : ℚ → ℝ)]
      rw [hy]
      exact Submodule.sum_mem _ fun x _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    obtain ⟨hp, hn⟩ := QuadraticForm.sigPos_eq_of_ratSpan
      (B'.toQuadraticMap.restrict (⊤ : Submodule ℚ (I → ℚ))) F
      (Q := R.toQuadraticMap.restrict ⊤)
      (fun r f => Subtype.ext (funext fun x => by simp [F, hup])) (fun f => hB' f.1)
      fun y => ⟨y, hspan y, by rw [sub_self]; exact Submodule.zero_mem _⟩
    rw [signatureOn, signatureOn, hp, hn]
  rw [← htop]
  -- the vectors of the characters form an orthogonal basis
  let v : J → I → ℝ := fun s => characterVector (ψ s)
  have hvv : ∀ s t, ∑ x, v s x * v t x = if s = t then (Fintype.card I : ℝ) else 0 := fun s t => by
    rw [sum_characterVector_mul]
    simp [hψ.eq_iff]
  have hcI : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 Fintype.card_pos
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have h0 : ∑ x, v s x * (∑ t, c t • v t) x = 0 := by rw [hc]; simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at h0
    rw [Finset.sum_comm] at h0
    simp only [mul_left_comm _ (c _), ← Finset.mul_sum, hvv, mul_ite, mul_zero,
      Finset.sum_ite_eq, mem_univ, if_true] at h0
    exact (mul_eq_zero.1 h0).resolve_right hcI.ne'
  have : Nonempty J := Fintype.card_pos_iff.1 (hcard ▸ Fintype.card_pos)
  let bJ := basisOfLinearIndependentOfCardEqFinrank hli
    (hcard.trans (Module.finrank_fintype_fun_eq_card ℝ).symm)
  have hRv : ∀ s t, R (v s) (v t) = (∑ z, (k z : ℂ) * ψ t z).re *
      if s = t then (Fintype.card I : ℝ) else 0 := fun s t => by
    rw [hR, ← hvv, Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have := sum_mul_characterVector (k := fun z => (k z : ℝ)) (fun z => by simp [hk]) (ψ t) x
    simp only [Complex.ofReal_ratCast] at this
    rw [this]
    ring
  rw [signatureOn_eq_sum_sign R hRs (fun s => ⟨v s, Submodule.mem_top⟩)
    (fun s t hst => (hRv s t).trans (by rw [if_neg hst, mul_zero]))
    fun y => ⟨fun s => bJ.repr y.1 s, Subtype.ext (by
      rw [Submodule.coe_sum]
      conv_rhs => rw [← bJ.sum_repr y.1]
      simp [bJ, coe_basisOfLinearIndependentOfCardEqFinrank])⟩]
  refine sum_congr rfl fun s _ => ?_
  rw [hRv, if_pos rfl, sign_mul, sign_pos hcI, mul_one]

end LinearMap.BilinForm
