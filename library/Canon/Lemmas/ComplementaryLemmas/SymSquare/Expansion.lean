import Canon.Lemmas.ComplementaryLemmas.SymSquare.Form
import Canon.Lemmas.ComplementaryLemmas.SymSquare.PrimaryGaussian
import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# The expansion of the cusp form of level 32

## Main results

* `ComplementaryLemmas.CMForm.coeff_qExpansion_form`: the `n`-th coefficient of the form is the sum of the
  primary Gaussian integers of norm `n`.
-/

open scoped GaussianInt

namespace ComplementaryLemmas.Gaussian

/-- A series over the primary numbers, collected by norms. -/
theorem hasSum_primaries {ι : Type*} (e : ι ≃ {x : GaussianInt // IsPrimary x})
    {w : GaussianInt → ℂ} {g : ℕ → ℂ} {S : ℂ}
    (h : HasSum (fun i ↦ w (e i) * g (e i : GaussianInt).norm.natAbs) S) :
    HasSum (fun n ↦ (∑ x ∈ primaries n, w x) * g n) S := by
  let f (x : {x : GaussianInt // IsPrimary x}) : ℂ := w x * g (x : GaussianInt).norm.natAbs
  have h1 : HasSum f S := e.hasSum_iff.1 h
  refine (h1.tsum_fiberwise fun x ↦ (x : GaussianInt).norm.natAbs).congr_fun fun n ↦ ?_
  let E : {x // x ∈ primaries n} ≃
      ((fun x : {x : GaussianInt // IsPrimary x} ↦ (x : GaussianInt).norm.natAbs) ⁻¹' {n}) :=
    { toFun x := ⟨⟨x, (mem_primaries.1 x.2).1⟩, by
        change (x : GaussianInt).norm.natAbs = n
        rw [(mem_primaries.1 x.2).2, Int.natAbs_natCast]⟩
      invFun y := ⟨y.1.1, mem_primaries.2 ⟨y.1.2, by
        have h2 : (y.1.1 : GaussianInt).norm.natAbs = n := y.2
        exact (Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)).symm.trans
          (congrArg Nat.cast h2)⟩⟩
      left_inv x := rfl
      right_inv y := rfl }
  rw [← E.tsum_eq, Finset.sum_mul, ← Finset.tsum_subtype (primaries n) (fun x ↦ w x * g n)]
  refine tsum_congr fun x ↦ ?_
  change w x * g n = w x * g (x : GaussianInt).norm.natAbs
  rw [(mem_primaries.1 x.2).2, Int.natAbs_natCast]

/-- A sum over the primary numbers of a given norm is the sum over their conjugates. -/
theorem sum_primaries_star (n : ℕ) (w : GaussianInt → ℂ) :
    ∑ x ∈ primaries n, w (star x) = ∑ x ∈ primaries n, w x := by
  refine Finset.sum_nbij' star star ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_primaries] at hx ⊢
    exact ⟨hx.1.star, by rw [Zsqrtd.norm_conj, hx.2]⟩
  · intro x hx
    rw [mem_primaries] at hx ⊢
    exact ⟨hx.1.star, by rw [Zsqrtd.norm_conj, hx.2]⟩
  · exact fun x _ ↦ star_star x
  · exact fun x _ ↦ star_star x
  · exact fun x _ ↦ rfl

/-- The sum of the primary numbers of norm `n` is the sum of their real parts. -/
theorem sum_re_primaries (n : ℕ) : ∑ x ∈ primaries n, (x.re : ℂ) = powerSum 1 n := by
  have h := sum_primaries_star n fun x ↦ (x : ℂ) ^ 1
  have h2 : ∑ x ∈ primaries n, (((star x : GaussianInt) : ℂ) ^ 1 + (x : ℂ) ^ 1) =
      ∑ x ∈ primaries n, 2 * (x.re : ℂ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [GaussianInt.toComplex_def, GaussianInt.toComplex_def, Zsqrtd.re_star, Zsqrtd.im_star]
    push_cast
    ring
  rw [Finset.sum_add_distrib, h, ← Finset.mul_sum] at h2
  rw [powerSum]
  linear_combination -h2 / 2

/-- The sum of the squares of the primary numbers of norm `n` is the sum of the real parts of the
squares. -/
theorem sum_re_sq_primaries (n : ℕ) :
    ∑ x ∈ primaries n, ((x.re ^ 2 - x.im ^ 2 : ℤ) : ℂ) = powerSum 2 n := by
  have h := sum_primaries_star n fun x ↦ (x : ℂ) ^ 2
  have h2 : ∑ x ∈ primaries n, (((star x : GaussianInt) : ℂ) ^ 2 + (x : ℂ) ^ 2) =
      ∑ x ∈ primaries n, 2 * ((x.re ^ 2 - x.im ^ 2 : ℤ) : ℂ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [GaussianInt.toComplex_def, GaussianInt.toComplex_def, Zsqrtd.re_star, Zsqrtd.im_star]
    push_cast
    linear_combination 2 * (x.im : ℂ) ^ 2 * Complex.I_sq
  rw [Finset.sum_add_distrib, h, ← Finset.mul_sum] at h2
  rw [powerSum]
  linear_combination -h2 / 2

/-- The primary numbers in the form `±((4n + 1) + 2mi)`, with the sign `(-1)ᵐ`. -/
def ofSigned (p : ℤ × ℤ) : GaussianInt :=
  if Even p.2 then ⟨4 * p.1 + 1, 2 * p.2⟩ else ⟨-(4 * p.1 + 1), -(2 * p.2)⟩

/-- The numbers `ofSigned` are primary. -/
theorem isPrimary_ofSigned (p : ℤ × ℤ) : IsPrimary (ofSigned p) := by
  rw [ofSigned]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    constructor <;> simp only [hm] <;> lia
  · obtain ⟨m, hm⟩ := Int.not_even_iff_odd.1 h
    constructor <;> simp only [hm] <;> lia

/-- Each primary number is written in one way as `±((4n + 1) + 2mi)`. -/
noncomputable def signedEquiv : ℤ × ℤ ≃ {x : GaussianInt // IsPrimary x} :=
  Equiv.ofBijective (fun p ↦ ⟨ofSigned p, isPrimary_ofSigned p⟩) (by
    constructor
    · rintro ⟨n, m⟩ ⟨n', m'⟩ h
      have h1 := congrArg Zsqrtd.re (Subtype.ext_iff.1 h)
      have h2 := congrArg Zsqrtd.im (Subtype.ext_iff.1 h)
      simp only [ofSigned] at h1 h2
      split_ifs at h1 h2 with h3 h4 h4
      · simp only at h1 h2
        rw [show n = n' by lia, show m = m' by lia]
      · simp only at h1 h2
        lia
      · simp only at h1 h2
        lia
      · simp only at h1 h2
        rw [show n = n' by lia, show m = m' by lia]
    · rintro ⟨x, ⟨b, hb⟩, ⟨k, hk⟩⟩
      rcases Int.even_or_odd b with hb' | hb'
      · obtain ⟨c, hc⟩ := hb'
        refine ⟨(k - c, b), Subtype.ext ?_⟩
        simp only [ofSigned, if_pos (show Even b from ⟨c, hc⟩)]
        ext <;> simp only <;> lia
      · have hb2 : ¬ Even (-b) := by rw [even_neg, Int.not_even_iff_odd]; exact hb'
        obtain ⟨c, hc⟩ := hb'
        refine ⟨(c - k, -b), Subtype.ext ?_⟩
        simp only [ofSigned, if_neg hb2]
        ext <;> simp only <;> lia)

/-- The real part of `ofSigned`. -/
theorem re_ofSigned (p : ℤ × ℤ) : ((ofSigned p).re : ℂ) = (4 * p.1 + 1) * (-1) ^ p.2 := by
  rw [ofSigned]
  split_ifs with h
  · rw [h.neg_one_zpow]
    push_cast
    ring
  · rw [(Int.not_even_iff_odd.1 h).neg_one_zpow]
    push_cast
    ring

/-- The norm of `ofSigned`. -/
theorem norm_ofSigned (p : ℤ × ℤ) : (ofSigned p).norm = (4 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2 := by
  rw [ofSigned, norm_eq]
  split_ifs
  · ring
  · ring

/-- The values of `signedEquiv`. -/
theorem coe_signedEquiv (p : ℤ × ℤ) : (signedEquiv p : GaussianInt) = ofSigned p :=
  rfl

end ComplementaryLemmas.Gaussian

namespace ComplementaryLemmas.CMForm

open Complex CongruenceSubgroup Gaussian
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm

/-- The product of two convergent series of complex numbers over the integers. -/
theorem hasSum_mul {f g : ℤ → ℂ} {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ℤ × ℤ ↦ f p.1 * g p.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

/-- The expansion of the form: the `n`-th coefficient is the sum of the primary Gaussian integers of
norm `n`. -/
theorem hasSum_form (τ : ℍ) :
    HasSum (fun n : ℕ ↦ powerSum 1 n • (Function.Periodic.qParam 1 τ) ^ n) (form τ) := by
  have h8 : 0 < (8 * (τ : ℂ)).im := by simpa using τ.im_pos
  have h1 := hasSum_mul (hasSum_thetaOdd h8) (hasSum_thetaFour h8)
  have h2 (p : ℤ × ℤ) : (((signedEquiv p : GaussianInt).re : ℤ) : ℂ) *
      Function.Periodic.qParam 1 τ ^ (signedEquiv p : GaussianInt).norm.natAbs =
        (4 * p.1 + 1 : ℂ) * cexp (π * I * (4 * p.1 + 1) ^ 2 * (8 * τ) / 4) *
          ((-1) ^ p.2 * cexp (π * I * p.2 ^ 2 * (8 * τ))) := by
    have h3 : (((ofSigned p).norm.natAbs : ℕ) : ℂ) = (4 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2 := by
      rw [GaussianInt.natCast_natAbs_norm, norm_ofSigned]
      push_cast
      rfl
    rw [coe_signedEquiv, re_ofSigned, Function.Periodic.qParam, ← Complex.exp_nat_mul, h3,
      mul_mul_mul_comm (4 * p.1 + 1 : ℂ) _ _ (cexp _), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h3 := hasSum_primaries signedEquiv (w := fun x ↦ (x.re : ℂ))
    (g := fun n ↦ Function.Periodic.qParam 1 τ ^ n) (h1.congr_fun h2)
  rw [form_apply]
  refine h3.congr_fun fun n ↦ ?_
  rw [sum_re_primaries, smul_eq_mul]

/-- The coefficients of the form. -/
theorem coeff_qExpansion_form (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 form).coeff n = powerSum 1 n := by
  refine (ModularFormClass.qExpansion_coeff_unique one_pos ?_ hasSum_form n).symm
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem (by rw [Gamma0_mem]; simp [ModularGroup.T])]
  exact AddSubgroup.mem_zmultiples 1

end ComplementaryLemmas.CMForm
