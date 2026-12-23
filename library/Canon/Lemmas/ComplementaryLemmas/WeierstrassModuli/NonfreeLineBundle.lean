import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.RingTheory.PicardGroup

/-!
# A line bundle that is not trivial

The ideal `(2, 1 + √-5)` of `ℤ[√-5]` is invertible and not principal.
-/

noncomputable section

namespace ComplementaryLemmas.NonfreeLineBundle

/-- A square root of `-5` in the complex numbers. -/
def root : { r : ℂ // r * r = ((-5 : ℤ) : ℂ) } :=
  ⟨Complex.I * Real.sqrt 5, by
    rw [mul_mul_mul_comm, Complex.I_mul_I, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num⟩

theorem exists_invertible_not_free : ∃ (L : Type) (_ : AddCommGroup L) (_ : Module (ℤ√(-5)) L),
    Module.Invertible (ℤ√(-5)) L ∧ ¬ Module.Free (ℤ√(-5)) L := by
  let : Algebra (ℤ√(-5)) ℂ := (Zsqrtd.lift root).toAlgebra
  have hinj : Function.Injective (algebraMap (ℤ√(-5)) ℂ) :=
    Zsqrtd.lift_injective root fun n h => by nlinarith [mul_self_nonneg n]
  have : FaithfulSMul (ℤ√(-5)) ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  let w : ℂ := algebraMap (ℤ√(-5)) ℂ ⟨1, 1⟩
  let I : Submodule (ℤ√(-5)) ℂ := Submodule.span _ {2, w}
  let J : Submodule (ℤ√(-5)) ℂ := Submodule.span _ {1, w / 2}
  have hw : w * (w / 2) = algebraMap (ℤ√(-5)) ℂ ⟨-2, 1⟩ := by
    rw [← mul_div_assoc, div_eq_iff two_ne_zero, ← map_mul,
      ← map_ofNat (algebraMap (ℤ√(-5)) ℂ) 2, ← map_mul]
    rfl
  have hIJ : I * J = 1 := by
    refine le_antisymm ?_ (Submodule.one_le.2 ?_)
    · rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨x, rfl | rfl, y, rfl | rfl, rfl⟩
      · exact Submodule.mem_one.2 ⟨2, (map_ofNat _ 2).trans (mul_one _).symm⟩
      · exact Submodule.mem_one.2 ⟨⟨1, 1⟩, (mul_div_cancel₀ _ two_ne_zero).symm⟩
      · exact Submodule.mem_one.2 ⟨⟨1, 1⟩, (mul_one _).symm⟩
      · exact Submodule.mem_one.2 ⟨⟨-2, 1⟩, hw.symm⟩
    · have h : (1 : ℂ) = w * 1 - w * (w / 2) - 2 * 1 := by
        rw [hw, mul_one, mul_one, ← map_ofNat (algebraMap (ℤ√(-5)) ℂ) 2, ← map_sub, ← map_sub,
          ← map_one (algebraMap (ℤ√(-5)) ℂ)]
        rfl
      have h1 : w ∈ I := Submodule.subset_span (by simp)
      have h2 : 2 ∈ I := Submodule.subset_span (by simp)
      have h3 : 1 ∈ J := Submodule.subset_span (by simp)
      have h4 : w / 2 ∈ J := Submodule.subset_span (by simp)
      exact h ▸ sub_mem (sub_mem (Submodule.mul_mem_mul h1 h3) (Submodule.mul_mem_mul h1 h4))
        (Submodule.mul_mem_mul h2 h3)
  let u : (Submodule (ℤ√(-5)) ℂ)ˣ := ⟨I, J, hIJ, (mul_comm _ _).trans hIJ⟩
  have hI : Module.Invertible (ℤ√(-5)) I := .left (Submodule.tensorInvEquiv u)
  refine ⟨I, inferInstance, inferInstance, hI, fun h => ?_⟩
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1 h
  have hpar : ∀ x ∈ I, ∃ z : ℤ√(-5), Even (z.re - z.im) ∧ algebraMap (ℤ√(-5)) ℂ z = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain rfl | rfl := hx
      · exact ⟨2, by decide, map_ofNat _ 2⟩
      · exact ⟨_, by decide, rfl⟩
    | zero => exact ⟨0, by decide, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, by simpa [add_sub_add_comm] using ha.add hb, map_add _ _ _⟩
    | smul r x _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      refine ⟨r * a, ?_, by rw [map_mul, Algebra.smul_def]⟩
      have h : (r * a).re - (r * a).im =
          (r.re - r.im) * (a.re - a.im) - 2 * (3 * r.im * a.im) := by
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
        ring
      exact h ▸ (ha.mul_left _).sub (even_two_mul _)
  obtain ⟨z, hz, hzx⟩ := hpar _ (e.symm 1).2
  have hgen (y : ℤ√(-5)) (hy : algebraMap (ℤ√(-5)) ℂ y ∈ I) : z ∣ y := by
    refine ⟨e ⟨_, hy⟩, hinj ?_⟩
    rw [map_mul, hzx, mul_comm, ← Algebra.smul_def, ← Submodule.coe_smul, ← map_smul, smul_eq_mul,
      mul_one, e.symm_apply_apply]
  have h4 := map_dvd Zsqrtd.normMonoidHom (hgen 2 (Submodule.subset_span (.inl (map_ofNat _ 2))))
  have h6 := map_dvd Zsqrtd.normMonoidHom (hgen ⟨1, 1⟩ (Submodule.subset_span (.inr rfl)))
  have h2 : z.re * z.re - -5 * z.im * z.im ∣ 2 := dvd_sub h6 h4
  have hle := Int.le_of_dvd two_pos h2
  have him : z.im = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  have hre : z.re ≤ 1 ∧ -1 ≤ z.re := ⟨by nlinarith, by nlinarith⟩
  rw [him] at h2 hz
  obtain h | h | h : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by omega
  all_goals rw [h] at h2 hz; revert h2 hz; decide

end ComplementaryLemmas.NonfreeLineBundle
