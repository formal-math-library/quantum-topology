/-
The faces of the exterior of the trivial plat seen in the exterior of a plat.
-/
import Canon.Lemmas.Braid.PlatExterior.Model

/-!
# Widening the box

The exterior of the trivial plat on `m` places has a narrower box than that of a plat on
`m + 2 * r` places.  A piecewise affine map of the real part carries one box to the other and
fixes all points near the free ends.

## Main definitions

* `Braid.PlatExterior.stretchRe`, `Braid.PlatExterior.stretch`: the map and its homeomorphism of
  the plane.

## Main results

* `Braid.PlatExterior.stretch_mem_box_iff`, `Braid.PlatExterior.stretch_eq_self`: its properties.
-/

noncomputable section

open Set

namespace Braid

namespace PlatExterior

variable {m M : ℕ}

/-- The identity up to `m - 1 / 2`, then affine with `m - 1 / 8` going to `M - 1 / 8`. -/
def stretchRe (m M : ℕ) (x : ℝ) : ℝ :=
  x + max 0 (x - (m - 1 / 2)) * (8 / 3 * ((M : ℝ) - m))

/-- The widening of the real part is strictly increasing. -/
theorem stretchRe_strictMono (h : m ≤ M) : StrictMono (stretchRe m M) := by
  have hc : (0 : ℝ) ≤ 8 / 3 * ((M : ℝ) - m) := by
    have : (m : ℝ) ≤ M := by exact_mod_cast h
    positivity
  exact strictMono_id.add_monotone fun a b hab =>
    mul_le_mul_of_nonneg_right (max_le_max le_rfl (by linarith)) hc

/-- The widening of the real part is onto the reals. -/
theorem stretchRe_surjective (h : m ≤ M) : Function.Surjective (stretchRe m M) := by
  have hc : (0 : ℝ) ≤ 8 / 3 * ((M : ℝ) - m) := by
    have : (m : ℝ) ≤ M := by exact_mod_cast h
    positivity
  intro y
  rcases le_total y ((m : ℝ) - 1 / 2) with hy | hy
  · exact ⟨y, by rw [stretchRe, max_eq_left (sub_nonpos.2 hy), zero_mul, add_zero]⟩
  · refine ⟨(y + ((m : ℝ) - 1 / 2) * (8 / 3 * ((M : ℝ) - m))) / (1 + 8 / 3 * ((M : ℝ) - m)), ?_⟩
    have h1 : (m : ℝ) - 1 / 2 ≤
        (y + ((m : ℝ) - 1 / 2) * (8 / 3 * ((M : ℝ) - m))) / (1 + 8 / 3 * ((M : ℝ) - m)) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    rw [stretchRe, max_eq_right (sub_nonneg.2 h1)]
    generalize hcv : 8 / 3 * ((M : ℝ) - m) = c at hc ⊢
    have : (1 : ℝ) + c ≠ 0 := by positivity
    field_simp
    ring

/-- The real map as a homeomorphism of the plane, the imaginary part staying. -/
def stretch (h : m ≤ M) : ℂ ≃ₜ ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.trans
    (((StrictMono.orderIsoOfSurjective (stretchRe m M) (stretchRe_strictMono h)
      (stretchRe_surjective h)).toHomeomorph.prodCongr (Homeomorph.refl ℝ)).trans
      Complex.equivRealProdCLM.toHomeomorph.symm)

/-- The widening acts on the real part by `stretchRe`. -/
@[simp]
theorem stretch_re (h : m ≤ M) (p : ℂ) : (stretch h p).re = stretchRe m M p.re := by
  rfl

/-- The widening keeps the imaginary part. -/
@[simp]
theorem stretch_im (h : m ≤ M) (p : ℂ) : (stretch h p).im = p.im := by
  rfl

/-- The map fixes the points of real part at most `m - 1 / 2`. -/
theorem stretch_eq_self (h : m ≤ M) {p : ℂ} (hp : p.re ≤ (m : ℝ) - 1 / 2) : stretch h p = p := by
  refine Complex.ext ?_ (stretch_im h p)
  rw [stretch_re, stretchRe, max_eq_left (sub_nonpos.2 hp), zero_mul, add_zero]

/-- The map carries one box onto the other. -/
theorem stretch_mem_box_iff (h : m ≤ M) (hm : 1 ≤ m) (p : ℂ) :
    stretch h p ∈ box M ↔ p ∈ box m := by
  have h1 : stretchRe m M (-1) = -1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [stretchRe, max_eq_left (by linarith), zero_mul, add_zero]
  have h2 : stretchRe m M ((m : ℝ) - 1 / 8) = (M : ℝ) - 1 / 8 := by
    rw [stretchRe, max_eq_right (by linarith)]
    ring
  have hs := stretchRe_strictMono h
  simp only [box, mem_ofPred_eq, mem_Icc, stretch_re, stretch_im]
  conv_lhs => rw [← h1, ← h2]
  rw [hs.le_iff_le, hs.le_iff_le]

end PlatExterior

end Braid
