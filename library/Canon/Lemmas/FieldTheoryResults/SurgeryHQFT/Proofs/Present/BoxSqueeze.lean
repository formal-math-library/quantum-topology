/-
The squeeze across the page of a slab about the coupons.
-/
import Canon.Lemmas.Analysis.FibrewiseInverse
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Configuration
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.Drawing

/-!
# Squeezing a slab across the page

A shear of space along the second axis makes a slab about a rectangle of the first page thin, so
that a height in it is the tangent of a small angle about the axis, times the first coordinate.
Lines along the second axis stay lines and keep their direction.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_shear_isotopy`: isotopies of space by shears.
* `FieldTheoryResults.SurgeryHQFT.exists_squeeze`: the squeeze.
-/

open Set Function Filter
open IsotopyExtension FieldTheoryResults.Orbifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- **Shears along the second axis**: heights that depend smoothly on the time, the first and the
second coordinate, increase in the second one and are the identity far out give an isotopy of
space. -/
theorem exists_shear_isotopy {h : ℝ × ℝ × ℝ → ℝ} (hs : ContDiff ℝ ∞ h)
    (h0 : ∀ x y, h (0, x, y) = y) (hd : ∀ u x y, 0 < deriv (fun y => h (u, x, y)) y) {M : ℝ}
    (hM : ∀ u x y, M ≤ |y| → h (u, x, y) = y) :
    ∃ H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsAmbientIsotopyRel ∅ H ∧ ∀ u p, H u p = !₂[p 0, h (u, p 0, p 1), p 2] := by
  refine ⟨fun u p => !₂[p 0, h (u, p 0, p 1), p 2], ⟨?_, fun p => ?_, fun u => ⟨?_, by simp,
    mapsTo_empty _ _, fun p _ => notMem_empty _⟩⟩, fun _ _ => rfl⟩
  · rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp <;> fun_prop
  · ext i
    fin_cases i <;> simp [h0]
  have hsurj : ∀ x, Surjective fun y => h (u, x, y) := fun x w => by
    have hc : Continuous fun y => h (u, x, y) := hs.continuous.comp (by fun_prop)
    set N := max (max M |w|) 0
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc
      (show -N ≤ N by linarith [le_max_right (max M |w|) 0]) hc.continuousOn
      (show w ∈ Icc (h (u, x, -N)) (h (u, x, N)) by
        have h1 : M ≤ |N| := le_trans (le_max_left _ _) ((le_max_left _ _).trans (le_abs_self N))
        have h2 : |w| ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
        rw [hM u x N h1, hM u x (-N) (by rwa [abs_neg])]
        exact ⟨by linarith [neg_abs_le w], (le_abs_self w).trans h2⟩)
    exact ⟨y, hy⟩
  obtain ⟨G, hG, hGh, hhG⟩ := Real.exists_contDiff_fibrewise_inverse (P := ℝ)
    (f := fun p => h (u, p.1, p.2)) (by fun_prop) (hd u) hsurj
  refine ⟨fun p => !₂[p 0, G (p 0, p 1), p 2], ?_, fun p => ?_, fun p => ?_⟩
  · rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp <;> fun_prop
  · ext i
    fin_cases i <;> simp [hGh]
  · ext i
    fin_cases i <;> simp [hhG]

/-- The tangent of the double of the angle with the tangent `tan (π y / 8b) / μ`. -/
def squeezeHeight (b μ y : ℝ) : ℝ :=
  2 * (Real.tan (Real.pi / (8 * b) * y) / μ) / (1 - (Real.tan (Real.pi / (8 * b) * y) / μ) ^ 2)

/-- Up to three quarters of the width the height is smooth, increases and is small. -/
theorem squeezeHeight_facts {b μ y : ℝ} (hb : 0 < b) (hμ : 3 ≤ μ) (hy : |y| ≤ 3 * b / 2) :
    ContDiffAt ℝ ∞ (squeezeHeight b μ) y ∧ 0 < deriv (squeezeHeight b μ) y ∧
      μ * |squeezeHeight b μ y| ≤ 6 * (Real.pi / (8 * b)) * |y| := by
  have hμ0 : (0 : ℝ) < μ := by linarith
  set a := Real.pi / (8 * b) with ha
  have ha0 : 0 < a := by positivity
  have hs : |a * y| ≤ 3 / 5 := by
    rw [abs_mul, abs_of_pos ha0]
    calc a * |y| ≤ a * (3 * b / 2) := mul_le_mul_of_nonneg_left hy ha0.le
      _ = 3 * Real.pi / 16 := by rw [ha]; field_simp; ring
      _ ≤ 3 / 5 := by linarith [Real.pi_lt_d2]
  have hcos : 4 / 5 ≤ Real.cos (a * y) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := a * y)
    have h2 : (a * y) ^ 2 ≤ (3 / 5) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    linarith
  have htan : |Real.tan (a * y)| ≤ 5 / 4 * |a * y| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos (by linarith : 0 < Real.cos (a * y)),
      div_le_iff₀ (by linarith)]
    nlinarith [Real.abs_sin_le_abs (x := a * y), abs_nonneg (a * y)]
  set q := Real.tan (a * y) / μ with hqdef
  have hq : μ * |q| ≤ 5 / 4 * |a * y| := by
    rwa [hqdef, abs_div, abs_of_pos hμ0, mul_div_cancel₀ _ hμ0.ne']
  have hq' : |q| ≤ 1 / 4 := by nlinarith [abs_nonneg q]
  have hq1 : 1 / 2 ≤ 1 - q ^ 2 := by nlinarith [sq_abs q, abs_nonneg q]
  have hc0 : Real.cos (a * y) ≠ 0 := by linarith
  have htd : ContDiffAt ℝ ∞ (fun y => Real.tan (a * y) / μ) y :=
    ((Real.contDiffAt_tan.2 hc0).comp y (contDiffAt_const.mul contDiffAt_id)).div_const μ
  refine ⟨(contDiffAt_const.mul htd).div (contDiffAt_const.sub (htd.pow 2))
    (by linarith : 1 - q ^ 2 ≠ 0), ?_, ?_⟩
  · have h1 : HasDerivAt (fun y => Real.tan (a * y) / μ)
        (1 / Real.cos (a * y) ^ 2 * a / μ) y :=
      ((Real.hasDerivAt_tan hc0).comp y (by simpa using (hasDerivAt_id y).const_mul a)).div_const μ
    have h2 := ((h1.const_mul 2).div ((h1.pow 2).const_sub 1) (by linarith : 1 - q ^ 2 ≠ 0))
    rw [show squeezeHeight b μ = fun y => 2 * (Real.tan (a * y) / μ) /
      (1 - (Real.tan (a * y) / μ) ^ 2) from rfl]
    rw [(show HasDerivAt (fun y => 2 * (Real.tan (a * y) / μ) /
      (1 - (Real.tan (a * y) / μ) ^ 2)) _ y from h2).deriv]
    simp only [Pi.pow_apply]
    refine div_pos ?_ (pow_pos (by linarith) 2)
    set q' := 1 / Real.cos (a * y) ^ 2 * a / μ
    have hq'0 : 0 < q' := by positivity
    rw [← hqdef]
    norm_num
    nlinarith [mul_pos hq'0 (show (0 : ℝ) < 1 + q ^ 2 by positivity)]
  · show μ * |2 * q / (1 - q ^ 2)| ≤ _
    rw [abs_div, abs_mul, abs_two, abs_of_pos (by linarith : 0 < 1 - q ^ 2), ← mul_div_assoc,
      div_le_iff₀ (by linarith)]
    rw [abs_mul, abs_of_pos ha0] at hq
    nlinarith [mul_nonneg ha0.le (abs_nonneg y)]

/-- **The squeeze.**  For large `μ` an isotopy of space gives a point `(r, y, z)` of the slab
about the coupons the height `r tan (2 arctan (tan (π y / 8b) / μ))`, and keeps the lines along
the second axis in the thinner slab. -/
theorem exists_squeeze {n g : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {b d : ℝ} (hb : 0 < b) (hbd : b < d)
    (hL : ∀ i t, L i t ∈ pageSlab g d →
      L i t 2 = 0 ∧ (∃ j : Fin g, L i t 0 = (g : ℝ) + 1 / 2 - (j : ℕ)) ∧ 0 < deriv (L i) t 1) :
    ∃ μ₀ : ℝ, ∀ μ, μ₀ ≤ μ → ∃ (H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      IsAmbientIsotopyRel ∅ H ∧ (∀ i t, H 1 (L i t) = L' i t) ∧
      (∀ i t, L' i t ∈ pageSlab g (d / 2) →
        L' i t 2 = 0 ∧ (∃ j : Fin g, L' i t 0 = (g : ℝ) + 1 / 2 - (j : ℕ)) ∧
          0 < deriv (L' i) t 1) ∧
      ∀ y : EuclideanSpace ℝ (Fin 3), y 0 ∈ Icc (1 : ℝ) ((g : ℝ) + 1) →
        |y 1| ≤ min (5 * b / 4) ((b + d) / 2) → |y 2| ≤ 1 / 2 →
          H 1 y = !₂[y 0, y 0 * (2 * (Real.tan (Real.pi / (8 * b) * y 1) / μ) /
            (1 - (Real.tan (Real.pi / (8 * b) * y 1) / μ) ^ 2)), y 2] := by
  have hd : 0 < d := hb.trans hbd
  set a := Real.pi / (8 * b) with ha
  have ha0 : 0 < a := by positivity
  set m := min (5 * b / 4) ((b + d) / 2) with hm
  set m' := m + min ((d - m) / 2) (b / 4) with hm'
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have hmd : m < d := (min_le_right _ _).trans_lt (by linarith)
  have hmm' : m < m' := lt_add_of_pos_right _ (lt_min (by linarith) (by linarith))
  have hm'd : m' < d := by
    have := min_le_left ((d - m) / 2) (b / 4)
    linarith
  have hm'b : m' ≤ 3 * b / 2 := by
    have := min_le_right ((d - m) / 2) (b / 4)
    have := min_le_left (5 * b / 4) ((b + d) / 2)
    linarith
  refine ⟨3 + 6 * a * ((g : ℝ) + 2), fun μ hμ => ?_⟩
  have hμ3 : 3 ≤ μ := by nlinarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
  set Δ := m' ^ 2 - m ^ 2 with hΔdef
  have hΔ : 0 < Δ := by nlinarith
  set β : ℝ → ℝ := fun y => Real.smoothTransition ((m' ^ 2 - y ^ 2) / Δ) with hβdef
  set ζ : ℝ → ℝ := fun x =>
    Real.smoothTransition (2 * x - 1) * Real.smoothTransition (2 * ((g : ℝ) + 3 / 2 - x)) with hζdef
  have hβ : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  have hζ : ContDiff ℝ ∞ ζ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  have hβ0 : ∀ y, m' ≤ |y| → β y = 0 := fun y hy =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [sq_abs y, hm0.trans hmm']) hΔ.le)
  set F := squeezeHeight b μ
  have hΦ : ContDiff ℝ ∞ fun y => β y * F y := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    rcases le_or_gt |y| m' with hy | hy
    · exact hβ.contDiffAt.mul (squeezeHeight_facts hb hμ3 (hy.trans hm'b)).1
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
      rw [hβ0 z (le_of_lt hz), zero_mul]
  set h : ℝ × ℝ × ℝ → ℝ := fun p => p.2.2 + Real.smoothTransition p.1 *
    (ζ p.2.1 * (p.2.1 * (β p.2.2 * F p.2.2) - β p.2.2 * p.2.2)) with hh
  have hfar : ∀ u x y, m' ≤ |y| → h (u, x, y) = y := fun u x y hy => by simp [hh, hβ0 y hy]
  have hhs : ContDiff ℝ ∞ h := by
    have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
    have hy : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
    exact hy.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hζ.comp hx).mul ((hx.mul (hΦ.comp hy)).sub ((hβ.comp hy).mul hy))))
  have hhd : ∀ u x y, 0 < deriv (fun y => h (u, x, y)) y := fun u x y => by
    rcases lt_or_ge m' |y| with hy | hy
    · have he : (fun y => h (u, x, y)) =ᶠ[𝓝 y] id := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
        exact hfar u x z (le_of_lt hz)
      rw [he.deriv_eq, deriv_id]
      exact one_pos
    obtain ⟨hFs, hFd, hFb⟩ := squeezeHeight_facts hb hμ3 (hy.trans hm'b)
    set k := Real.smoothTransition u * ζ x with hk
    have hk0 : 0 ≤ k := mul_nonneg (Real.smoothTransition.nonneg _)
      (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    have hk1 : k ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
      (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
      (mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _))
    have hβ' : HasDerivAt β (deriv Real.smoothTransition ((m' ^ 2 - y ^ 2) / Δ) *
        (-(2 * y) / Δ)) y := by
      have h1 : HasDerivAt (fun y => (m' ^ 2 - y ^ 2) / Δ) (-(2 * y) / Δ) y := by
        simpa using ((hasDerivAt_pow 2 y).const_sub (m' ^ 2)).div_const Δ
      exact (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)) _).hasDerivAt.comp
        y h1
    set σ := deriv Real.smoothTransition ((m' ^ 2 - y ^ 2) / Δ)
    have hσ : 0 ≤ σ := Real.smoothTransition.monotone.deriv_nonneg
    have hF' := (hFs.differentiableAt (by simp)).hasDerivAt
    have hder : HasDerivAt (fun y => h (u, x, y))
        ((1 - k * β y) + k * β y * (x * deriv F y) +
          k * (σ * (-(2 * y) / Δ)) * (x * F y - y)) y := by
      have h2 := ((((hβ'.mul hF').const_mul x).sub (hβ'.mul (hasDerivAt_id y))).const_mul k)
      refine (((hasDerivAt_id y).add h2).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_))
        |>.congr_deriv ?_
      · simp only [hh, hk, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id]
        ring
      · simp only [id]
        ring
    rw [hder.deriv]
    rcases hk0.eq_or_lt with e | hkpos
    · rw [← e]
      norm_num
    have hx : 1 / 2 < x ∧ x < (g : ℝ) + 3 / 2 := by
      refine ⟨lt_of_not_ge fun hc => hkpos.ne' ?_, lt_of_not_ge fun hc => hkpos.ne' ?_⟩
      · simp [hk, hζdef, Real.smoothTransition.zero_of_nonpos (show 2 * x - 1 ≤ 0 by linarith)]
      · simp [hk, hζdef, Real.smoothTransition.zero_of_nonpos
          (show 2 * ((g : ℝ) + 3 / 2 - x) ≤ 0 by linarith)]
    have hxF : |x * F y| ≤ |y| := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < x)]
      refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < μ by linarith)
      calc μ * (x * |F y|) = x * (μ * |F y|) := by ring
        _ ≤ x * (6 * a * |y|) := mul_le_mul_of_nonneg_left hFb (by linarith)
        _ ≤ μ * |y| := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg y)
    have hlast : 0 ≤ σ * (-(2 * y) / Δ) * (x * F y - y) := by
      have h1 : 0 ≤ y * (y - x * F y) := by
        nlinarith [le_abs_self (y * (x * F y)), abs_mul y (x * F y), sq_abs y, abs_nonneg y]
      rw [show σ * (-(2 * y) / Δ) * (x * F y - y) = σ * (2 / Δ) * (y * (y - x * F y)) by ring]
      exact mul_nonneg (mul_nonneg hσ (by positivity)) h1
    have hβ01 : 0 ≤ β y ∧ β y ≤ 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hkβ : k * β y ≤ 1 := mul_le_one₀ hk1 hβ01.1 hβ01.2
    have hxd : 0 < x * deriv F y := mul_pos (by linarith) hFd
    have hlast' : 0 ≤ k * (σ * (-(2 * y) / Δ)) * (x * F y - y) := by
      rw [mul_assoc k]
      exact mul_nonneg hk0 hlast
    rcases hkβ.eq_or_lt with e | e
    · rw [e]
      linarith
    · nlinarith [mul_nonneg (mul_nonneg hk0 hβ01.1) hxd.le]
  obtain ⟨H, hH, hHp⟩ := exists_shear_isotopy hhs (fun x y => by simp [hh]) hhd hfar
  obtain ⟨D, hD⟩ := exists_diffeomorph_of_isotopy hH
  refine ⟨H, L.mapDiffeo D, hH, fun i t => by rw [Knot.Link.mapDiffeo_apply, hD], fun i t ht => ?_,
    fun y hy₀ hy₁ _ => ?_⟩
  · have hLD : ∀ s, L.mapDiffeo D i s = !₂[L i s 0, h (1, L i s 0, L i s 1), L i s 2] := fun s => by
      rw [Knot.Link.mapDiffeo_apply, hD, hHp]
    rw [hLD] at ht
    obtain ⟨⟨h₀, h₀'⟩, h₁, h₂⟩ := ht
    simp at h₀ h₀' h₁ h₂
    have hy : |L i t 1| < d := by
      rcases lt_or_ge |L i t 1| m' with hy | hy
      · linarith
      · rw [hfar _ _ _ hy] at h₁
        linarith
    set U : Set (EuclideanSpace ℝ (Fin 3)) :=
      {p | (1 - d < p 0 ∧ p 0 < (g : ℝ) + 1 + d) ∧ |p 1| < d ∧ |p 2| < 1 / 2 + d}
    have hp : ∀ k, Continuous fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k => by fun_prop
    have hU : IsOpen U := ((isOpen_lt continuous_const (hp 0)).inter
      (isOpen_lt (hp 0) continuous_const)).inter ((isOpen_lt (hp 1).abs continuous_const).inter
        (isOpen_lt (hp 2).abs continuous_const))
    have htU : L i t ∈ U := ⟨⟨by linarith, by linarith⟩, hy, by linarith⟩
    have hslab : ∀ p ∈ U, p ∈ pageSlab g d := fun p hp =>
      ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2.1.le, hp.2.2.le⟩
    obtain ⟨hz, ⟨j, hj⟩, hpos⟩ := hL i t (hslab _ htU)
    have hLc : Continuous (L i) := (L.contDiff i).continuous
    have hev : ∀ᶠ s in 𝓝 t, L i s 0 = L i t 0 := by
      filter_upwards [(hU.preimage hLc).mem_nhds htU, ((isOpen_lt (f := fun s => |L i s 0 - L i t 0|)
        (g := fun _ => (1 : ℝ)) (by fun_prop) continuous_const).mem_nhds (by simp :
          |L i t 0 - L i t 0| < (1 : ℝ)))] with s hs hs'
      obtain ⟨-, ⟨j', hj'⟩, -⟩ := hL i s (hslab _ hs)
      change |L i s 0 - L i t 0| < (1 : ℝ) at hs'
      rw [hj, hj', abs_lt] at hs'
      have h₁ : ((j' : ℕ) : ℝ) < (j : ℕ) + 1 := by linarith
      have h₂ : ((j : ℕ) : ℝ) < (j' : ℕ) + 1 := by linarith
      have h₁' : (j' : ℕ) < (j : ℕ) + 1 := by exact_mod_cast h₁
      have h₂' : (j : ℕ) < (j' : ℕ) + 1 := by exact_mod_cast h₂
      rw [hj, hj', show (j' : ℕ) = (j : ℕ) by omega]
    refine ⟨by rw [hLD]; simpa using hz, ⟨j, by rw [hLD]; simpa using hj⟩, ?_⟩
    have hL₁ : HasDerivAt (fun s => L i s 1) (deriv (L i) t 1) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
        ((L.contDiff i).differentiable (by simp) t).hasDerivAt
    have hh₁ : HasDerivAt (fun y => h (1, L i t 0, y))
        (deriv (fun y => h (1, L i t 0, y)) (L i t 1)) (L i t 1) :=
      ((hhs.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
        (by simp) _).hasDerivAt
    have h3 : HasDerivAt (fun s => L.mapDiffeo D i s 1)
        (deriv (fun y => h (1, L i t 0, y)) (L i t 1) * deriv (L i) t 1) t := by
      refine (hh₁.comp t hL₁).congr_of_eventuallyEq ?_
      filter_upwards [hev] with s hs
      rw [hLD]
      simp [hs]
    have h4 : HasDerivAt (fun s => L.mapDiffeo D i s 1) (deriv (L.mapDiffeo D i) t 1) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
        (((L.mapDiffeo D).contDiff i).differentiable (by simp) t).hasDerivAt
    rw [h4.unique h3]
    exact mul_pos (hhd _ _ _) hpos
  · have hβ1 : β (y 1) = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hΔ).2 (by
      rw [hΔdef, ← sq_abs (y 1)]
      nlinarith [abs_nonneg (y 1)]))
    have hζ1 : ζ (y 0) = 1 := by
      simp [hζdef, Real.smoothTransition.one_of_one_le, show 1 ≤ 2 * y 0 - 1 by linarith [hy₀.1],
        show 1 ≤ 2 * ((g : ℝ) + 3 / 2 - y 0) by linarith [hy₀.2]]
    rw [hHp]
    simp [hh, hβ1, hζ1, F, squeezeHeight, ha]

end FieldTheoryResults.SurgeryHQFT

end
