/-
Terms of equations on a punctured surface: sums, moved vectors, extensions.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.FullTerm

/-!
# Calculus of terms

On a punctured surface with a vector field `Y` without zeros we consider the equations
`df(Y) + i df(i Y) = R (z, f(z), df(Y), df(i Y))`.  A term `R` with bounded derivatives can be
changed far from a given family of vectors, so that it is linear there.

## Main results

* `EmbeddedContact.IsFullTerm.extend`: terms that are linear far away.
* `EmbeddedContact.IsNearTerm.add`: sums of vectors near those of a linear equation.
-/

universe u

open Complex FarFloer.Taubes FloerAnalysis Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ}

section Calculus

variable {K K' ε ε' : ℝ} {R R' : v.Domain → ℂ × ℂ × ℂ → ℂ}

/-- Terms with a larger slope. -/
theorem IsFullTerm.mono_slope (h : IsFullTerm v Y K ε R) (hε : ε ≤ ε') : IsFullTerm v Y K ε' R :=
  { h with
    norm_fderiv_snd_le := fun z q P hz =>
      (h.norm_fderiv_snd_le z q P hz).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg P)) }

/-- The term of a fixed vector is differentiable. -/
theorem IsFullTerm.mdifferentiableAt [T1Space v.Domain] (h : IsFullTerm v Y K ε R) {z : v.Domain}
    (hz : z ∈ v.interior) (q : ℂ × ℂ × ℂ) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => R z q) z :=
  ((h.contMDiffOn.contMDiffAt ((isOpen_punctured.prod isOpen_univ).mem_nhds
    ⟨hz, mem_univ q⟩)).comp z (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)

/-- The sum of two terms. -/
theorem IsFullTerm.add [T1Space v.Domain] (h : IsFullTerm v Y K ε R)
    (h' : IsFullTerm v Y K' ε' R') :
    IsFullTerm v Y (K + K') (ε + ε') fun z q => R z q + R' z q where
  contMDiffOn := h.contMDiffOn.add h'.contMDiffOn
  norm_fderiv_le z q hz := by
    rw [fderiv_fun_add ((h.contDiff hz).differentiable (by simp) q)
      ((h'.contDiff hz).differentiable (by simp) q)]
    exact (norm_add_le _ _).trans (add_le_add (h.norm_fderiv_le z q hz) (h'.norm_fderiv_le z q hz))
  norm_fderiv_snd_le z q P hz := by
    rw [fderiv_fun_add ((h.contDiff hz).differentiable (by simp) q)
      ((h'.contDiff hz).differentiable (by simp) q), add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.norm_fderiv_snd_le z q P hz)
      (h'.norm_fderiv_snd_le z q P hz))
  norm_mfderiv_le z q hz := by
    have h1 := ((h.mdifferentiableAt hz q).hasMFDerivAt.add
      (h'.mdifferentiableAt hz q).hasMFDerivAt).mfderiv
    have h2 := h.norm_mfderiv_le z q hz
    have h3 := h'.norm_mfderiv_le z q hz
    have h4 (w : ℂ) : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => R z q + R' z q) z) w =
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => R z q) z) w +
          (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => R' z q) z) w :=
      DFunLike.congr_fun h1 w
    intro dR
    rw [add_mul, h4, h4]
    exact ⟨(norm_add_le _ _).trans (add_le_add h2.1 h3.1),
      (norm_add_le _ _).trans (add_le_add h2.2 h3.2)⟩

/-- A term of the images of the vectors under a map that does not mix the value and the
derivatives. -/
theorem IsFullTerm.comp (h : IsFullTerm v Y K ε R) {χ : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ}
    (hχ : ContDiff ℝ ∞ χ) (h0 : χ 0 = 0) {C : ℝ} (hC : 1 ≤ C)
    (h1 : ∀ q q', ‖fderiv ℝ χ q q'‖ ≤ C * ‖q'‖) (h2 : ∀ q P, (fderiv ℝ χ q (0, P)).1 = 0) :
    IsFullTerm v Y (C * K) (C * ε) fun z q => R z (χ q) := by
  have hd {z : v.Domain} (hz : z ∈ v.interior) (q q' : ℂ × ℂ × ℂ) :
      fderiv ℝ (fun q => R z (χ q)) q q' = fderiv ℝ (R z) (χ q) (fderiv ℝ χ q q') :=
    DFunLike.congr_fun (fderiv_comp q ((h.contDiff hz).differentiable (by simp) _)
      (hχ.differentiable (by simp) q)) q'
  have hK {z : v.Domain} (hz : z ∈ v.interior) : 0 ≤ K :=
    (norm_nonneg _).trans (h.norm_fderiv_le z 0 hz)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨h.contMDiffOn.comp (f := fun x : v.Domain × ℂ × ℂ × ℂ => (x.1, χ x.2))
    (contMDiffOn_fst.prodMk (hχ.contMDiff.comp contMDiff_snd).contMDiffOn) fun x hx =>
      ⟨hx.1, mem_univ _⟩, fun z q hz => ?_, fun z q P hz => ?_, fun z q hz => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (hK hz)) fun q' => ?_
    rw [hd hz, mul_comm C, mul_assoc]
    exact (ContinuousLinearMap.le_of_opNorm_le _ (h.norm_fderiv_le z _ hz) _).trans
      (mul_le_mul_of_nonneg_left (h1 q q') (hK hz))
  · have h3 : fderiv ℝ χ q (0, P) = (0, (fderiv ℝ χ q (0, P)).2) := Prod.ext (h2 q P) rfl
    rw [hd hz, h3, mul_comm C, mul_assoc]
    refine (h.norm_fderiv_snd_le z _ _ hz).trans (mul_le_mul_of_nonneg_left
      ((norm_snd_le _).trans ((h1 q (0, P)).trans_eq ?_)) (h.slope_nonneg hz))
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg P)]
  · have h3 : K * (1 + ‖χ q‖) ≤ C * K * (1 + ‖q‖) := by
      have h4 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun q _ => hχ.differentiable (by simp) q)
        (fun q _ => ContinuousLinearMap.opNorm_le_bound _ hC0 (h1 q)) (mem_univ 0) (mem_univ q)
      rw [h0, sub_zero, sub_zero] at h4
      rw [mul_comm C, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (hK hz)
    exact ⟨(h.norm_mfderiv_le z _ hz).1.trans h3, (h.norm_mfderiv_le z _ hz).2.trans h3⟩

/-- A term with moved vectors. -/
theorem IsFullTerm.shift [T1Space v.Domain] (h : IsFullTerm v Y K ε R)
    {c : v.Domain → ℂ × ℂ × ℂ}
    (hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ c v.interior) {C : ℝ}
    (hC : ∀ z ∈ v.interior, ‖c z‖ ≤ C ∧ ∀ u : ℂ, ‖(show ℂ →L[ℝ] ℂ × ℂ × ℂ from
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ) c z) (u * Y z)‖ ≤ C * ‖u‖) :
    IsFullTerm v Y (K * (1 + 2 * C)) ε fun z q => R z (q + c z) := by
  have hd {z : v.Domain} (q : ℂ × ℂ × ℂ) : fderiv ℝ (fun q => R z (q + c z)) q =
      fderiv ℝ (R z) (q + c z) := fderiv_comp_add_right (c z)
  have hK {z : v.Domain} (hz : z ∈ v.interior) : 0 ≤ K :=
    (norm_nonneg _).trans (h.norm_fderiv_le z 0 hz)
  have hC0 {z : v.Domain} (hz : z ∈ v.interior) : 0 ≤ C := (norm_nonneg _).trans (hC z hz).1
  refine ⟨h.contMDiffOn.comp (f := fun x : v.Domain × ℂ × ℂ × ℂ => (x.1, x.2 + c x.1))
    (contMDiffOn_fst.prodMk (contMDiffOn_snd.add (hc.comp contMDiffOn_fst fun x hx => hx.1)))
      fun x hx => ⟨hx.1, mem_univ _⟩, fun z q hz => ?_, fun z q P hz => ?_, fun z q hz => ?_⟩
  · rw [hd]
    refine (h.norm_fderiv_le z _ hz).trans (le_mul_of_one_le_right (hK hz) ?_)
    linarith [hC0 hz]
  · rw [hd]
    exact h.norm_fderiv_snd_le z _ P hz
  · have h1 : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ × ℂ × ℂ)) 𝓘(ℝ, ℂ)
        (fun x : v.Domain × ℂ × ℂ × ℂ => R x.1 x.2) (z, q + c z) :=
      (h.contMDiffOn.contMDiffAt ((isOpen_punctured.prod isOpen_univ).mem_nhds
        ⟨hz, mem_univ _⟩)).mdifferentiableAt (by simp)
    obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ × ℂ × ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ) c z := ⟨_, rfl⟩
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ) (fun z => q + c z) z L := by
      have h2 := (hasMFDerivAt_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ × ℂ × ℂ)) q z).add
        ((hc.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt
      rw [← hL] at h2
      exact zero_add L ▸ h2
    have h3 := (h1.hasMFDerivAt.comp z ((hasMFDerivAt_id z).prodMk h2)).mfderiv
    have h4 (w : ℂ) :
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => R z (q + c z)) z) w =
          (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z' => R z' (q + c z)) z) w +
            fderiv ℝ (R z) (q + c z) (L w) := by
      rw [← mfderiv_eq_fderiv]
      exact (DFunLike.congr_fun h3 w).trans (mfderiv_prod_eq_add_apply h1)
    obtain ⟨h5, h6⟩ := hC z hz
    rw [← hL] at h6
    have h7 (u : ℂ) (hu : ‖u‖ = 1) : ‖fderiv ℝ (R z) (q + c z) (L (u * Y z))‖ ≤ K * C :=
      (ContinuousLinearMap.le_of_opNorm_le _ (h.norm_fderiv_le z _ hz) _).trans
        (mul_le_mul_of_nonneg_left ((h6 u).trans_eq (by rw [hu, mul_one])) (hK hz))
    have h8 : K * (1 + ‖q + c z‖) + K * C ≤ K * (1 + 2 * C) * (1 + ‖q‖) := by
      have h9 : 1 + ‖q + c z‖ + C ≤ (1 + 2 * C) * (1 + ‖q‖) := by
        nlinarith [norm_add_le q (c z), mul_nonneg (hC0 hz) (norm_nonneg q)]
      rw [← mul_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left h9 (hK hz)
    intro dR
    obtain ⟨h9, h10⟩ := h.norm_mfderiv_le z (q + c z) hz
    refine ⟨?_, ?_⟩
    · have := h7 1 norm_one
      rw [one_mul] at this
      rw [h4]
      exact (norm_add_le _ _).trans ((add_le_add h9 this).trans h8)
    · rw [h4]
      exact (norm_add_le _ _).trans ((add_le_add h10 (h7 I norm_I)).trans h8)

/-- Linear terms. -/
theorem isFullTerm_of_linear [T1Space v.Domain] {L : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}
    (hL : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ →L[ℝ] ℂ) ∞ L v.interior)
    (hK : ∀ z ∈ v.interior, ‖L z‖ ≤ K ∧ ∀ u : ℂ, ‖(show ℂ →L[ℝ] ℂ × ℂ × ℂ →L[ℝ] ℂ from
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ →L[ℝ] ℂ) L z) (u * Y z)‖ ≤ K * ‖u‖)
    (hε : ∀ z ∈ v.interior, ∀ P, ‖L z (0, P)‖ ≤ ε * ‖P‖) :
    IsFullTerm v Y K ε fun z q => L z q where
  contMDiffOn := (hL.comp contMDiffOn_fst fun x hx => hx.1).clm_apply contMDiffOn_snd
  norm_fderiv_le z q hz := by
    rw [(L z).fderiv]
    exact (hK z hz).1
  norm_fderiv_snd_le z q P hz := by
    rw [(L z).fderiv]
    exact hε z hz P
  norm_mfderiv_le z q hz := by
    obtain ⟨D, hD⟩ : ∃ D : ℂ →L[ℝ] ℂ × ℂ × ℂ →L[ℝ] ℂ,
      D = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ →L[ℝ] ℂ) L z := ⟨_, rfl⟩
    have h1 := ((ContinuousLinearMap.apply ℝ ℂ q).hasFDerivAt.hasMFDerivAt.comp z
      ((hL.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt
        (by simp)).hasMFDerivAt).mfderiv
    have h2 (w : ℂ) :
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => L z q) z) w = D w q := by
      rw [hD]
      exact DFunLike.congr_fun h1 w
    obtain ⟨h3, h4⟩ := hK z hz
    rw [← hD] at h4
    have h5 (u : ℂ) (hu : ‖u‖ = 1) : ‖D (u * Y z) q‖ ≤ K * (1 + ‖q‖) := by
      refine (ContinuousLinearMap.le_of_opNorm_le _ (h4 u) q).trans ?_
      rw [hu, mul_one]
      exact mul_le_mul_of_nonneg_left (by linarith) ((norm_nonneg _).trans h3)
    intro dL
    rw [h2, h2]
    exact ⟨by simpa using h5 1 norm_one, h5 I norm_I⟩

/-- **Terms near a family of vectors extend to all vectors**: far away they are linear. -/
theorem IsFullTerm.extend [T1Space v.Domain] (h : IsFullTerm v Y K ε R)
    {L : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} (hL : IsFullTerm v Y K' ε' fun z q => L z q)
    {c : v.Domain → ℂ × ℂ × ℂ} (hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ c v.interior) {A : ℝ}
    (hA : ∀ z ∈ v.interior, ‖c z‖ ≤ A ∧ ∀ u : ℂ, ‖(show ℂ →L[ℝ] ℂ × ℂ × ℂ from
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ) c z) (u * Y z)‖ ≤ A * ‖u‖)
    {χ : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ} (hχ : ContDiff ℝ ∞ χ) (h0 : χ 0 = 0) {C : ℝ} (hC : 1 ≤ C)
    (h1 : ∀ q q', ‖fderiv ℝ χ q q'‖ ≤ C * ‖q'‖ ∧ ‖(fderiv ℝ χ q q').1‖ ≤ C * ‖q'.1‖) :
    IsFullTerm v Y ((C * (K * (1 + 2 * A)) + (1 + C) * K') * (1 + 2 * A)) (C * ε + (1 + C) * ε')
      fun z q => R z (χ (q - c z) + c z) + L z (q - c z - χ (q - c z)) := by
  have h2 (q : ℂ × ℂ × ℂ) (P : ℂ × ℂ) : (fderiv ℝ χ q (0, P)).1 = 0 := by
    simpa using (h1 q (0, P)).2
  have h3 (q q' : ℂ × ℂ × ℂ) : fderiv ℝ (fun q => q - χ q) q q' = q' - fderiv ℝ χ q q' := by
    rw [fderiv_fun_sub differentiableAt_fun_id (hχ.differentiable (by simp) q), fderiv_fun_id]
    rfl
  have h4 := ((h.shift hc hA).comp hχ h0 hC (fun q q' => (h1 q q').1) h2).add
    (hL.comp (contDiff_id.sub hχ) (by simp [h0]) (by linarith : 1 ≤ 1 + C) (fun q q' => by
      refine (congrArg norm (h3 q q')).trans_le ((_root_.norm_sub_le _ _).trans ?_)
      linarith [(h1 q q').1]) fun q P => (congrArg Prod.fst (h3 q (0, P))).trans (by simp [h2]))
  have h5 := h4.shift (c := fun z => -c z) (C := A) hc.neg fun z hz => ?_
  · simpa only [← sub_eq_add_neg, id] using h5
  · have h6 (w : ℂ) : (show ℂ →L[ℝ] ℂ × ℂ × ℂ from
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ) (fun z => -c z) z) w = -(show ℂ →L[ℝ] ℂ × ℂ × ℂ from
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ) c z) w := DFunLike.congr_fun (mfderiv_neg (f := c)) w
    exact ⟨(norm_neg _).trans_le (hA z hz).1, fun u => by
      rw [h6, norm_neg]
      exact (hA z hz).2 u⟩

end Calculus

/-- The sum of vectors that are near `B z q` and `B z q'`. -/
theorem IsNearTerm.add {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {S : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    {N : v.Domain → Set v.Domain} {Q Z : Set v.Domain} {K μ η C : ℝ} {z : v.Domain} {a a' : ℂ}
    {q q' : ℂ × ℂ × ℂ} (h : IsNearTerm v σ l B S N Q Z K μ η z a q)
    (h' : IsNearTerm v σ l B S N Q Z K μ η z a' q') (hK : 0 ≤ K) (hμ : 0 ≤ μ) (hη : 0 ≤ η)
    (h1 : ‖q‖ + ‖q'‖ ≤ C * ‖q + q'‖) (h2 : ‖q.1‖ + ‖q'.1‖ ≤ C * ‖(q + q').1‖) :
    IsNearTerm v σ l B S N Q Z (C * K) (C * μ) (C * η) z (a + a') (q + q') := by
  refine ⟨fun hz => ?_, fun p hp hz => ?_⟩
  · have h3 : Z.indicator (fun _ => C * K) z = C * Z.indicator (fun _ => K) z := by
      by_cases hZ : z ∈ Z <;> simp [hZ]
    have h4 : a + a' - B z (q + q') = a - B z q + (a' - B z q') := by
      rw [map_add]
      ring
    have h5 := mul_le_mul_of_nonneg_left h1 hμ
    have h6 := mul_le_mul_of_nonneg_left h2 (indicator_nonneg (s := Z) (fun _ _ => hK) z)
    rw [h3, h4]
    refine (norm_add_le _ _).trans ?_
    linarith [h.1 hz, h'.1 hz]
  · set w := endTurn v p (σ p) (l p) z
    set A := S p (endCoordinate v p (σ p) z).im
    have h4 : w * (a + a') + A (q + q').1 = w * a + A q.1 + (w * a' + A q'.1) := by
      rw [Prod.fst_add, map_add]
      ring
    have h5 := mul_le_mul_of_nonneg_left h1 hη
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    linarith [h.2 p hp hz, h'.2 p hp hz]

/-- The derivative of an extended term. -/
theorem fderiv_extension_apply {G : ℂ × ℂ × ℂ → ℂ} (hG : Differentiable ℝ G)
    (L : ℂ × ℂ × ℂ →L[ℝ] ℂ) {χ : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ} (hχ : Differentiable ℝ χ)
    (c q q' : ℂ × ℂ × ℂ) : fderiv ℝ (fun q => G (χ (q - c) + c) + L (q - c - χ (q - c))) q q' =
      fderiv ℝ G (χ (q - c) + c) (fderiv ℝ χ (q - c) q') + L (q' - fderiv ℝ χ (q - c) q') := by
  have h1 : HasFDerivAt (fun q => q - c) (.id ℝ (ℂ × ℂ × ℂ)) q := (hasFDerivAt_id q).sub_const c
  have h2 : HasFDerivAt (fun q => χ (q - c)) _ q := (hχ (q - c)).hasFDerivAt.comp q h1
  have h3 : HasFDerivAt (fun q => G (χ (q - c) + c) + L (q - c - χ (q - c))) _ q :=
    ((hG (χ (q - c) + c)).hasFDerivAt.comp q (h2.add_const c)).add
      (L.hasFDerivAt.comp q (h1.sub h2))
  exact DFunLike.congr_fun h3.fderiv q'

end EmbeddedContact
