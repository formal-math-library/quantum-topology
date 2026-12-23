/-
Compressed tori are foldable.
-/
import Canon.Lemmas.DiscEmbedding.Good.CompressedTorus
import Canon.Lemmas.DiscEmbedding.Good.Fold.Criterion

/-!
# Compressed tori are foldable

The compressed torus is deformed by moving its two parallels together to the disc and pushing the
middle down to a deep level, the flat part rigidly and the band linearly in the coordinates of the
torus.  Far out, near the puncture, the level returns to the given one.  At the end the parallels
and the outer band are folded by the conjugation and the rest lies at real levels which a given
compact part of `W` does not meet.

## Main definitions and results

* `DiscEmbedding.foldDisc`: the deformation.
* `DiscEmbedding.isFoldable_compressedDisc`: compressed tori are foldable.
-/

open Set Filter Metric Function Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace DiscEmbedding

/-- Zero in the middle of the band, one near its walls. -/
def foldBlend (e η₀ τ : ℝ) : ℝ :=
  Real.smoothTransition ((τ - (1 / 2 - e / 2 + η₀ / 2)) / (η₀ / 4)) +
    Real.smoothTransition ((-τ - (1 / 2 - e / 2 + η₀ / 2)) / (η₀ / 4))

/-- The band pushed down by `Δ`, with its walls moved to the middle of the two parallels. -/
def foldedBand (N Δ e η₀ : ℝ) (ζ : ℂ) : ℂ × ℂ :=
  (⟨ζ.re, 1 + cornerArc e ζ.im / (1 - e / 2)⟩,
    ⟨N + Δ * (1 - foldBlend e η₀ ζ.im), foldBlend e η₀ ζ.im * cornerRise e ζ.im⟩)

/-- The band on its way down. -/
def bandFold (j : ℤ) (N Δ e η₀ : ℝ) (q : ℝ × ℂ) : ℂ × ℂ :=
  (1 - q.1) • bandMap j (η₀ / 2) N e (q.2, 0) + q.1 • foldedBand N Δ e η₀ q.2

variable {M : Type*}

/-- The middle of the sphere on its way to the fold. -/
def innerFold (R E : ℂ × ℂ → M) (j : ℤ) (N Δ e η₀ c : ℝ) (q : ℝ × ℂ) : M :=
  if wallScale e η₀ * ‖q.2 + I * (Real.pi * c : ℝ)‖ < ‖q.2 - I * (Real.pi * c : ℝ)‖ then
    E (wallScale e η₀ * sphereRatio c q.2, ((-((1 - q.1) * (e / 4)) : ℝ) : ℂ))
  else if wallScale e η₀ * ‖q.2 - I * (Real.pi * c : ℝ)‖ < ‖q.2 + I * (Real.pi * c : ℝ)‖ then
    E (wallScale e η₀ * conj (sphereRatio (-c) q.2), (((1 - q.1) * (e / 4) : ℝ) : ℂ))
  else R (bandFold j N Δ e η₀ (q.1, log (sphereRatio c q.2) / (2 * Real.pi * I)))

/-- The compressed torus on its way to the fold. -/
def foldDisc (R E : ℂ × ℂ → M) (j : ℤ) (N Δ e η₀ c : ℝ) (q : ℝ × ℂ) : M :=
  if ‖q.2‖ < 1 / 4 then innerFold R E j N Δ e η₀ c q
  else R (bandFold j N Δ e η₀ (q.1, holeCoord c q.2⁻¹))

variable {e η₀ N Δ : ℝ} {j : ℤ}

/-- The weight is zero in the middle. -/
theorem foldBlend_eq_zero (hη₀ : 0 < η₀) {τ : ℝ} (h : |τ| ≤ 1 / 2 - e / 2 + η₀ / 2) :
    foldBlend e η₀ τ = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [foldBlend, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), add_zero]

/-- The weight is one next to the walls. -/
theorem foldBlend_eq_one (hη₀ : 0 < η₀) (he1 : e < 1 / 2) {τ : ℝ}
    (h : 1 / 2 - e / 2 + 3 * η₀ / 4 ≤ |τ|) : foldBlend e η₀ τ = 1 := by
  rcases le_abs'.1 h with h1 | h1
  · rw [foldBlend, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      Real.smoothTransition.one_of_one_le
        (by rw [le_div_iff₀ (by linarith)]; linarith), zero_add]
  · rw [foldBlend, Real.smoothTransition.one_of_one_le
      (by rw [le_div_iff₀ (by linarith)]; linarith),
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), add_zero]

/-- The pushed band is smooth. -/
theorem contDiff_bandFold : ContDiff ℝ ∞ (bandFold j N Δ e η₀) := by
  have hmk : ∀ {f g : ℝ × ℂ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun q => (⟨f q, g q⟩ : ℂ) := fun hf hg =>
    Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  have him : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.im := imCLM.contDiff.comp contDiff_snd
  have hb : ContDiff ℝ ∞ fun q : ℝ × ℂ => foldBlend e η₀ q.2.im :=
    (Real.smoothTransition.contDiff.comp ((him.sub contDiff_const).div_const _)).add
      (Real.smoothTransition.contDiff.comp ((him.neg.sub contDiff_const).div_const _))
  exact ((contDiff_const.sub contDiff_fst).smul
    ((contDiff_bandMap j (η₀ / 2) N e).comp (contDiff_snd.prodMk contDiff_const))).add
      (contDiff_fst.smul ((hmk (reCLM.contDiff.comp contDiff_snd)
        (contDiff_const.add (((contDiff_cornerArc e).comp him).div_const _))).prodMk
        (hmk (contDiff_const.add (contDiff_const.mul (contDiff_const.sub hb)))
          (hb.mul ((contDiff_cornerRise e).comp him)))))

/-- The pushed band repeats along the circle. -/
theorem bandFold_add_int (s : ℝ) (ζ : ℂ) (n : ℤ) :
    bandFold j N Δ e η₀ (s, ζ + n) =
      ((bandFold j N Δ e η₀ (s, ζ)).1 + n, (bandFold j N Δ e η₀ (s, ζ)).2) := by
  simp only [bandFold, bandMap_add_int j (η₀ / 2) N e (ζ, (0 : ℂ)) n]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [foldedBand] <;> ring

/-- The pushed band in the flat part. -/
theorem bandFold_flat (hη₀ : 0 < η₀) (he : 0 < e) (he1 : e < 1) (heh : e < η₀ / 2) (s : ℝ)
    {ζ : ℂ} (hζ : |ζ.im| ≤ 1 / 2 - e / 2) :
    bandFold j N Δ e η₀ (s, ζ) =
      (⟨ζ.re, 1 + ((1 - s) + s / (1 - e / 2)) * ζ.im⟩, (N : ℂ) + ((s * Δ : ℝ) : ℂ)) := by
  obtain ⟨ha, hr⟩ := cornerArc_of_abs_le he hζ
  simp only [bandFold, foldedBand, bandMap_core_flat (half_pos hη₀) he he1 heh hζ, ha, hr,
    foldBlend_eq_zero (e := e) hη₀ (hζ.trans (by linarith))]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp <;> ring

/-- The height of the band over one half of the corner. -/
theorem bandMap_im_mem (hη₀ : 0 < η₀) (hη₁ : η₀ ≤ 1 / 2) (he : 0 < e) (heh : e < η₀ / 4) {ζ : ℂ}
    (h : |ζ.im| ≤ 1 / 2 - e / 2 + η₀) :
    (1 / 2 - e / 2 ≤ ζ.im →
      (bandMap j (η₀ / 2) N e (ζ, 0)).1.im - 1 ∈ Ioo (1 / 4 : ℝ) (3 / 4)) ∧
    (ζ.im ≤ -(1 / 2 - e / 2) →
      (bandMap j (η₀ / 2) N e (ζ, 0)).1.im - 1 ∈ Ioo (-(3 / 4) : ℝ) (-(1 / 4))) := by
  have he1 : e < 1 := by linarith
  have hM : (0 : ℝ) < 1 / 2 - e / 4 := by linarith
  obtain ⟨hl, hu⟩ := abs_le.1 h
  have hS : ∀ d : ℝ, bandOffset e ζ.im = d → normalStrip (cornerRise e) (bandOffset e)
      (deriv (cornerArc e)) (ζ, 0) = (⟨ζ.re, cornerRise e ζ.im⟩, (d : ℂ)) := fun d hd => by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [normalStrip, hd]
  have hwall : ∀ d y : ℝ, bandOffset e ζ.im = d → bandHeight e ζ.im = y →
      cornerRise e ζ.im ∈ Icc 0 η₀ → d ∈ Icc (-(e / 2)) (e / 2) →
      |(bandMap j (η₀ / 2) N e (ζ, 0)).1.im - y| < 1 / 4 := fun d y hd hy ht hd' => by
    obtain ⟨-, h2, -⟩ := bandPoint_mem (j := j) (N := N) (s := ζ.re) (ε₀ := 1 / 2) hη₀ hη₁ le_rfl
      (by linarith) (by linarith) ht hd'
    simp only [bandMap, hS d hd, hy]
    simpa [bandPlace] using h2
  constructor
  · intro hb
    obtain ⟨⟨a1, a2⟩, r1, r2⟩ := cornerArc_mem he he1 hb
    rcases le_total ζ.im (1 / 2 - e / 4) with hs | hs
    · rw [bandMap_core_of_le (half_pos hη₀) he he1 (by linarith)
        (abs_le.2 ⟨by linarith, hs⟩)]
      constructor <;> simp <;> linarith
    · obtain ⟨hf, -⟩ := cornerArc_of_le he he1 hs
      obtain ⟨hF, hy⟩ := bandOffset_bandHeight_of_straight he1 (σ := 1) (by rw [hf, one_mul])
      have := abs_lt.1 (hwall _ _ hF hy ⟨r1, by linarith⟩ ⟨by linarith, by linarith⟩)
      constructor <;> linarith
  · intro hb
    obtain ⟨⟨a1, a2⟩, r1, r2⟩ := cornerArc_mem he he1 (τ := -ζ.im) (by linarith)
    rw [cornerArc_neg] at a1 a2
    rw [cornerRise_neg] at r1 r2
    rcases le_total (-ζ.im) (1 / 2 - e / 4) with hs | hs
    · rw [bandMap_core_of_le (half_pos hη₀) he he1 (by linarith)
        (abs_le.2 ⟨by linarith, by linarith⟩)]
      constructor <;> simp <;> linarith
    · obtain ⟨hf, -⟩ := cornerArc_of_le he he1 hs
      rw [cornerArc_neg] at hf
      obtain ⟨hF, hy⟩ := bandOffset_bandHeight_of_straight he1 (σ := -1)
        (show cornerArc e ζ.im = -1 * (1 / 2 - e / 4) by linarith)
      have := abs_lt.1 (hwall _ _ hF hy ⟨r1, by linarith⟩ ⟨by linarith, by linarith⟩)
      constructor <;> linarith

/-- Over the corner the pushed band misses the punctures. -/
theorem bandFold_corner_notMem (hη₀ : 0 < η₀) (hη₁ : η₀ ≤ 1 / 2) (he : 0 < e) (heh : e < η₀ / 4)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {ζ : ℂ} (h : |ζ.im| ≤ 1 / 2 - e / 2 + η₀)
    (hb : 1 / 2 - e / 2 ≤ |ζ.im|) : (bandFold j N Δ e η₀ (s, ζ)).1 ∉ gaussLattice := by
  intro hl
  obtain ⟨-, n, hn⟩ := mem_gaussLattice.1 hl
  obtain ⟨hpos, hneg⟩ := bandMap_im_mem (j := j) (N := N) hη₀ hη₁ he heh h
  set B := (bandMap j (η₀ / 2) N e (ζ, 0)).1.im - 1 with hB
  set K := cornerArc e ζ.im / (1 - e / 2) with hK
  have him : (n : ℝ) = 1 + ((1 - s) * B + s * K) := by
    rw [← hn]
    simp only [bandFold, foldedBand, Prod.fst_add, Prod.smul_fst, add_im, smul_im, smul_eq_mul,
      hB, hK]
    ring
  have hcomb : ∀ a b : ℝ, B ∈ Ioo a b → K ∈ Ioo a b → (1 - s) * B + s * K ∈ Ioo a b :=
    fun a b hBm hKm => by
      have := convex_Ioo a b hBm hKm (show 0 ≤ 1 - s by linarith [hs.2]) hs.1 (by ring)
      simpa [smul_eq_mul] using this
  have hd : (0 : ℝ) < 1 - e / 2 := by linarith
  rcases le_abs'.1 hb with h1 | h1
  · obtain ⟨⟨a1, a2⟩, -⟩ := cornerArc_mem he (by linarith) (τ := -ζ.im) (by linarith)
    rw [cornerArc_neg] at a1 a2
    obtain ⟨g1, g2⟩ := hcomb _ _ (hneg h1) ⟨by rw [hK, lt_div_iff₀ hd]; linarith,
      by rw [hK, div_lt_iff₀ hd]; linarith⟩
    have e1 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    have e2 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    omega
  · obtain ⟨⟨a1, a2⟩, -⟩ := cornerArc_mem he (by linarith) h1
    obtain ⟨g1, g2⟩ := hcomb _ _ (hpos h1) ⟨by rw [hK, lt_div_iff₀ hd]; linarith,
      by rw [hK, div_lt_iff₀ hd]; linarith⟩
    have e1 : (1 : ℤ) < n := by exact_mod_cast (show (1 : ℝ) < n by linarith)
    have e2 : n < 2 := by exact_mod_cast (show (n : ℝ) < 2 by linarith)
    omega

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  {R E : ℂ × ℂ → M} {c ε rE : ℝ}

omit [TopologicalSpace M] in
/-- At the start it is the compressed torus. -/
theorem foldDisc_zero (p : ℂ) :
    foldDisc R E j N Δ e η₀ c (0, p) = compressedDisc R E j N e η₀ c (p, 0) := by
  simp [foldDisc, compressedDisc, innerFold, innerDisc, bandFold, holeParam]

/-- Two parameters with one cylinder coordinate give one point of the pushed band. -/
theorem bandFold_congr (hR : IsTube J gaussLattice R) {s : ℝ} {ζ ζ' : ℂ}
    (hexp : exp (2 * Real.pi * I * ζ) = exp (2 * Real.pi * I * ζ')) :
    R (bandFold j N Δ e η₀ (s, ζ)) = R (bandFold j N Δ e η₀ (s, ζ')) := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hexp
  have hz : ζ = ζ' + n := by
    apply mul_left_cancel₀ two_pi_I_ne_zero
    rw [hn]
    ring
  rw [hz, bandFold_add_int]
  exact hR.apply_add (mem_gaussLattice.2 ⟨⟨n, by simp⟩, 0, by simp⟩) _ _

/-- The hole coordinate is not zero. -/
theorem holeCoord_ne_zero (hc : 0 < c)
    (hH : ∀ u ∈ ball (0 : ℂ) 9, ContDiffAt ℝ ∞ (holeCoord c) u ∧
      Injective (fderiv ℝ (holeCoord c) u) ∧ ‖holeCoord c u‖ ≤ 10 * c ∧
        (1 < ‖u‖ → c < ‖holeCoord c u‖))
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) 9) (h0 : u ≠ 0) : holeCoord c u ≠ 0 := by
  rcases lt_or_ge 1 ‖u‖ with h | h
  · exact norm_pos_iff.1 (hc.trans ((hH u hu).2.2.2 h))
  · rw [holeCoord_of_le (by rw [← Complex.sq_norm]; nlinarith [norm_nonneg u])]
    exact mul_ne_zero (ofReal_ne_zero.2 hc.ne') h0

/-- A parallel of the disc on its way to the disc is smooth. -/
theorem contMDiffAt_parallel (hE : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ E (ball 0 2 ×ˢ ball 0 rE))
    (herE : e / 4 < rE) {s : ℝ} (hv : |(1 - s) * (e / 4)| ≤ e / 4) {p : ℂ} {ψ : ℂ → ℂ} (k : ℝ)
    (hk : |k| ≤ 1) (hψ : ContDiffAt ℝ ∞ ψ p) (hn : ‖ψ p‖ < 2) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) J ∞
      (fun q : ℝ × ℂ => E (ψ q.2, ((k * ((1 - q.1) * (e / 4)) : ℝ) : ℂ))) (s, p) := by
  have hscal : ContDiff ℝ ∞ fun q : ℝ × ℂ => ((k * ((1 - q.1) * (e / 4)) : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp
      (contDiff_const.mul ((contDiff_const.sub contDiff_fst).mul contDiff_const))
  refine ContMDiffAt.comp (s, p) (hE.contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds
    ⟨mem_ball_zero_iff.2 hn, mem_ball_zero_iff.2 ?_⟩))
    ((hψ.comp (s, p) contDiffAt_snd).prodMk hscal.contDiffAt).contMDiffAt
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  exact lt_of_le_of_lt ((mul_le_of_le_one_left (abs_nonneg _) hk).trans hv) herE

section Construction

variable (hR : IsTube J gaussLattice R) (hη₀ : 0 < η₀) (hη₁ : η₀ ≤ 1 / 2) (hε : 0 < ε)
  (hcollar : ∀ ζ v : ℂ, |ζ.im| < ε → ‖v‖ < ε → E (exp (2 * Real.pi * I * ζ), v) =
    R (⟨ζ.re, 1 / 2 + (exp (-(turnAngle j ζ.re : ℝ) * I) * v).re⟩,
      ⟨N + (exp (-(turnAngle j ζ.re : ℝ) * I) * v).im, η₀ + ζ.im⟩))
  (he : 0 < e) (heh : e < η₀ / 4) (hc : 0 < c) (hcπ : Real.pi * c < 1 / 100)

include hR hη₀ hη₁ hcollar he heh in
/-- At its top the pushed band is the collar of a parallel of the disc. -/
theorem bandFold_eq_disc {s : ℝ} {ζ : ℂ}
    (hζ : |ζ.im - (1 / 2 - e / 2 + η₀)| < min ε (η₀ / 4)) (hv : |(1 - s) * (e / 4)| < ε) :
    R (bandFold j N Δ e η₀ (s, ζ)) =
      E (wallScale e η₀ * exp (2 * Real.pi * I * ζ), ((-((1 - s) * (e / 4)) : ℝ) : ℂ)) := by
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hζ
  have h3 := abs_lt.1 h2
  have he1 : e < 1 := by linarith
  have hd : (1 - e / 2 : ℝ) ≠ 0 := by linarith
  obtain ⟨hf, hr⟩ := cornerArc_of_le he he1 (τ := ζ.im) (by linarith)
  have hbl := foldBlend_eq_one (e := e) hη₀ (by linarith) (τ := ζ.im)
    (le_trans (by linarith) (le_abs_self _))
  have := hcollar ⟨ζ.re, ζ.im - (1 / 2 - e / 2 + η₀)⟩ ((-((1 - s) * (e / 4)) : ℝ) : ℂ) h1
    (by rwa [Complex.norm_real, Real.norm_eq_abs, abs_neg])
  have hexp : exp (2 * Real.pi * I * ⟨ζ.re, ζ.im - (1 / 2 - e / 2 + η₀)⟩) =
      wallScale e η₀ * exp (2 * Real.pi * I * ζ) := by
    rw [wallScale, ofReal_exp, ← exp_add]
    congr 1
    apply Complex.ext <;> simp
    all_goals ring
  rw [hexp] at this
  rw [this]
  refine Eq.trans ?_ (hR.apply_add (l := I) (mem_gaussLattice.2 ⟨⟨0, by simp⟩, 1, by simp⟩) _ _)
  congr 1
  have hk : cornerArc e ζ.im / (1 - e / 2) = 1 / 2 := by
    rw [hf, div_eq_iff hd]; ring
  simp only [bandFold, foldedBand, hbl, hr, hk,
    bandMap_of_wall (half_pos hη₀) he he1 (show 1 / 2 - e / 4 < ζ.im by linarith)
      (show η₀ / 2 ≤ ζ.im - (1 / 2 - e / 2) by linarith)]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp <;> ring

omit [TopologicalSpace M] in
include hη₀ hη₁ hcollar he heh in
/-- At its other top the pushed band is the collar of the other parallel. -/
theorem bandFold_eq_disc' {s : ℝ} {ζ : ℂ}
    (hζ : |ζ.im + (1 / 2 - e / 2 + η₀)| < min ε (η₀ / 4)) (hv : |(1 - s) * (e / 4)| < ε) :
    R (bandFold j N Δ e η₀ (s, ζ)) =
      E (wallScale e η₀ * conj (exp (-(2 * Real.pi * I * ζ))),
        (((1 - s) * (e / 4) : ℝ) : ℂ)) := by
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hζ
  have h3 := abs_lt.1 h2
  have he1 : e < 1 := by linarith
  have hd : (1 - e / 2 : ℝ) ≠ 0 := by linarith
  obtain ⟨hf, hr⟩ := cornerArc_of_le he he1 (τ := -ζ.im) (by linarith)
  rw [cornerArc_neg] at hf
  rw [cornerRise_neg] at hr
  have hbl := foldBlend_eq_one (e := e) hη₀ (by linarith) (τ := ζ.im)
    (le_trans (by linarith) (neg_le_abs _))
  have := hcollar ⟨ζ.re, -ζ.im - (1 / 2 - e / 2 + η₀)⟩ (((1 - s) * (e / 4) : ℝ) : ℂ)
    (by rw [show -ζ.im - (1 / 2 - e / 2 + η₀) = -(ζ.im + (1 / 2 - e / 2 + η₀)) by ring,
      abs_neg]; exact h1) (by rwa [Complex.norm_real, Real.norm_eq_abs])
  have hexp : exp (2 * Real.pi * I * ⟨ζ.re, -ζ.im - (1 / 2 - e / 2 + η₀)⟩) =
      wallScale e η₀ * conj (exp (-(2 * Real.pi * I * ζ))) := by
    rw [wallScale, ofReal_exp, ← exp_conj, ← exp_add]
    congr 1
    apply Complex.ext <;> simp
    all_goals ring
  rw [hexp] at this
  rw [this]
  congr 1
  have hk : cornerArc e ζ.im / (1 - e / 2) = -(1 / 2) := by
    rw [show cornerArc e ζ.im = -(1 / 2 - e / 4) by linarith, div_eq_iff hd]; ring
  simp only [bandFold, foldedBand, hbl, hr, hk,
    bandMap_of_wall' (half_pos hη₀) he he1 (show 1 / 2 - e / 4 < -ζ.im by linarith)
      (show η₀ / 2 ≤ -ζ.im - (1 / 2 - e / 2) by linarith)]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
  all_goals ring

include hR hη₀ hη₁ hcollar he heh in
/-- A little past the walls the pushed band still gives the middle of the fold. -/
theorem innerFold_eq_band {q : ℝ × ℂ} {ζ : ℂ}
    (hexp : exp (2 * Real.pi * I * ζ) = sphereRatio c q.2)
    (hζ : |ζ.im| < 1 / 2 - e / 2 + η₀ + min ε (η₀ / 4)) (hv : |(1 - q.1) * (e / 4)| < ε) :
    innerFold R E j N Δ e η₀ c q = R (bandFold j N Δ e η₀ (q.1, ζ)) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hζ
  rw [innerFold]
  split_ifs with ha hb
  · rw [wallScale, (exp_mul_norm_lt_iff hexp).1] at ha
    rw [bandFold_eq_disc hR hη₀ hη₁ hcollar he heh ?_ hv, hexp]
    rw [abs_of_pos (by linarith)]
    linarith
  · rw [wallScale, (exp_mul_norm_lt_iff hexp).2] at hb
    rw [bandFold_eq_disc' hη₀ hη₁ hcollar he heh ?_ hv, exp_neg, hexp, sphereRatio_neg]
    rw [abs_of_neg (by linarith)]
    linarith
  · exact bandFold_congr hR (by rw [hexp, mul_div_cancel₀ _ two_pi_I_ne_zero,
      exp_log (hexp ▸ exp_ne_zero _)])

include hR hη₀ hη₁ he heh hc hcπ in
/-- The two descriptions agree round the middle. -/
theorem innerFold_eq_outer {q : ℝ × ℂ} (h1 : 1 / 8 < ‖q.2‖) (h2 : ‖q.2‖ < 1 / 2) :
    innerFold R E j N Δ e η₀ c q = R (bandFold j N Δ e η₀ (q.1, holeCoord c q.2⁻¹)) := by
  obtain ⟨hn, hn'⟩ := not_cap hη₀ he (by linarith) hc hcπ h1
  have hp0 : 0 < ‖q.2‖ := by linarith
  have hu9 : ‖q.2⁻¹‖ < 9 := by
    rw [norm_inv, inv_lt_comm₀ hp0 (by norm_num)]
    linarith
  have hu2 : 2 < ‖q.2⁻¹‖ := by
    rw [norm_inv, lt_inv_comm₀ (by norm_num) hp0]
    linarith
  have hsq : 4 ≤ normSq q.2⁻¹ := by rw [← Complex.sq_norm]; nlinarith
  have hA : ‖I * ((Real.pi * c : ℝ) : ℂ)‖ = Real.pi * c := by
    rw [norm_mul, norm_I, one_mul, Complex.norm_of_nonneg (by positivity)]
  have hsmall : ‖((Real.pi * c : ℝ) : ℂ) * I * q.2⁻¹‖ < 1 := by
    rw [norm_mul, mul_comm _ I, hA]
    nlinarith [norm_nonneg q.2⁻¹]
  rw [innerFold, if_neg hn, if_neg hn', holeCoord_of_ge hsq]
  refine bandFold_congr hR ?_
  rw [exp_holeLog hsmall, mul_div_cancel₀ _ two_pi_I_ne_zero]
  have hden : q.2 - I * (Real.pi * c : ℝ) ≠ 0 := fun h => by
    rw [sub_eq_zero] at h
    have := congrArg norm h
    rw [hA] at this
    linarith
  have hnum : q.2 + I * (Real.pi * c : ℝ) ≠ 0 := fun h => by
    have := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, hA] at this
    linarith
  have hq : q.2 ≠ 0 := norm_pos_iff.1 hp0
  rw [exp_log (show sphereRatio c q.2 ≠ 0 from div_ne_zero hnum hden), sphereRatio]
  field_simp

include hR hη₀ hη₁ hε hcollar he heh hc in
/-- Between the parallels the deformation is the pushed band in a branch of the cylinder
coordinate. -/
theorem exists_innerFold_eventuallyEq (heε : e / 4 < ε) {s : ℝ} {p : ℂ}
    (hv : |(1 - s) * (e / 4)| ≤ e / 4)
    (hneg : ¬wallScale e η₀ * ‖p + I * (Real.pi * c : ℝ)‖ < ‖p - I * (Real.pi * c : ℝ)‖)
    (hpos : ¬wallScale e η₀ * ‖p - I * (Real.pi * c : ℝ)‖ < ‖p + I * (Real.pi * c : ℝ)‖) :
    ∃ ψ : ℂ → ℂ, ContDiffAt ℝ ∞ ψ p ∧ innerFold R E j N Δ e η₀ c =ᶠ[𝓝 (s, p)]
      fun q => R (bandFold j N Δ e η₀ (q.1, ψ q.2)) := by
  have he1 : e < 1 / 2 := by linarith
  have hsnd := continuous_snd.tendsto ((s, p) : ℝ × ℂ)
  obtain ⟨hξ0, hζ₀⟩ := exists_sphereRatio_eq_exp hη₀ he he1 hc hneg hpos
  have hm : p - I * (Real.pi * c : ℝ) ≠ 0 := fun h => hξ0 (by rw [sphereRatio, h, div_zero])
  set ξ₀ := sphereRatio c p with hξ₀
  set ψ : ℂ → ℂ := fun x =>
    log (sphereRatio c x / ξ₀) / (2 * Real.pi * I) + log ξ₀ / (2 * Real.pi * I) with hψdef
  have hslit : sphereRatio c p / ξ₀ ∈ slitPlane := by simp [← hξ₀, hξ0]
  have hψd : ContDiffAt ℝ ∞ ψ p :=
    ((((contDiffAt_log hslit).restrict_scalars ℝ).comp p
      ((eventually_contDiffAt_sphereRatio hm).self_of_nhds.div_const _)).div_const _).add
        contDiffAt_const
  refine ⟨ψ, hψd, ?_⟩
  have hnear : ∀ᶠ x in 𝓝 p, |(ψ x).im| < 1 / 2 - e / 2 + η₀ + min ε (η₀ / 4) :=
    ((continuous_abs.comp continuous_im).continuousAt.comp
      hψd.continuousAt).eventually (eventually_lt_nhds (by
        have := lt_min hε (show 0 < η₀ / 4 by linarith)
        simp only [Function.comp_apply, hψdef, ← hξ₀, div_self hξ0, log_one, zero_div, zero_add]
        linarith))
  have hne : ∀ᶠ x in 𝓝 p, sphereRatio c x ≠ 0 :=
    (hasDerivAt_sphereRatio hm).continuousAt.eventually_ne hξ0
  have hvs : ∀ᶠ q : ℝ × ℂ in 𝓝 (s, p), |(1 - q.1) * (e / 4)| < ε := by
    have h1 : Continuous fun q : ℝ × ℂ => |(1 - q.1) * (e / 4)| := by fun_prop
    exact (h1.tendsto (s, p)).eventually (eventually_lt_nhds (hv.trans_lt heε))
  filter_upwards [hsnd.eventually (hne.and hnear), hvs] with q ⟨hq, hζ⟩ hv1
  refine innerFold_eq_band hR hη₀ hη₁ hcollar he heh ?_ hζ hv1
  simp only [hψdef, mul_add, mul_div_cancel₀ _ two_pi_I_ne_zero]
  rw [exp_add, exp_log (div_ne_zero hq hξ0), exp_log hξ0, div_mul_cancel₀ _ hξ0]

variable (hH : ∀ u ∈ ball (0 : ℂ) 9, ContDiffAt ℝ ∞ (holeCoord c) u ∧
    Injective (fderiv ℝ (holeCoord c) u) ∧ ‖holeCoord c u‖ ≤ 10 * c ∧
      (1 < ‖u‖ → c < ‖holeCoord c u‖))
  (hE : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ E (ball 0 2 ×ˢ ball 0 rE))
  (herE : e / 4 < rE) (heε : e / 4 < ε)

include hR hη₀ hη₁ hε hcollar he heh hc hcπ hH hE herE heε in
/-- The deformation is smooth. -/
theorem contMDiffAt_foldDisc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p : ℂ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) J ∞ (foldDisc R E j N Δ e η₀ c) (s, p) := by
  have he1 : e < 1 / 2 := by linarith
  have hκ := two_le_wallScale hη₀ he he1
  have hband : ∀ {ψ : ℂ → ℂ}, ContDiffAt ℝ ∞ ψ p → ContMDiffAt 𝓘(ℝ, ℝ × ℂ) J ∞
      (fun q : ℝ × ℂ => R (bandFold j N Δ e η₀ (q.1, ψ q.2))) (s, p) := fun hψ =>
    hR.contMDiff.contMDiffAt.comp (s, p) ((contDiff_bandFold.contDiffAt.comp (s, p)
      (contDiffAt_fst.prodMk (hψ.comp (s, p) contDiffAt_snd))).contMDiffAt)
  have hsnd := continuous_snd.tendsto ((s, p) : ℝ × ℂ)
  rcases le_or_gt (1 / 2) ‖p‖ with hp | hp
  · have hp0 : p ≠ 0 := norm_pos_iff.1 (by linarith)
    have hu : p⁻¹ ∈ ball (0 : ℂ) 9 := by
      rw [mem_ball_zero_iff, norm_inv, inv_lt_comm₀ (by linarith) (by norm_num)]
      linarith
    refine (hband (ψ := fun x => holeCoord c x⁻¹)
      ((hH _ hu).1.comp p (contDiffAt_inv ℝ hp0))).congr_of_eventuallyEq ?_
    filter_upwards [hsnd.eventually ((continuous_norm.tendsto p).eventually
      (eventually_gt_nhds (show (1 / 4 : ℝ) < ‖p‖ by linarith)))] with q hq
    exact if_neg (not_lt.2 hq.le)
  have hinner : foldDisc R E j N Δ e η₀ c =ᶠ[𝓝 (s, p)] innerFold R E j N Δ e η₀ c := by
    filter_upwards [hsnd.eventually ((continuous_norm.tendsto p).eventually
      (eventually_lt_nhds hp))] with q hq
    rw [foldDisc]
    split_ifs with h
    · rfl
    · exact (innerFold_eq_outer hR hη₀ hη₁ he heh hc hcπ (by linarith [not_lt.1 h]) hq).symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hinner
  have hv : |(1 - s) * (e / 4)| ≤ e / 4 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith [hs.2]) (by linarith))]
    exact mul_le_of_le_one_left (by linarith) (by linarith [hs.1])
  have hcap := fun {ψ : ℂ → ℂ} (k : ℝ) (hk : |k| ≤ 1) (hψ : ContDiffAt ℝ ∞ ψ p)
      (hn : ‖ψ p‖ < 2) => contMDiffAt_parallel (e := e) hE herE hv k hk hψ hn
  by_cases hneg : wallScale e η₀ * ‖p + I * (Real.pi * c : ℝ)‖ < ‖p - I * (Real.pi * c : ℝ)‖
  · have hden : p - I * (Real.pi * c : ℝ) ≠ 0 := fun h => by
      rw [h, norm_zero] at hneg
      nlinarith [norm_nonneg (p + I * (Real.pi * c : ℝ))]
    refine (hcap (ψ := fun x => (wallScale e η₀ : ℂ) * sphereRatio c x) (-1) (by simp)
      (contDiffAt_const.mul (eventually_contDiffAt_sphereRatio hden).self_of_nhds)
      ?_).congr_of_eventuallyEq ?_
    · rw [norm_mul, sphereRatio, norm_div, Complex.norm_of_nonneg (by linarith), ← mul_div_assoc,
        div_lt_iff₀ (norm_pos_iff.2 hden)]
      linarith [norm_nonneg (p - I * (Real.pi * c : ℝ))]
    · filter_upwards [hsnd.eventually ((isOpen_lt
        (f := fun x : ℂ => wallScale e η₀ * ‖x + I * (Real.pi * c : ℝ)‖)
        (g := fun x : ℂ => ‖x - I * (Real.pi * c : ℝ)‖) (by fun_prop)
        (by fun_prop)).mem_nhds hneg)] with q hq
      rw [innerFold, if_pos hq, neg_one_mul]
  by_cases hpos : wallScale e η₀ * ‖p - I * (Real.pi * c : ℝ)‖ < ‖p + I * (Real.pi * c : ℝ)‖
  · have hden : p - I * ((Real.pi * -c : ℝ) : ℂ) ≠ 0 := fun h => by
      have h' : p + I * (Real.pi * c : ℝ) = 0 := by rw [← h]; push_cast; ring
      rw [h', norm_zero] at hpos
      nlinarith [norm_nonneg (p - I * (Real.pi * c : ℝ))]
    refine (hcap (ψ := fun x => (wallScale e η₀ : ℂ) * conj (sphereRatio (-c) x)) 1 (by simp)
      (contDiffAt_const.mul (conjCLE.contDiff.contDiffAt.comp p
        (eventually_contDiffAt_sphereRatio hden).self_of_nhds)) ?_).congr_of_eventuallyEq ?_
    · rw [norm_mul, Complex.norm_conj, sphereRatio_neg, sphereRatio, inv_div, norm_div,
        Complex.norm_of_nonneg (by linarith), ← mul_div_assoc,
        div_lt_iff₀ (lt_of_le_of_lt (mul_nonneg (by linarith) (norm_nonneg _)) hpos)]
      linarith [norm_nonneg (p + I * (Real.pi * c : ℝ))]
    · filter_upwards [hsnd.eventually ((isOpen_lt
        (f := fun x : ℂ => wallScale e η₀ * ‖x - I * (Real.pi * c : ℝ)‖)
        (g := fun x : ℂ => ‖x + I * (Real.pi * c : ℝ)‖) (by fun_prop)
        (by fun_prop)).mem_nhds hpos)] with q hq
      have hq' : ¬wallScale e η₀ * ‖q.2 + I * (Real.pi * c : ℝ)‖ <
          ‖q.2 - I * (Real.pi * c : ℝ)‖ := fun h => by
        nlinarith [norm_nonneg (q.2 + I * (Real.pi * c : ℝ)),
          norm_nonneg (q.2 - I * (Real.pi * c : ℝ))]
      rw [innerFold, if_neg hq', if_pos hq, one_mul]
  obtain ⟨ψ, hψ, hev⟩ := exists_innerFold_eventuallyEq (Δ := Δ) hR hη₀ hη₁ hε hcollar he heh hc
    heε hv hneg hpos
  exact (hband hψ).congr_of_eventuallyEq hev

end Construction

omit [TopologicalSpace M] in
/-- Outside the middle the deformation runs in the torus at real levels. -/
theorem foldDisc_outer (hη₀ : 0 < η₀) (he : 0 < e) (heh : e < η₀ / 4) (he1 : e < 1 / 2)
    (hc : 0 < c) (hcπ : Real.pi * c < 1 / 100)
    (hH : ∀ u ∈ ball (0 : ℂ) 9, ContDiffAt ℝ ∞ (holeCoord c) u ∧
      Injective (fderiv ℝ (holeCoord c) u) ∧ ‖holeCoord c u‖ ≤ 10 * c ∧
        (1 < ‖u‖ → c < ‖holeCoord c u‖))
    (s : ℝ) {p : ℂ} (hp : 1 / 4 ≤ ‖p‖) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ ‖ζ‖ ≤ 10 * c ∧ (1 ≤ ‖p‖ → ‖ζ‖ = c / ‖p‖) ∧
      foldDisc R E j N Δ e η₀ c (s, p) =
        R (⟨ζ.re, 1 + ((1 - s) + s / (1 - e / 2)) * ζ.im⟩, (N : ℂ) + ((s * Δ : ℝ) : ℂ)) := by
  have hp0 : p ≠ 0 := norm_pos_iff.1 (by linarith)
  have hu : p⁻¹ ∈ ball (0 : ℂ) 9 := by
    rw [mem_ball_zero_iff, norm_inv, inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  have h10 := (hH _ hu).2.2.1
  refine ⟨holeCoord c p⁻¹, holeCoord_ne_zero hc hH hu (inv_ne_zero hp0), h10, fun h => ?_, ?_⟩
  · have hn : ‖p⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h
    rw [holeCoord_of_le (by rw [← Complex.sq_norm]; nlinarith [norm_nonneg p⁻¹]), norm_mul,
      Complex.norm_of_nonneg hc.le, norm_inv, ← div_eq_mul_inv]
  · rw [foldDisc, if_neg (not_lt.2 hp), bandFold_flat hη₀ he (by linarith) (by linarith)]
    refine ((abs_im_le_norm _).trans h10).trans ?_
    nlinarith [Real.two_le_pi]

/-- The deformation misses the puncture. -/
theorem foldDisc_ne_puncture (hR : IsTube J gaussLattice R) (hη₀ : 0 < η₀) (hη₁ : η₀ ≤ 1 / 2)
    (he : 0 < e) (heh : e < η₀ / 4) (hc : 0 < c) (hcπ : Real.pi * c < 1 / 100) (hΔ : Δ ≠ 0)
    (hH : ∀ u ∈ ball (0 : ℂ) 9, ContDiffAt ℝ ∞ (holeCoord c) u ∧
      Injective (fderiv ℝ (holeCoord c) u) ∧ ‖holeCoord c u‖ ≤ 10 * c ∧
        (1 < ‖u‖ → c < ‖holeCoord c u‖))
    (hEne : ∀ (q : ℂ) (a : ℝ), ‖q‖ ≤ 1 → |a| ≤ e / 4 → E (q, (a : ℂ)) ≠ R (0, (N : ℂ)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p : ℂ) :
    foldDisc R E j N Δ e η₀ c (s, p) ≠ R (0, (N : ℂ)) := by
  intro hbad
  have he1 : e < 1 / 2 := by linarith
  have hκ := two_le_wallScale hη₀ he he1
  rcases le_or_gt (1 / 4) ‖p‖ with hp | hp
  · obtain ⟨ζ, h0, h10, -, heq⟩ := foldDisc_outer (R := R) (E := E) (j := j) (N := N) (Δ := Δ)
      hη₀ he heh he1 hc hcπ hH s hp
    rw [heq] at hbad
    obtain ⟨-, hl⟩ := (hR.eq_iff _ _).1 hbad
    set μ := (1 - s) + s / (1 - e / 2)
    have hm : μ ∈ Icc (1 : ℝ) 2 := by
      have h1 : s ≤ s / (1 - e / 2) := by rw [le_div_iff₀ (by linarith)]; nlinarith [hs.1]
      have h2 : s / (1 - e / 2) ≤ 2 * s := by rw [div_le_iff₀ (by linarith)]; nlinarith [hs.1]
      exact ⟨by linarith, by linarith [hs.1, hs.2]⟩
    obtain ⟨⟨m, hm'⟩, n, hn⟩ := mem_gaussLattice.1 hl
    simp only [zero_sub, neg_re, neg_im] at hm' hn
    have hc1 : c < 1 / 200 := by nlinarith [Real.two_le_pi]
    have hti := abs_le.1 ((abs_im_le_norm ζ).trans h10)
    have htr := abs_le.1 ((abs_re_le_norm ζ).trans h10)
    have hn1 : n = -1 := by
      have h1 : (-2 : ℤ) < n := by exact_mod_cast (show (-2 : ℝ) < n by nlinarith [hm.1, hm.2])
      have h2 : n < 0 := by exact_mod_cast (show (n : ℝ) < 0 by nlinarith [hm.1, hm.2])
      omega
    have hm1 : m = 0 := by
      have h1 : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
      have h2 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
      omega
    rw [hn1] at hn
    rw [hm1] at hm'
    push_cast at hn hm'
    have hzero : μ * ζ.im = 0 := by linarith
    exact h0 (Complex.ext (by simp; linarith)
      (by simpa using (mul_eq_zero.1 hzero).resolve_left (by linarith [hm.1])))
  · rw [foldDisc, if_pos hp, innerFold] at hbad
    have hv : |(1 - s) * (e / 4)| ≤ e / 4 := by
      rw [abs_of_nonneg (mul_nonneg (by linarith [hs.2]) (by linarith))]
      exact mul_le_of_le_one_left (by linarith) (by linarith [hs.1])
    split_ifs at hbad with ha hb
    · refine hEne _ _ ?_ (by rwa [abs_neg]) hbad
      rw [norm_mul, sphereRatio, norm_div, Complex.norm_of_nonneg (by linarith), ← mul_div_assoc]
      exact div_le_one_of_le₀ ha.le (norm_nonneg _)
    · refine hEne _ _ ?_ hv hbad
      rw [norm_mul, Complex.norm_conj, sphereRatio_neg, sphereRatio, inv_div, norm_div,
        Complex.norm_of_nonneg (by linarith), ← mul_div_assoc]
      exact div_le_one_of_le₀ hb.le (norm_nonneg _)
    obtain ⟨hξ0, hτ⟩ := exists_sphereRatio_eq_exp hη₀ he he1 hc ha hb
    set ζ := log (sphereRatio c p) / (2 * Real.pi * I) with hζ
    obtain ⟨hw, hl⟩ := (hR.eq_iff _ _).1 hbad
    simp only [zero_sub] at hl
    have hl' : (bandFold j N Δ e η₀ (s, ζ)).1 ∈ gaussLattice := by simpa using neg_mem hl
    rcases le_or_gt (1 / 2 - e / 2) |ζ.im| with hcorner | hflat
    · exact bandFold_corner_notMem hη₀ hη₁ he heh hs hτ hcorner hl'
    rw [bandFold_flat hη₀ he (by linarith) (by linarith) s hflat.le] at hw hl'
    have hs0 : s = 0 := by
      have := congrArg Complex.re hw
      simp at this
      exact this.resolve_right hΔ
    obtain ⟨⟨m, hm'⟩, n, hn⟩ := mem_gaussLattice.1 hl'
    simp only [hs0, sub_zero, zero_div, add_zero, one_mul] at hm' hn
    obtain ⟨hb1, hb2⟩ := abs_lt.1 hflat
    have hn1 : n = 1 := by
      have h1' : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
      have h2' : n < (2 : ℤ) := by exact_mod_cast (show (n : ℝ) < 2 by linarith)
      omega
    rw [hn1] at hn
    push_cast at hn
    have hint : ζ = (m : ℂ) := Complex.ext (by simp [hm']) (by simp; linarith)
    have h1 : sphereRatio c p = 1 := by
      rw [← exp_log hξ0, show log (sphereRatio c p) = 2 * Real.pi * I * ζ by
        rw [hζ, mul_div_cancel₀ _ two_pi_I_ne_zero], hint]
      exact exp_eq_one_iff.2 ⟨m, by ring⟩
    have hden : p - I * (Real.pi * c : ℝ) ≠ 0 := fun h => hξ0 (by
      rw [sphereRatio, h, div_zero])
    rw [sphereRatio, div_eq_one_iff_eq hden] at h1
    exact sphereAxis_ne_zero hc (by linear_combination h1 / 2)

/-- Where the end of the deformation is folded. -/
def foldSet (e c : ℝ) : Set ℂ :=
  {p | ‖p‖ < 1 / 4 ∧ (Real.exp (2 * Real.pi * (1 / 2 - e / 4)) * ‖p + I * (Real.pi * c : ℝ)‖ <
      ‖p - I * (Real.pi * c : ℝ)‖ ∨ Real.exp (2 * Real.pi * (1 / 2 - e / 4)) *
      ‖p - I * (Real.pi * c : ℝ)‖ < ‖p + I * (Real.pi * c : ℝ)‖)}

/-- The distances from the poles are exchanged by the conjugation. -/
theorem norm_conj_add_sub (c : ℝ) (p : ℂ) :
    ‖conj p + I * (Real.pi * c : ℝ)‖ = ‖p - I * (Real.pi * c : ℝ)‖ ∧
      ‖conj p - I * (Real.pi * c : ℝ)‖ = ‖p + I * (Real.pi * c : ℝ)‖ := by
  constructor <;> rw [← Complex.norm_conj] <;> simp [sub_eq_add_neg]

/-- The fold set is open. -/
theorem isOpen_foldSet (e c : ℝ) : IsOpen (foldSet e c) :=
  (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt
      (f := fun p : ℂ => Real.exp (2 * Real.pi * (1 / 2 - e / 4)) * ‖p + I * (Real.pi * c : ℝ)‖)
      (g := fun p : ℂ => ‖p - I * (Real.pi * c : ℝ)‖) (by fun_prop) (by fun_prop)).union (isOpen_lt
      (f := fun p : ℂ => Real.exp (2 * Real.pi * (1 / 2 - e / 4)) * ‖p - I * (Real.pi * c : ℝ)‖)
      (g := fun p : ℂ => ‖p + I * (Real.pi * c : ℝ)‖) (by fun_prop) (by fun_prop)))

/-- The fold set is symmetric. -/
theorem conj_mem_foldSet {p : ℂ} : conj p ∈ foldSet e c ↔ p ∈ foldSet e c := by
  simp only [foldSet, mem_ofPred_eq, Complex.norm_conj, (norm_conj_add_sub c p).1,
    (norm_conj_add_sub c p).2, or_comm]

/-- At the end the two halves of the outer band differ by a period. -/
theorem bandFold_one_conj (hR : IsTube J gaussLattice R) (he : 0 < e) (he1 : e < 1) {ζ : ℂ}
    (h : 1 / 2 - e / 4 ≤ ζ.im) :
    R (bandFold j N Δ e η₀ (1, ζ)) = R (bandFold j N Δ e η₀ (1, conj ζ)) := by
  obtain ⟨hf, -⟩ := cornerArc_of_le he he1 h
  have hbl : foldBlend e η₀ (-ζ.im) = foldBlend e η₀ ζ.im := by
    simp only [foldBlend, neg_neg]
    exact add_comm _ _
  have hd : (1 - e / 2 : ℝ) ≠ 0 := by linarith
  have hk : cornerArc e ζ.im / (1 - e / 2) = 1 / 2 := by
    rw [hf, div_eq_iff hd]; ring
  refine Eq.trans (congrArg R ?_)
    (hR.apply_add (l := I) (mem_gaussLattice.2 ⟨⟨0, by simp⟩, 1, by simp⟩) _ _)
  simp only [bandFold, sub_self, zero_smul, one_smul, zero_add, foldedBand, conj_re, conj_im, hbl,
    cornerArc_neg, cornerRise_neg, neg_div, hk]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
  ring

/-- The end of the deformation is kept by the conjugation on the fold set. -/
theorem foldDisc_conj (hR : IsTube J gaussLattice R) (hη₀ : 0 < η₀) (he : 0 < e)
    (he1 : e < 1 / 2) (hc : 0 < c) {p : ℂ} (hp : p ∈ foldSet e c) :
    foldDisc R E j N Δ e η₀ c (1, conj p) = foldDisc R E j N Δ e η₀ c (1, p) := by
  obtain ⟨hp4, hpU⟩ := hp
  have hκ := two_le_wallScale hη₀ he he1
  obtain ⟨e1, e2⟩ := norm_conj_add_sub c p
  have hs1 : sphereRatio c (conj p) = conj (sphereRatio (-c) p) := by
    simp [sphereRatio, map_div₀, sub_eq_add_neg]
  have hs2 : sphereRatio (-c) (conj p) = conj (sphereRatio c p) := by
    simp [sphereRatio, map_div₀, sub_eq_add_neg]
  simp only [foldDisc, Complex.norm_conj, if_pos hp4, innerFold, e1, e2, sub_self, zero_mul,
    neg_zero, hs1, hs2, conj_conj]
  by_cases ha : wallScale e η₀ * ‖p + I * (Real.pi * c : ℝ)‖ < ‖p - I * (Real.pi * c : ℝ)‖
  · rw [if_neg (fun h => by
      nlinarith [norm_nonneg (p + I * (Real.pi * c : ℝ)),
        norm_nonneg (p - I * (Real.pi * c : ℝ))]), if_pos ha, if_pos ha]
  by_cases hb : wallScale e η₀ * ‖p - I * (Real.pi * c : ℝ)‖ < ‖p + I * (Real.pi * c : ℝ)‖
  · rw [if_pos hb, if_neg ha, if_pos hb]
  rw [if_neg hb, if_neg ha, if_neg ha, if_neg hb]
  obtain ⟨hξ0, -⟩ := exists_sphereRatio_eq_exp hη₀ he he1 hc ha hb
  set ζ := log (sphereRatio c p) / (2 * Real.pi * I) with hζ
  have hexp : exp (2 * Real.pi * I * ζ) = sphereRatio c p := by
    rw [hζ, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log hξ0]
  have hexp' : exp (2 * Real.pi * I * conj ζ) = conj (sphereRatio (-c) p) := by
    rw [sphereRatio_neg, ← hexp, ← exp_neg, ← exp_conj]
    congr 1
    simp [map_ofNat]
  rw [← bandFold_congr hR (ζ := conj ζ) (by
    rw [hexp', mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (hexp' ▸ exp_ne_zero _)])]
  rcases hpU with h | h
  · rw [(exp_mul_norm_lt_iff hexp).1] at h
    exact (bandFold_one_conj hR he (by linarith) h.le).symm
  · rw [(exp_mul_norm_lt_iff hexp).2] at h
    have := bandFold_one_conj (j := j) (N := N) (Δ := Δ) (η₀ := η₀) hR he (by linarith)
      (ζ := conj ζ) (by rw [conj_im]; linarith)
    rwa [conj_conj] at this

omit [TopologicalSpace M] in
/-- In the middle off the fold set the end is at the deep level. -/
theorem foldDisc_one_middle (hη₀ : 0 < η₀) (he : 0 < e) (heh : e < η₀ / 4) (he1 : e < 1 / 2)
    (hc : 0 < c) {p : ℂ} (hp4 : ‖p‖ < 1 / 4) (hp : p ∉ foldSet e c) :
    ∃ z : ℂ, foldDisc R E j N Δ e η₀ c (1, p) = R (z, (N : ℂ) + (Δ : ℂ)) := by
  simp only [foldSet, mem_ofPred_eq, not_and, not_or, not_lt] at hp
  obtain ⟨g1, g2⟩ := hp hp4
  have hκκ : Real.exp (2 * Real.pi * (1 / 2 - e / 4)) ≤ wallScale e η₀ := by
    rw [wallScale]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have ha : ¬wallScale e η₀ * ‖p + I * (Real.pi * c : ℝ)‖ < ‖p - I * (Real.pi * c : ℝ)‖ :=
    not_lt.2 (g1.trans (mul_le_mul_of_nonneg_right hκκ (norm_nonneg _)))
  have hb : ¬wallScale e η₀ * ‖p - I * (Real.pi * c : ℝ)‖ < ‖p + I * (Real.pi * c : ℝ)‖ :=
    not_lt.2 (g2.trans (mul_le_mul_of_nonneg_right hκκ (norm_nonneg _)))
  obtain ⟨hξ0, -⟩ := exists_sphereRatio_eq_exp hη₀ he he1 hc ha hb
  set ζ := log (sphereRatio c p) / (2 * Real.pi * I) with hζ
  have hexp : exp (2 * Real.pi * I * ζ) = sphereRatio c p := by
    rw [hζ, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log hξ0]
  rw [← not_lt, (exp_mul_norm_lt_iff hexp).1, not_lt] at g1
  rw [← not_lt, (exp_mul_norm_lt_iff hexp).2, not_lt] at g2
  have hbl : foldBlend e η₀ ζ.im = 0 :=
    foldBlend_eq_zero hη₀ (abs_le.2 ⟨by linarith, by linarith⟩)
  refine ⟨(foldedBand N Δ e η₀ ζ).1, ?_⟩
  rw [foldDisc, if_pos (show ‖((1 : ℝ), p).2‖ < 1 / 4 from hp4), innerFold, if_neg ha, if_neg hb]
  refine congrArg R (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp [bandFold, foldedBand, hbl, ← hζ]

variable {W : Set M} {ι : Type*} [T2Space M]

/-- **Compressed tori are foldable.** -/
theorem isFoldable_compressedDisc (S : DualSystem J W ι) (i : ι) (hN : N ≤ 0)
    (hη₀ : 0 < η₀) (hη₁ : η₀ ≤ 1 / 2) (hε : 0 < ε)
    (hcollar : ∀ ζ v : ℂ, |ζ.im| < ε → ‖v‖ < ε → E (exp (2 * Real.pi * I * ζ), v) =
      S.torus i (⟨ζ.re, 1 / 2 + (exp (-(turnAngle j ζ.re : ℝ) * I) * v).re⟩,
        ⟨N + (exp (-(turnAngle j ζ.re : ℝ) * I) * v).im, η₀ + ζ.im⟩))
    (he : 0 < e) (heh : e < η₀ / 4) (hc : 0 < c) (hcπ : Real.pi * c < 1 / 100)
    (hH : ∀ u ∈ ball (0 : ℂ) 9, ContDiffAt ℝ ∞ (holeCoord c) u ∧
      Injective (fderiv ℝ (holeCoord c) u) ∧ ‖holeCoord c u‖ ≤ 10 * c ∧
        (1 < ‖u‖ → c < ‖holeCoord c u‖))
    (hE : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ E (ball 0 2 ×ˢ ball 0 rE)) (herE : e / 4 < rE)
    (heε : e / 4 < ε)
    (hEW : ∀ (q : ℂ) (a : ℝ), ‖q‖ ≤ 1 → |a| ≤ e / 4 → E (q, (a : ℂ)) ∈ W) :
    IsFoldable J W (S.torus i) N c fun p => compressedDisc (S.torus i) E j N e η₀ c (p, 0) := by
  intro K hK hKW
  have hR : IsTube J gaussLattice (S.torus i) := S.isTube i
  have he1 : e < 1 / 2 := by linarith
  obtain ⟨Na, hNa⟩ := S.thin K hKW hK
  -- the deep level
  obtain ⟨Δ, hΔN, hΔa⟩ : ∃ Δ : ℝ, Δ < 0 ∧ N + Δ < Na :=
    ⟨min (Na - 1) (N - 1) - N, by linarith [min_le_right (Na - 1) (N - 1)],
      by linarith [min_le_left (Na - 1) (N - 1)]⟩
  have hpunct : ∀ w : ℂ, w.re ≤ 0 → S.torus i (0, w) ∉ W := fun w hw h =>
    (S.mem_iff i 0 w hw).1 h (zero_mem _)
  have hdeep : ∀ z : ℂ, S.torus i (z, (N : ℂ) + (Δ : ℂ)) ∉ K := fun z =>
    hNa i z _ (by simpa using hΔa)
  -- the tube round the puncture
  obtain ⟨ρ, hρ, hρK⟩ : ∃ ρ > (0 : ℝ), ∀ z : ℂ, ‖z‖ < ρ → ∀ q ∈ Icc Δ 0,
      S.torus i (z, (N : ℂ) + (q : ℂ)) ∉ K := by
    have h : ∀ᶠ z : ℂ in 𝓝 0, ∀ q ∈ Icc Δ 0, S.torus i (z, (N : ℂ) + (q : ℂ)) ∉ K :=
      isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun z q => S.torus i (z, (N : ℂ) + ((q : ℝ) : ℂ)) ∉ K) fun q hq =>
          ((hR.contMDiff.continuous.comp (by fun_prop : Continuous fun x : ℂ × ℝ =>
            (x.1, (N : ℂ) + (x.2 : ℂ)))).tendsto ((0 : ℂ), q)).eventually
            (hK.isClosed.isOpen_compl.mem_nhds fun h =>
              hpunct _ (by simp; linarith [hq.2]) (hKW h))
    obtain ⟨ρ, hρ, hsub⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨ρ, hρ, fun z hz => hsub (by rwa [dist_zero_right])⟩
  obtain ⟨R₁, hR₁, hR₁ρ⟩ : ∃ R₁ : ℝ, 2 ≤ R₁ ∧ 2 * c < R₁ * ρ := by
    refine ⟨max 1 (2 * c / ρ) + 1, by linarith [le_max_left 1 (2 * c / ρ)], ?_⟩
    rw [← div_lt_iff₀ hρ]
    linarith [le_max_right 1 (2 * c / ρ)]
  set cb : ℂ → ℝ := fun p => Real.smoothTransition (2 - ‖p‖ ^ 2 / R₁ ^ 2) with hcb
  have hcb1 : ∀ p : ℂ, ‖p‖ ≤ R₁ → cb p = 1 := fun p hp => by
    refine Real.smoothTransition.one_of_one_le ?_
    have : ‖p‖ ^ 2 / R₁ ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg p) hp 2
    linarith
  have h01 : ∀ (t : ℝ) p, Real.smoothTransition t * cb p ∈ Icc (0 : ℝ) 1 := fun t p =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  refine ⟨fun q => foldDisc (S.torus i) E j N Δ e η₀ c (Real.smoothTransition q.1 * cb q.2, q.2),
    2 * R₁, foldSet e c, by linarith, ?_, fun t p hp => ?_, fun t p => ?_, fun p => ?_,
    isOpen_foldSet e c, fun p => conj_mem_foldSet, fun p hp => ?_, fun p hp => ?_⟩
  · suffices h : ContMDiff 𝓘(ℝ, ℝ × ℂ) J ∞ fun q : ℝ × ℂ =>
        foldDisc (S.torus i) E j N Δ e η₀ c (Real.smoothTransition q.1 * cb q.2, q.2) by
      rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    intro q
    have hg : ContDiff ℝ ∞ fun q : ℝ × ℂ => (Real.smoothTransition q.1 * cb q.2, q.2) :=
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub
          (((contDiff_norm_sq ℝ).comp contDiff_snd).div_const _)))).prodMk contDiff_snd
    exact (contMDiffAt_foldDisc (Δ := Δ) hR hη₀ hη₁ hε hcollar he heh hc hcπ hH hE herE heε
      (h01 q.1 q.2) q.2).comp (f := fun q : ℝ × ℂ => (Real.smoothTransition q.1 * cb q.2, q.2)) q
      hg.contMDiff.contMDiffAt
  · have h0 : cb p = 0 := by
      refine Real.smoothTransition.zero_of_nonpos ?_
      have : 4 ≤ ‖p‖ ^ 2 / R₁ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    simp only [h0, mul_zero, foldDisc_zero]
    rw [compressedDisc_rim hR N he he1 heh hc hcπ (show 3 / 4 < ‖p‖ by linarith)
      (by simpa using (show (0 : ℝ) < η₀ / 32 by linarith)), add_zero]
  · exact foldDisc_ne_puncture hR hη₀ hη₁ he heh hc hcπ hΔN.ne hH
      (fun q a hq ha h => hpunct N (by simpa using hN) (h ▸ hEW q a hq ha)) (h01 t p) p
  · simp only [Real.smoothTransition.zero, zero_mul, foldDisc_zero]
  · have h1 : ∀ z : ℂ, ‖z‖ < 1 / 4 → cb z = 1 := fun z hz => hcb1 z (by linarith)
    simp only [Real.smoothTransition.one, one_mul, h1 p hp.1,
      h1 (conj p) (by rw [Complex.norm_conj]; exact hp.1)]
    exact foldDisc_conj hR hη₀ he he1 hc hp
  · simp only [Real.smoothTransition.one, one_mul]
    rcases le_or_gt (1 / 4) ‖p‖ with hp4 | hp4
    · obtain ⟨ζ, -, h10, hfar, heq⟩ := foldDisc_outer (R := S.torus i) (E := E) (j := j) (N := N)
        (Δ := Δ) hη₀ he heh he1 hc hcπ hH (cb p) hp4
      refine ⟨_, _, heq, ?_⟩
      rw [heq]
      rcases le_or_gt ‖p‖ R₁ with h | h
      · rw [hcb1 p h, one_mul]
        exact hdeep _
      set μ := (1 - cb p) + cb p / (1 - e / 2) with hμ
      rw [show (⟨ζ.re, 1 + μ * ζ.im⟩ : ℂ) = ⟨ζ.re, μ * ζ.im⟩ + I from
        Complex.ext (by simp) (by simp [add_comm]),
        hR.apply_add (mem_gaussLattice.2 ⟨⟨0, by simp⟩, 1, by simp⟩)]
      have hb0 : 0 ≤ cb p := Real.smoothTransition.nonneg _
      have hb1 : cb p ≤ 1 := Real.smoothTransition.le_one _
      refine hρK _ ?_ _ ⟨by nlinarith, by nlinarith⟩
      have hμ2 : μ ^ 2 ≤ 2 ^ 2 := by
        have h2 : cb p / (1 - e / 2) ≤ 2 * cb p := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have h3 : 0 ≤ cb p / (1 - e / 2) := div_nonneg hb0 (by linarith)
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hn : ‖(⟨ζ.re, μ * ζ.im⟩ : ℂ)‖ ≤ 2 * ‖ζ‖ := by
        rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
          Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
        nlinarith [mul_self_nonneg ζ.re, mul_self_nonneg ζ.im]
      rw [hfar (by linarith)] at hn
      refine hn.trans_lt ?_
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
      nlinarith
    · rw [hcb1 p (by linarith)]
      obtain ⟨z, hz⟩ := foldDisc_one_middle (R := S.torus i) (E := E) (j := j) (N := N) (Δ := Δ)
        hη₀ he heh he1 hc hp4 hp
      exact ⟨z, Δ, hz, hz ▸ hdeep z⟩

end DiscEmbedding
