/-
Discs attached along an arc keep a plane set squeezable.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Squeeze
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Squares and discs in squeezable sets

An embedded square is squeezable, and so is an embedded disc.  A squeezable compact set stays
squeezable when a square is attached along a whole edge, or a disc along an arc of its circle:
the disc is pushed in the direction across the chord of the arc, after it has been narrowed
towards it, into a neighbourhood of the arc.

## Main results

* `Standardisation.isSqueezable_square`
* `Standardisation.isSqueezable_disc`
* `Standardisation.IsSqueezable.attach_square_of_isCompact`
* `Standardisation.IsSqueezable.attach_disc`
-/

noncomputable section

open Set Filter Function Metric Complex
open scoped Topology ContDiff Manifold

namespace Standardisation

/-- A point of the plane times `I`, as a diffeomorphism: the quarter turn. -/
def quarterTurn : ℂ ≃ₘ[ℝ] ℂ :=
  ⟨⟨fun z => z * I, fun z => z * -I, fun z => by simp [mul_assoc], fun z => by simp [mul_assoc]⟩,
    (contDiff_id.mul contDiff_const).contMDiff, (contDiff_id.mul contDiff_const).contMDiff⟩

/-- A diffeomorphism of the line, supported in an interval, which takes a subinterval into a
prescribed one and fixes what is below a level. -/
theorem exists_line_squeeze {lo b hi δ : ℝ} (hlb : lo < b) (hbh : b < hi) (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ t ∉ Icc lo hi, g t = t) ∧
      g lo = lo ∧ g b ≤ lo + δ ∧ g b ≤ b ∧ StrictMono g := by
  obtain ⟨m, hm⟩ : ∃ m, m = (lo + hi) / 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = min (lo + δ) b := ⟨_, rfl⟩
  have hc1 : lo < c := hc ▸ lt_min (by linarith) hlb
  have hc2 : c ≤ b := hc ▸ min_le_right _ _
  obtain ⟨g₀, hg, hg', hgid, hgv⟩ := Skein.LevelSlide.exists_contDiff_deriv_pos_eq_id
    (a := b - m) (c := c - m) (r := (hi - lo) / 2) (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith)
  have hd : ∀ t, HasDerivAt (fun t => m + g₀ (t - m)) (deriv g₀ (t - m)) t := fun t => by
    simpa using ((hg.differentiable (by simp) _).hasDerivAt.comp t
      ((hasDerivAt_id t).sub_const m)).const_add m
  have hpos : ∀ t, 0 < deriv (fun t => m + g₀ (t - m)) t := fun t => (hd t).deriv ▸ hg' _
  refine ⟨fun t => m + g₀ (t - m), contDiff_const.add (hg.comp (contDiff_id.sub contDiff_const)),
    hpos, fun t ht => ?_, ?_, ?_, ?_, strictMono_of_deriv_pos hpos⟩
  · rw [mem_Icc, not_and_or, not_le, not_le] at ht
    dsimp only
    rw [hgid _ (by rcases ht with h | h
                   · exact le_abs.2 (Or.inr (by linarith))
                   · exact le_abs.2 (Or.inl (by linarith)))]
    ring
  · dsimp only
    rw [hgid _ (le_abs.2 (Or.inr (by linarith)))]
    ring
  · dsimp only
    rw [hgv, add_sub_cancel, hc]
    exact min_le_left _ _
  · dsimp only
    rw [hgv, add_sub_cancel]
    exact hc2

/-- A smooth cut-off of an interval. -/
theorem exists_plateau {a b ν : ℝ} (hν : 0 < ν) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t ∈ Icc a b, χ t = 1) ∧
      (∀ t ∉ Icc (a - ν) (b + ν), χ t = 0) ∧ ∀ t, χ t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨fun t => Real.smoothTransition ((t - (a - ν)) / ν) *
    Real.smoothTransition (((b + ν) - t) / ν), ?_, fun t ht => ?_, fun t ht => ?_,
    fun t => ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩⟩
  · exact (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  · dsimp only
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul] <;>
      rw [le_div_iff₀ hν] <;> linarith [ht.1, ht.2]
  · rw [mem_Icc, not_and_or, not_le, not_le] at ht
    dsimp only
    rcases ht with ht | ht
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hν.le), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (a := b + ν - t) (by linarith) hν.le), mul_zero]

/-- A neighbourhood of an axis-parallel rectangle contains a larger one. -/
theorem exists_box_subset {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {O : Set ℂ} (hO : IsOpen O)
    (hsub : Icc a b ×ℂ Icc c d ⊆ O) :
    ∃ ν > 0, Icc (a - ν) (b + ν) ×ℂ Icc (c - ν) (d + ν) ⊆ O := by
  obtain ⟨ν, hν, hνO⟩ := ((isCompact_Icc (a := a) (b := b)).reProdIm
    (isCompact_Icc (a := c) (b := d))).exists_thickening_subset_open hO hsub
  refine ⟨ν / 4, by positivity, fun z hz => ?_⟩
  have hcl : ∀ {a b : ℝ}, a ≤ b → ∀ t ∈ Icc (a - ν / 4) (b + ν / 4),
      ∃ t' ∈ Icc a b, |t - t'| ≤ ν / 4 := fun {a b} hab t ⟨h1, h2⟩ => by
    rcases le_total t a with h | h
    · exact ⟨a, ⟨le_rfl, hab⟩, by rw [abs_le]; constructor <;> linarith⟩
    rcases le_total t b with h' | h'
    · exact ⟨t, ⟨h, h'⟩, by rw [sub_self, abs_zero]; linarith⟩
    · exact ⟨b, ⟨hab, le_rfl⟩, by rw [abs_le]; constructor <;> linarith⟩
  rw [mem_reProdIm] at hz
  obtain ⟨x, hx, hx'⟩ := hcl hab _ hz.1
  obtain ⟨y, hy, hy'⟩ := hcl hcd _ hz.2
  refine hνO (mem_thickening_iff.2 ⟨(x : ℂ) + (y : ℂ) * I, ?_, ?_⟩)
  · rw [mem_reProdIm]
    simpa using ⟨hx, hy⟩
  · rw [Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp
    linarith

/-- A rectangle has a diffeomorphism supported near it that makes it as small as prescribed,
about its lower left corner. -/
theorem exists_diffeomorph_box {a b c d δ : ℝ} (hab : a < b) (hcd : c < d) (hδ : 0 < δ)
    {O : Set ℂ} (hO : IsOpen O) (hsub : Icc a b ×ℂ Icc c d ⊆ O) :
    ∃ h : ℂ ≃ₘ[ℝ] ℂ, IsSupported h O ∧
      ∀ z ∈ Icc a b ×ℂ Icc c d, h z ∈ Icc a (a + δ) ×ℂ Icc c (c + δ) := by
  obtain ⟨ν, hν, hbox⟩ := exists_box_subset hab.le hcd.le hO hsub
  obtain ⟨g₁, hg₁, hg₁', hg₁id, hg₁a, hg₁b, hg₁bd, hg₁m⟩ :=
    exists_line_squeeze hcd (show d < d + ν by linarith) hδ
  obtain ⟨g₂, hg₂, hg₂', hg₂id, hg₂a, hg₂b, -, hg₂m⟩ :=
    exists_line_squeeze hab (show b < b + ν by linarith) hδ
  obtain ⟨χ₁, hχ₁, hχ₁1, hχ₁0, hχ₁01⟩ := exists_plateau (a := a) (b := b) hν
  obtain ⟨χ₂, hχ₂, hχ₂1, hχ₂0, hχ₂01⟩ := exists_plateau (a := -d) (b := -c) hν
  obtain ⟨k₁, hk₁re, hk₁im, hk₁id⟩ := exists_diffeomorph_vertical hg₁ hg₁' hg₁id hχ₁ hχ₁01 hχ₁0
  obtain ⟨k₂, hk₂re, hk₂im, hk₂id⟩ := exists_diffeomorph_vertical hg₂ hg₂' hg₂id hχ₂ hχ₂01 hχ₂0
  set k := (quarterTurn.trans k₂).trans quarterTurn.symm
  have hkim : ∀ z, (k z).im = z.im := fun z => by
    show ((k₂ (z * I)) * -I).im = z.im
    simp [hk₂re]
  have hkre : ∀ z, (k z).re = z.re + χ₂ (-z.im) * (g₂ z.re - z.re) := fun z => by
    show ((k₂ (z * I)) * -I).re = _
    simp [hk₂im]
  refine ⟨k₁.trans k, IsSupported.trans ?_ ?_, fun z hz => ?_⟩
  · exact ⟨_, isCompact_Icc.reProdIm isCompact_Icc,
      (reProdIm_subset_iff.2 (prod_mono le_rfl (Icc_subset_Icc (by linarith) le_rfl))).trans hbox,
      hk₁id⟩
  · refine ⟨Icc a (b + ν) ×ℂ Icc (c - ν) (d + ν), isCompact_Icc.reProdIm isCompact_Icc,
      (reProdIm_subset_iff.2 (prod_mono (Icc_subset_Icc (by linarith) le_rfl) le_rfl)).trans hbox,
      fun z hz => ?_⟩
    refine Complex.ext ?_ (hkim z)
    rw [hkre]
    rw [mem_reProdIm, not_and_or] at hz
    rcases hz with hz | hz
    · simp [hg₂id _ hz]
    · rw [hχ₂0 _ (fun h => hz ⟨by linarith [h.2], by linarith [h.1]⟩)]
      ring
  · rw [mem_reProdIm] at hz
    have hv : (k₁ z).im ∈ Icc c (c + δ) := by
      rw [hk₁im, hχ₁1 _ hz.1]
      constructor
      · linarith [hg₁m.monotone hz.2.1]
      · linarith [hg₁m.monotone hz.2.2]
    have hvd : (k₁ z).im ≤ d := by
      rw [hk₁im, hχ₁1 _ hz.1]
      linarith [hg₁m.monotone hz.2.2]
    rw [mem_reProdIm]
    refine ⟨?_, ?_⟩
    · show (k (k₁ z)).re ∈ Icc a (a + δ)
      rw [hkre, hk₁re, hχ₂1 _ ⟨by linarith [hvd], by linarith [hv.1]⟩]
      constructor
      · linarith [hg₂m.monotone hz.1.1]
      · linarith [hg₂m.monotone hz.1.2]
    · show (k (k₁ z)).im ∈ Icc c (c + δ)
      rw [hkim]
      exact hv

/-- An embedded rectangle in an open set is squeezable there. -/
theorem isSqueezable_square {N O : Set ℂ} (hN : IsOpen N) {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hO : IsOpen O) (hQ : Icc a b ×ℂ Icc c d ⊆ O) {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f O)
    (hfi : InjOn f O) (hfd : ∀ z ∈ O, (fderiv ℝ f z).det ≠ 0) (hfN : f '' O ⊆ N) :
    IsSqueezable N (f '' (Icc a b ×ℂ Icc c d)) := by
  have hq : (⟨a, c⟩ : ℂ) ∈ O := hQ (mem_reProdIm.2 ⟨⟨le_rfl, hab.le⟩, le_rfl, hcd.le⟩)
  obtain ⟨ρ, hρ, hρN⟩ := Metric.isOpen_iff.1 hN _ (hfN ⟨_, hq, rfl⟩)
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1
    ((hf.continuousOn.isOpen_inter_preimage hO (isOpen_ball (x := f ⟨a, c⟩) (ε := ρ / 2))).mem_nhds
      ⟨hq, mem_ball_self (by positivity)⟩)
  obtain ⟨h, hh, hmap⟩ := exists_diffeomorph_box hab hcd (δ := δ / 4) (by positivity) hO hQ
  obtain ⟨h', hh', hconj⟩ := exists_diffeomorph_conj hO hf hfi hfd h hh
  refine ⟨f ⟨a, c⟩, ρ / 2, by positivity, by simpa [two_mul] using hρN, h', hh'.mono hfN, ?_⟩
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  rw [hconj z (hQ hz)]
  have hm := hmap z hz
  rw [mem_reProdIm] at hm
  refine (hδV ?_).2
  rw [mem_ball, Complex.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [sub_re, sub_im]
  rw [abs_of_nonneg (by linarith [hm.1.1]), abs_of_nonneg (by linarith [hm.2.1])]
  linarith [hm.1.2, hm.2.2]

/-- An embedded disc in an open set is squeezable there. -/
theorem isSqueezable_disc {N : Set ℂ} (hN : IsOpen N) (D : ℂ ≃ₘ[ℝ] ℂ)
    (hD : D '' closedBall 0 1 ⊆ N) : IsSqueezable N (D '' closedBall 0 1) := by
  obtain ⟨ρ, hρ, hρN⟩ := Metric.isOpen_iff.1 hN _ (hD ⟨0, mem_closedBall_self zero_le_one, rfl⟩)
  set O := D ⁻¹' N
  have hO : IsOpen O := hN.preimage D.continuous
  obtain ⟨μ, hμ, hμO⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hO
    fun z hz => hD ⟨z, hz, rfl⟩
  rw [cthickening_closedBall hμ.le zero_le_one] at hμO
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1
    ((isOpen_ball.preimage D.continuous).mem_nhds
      (show (0 : ℂ) ∈ D ⁻¹' ball (D 0) (ρ / 2) from mem_ball_self (by positivity)))
  set δ₁ := min (δ / 2) 1
  have hδ₁ : 0 < δ₁ := lt_min (by positivity) one_pos
  obtain ⟨g, hgin, hgout⟩ := Canon.exists_radialContraction (n := 2) (a := 1) (b := 1 + μ)
    zero_le_one (by linarith) hδ₁ (min_le_right _ _)
  set ι := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toDiffeomorph
  set k : ℂ ≃ₘ[ℝ] ℂ := (ι.trans g).trans ι.symm
  have hnorm : ∀ z, ‖(ι z : EuclideanSpace ℝ (Fin 2))‖ = ‖z‖ := fun z =>
    Complex.orthonormalBasisOneI.repr.norm_map z
  have hk : IsSupported k O := ⟨closedBall 0 (1 + μ), isCompact_closedBall _ _,
    by rwa [add_comm], fun z hz => by
      show ι.symm (g (ι z)) = z
      rw [hgout _ (by simpa [mem_closedBall_zero_iff, hnorm] using hz), ι.symm_apply_apply]⟩
  obtain ⟨h', hh', hconj⟩ := exists_diffeomorph_conj hO D.contDiff.contDiffOn D.injective.injOn
    (fun z _ => Schoenflies.det_fderiv_ne_zero D.toHomeomorph D.contDiff.contDiffAt
      D.symm.contDiff.contDiffAt) k hk
  refine ⟨D 0, ρ / 2, by positivity, by simpa [two_mul] using hρN, h',
    hh'.mono (image_preimage_subset _ _), ?_⟩
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  rw [hconj z (hD ⟨z, hz, rfl⟩)]
  refine hδV ?_
  rw [mem_closedBall_zero_iff] at hz
  rw [mem_ball_zero_iff, ← hnorm]
  show ‖ι (ι.symm (g (ι z)))‖ < δ
  rw [ι.apply_symm_apply, hgin _ (by simpa [hnorm] using hz), norm_smul,
    Real.norm_of_nonneg hδ₁.le, hnorm]
  calc δ₁ * ‖z‖ ≤ δ / 2 * 1 := mul_le_mul (min_le_left _ _) hz (norm_nonneg _) (by positivity)
    _ < δ := by linarith

/-- **Attaching a square to a compact set.**  A chart of a neighbourhood of the square in which
the set meets the square only in the bottom edge, containing it, and near that edge lies below
it keeps it squeezable with the square. -/
theorem IsSqueezable.attach_square_of_isCompact {N M : Set ℂ} (hM : IsSqueezable N M)
    (hMc : IsCompact M) (hN : IsOpen N) {O : Set ℂ} (hO : IsOpen O)
    (hQ : Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1 ⊆ O) {c : ℂ → ℂ}
    (hc : ContDiffOn ℝ ∞ c O) (hci : InjOn c O) (hcd : ∀ z ∈ O, (fderiv ℝ c z).det ≠ 0)
    (hcN : c '' (Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1) ⊆ N)
    (hbot : ∀ x ∈ Icc (-1 : ℝ) 1, c (x + ((-1 : ℝ) : ℂ) * I) ∈ M)
    (hmeet : ∀ z ∈ Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1, c z ∈ M →
      ∀ᶠ y in 𝓝 z, c y ∈ M → y.im ≤ -1) :
    IsSqueezable N (M ∪ c '' (Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1)) := by
  set O₁ := O ∩ c ⁻¹' N
  have hO₁ : IsOpen O₁ := hc.continuousOn.isOpen_inter_preimage hO hN
  set good := interior {y | c y ∈ M → y.im ≤ -1}
  have hgood : Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1 ⊆ O₁ ∩ good := fun z hz => by
    refine ⟨⟨hQ hz, hcN ⟨z, hz, rfl⟩⟩, mem_interior_iff_mem_nhds.2 ?_⟩
    by_cases hzM : c z ∈ M
    · exact hmeet z hz hzM
    · filter_upwards [(hc.contDiffAt (hO.mem_nhds (hQ hz))).continuousAt
        (hMc.isClosed.isOpen_compl.mem_nhds hzM)] with y hy h
      exact absurd h hy
  exact hM.attach_square (hO₁.inter isOpen_interior) hgood
    (hc.mono fun y hy => hy.1.1) (hci.mono fun y hy => hy.1.1) (fun y hy => hcd y hy.1.1)
    (by rintro _ ⟨y, hy, rfl⟩; exact hy.1.2) hbot
    fun y hy h => (interior_subset hy.2 : c y ∈ M → y.im ≤ -1) h

/-- The disc coordinate `x + u i ↦ x + u √(R² - x²) i`. -/
def discCoord (R : ℝ) (p : ℂ) : ℂ :=
  (p.re : ℂ) + ((p.im * Real.sqrt (R ^ 2 - p.re ^ 2) : ℝ) : ℂ) * I

/-- Its inverse. -/
def discCoordInv (R : ℝ) (z : ℂ) : ℂ :=
  (z.re : ℂ) + ((z.im / Real.sqrt (R ^ 2 - z.re ^ 2) : ℝ) : ℂ) * I

/-- The first coordinate is kept. -/
theorem discCoord_re (R : ℝ) (p : ℂ) : (discCoord R p).re = p.re := by simp [discCoord]

/-- The second coordinate of the disc coordinate. -/
theorem discCoord_im (R : ℝ) (p : ℂ) :
    (discCoord R p).im = p.im * Real.sqrt (R ^ 2 - p.re ^ 2) := by simp [discCoord]

/-- The first coordinate is kept back. -/
theorem discCoordInv_re (R : ℝ) (z : ℂ) : (discCoordInv R z).re = z.re := by simp [discCoordInv]

/-- The second coordinate of the inverse. -/
theorem discCoordInv_im (R : ℝ) (z : ℂ) :
    (discCoordInv R z).im = z.im / Real.sqrt (R ^ 2 - z.re ^ 2) := by simp [discCoordInv]

/-- The domain of the disc coordinate. -/
def discStrip (R : ℝ) : Set ℂ := Ioo (-R) R ×ℂ Ioo (-1 : ℝ) 1

/-- Over the strip the radicand is positive. -/
theorem radicand_pos {R : ℝ} {x : ℝ} (hx : |x| < R) : 0 < R ^ 2 - x ^ 2 := by
  have := pow_lt_pow_left₀ hx (abs_nonneg x) two_ne_zero
  rw [sq_abs] at this
  linarith

/-- The strip is open. -/
theorem isOpen_discStrip (R : ℝ) : IsOpen (discStrip R) :=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

/-- The disc coordinate is smooth on the strip, with the inverse `discCoordInv`. -/
theorem discCoord_spec {R : ℝ} {p : ℂ} (hp : p ∈ discStrip R) :
    ContDiffAt ℝ ∞ (discCoord R) p ∧ discCoordInv R (discCoord R p) = p ∧
      (fderiv ℝ (discCoord R) p).det ≠ 0 := by
  have h1 : ∀ q ∈ discStrip R, ContDiffAt ℝ ∞ (discCoord R) q ∧
      discCoordInv R (discCoord R q) = q := fun q hq => by
    rw [discStrip, mem_reProdIm] at hq
    have hs := radicand_pos (abs_lt.2 hq.1)
    refine ⟨(ofRealCLM.contDiff.contDiffAt.comp q reCLM.contDiff.contDiffAt).add
      ((ofRealCLM.contDiff.contDiffAt.comp q (imCLM.contDiff.contDiffAt.mul
        ((contDiffAt_const.sub (reCLM.contDiff.contDiffAt.pow 2)).sqrt hs.ne'))).mul
          contDiffAt_const), ?_⟩
    apply Complex.ext
    · rw [discCoordInv_re, discCoord_re]
    · rw [discCoordInv_im, discCoord_im, discCoord_re,
        mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hs).ne']
  have hp' := hp
  rw [discStrip, mem_reProdIm] at hp'
  have hs := radicand_pos (abs_lt.2 hp'.1)
  have hid : ContDiffAt ℝ ∞ (discCoordInv R) (discCoord R p) := by
    refine (ofRealCLM.contDiff.contDiffAt.comp _ reCLM.contDiff.contDiffAt).add
      ((ofRealCLM.contDiff.contDiffAt.comp _ (imCLM.contDiff.contDiffAt.div
        ((contDiffAt_const.sub (reCLM.contDiff.contDiffAt.pow 2)).sqrt ?_) ?_)).mul
          contDiffAt_const)
    · simpa [discCoord_re] using hs.ne'
    · simpa [discCoord_re] using (Real.sqrt_pos.2 hs).ne'
  exact ⟨(h1 p hp).1, (h1 p hp).2, Schoenflies.det_fderiv_ne_zero_of_eventually_leftInverse
    ((h1 p hp).1.differentiableAt (by simp)) (hid.differentiableAt (by simp))
    (eventually_of_mem ((isOpen_discStrip R).mem_nhds hp) fun q hq => (h1 q hq).2)⟩

/-- The strip goes into the disc of radius `R`. -/
theorem discCoord_mem {R : ℝ} (hR : 0 ≤ R) {p : ℂ} (hp : p ∈ discStrip R) :
    discCoord R p ∈ closedBall (0 : ℂ) R := by
  rw [discStrip, mem_reProdIm] at hp
  have hs := radicand_pos (abs_lt.2 hp.1)
  have hi : p.im ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_lt.2 hp.2).le
  rw [mem_closedBall_zero_iff, ← abs_norm, ← abs_of_nonneg hR, ← sq_le_sq,
    Complex.sq_norm, Complex.normSq_apply, discCoord_re, discCoord_im]
  have hle := mul_le_mul_of_nonneg_right hi hs.le
  have hsq := Real.sq_sqrt hs.le
  rw [abs_of_nonneg hR] at *
  calc p.re * p.re + p.im * √(R ^ 2 - p.re ^ 2) * (p.im * √(R ^ 2 - p.re ^ 2))
      = p.re ^ 2 + p.im ^ 2 * √(R ^ 2 - p.re ^ 2) ^ 2 := by ring
    _ ≤ R ^ 2 := by rw [hsq]; linarith

/-- A point of the closed unit disc comes from the middle of the strip. -/
theorem discCoord_discCoordInv {R : ℝ} (hR : 1 < R) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    discCoord R (discCoordInv R z) = z ∧ |(discCoordInv R z).im| ≤ 1 / R ∧
      |(discCoordInv R z).re| ≤ 1 := by
  have hzre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz
  have hs := radicand_pos (hzre.trans_lt hR)
  refine ⟨?_, ?_, discCoordInv_re R z ▸ hzre⟩
  · apply Complex.ext
    · rw [discCoord_re, discCoordInv_re]
    · rw [discCoord_im, discCoordInv_im, discCoordInv_re,
        div_mul_cancel₀ _ (Real.sqrt_pos.2 hs).ne']
  · rw [discCoordInv_im, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      div_le_div_iff₀ (Real.sqrt_pos.2 hs) (by linarith), one_mul]
    refine Real.le_sqrt_of_sq_le ?_
    have hn := Complex.sq_norm z
    rw [Complex.normSq_apply] at hn
    have h1 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
    rw [mul_pow, sq_abs]
    nlinarith [mul_nonneg (sq_nonneg z.re) (show (0 : ℝ) ≤ R ^ 2 - 1 by nlinarith)]

/-- A map of the line that keeps an interval and takes `[-1, 1]` into a slightly larger one. -/
theorem exists_narrowing {x₁ x₂ η S : ℝ} (hη : 0 < η) (h₁ : -1 < x₁ - η) (h₁₂ : x₁ ≤ x₂)
    (h₂ : x₂ + η < 1) (hS : 1 < S) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ t ∉ Icc (-S) S, g t = t) ∧
      (∀ t ∈ Icc (x₁ - η) (x₂ + η), g t = t) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, g t ∈ Icc (x₁ - 2 * η) (x₂ + 2 * η) := by
  obtain ⟨gr, hgr, hgr', hgrid, hgra, hgrb, -, hgrm⟩ := exists_line_squeeze
    (lo := x₂ + η) (b := 1) h₂ hS hη
  obtain ⟨gl, hgl, hgl', hglid, hgla, hglb, -, hglm⟩ := exists_line_squeeze
    (lo := -(x₁ - η)) (b := 1) (by linarith) hS hη
  have hglfix : ∀ t, x₁ - η ≤ t → gl (-t) = -t := fun t ht => by
    rcases ht.lt_or_eq with h | h
    · exact hglid _ fun hm => by linarith [hm.1]
    · rw [← h, hgla]
  have hgrfix : ∀ t, t ≤ x₂ + η → gr t = t := fun t ht => by
    rcases ht.lt_or_eq with h | h
    · exact hgrid _ fun hm => by linarith [hm.1]
    · rw [h, hgra]
  refine ⟨fun t => -gl (-gr t), (hgl.comp hgr.neg).neg, fun t => ?_, fun t ht => ?_,
    fun t ht => by simp only [hgrfix t ht.2, hglfix t ht.1, neg_neg], fun t ht => ?_⟩
  · have h2 : HasDerivAt (fun t => -gl (-gr t)) (-(deriv gl (-gr t) * -deriv gr t)) t :=
      ((hgl.differentiable (by simp) _).hasDerivAt.comp t
        (hgr.differentiable (by simp) t).hasDerivAt.neg).neg
    rw [h2.deriv]
    nlinarith [mul_pos (hgl' (-gr t)) (hgr' t)]
  · have h1 : gr t = t := hgrid _ fun hm => ht ⟨by linarith [hm.1], hm.2⟩
    have h2 : gl (-t) = -t := hglid _ fun hm => ht ⟨by linarith [hm.2], by linarith [hm.1]⟩
    simp [h1, h2]
  · have h1 : gr t ≤ x₂ + 2 * η := by linarith [hgrm.monotone ht.2]
    have h2 : -1 ≤ gr t := by
      have := hgrm.monotone ht.1
      rwa [hgrfix (-1) (by linarith)] at this
    constructor
    · show x₁ - 2 * η ≤ -gl (-gr t)
      linarith [hglm.monotone (show -gr t ≤ 1 by linarith)]
    · show -gl (-gr t) ≤ x₂ + 2 * η
      rcases le_or_gt (x₁ - η) (gr t) with h | h
      · rw [hglfix _ h]
        linarith
      · have := hglm.monotone (show -(x₁ - η) ≤ -gr t by linarith)
        rw [hgla] at this
        linarith

/-- Where a set near the disc keeps to a stretch of the lower half circle it keeps to it in the
coordinates of every slightly larger disc. -/
theorem eventually_mem_near_arc {M : Set ℂ} (hM : IsClosed M) {x₁ x₂ η : ℝ} (hη : 0 < η)
    (hη1 : η < 1)
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ M → ‖z‖ = 1 ∧ z.im < 0 ∧ z.re ∈ Icc x₁ x₂) :
    ∀ᶠ R in 𝓝 (1 : ℝ), 1 < R → ∀ p ∈ discStrip R, discCoord R p ∈ M →
      p.re ∈ Ioo (x₁ - η) (x₂ + η) ∧ p.im < -1 + η := by
  set G : Set (ℝ × ℂ) := {q | (q.2.re ∈ Ioo (x₁ - η) (x₂ + η) ∧ q.2.im < 0 ∧
    (1 - η) ^ 2 * (q.1 ^ 2 - q.2.re ^ 2) < q.2.im ^ 2) ∨ q.2 ∉ M}
  have hG : IsOpen G := by
    refine IsOpen.union ?_ (hM.isOpen_compl.preimage continuous_snd)
    exact (isOpen_Ioo.preimage (continuous_re.comp continuous_snd)).inter
      ((isOpen_lt (continuous_im.comp continuous_snd) continuous_const).inter
        (isOpen_lt (continuous_const.mul ((continuous_fst.pow 2).sub
          ((continuous_re.comp continuous_snd).pow 2)))
          ((continuous_im.comp continuous_snd).pow 2)))
  obtain ⟨U₁, U₂, hU₁, hU₂, hU₁1, hU₂B, hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : ℝ))) (isCompact_closedBall (0 : ℂ) 1) hG (by
      rintro ⟨R, z⟩ ⟨hR, hz⟩
      rw [mem_singleton_iff] at hR
      subst hR
      by_cases hzM : z ∈ M
      · obtain ⟨h1, h2, h3⟩ := h z hz hzM
        refine Or.inl ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, h2, ?_⟩
        have hsq := Complex.sq_norm z
        rw [h1, Complex.normSq_apply] at hsq
        show (1 - η) ^ 2 * (1 ^ 2 - z.re ^ 2) < z.im ^ 2
        rw [show (1 : ℝ) ^ 2 - z.re ^ 2 = z.im ^ 2 by nlinarith]
        exact mul_lt_of_lt_one_left (by nlinarith [h2]) (by nlinarith)
      · exact Or.inr hzM)
  obtain ⟨μ, hμ, hμU⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hU₂ hU₂B
  rw [cthickening_closedBall hμ.le zero_le_one] at hμU
  filter_upwards [hU₁.mem_nhds (hU₁1 rfl), Iio_mem_nhds (show (1 : ℝ) < μ + 1 by linarith)]
    with R hR hRμ hR1 p hp hpM
  have hmem := hsub (mk_mem_prod hR (hμU (closedBall_subset_closedBall (le_of_lt hRμ)
    (discCoord_mem (by linarith) hp))))
  rcases hmem with ⟨hre, him, hsq⟩ | hn
  · rw [discStrip, mem_reProdIm] at hp
    have hs := radicand_pos (abs_lt.2 hp.1)
    simp only [discCoord_re, discCoord_im, mul_pow, Real.sq_sqrt hs.le] at hre him hsq
    refine ⟨hre, ?_⟩
    have hneg : p.im < 0 := by
      by_contra hn
      exact absurd him (not_lt.2 (mul_nonneg (not_lt.1 hn) (Real.sqrt_nonneg _)))
    have h2 : (1 - η) ^ 2 < p.im ^ 2 := lt_of_mul_lt_mul_right hsq hs.le
    rw [sq_lt_sq, abs_of_pos (show 0 < 1 - η by linarith), abs_of_neg hneg] at h2
    linarith
  · exact absurd hpM hn

/-- Slightly larger discs see a rectangle over an arc of the lower half circle inside a
neighbourhood of the arc. -/
theorem eventually_box_subset {V : Set ℂ} (hV : IsOpen V) {x₁ x₂ : ℝ} (h₁₂ : x₁ ≤ x₂)
    (h : ∀ x ∈ Icc x₁ x₂, discCoord 1 (x + ((-1 : ℝ) : ℂ) * I) ∈ V) :
    ∃ ν > 0, ∀ᶠ R in 𝓝 (1 : ℝ), ∀ p ∈ Icc (x₁ - ν) (x₂ + ν) ×ℂ Icc (-1 - ν) (-1 + ν),
      discCoord R p ∈ V := by
  set Φ : ℝ × ℂ → ℂ := fun q => discCoord q.1 q.2
  have hΦc : Continuous Φ :=
    (continuous_ofReal.comp (continuous_re.comp continuous_snd)).add
      ((continuous_ofReal.comp ((continuous_im.comp continuous_snd).mul
        (Real.continuous_sqrt.comp ((continuous_fst.pow 2).sub
          ((continuous_re.comp continuous_snd).pow 2))))).mul continuous_const)
  obtain ⟨U₁, U₂, hU₁, hU₂, hU₁1, hU₂α, hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : ℝ)))
    ((isCompact_Icc (a := x₁) (b := x₂)).reProdIm (isCompact_singleton (x := (-1 : ℝ))))
    (hV.preimage hΦc) (by
      rintro ⟨R, p⟩ ⟨hR, hp⟩
      rw [mem_singleton_iff] at hR
      rw [mem_reProdIm, mem_singleton_iff] at hp
      subst hR
      have := h _ hp.1
      rwa [← hp.2, re_add_im_mul] at this)
  obtain ⟨ν, hν, hνU⟩ := exists_box_subset h₁₂ le_rfl hU₂
    (show Icc x₁ x₂ ×ℂ Icc (-1 : ℝ) (-1) ⊆ U₂ by rwa [Icc_self])
  exact ⟨ν, hν, eventually_of_mem (hU₁.mem_nhds (hU₁1 rfl)) fun R hR p hp =>
    hsub (mk_mem_prod hR (hνU hp))⟩

/-- **Attaching a disc along an arc.**  A diffeomorphism of the plane carries the closed disc
into `N`, and the squeezable compact set meets the image in a connected part of the lower half
of its circle: then it is squeezable with the disc. -/
theorem IsSqueezable.attach_disc {N M : Set ℂ} (hM : IsSqueezable N M) (hMc : IsCompact M)
    (hN : IsOpen N) (D : ℂ ≃ₘ[ℝ] ℂ) (hD : D '' closedBall 0 1 ⊆ N)
    (hsphere : ∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ M → ‖z‖ = 1 ∧ z.im < 0)
    (hconn : IsPreconnected (closedBall (0 : ℂ) 1 ∩ D ⁻¹' M))
    (hne : (closedBall (0 : ℂ) 1 ∩ D ⁻¹' M).Nonempty) :
    IsSqueezable N (M ∪ D '' closedBall 0 1) := by
  obtain ⟨cc, ρc, hρc, hball, h₀, hh₀, hM₀⟩ := hM
  set V := D ⁻¹' (h₀ ⁻¹' ball cc ρc)
  have hVo : IsOpen V := (isOpen_ball.preimage h₀.continuous).preimage D.continuous
  set α := closedBall (0 : ℂ) 1 ∩ D ⁻¹' M
  have hαc : IsCompact α :=
    (isCompact_closedBall _ _).inter_right (hMc.isClosed.preimage D.continuous)
  -- the interval under the arc
  have hJc : IsCompact (Complex.re '' α) := hαc.image continuous_re
  set x₁ := sInf (Complex.re '' α)
  set x₂ := sSup (Complex.re '' α)
  have hmem₁ : x₁ ∈ Complex.re '' α := hJc.sInf_mem (hne.image _)
  have hmem₂ : x₂ ∈ Complex.re '' α := hJc.sSup_mem (hne.image _)
  have hlt : ∀ x ∈ Complex.re '' α, |x| < 1 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := hsphere z hz.1 hz.2
    have := Complex.sq_norm z
    rw [h1, Complex.normSq_apply] at this
    rw [← sq_lt_one_iff_abs_lt_one]
    nlinarith
  have hx₁ : -1 < x₁ := (abs_lt.1 (hlt _ hmem₁)).1
  have hx₂ : x₂ < 1 := (abs_lt.1 (hlt _ hmem₂)).2
  have hx₁₂ : x₁ ≤ x₂ := csInf_le hJc.bddBelow hmem₂
  obtain ⟨ν, hν, hbox⟩ := eventually_box_subset hVo hx₁₂ fun x hx => by
    obtain ⟨z, hz, hzx⟩ := (hconn.image _ continuous_re.continuousOn).ordConnected.out
      hmem₁ hmem₂ hx
    obtain ⟨h1, h2⟩ := hsphere z hz.1 hz.2
    have hsq := Complex.sq_norm z
    rw [h1, Complex.normSq_apply, one_pow] at hsq
    have him : -Real.sqrt (1 - x ^ 2) = z.im := by
      rw [← hzx, show 1 - z.re ^ 2 = (-z.im) ^ 2 by nlinarith, Real.sqrt_sq (by linarith)]
      ring
    have hzeq : discCoord 1 (x + ((-1 : ℝ) : ℂ) * I) = z := by
      apply Complex.ext <;> simp [discCoord, hzx, him]
    exact hzeq ▸ hM₀ ⟨D z, hz.2, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = min (min ν (1 / 4)) (min (1 + x₁) (1 - x₂)) / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact half_pos (lt_min (lt_min hν (by norm_num)) (lt_min (by linarith) (by linarith)))
  have hηb : 2 * η ≤ ν ∧ 2 * η ≤ 1 / 4 ∧ 2 * η ≤ 1 + x₁ ∧ 2 * η ≤ 1 - x₂ := by
    rw [hη]
    have h1 := min_le_left (min ν (1 / 4)) (min (1 + x₁) (1 - x₂))
    have h2 := min_le_right (min ν (1 / 4)) (min (1 + x₁) (1 - x₂))
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [min_le_left ν (1 / 4 : ℝ), min_le_right ν (1 / 4 : ℝ),
        min_le_left (1 + x₁) (1 - x₂), min_le_right (1 + x₁) (1 - x₂)]
  obtain ⟨μ, hμ, hμN⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (hN.preimage D.continuous) fun z hz => hD ⟨z, hz, rfl⟩
  rw [cthickening_closedBall hμ.le zero_le_one] at hμN
  obtain ⟨R, hRbox, hRnear, hRμ, hR1⟩ :=
    (((hbox.filter_mono nhdsWithin_le_nhds).and (((eventually_mem_near_arc
      (M := D ⁻¹' M) (hMc.isClosed.preimage D.continuous) hη0 (x₁ := x₁) (x₂ := x₂)
      (by linarith) fun z hz hzM => ⟨(hsphere z hz hzM).1, (hsphere z hz hzM).2,
        csInf_le hJc.bddBelow ⟨z, ⟨hz, hzM⟩, rfl⟩,
        le_csSup hJc.bddAbove ⟨z, ⟨hz, hzM⟩, rfl⟩⟩).filter_mono nhdsWithin_le_nhds).and
      ((eventually_nhdsWithin_of_eventually_nhds
        (Iio_mem_nhds (show (1 : ℝ) < μ + 1 by linarith))).and
        (self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)))))).exists
  -- narrow the disc, then push it across
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ' = max (1 / R) (-1 + 2 * η) := ⟨_, rfl⟩
  have hρR : 1 / R ≤ ρ' := hρ' ▸ le_max_left _ _
  have hρ1 : ρ' < 1 := hρ' ▸ max_lt ((div_lt_one (by linarith)).2 hR1) (by linarith [hηb.2.1])
  obtain ⟨gh, hgh, hgh', hghid, hghfix, hghmem⟩ := exists_narrowing hη0
    (x₁ := x₁) (x₂ := x₂) (S := (1 + R) / 2) (by linarith [hηb.2.2.1]) hx₁₂
    (by linarith [hηb.2.2.2]) (by linarith)
  obtain ⟨gv, hgv, hgv', hgvid, hgva, hgvb, -, hgvm⟩ := exists_line_squeeze
    (lo := -1 + η) (b := ρ') (hi := (1 + ρ') / 2)
    (hρ' ▸ lt_max_of_lt_right (by linarith)) (by linarith) hη0
  obtain ⟨χh, hχh, hχh1, hχh0, hχh01⟩ := exists_plateau (a := -ρ') (b := ρ')
    (show 0 < (1 - ρ') / 2 by linarith)
  obtain ⟨χv, hχv, hχv1, hχv0, hχv01⟩ := exists_plateau (a := x₁ - 2 * η) (b := x₂ + 2 * η)
    (show 0 < (R - 1) / 2 by linarith)
  obtain ⟨kh, hkhre, hkhim, hkhid⟩ := exists_diffeomorph_vertical hgh hgh' hghid
    (χ := fun t => χh (-t)) (x₀ := -(ρ' + (1 - ρ') / 2)) (x₁ := ρ' + (1 - ρ') / 2)
    (hχh.comp contDiff_neg) (fun t => hχh01 _)
    (fun t ht => hχh0 _ fun hm => ht ⟨by linarith [hm.2], by linarith [hm.1]⟩)
  obtain ⟨kv, hkvre, hkvim, hkvid⟩ := exists_diffeomorph_vertical hgv hgv' hgvid hχv hχv01 hχv0
  set k := (quarterTurn.trans kh).trans quarterTurn.symm
  have hkim : ∀ z, (k z).im = z.im := fun z => by
    show ((kh (z * I)) * -I).im = z.im
    simp [hkhre]
  have hkre : ∀ z, (k z).re = z.re + χh z.im * (gh z.re - z.re) := fun z => by
    show ((kh (z * I)) * -I).re = _
    simp [hkhim]
  have hks : IsSupported k (discStrip R) := by
    refine ⟨Icc (-((1 + R) / 2)) ((1 + R) / 2) ×ℂ
      Icc (-(ρ' + (1 - ρ') / 2)) (ρ' + (1 - ρ') / 2), isCompact_Icc.reProdIm isCompact_Icc,
      reProdIm_subset_iff.2 (prod_mono (Icc_subset_Ioo (by linarith) (by linarith))
        (Icc_subset_Ioo (by linarith) (by linarith))), fun z hz => ?_⟩
    refine Complex.ext ?_ (hkim z)
    rw [hkre]
    rw [mem_reProdIm, not_and_or] at hz
    rcases hz with hz | hz
    · simp [hghid _ hz]
    · rw [hχh0 _ fun hm => hz ⟨by linarith [hm.1], by linarith [hm.2]⟩]
      ring
  have hkvs : IsSupported kv (discStrip R) := ⟨_, isCompact_Icc.reProdIm isCompact_Icc,
    reProdIm_subset_iff.2 (prod_mono
      (Icc_subset_Ioo (by linarith [hηb.2.2.1]) (by linarith [hηb.2.2.2]))
      (Icc_subset_Ioo (by linarith) (by linarith))), hkvid⟩
  obtain ⟨h', hh', hconj⟩ := exists_diffeomorph_conj (isOpen_discStrip R)
    (Φ := D ∘ discCoord R)
    (fun p hp => (D.contDiff.contDiffAt.comp p (discCoord_spec hp).1).contDiffWithinAt)
    (fun p hp q hq h => by
      rw [← (discCoord_spec hp).2.1, ← (discCoord_spec hq).2.1, D.injective h])
    (fun p hp => Schoenflies.det_fderiv_comp_ne_zero ((D.contDiff.differentiable (by simp)) _)
      ((discCoord_spec hp).1.differentiableAt (by simp))
      (Schoenflies.det_fderiv_ne_zero D.toHomeomorph D.contDiff.contDiffAt
        D.symm.contDiff.contDiffAt) (discCoord_spec hp).2.2)
    (k.trans kv) (hks.trans hkvs)
  have hcN : (D ∘ discCoord R) '' discStrip R ⊆ N := by
    rintro _ ⟨p, hp, rfl⟩
    exact hμN (closedBall_subset_closedBall hRμ.le (discCoord_mem (by linarith) hp))
  refine ⟨cc, ρc, hρc, hball, h'.trans h₀, (hh'.mono hcN).trans hh₀, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  show h' w ∈ h₀ ⁻¹' ball cc ρc
  obtain ⟨K, hK, hKc, hKid⟩ := hh'
  rcases hw with hw | ⟨z, hz, rfl⟩
  · by_cases hwO : w ∈ (D ∘ discCoord R) '' discStrip R
    · obtain ⟨p, hp, rfl⟩ := hwO
      obtain ⟨hre, him⟩ := hRnear hR1 p hp hw
      have h1 : k p = p := Complex.ext
        (by rw [hkre, hghfix _ ⟨hre.1.le, hre.2.le⟩]; ring) (hkim p)
      have h2 : kv p = p := Complex.ext (hkvre p) (by
        rw [hkvim, hgvid _ fun hm => by linarith [hm.1]]
        ring)
      rw [hconj p hp, show (k.trans kv) p = kv (k p) from rfl, h1, h2]
      exact hM₀ ⟨_, hw, rfl⟩
    · rw [hKid w fun hk => hwO (hKc hk)]
      exact hM₀ ⟨_, hw, rfl⟩
  · obtain ⟨hzc, hbound, hzre⟩ := discCoord_discCoordInv hR1 (mem_closedBall_zero_iff.1 hz)
    set p := discCoordInv R z
    have hρb := abs_le.1 (hbound.trans hρR)
    have hpO : p ∈ discStrip R := mem_reProdIm.2
      ⟨abs_lt.1 (hzre.trans_lt hR1), abs_lt.1 ((hbound.trans hρR).trans_lt hρ1)⟩
    rw [← hzc, show D (discCoord R p) = (D ∘ discCoord R) p from rfl, hconj p hpO]
    have h1re : (k p).re ∈ Icc (x₁ - 2 * η) (x₂ + 2 * η) := by
      rw [hkre, hχh1 _ hρb]
      simpa using hghmem _ (abs_le.1 hzre)
    have h2im : (kv (k p)).im ∈ Icc (-1 : ℝ) (-1 + 2 * η) := by
      rw [hkvim, hχv1 _ h1re, hkim]
      rcases lt_or_ge p.im (-1 + η) with h | h
      · rw [hgvid _ fun hm => by linarith [hm.1]]
        constructor <;> linarith
      · constructor
        · linarith [hgvm.monotone h]
        · linarith [hgvm.monotone hρb.2]
    refine hRbox (kv (k p)) ?_
    rw [mem_reProdIm, hkvre]
    exact ⟨⟨by linarith [h1re.1, hηb.1], by linarith [h1re.2, hηb.1]⟩,
      ⟨by linarith [h2im.1], by linarith [h2im.2, hηb.1]⟩⟩

end Standardisation
