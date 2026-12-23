/-
Periodic classes of two waves in bands.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.HS.ClassTransfer
import Canon.Lemmas.FloerAnalysis.ISO.BandField
import Canon.Lemmas.FloerAnalysis.ISO.LiftedDiscIndex

/-!
# Periodic classes of two waves

Two different small waves `v`, `v'` in disjoint bands cross, and a common point of the two tori
has one crossing in every band.  With the paths `n k` times round one disc leads from the point
to itself: in the band `k` it runs along the first wave and back along the second, staying
between the two.  So its domain is zero outside the bands and jumps by `n k` and `-n k`.  The
entries of the disc are distinct, as their bands are, and the field across the bands does not
vanish at them, so the index is zero.  The families may have further curves that miss the bands:
there the entries are constant, and the field is continued by one transverse to both families.

## Main results

* `FloerAnalysis.Isotopy.IsBandFamily.exists_periodicClass_of_bands`: the periodic classes of
  families with waves in some bands.
* `FloerAnalysis.Isotopy.IsBandFamily.exists_periodicClass`: those with waves in all bands.
* `FloerAnalysis.Isotopy.IsBandModel.hasPrescribedJumps`: the classes of the pair `(1, 2)` of the
  quadruple of a band model, as the passage of classes along triangles asks.
-/

noncomputable section

namespace FloerAnalysis

namespace Isotopy

open Set Function Filter Metric HeegaardFloer
open scoped Topology Manifold ContDiff Real ComplexConjugate

/-- A wave changes at most as fast as the sum of its coefficients says. -/
theorem abs_wave_sub_wave_le (v : ℝ × ℝ) (s t : ℝ) :
    |wave v s - wave v t| ≤ (|v.1| + |v.2|) * |s - t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_ : x ∈ (univ : Set ℝ)) => (hasDerivAt_wave v x).hasDerivWithinAt)
    (fun x _ => (abs_wave_le _ x).trans (le_of_eq (by rw [abs_neg, add_comm])))
    convex_univ (mem_univ t) (mem_univ s)
  simpa [Real.norm_eq_abs] using h

/-- The angle of a disc that runs from the angle `φ` at `-i` to `ψ` at `i`. -/
def sweepAngle (φ ψ : ℝ) (z : ℂ) : ℝ :=
  φ + (ψ - φ) / 2 * (1 + z.im)

/-- The height of the disc: the first wave for non-negative real part, then moving to the second
within a bound that the distance from the imaginary axis allows. -/
def sweepHeight (v v' : ℝ × ℝ) (φ ψ : ℝ) (z : ℂ) : ℝ :=
  wave v (sweepAngle φ ψ z) +
    max (-((|(v' - v).1| + |(v' - v).2|) * (|ψ - φ| / 2) * max (-z.re) 0))
      (min ((|(v' - v).1| + |(v' - v).2|) * (|ψ - φ| / 2) * max (-z.re) 0)
        (wave (v' - v) (sweepAngle φ ψ z)))

variable {v v' : ℝ × ℝ} {φ ψ : ℝ} {z : ℂ}

/-- The angle depends continuously on the point. -/
theorem continuous_sweepAngle (φ ψ : ℝ) : Continuous (sweepAngle φ ψ) :=
  continuous_const.add (continuous_const.mul (continuous_const.add Complex.continuous_im))

/-- The height depends continuously on the point. -/
theorem continuous_sweepHeight (v v' : ℝ × ℝ) (φ ψ : ℝ) :
    Continuous (sweepHeight v v' φ ψ) := by
  have hw : ∀ w, Continuous fun z => wave w (sweepAngle φ ψ z) := fun w =>
    (contDiff_wave w).continuous.comp (continuous_sweepAngle φ ψ)
  have hp : Continuous fun z : ℂ =>
      (|(v' - v).1| + |(v' - v).2|) * (|ψ - φ| / 2) * max (-z.re) 0 :=
    continuous_const.mul (Complex.continuous_re.neg.max continuous_const)
  exact (hw v).add (hp.neg.max (hp.min (hw _)))

/-- On the right half the height is the first wave. -/
theorem sweepHeight_of_nonneg (hz : 0 ≤ z.re) :
    sweepHeight v v' φ ψ z = wave v (sweepAngle φ ψ z) := by
  rw [sweepHeight, max_eq_right (neg_nonpos.2 hz)]
  simp

/-- On the left half of the circle the height is the second wave. -/
theorem sweepHeight_of_nonpos (hφ : wave (v - v') φ = 0) (hψ : wave (v - v') ψ = 0)
    (hz : ‖z‖ = 1) (hre : z.re ≤ 0) :
    sweepHeight v v' φ ψ z = wave v' (sweepAngle φ ψ z) := by
  set L := |(v' - v).1| + |(v' - v).2| with hL
  have h0 : wave (v' - v) φ = 0 := by
    rw [wave_sub] at hφ ⊢
    linarith
  have h2 : wave (v' - v) ψ = 0 := by
    rw [wave_sub] at hψ ⊢
    linarith
  have hL0 : 0 ≤ L * (|ψ - φ| / 2) := by positivity
  have hy : |z.im| ≤ 1 := hz ▸ Complex.abs_im_le_norm z
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have hxy : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  have hb1 : |wave (v' - v) (sweepAngle φ ψ z)| ≤ L * (|ψ - φ| / 2) * (1 + z.im) := by
    have h := abs_wave_sub_wave_le (v' - v) (sweepAngle φ ψ z) φ
    rw [h0, sub_zero, sweepAngle, add_sub_cancel_left, abs_mul, abs_div, abs_two,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + z.im), ← mul_assoc] at h
    exact h
  have hb2 : |wave (v' - v) (sweepAngle φ ψ z)| ≤ L * (|ψ - φ| / 2) * (1 - z.im) := by
    have h := abs_wave_sub_wave_le (v' - v) (sweepAngle φ ψ z) ψ
    rw [h2, sub_zero, sweepAngle,
      show φ + (ψ - φ) / 2 * (1 + z.im) - ψ = -((ψ - φ) / 2 * (1 - z.im)) by ring, abs_neg,
      abs_mul, abs_div, abs_two, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - z.im),
      ← mul_assoc] at h
    exact h
  have hb : |wave (v' - v) (sweepAngle φ ψ z)| ≤ L * (|ψ - φ| / 2) * max (-z.re) 0 := by
    rw [max_eq_left (neg_nonneg.2 hre)]
    rcases le_total (1 + z.im) (1 - z.im) with h | h
    · refine hb1.trans (mul_le_mul_of_nonneg_left ?_ hL0)
      nlinarith
    · refine hb2.trans (mul_le_mul_of_nonneg_left ?_ hL0)
      nlinarith
  obtain ⟨hlo, hhi⟩ := abs_le.1 hb
  rw [sweepHeight, min_eq_right hhi, max_eq_right hlo, wave_sub]
  ring

/-- The height stays between the two waves. -/
theorem abs_sweepHeight_lt {r : ℝ} (hv : |v.1| + |v.2| < r) (hv' : |v'.1| + |v'.2| < r)
    (φ ψ : ℝ) (z : ℂ) : |sweepHeight v v' φ ψ z| < r := by
  obtain ⟨a1, a2⟩ := abs_lt.1 ((abs_wave_le v (sweepAngle φ ψ z)).trans_lt hv)
  obtain ⟨b1, b2⟩ := abs_lt.1 ((abs_wave_le v' (sweepAngle φ ψ z)).trans_lt hv')
  have hp : 0 ≤ (|(v' - v).1| + |(v' - v).2|) * (|ψ - φ| / 2) * max (-z.re) 0 := by positivity
  rw [sweepHeight, wave_sub]
  generalize (|(v' - v).1| + |(v' - v).2|) * (|ψ - φ| / 2) * max (-z.re) 0 = c at hp
  rw [abs_lt]
  rcases le_total 0 (wave v' (sweepAngle φ ψ z) - wave v (sweepAngle φ ψ z)) with h | h
  · rw [max_eq_right ((neg_nonpos.2 hp).trans (le_min hp h))]
    constructor <;>
      linarith [min_le_right c (wave v' (sweepAngle φ ψ z) - wave v (sweepAngle φ ψ z)),
        le_min hp h]
  · rw [min_eq_right (h.trans hp)]
    constructor <;>
      linarith [le_max_right (-c) (wave v' (sweepAngle φ ψ z) - wave v (sweepAngle φ ψ z)),
        max_le (neg_nonpos.2 hp) h]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ} {K : Set S}
  {G : Fin d → ℝ × ℝ → S}

/-- A point of the graph of a wave at an angle, on the circle. -/
theorem IsBandFamily.bandCurve_exp {n : Type*} {G : n → ℝ × ℝ → S} (hG : IsBandFamily K G)
    (hv : |v.1| + |v.2| < 1) (k : n) (t : ℝ) : bandCurve G v k (Circle.exp t) = G k (t, wave v t) :=
  Manifold.circleDescent_exp ((hG.isCircleSystem_waveGraph hv).periodic k) t

/-- The graphs of a small wave form a curve family. -/
theorem IsBandFamily.isCurveFamily_bandCurve (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1) :
    CurveFamily.IsCurveFamily (bandCurve G v) := by
  have hs := hG.isCircleSystem_waveGraph hv
  refine Diag.isCurveFamily_of_isSmoothEmbedding hs.isSmoothEmbedding_circleDescent
    fun i j hij => ?_
  simp only [bandCurve, Manifold.range_circleDescent (hs.periodic _)]
  exact hs.disjoint hij

omit [RiemannSurface S] in
/-- A point of a band in the closed strip of height `r` lies in the compact part of that height. -/
theorem IsBandFamily.mem_compact_strip {n : Type*} {G : n → ℝ × ℝ → S} (hG : IsBandFamily K G)
    (i : n) {r : ℝ} {q : ℝ × ℝ} (hq : |q.2| ≤ r) :
    G i q ∈ ⋃ i, G i '' (Icc 0 (2 * π) ×ˢ Icc (-r) r) := by
  obtain ⟨θ, hθ, he⟩ := (hG.isBandSystem.periodic i q.2).exists_mem_Ico₀ Real.two_pi_pos q.1
  exact mem_iUnion.2 ⟨i, (θ, q.2), ⟨Ico_subset_Icc_self hθ, abs_le.1 hq⟩, he.symm⟩

/-- **A field for two families with waves in some bands.**  If two crossing families are small
waves in some bands and their other curves miss these bands, a continuous field is transverse to
both families and non-zero at the points of the bands between the waves. -/
theorem IsBandFamily.exists_field_of_bands {ι : Type*} [Finite ι] {G : ι → ℝ × ℝ → S}
    (hG : IsBandFamily K G) {r : ℝ} (hr : r < 1) (hv : |v.1| + |v.2| < r)
    (hv' : |v'.1| + |v'.2| < r) {a b : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b) {e : ι → Fin d}
    (hae : ∀ i, a (e i) = bandCurve G v i) (hbe : ∀ i, b (e i) = bandCurve G v' i)
    (hoff : ∀ k ∉ range e, ∀ i q, |(q : ℝ × ℝ).2| < 1 → G i q ∉ range (a k) ∪ range (b k)) :
    ∃ V : S → ℂ, TransverseField.IsContinuousField V ∧
      (∀ k t, (conj (velocity (a k) t) * V (a k t)).im ≠ 0) ∧
      (∀ k t, (conj (velocity (b k) t) * V (b k t)).im ≠ 0) ∧
      ∀ i q, |(q : ℝ × ℝ).2| < r → V (G i q) ≠ 0 := by
  classical
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  obtain ⟨W, hW, hWa, hWb⟩ := TransverseField.exists_transverse ha hb hab
    (sa := fun _ => 1) (sb := fun _ => 1) (fun _ => one_ne_zero) fun _ => one_ne_zero
  set C : Set S := ⋃ i, G i '' (Icc 0 (2 * π) ×ˢ Icc (-r) r) with hC
  set D : Set S := ⋃ k ∈ (range e)ᶜ, range (a k) ∪ range (b k) with hD
  have hDc : IsCompact D := (Set.toFinite _).isCompact_biUnion fun k _ =>
    (isCompact_range (ha.continuous k)).union (isCompact_range (hb.continuous k))
  have hCc : IsCompact C := isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image (hG.isBand i).contMDiff.continuous
  have hdis : Disjoint D C := disjoint_left.2 fun p hp hpC => by
    obtain ⟨i, q, ⟨-, hq⟩, rfl⟩ := mem_iUnion.1 hpC
    obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 hp
    exact hoff k hk i q ((abs_le.2 hq).trans_lt hr) hpk
  obtain ⟨χ, hχD, hχC, -, -⟩ := exists_continuous_one_zero_of_isCompact hDc hCc.isClosed hdis
  set V : S → ℂ := bandField G r + fun p => (χ p : ℂ) * W p with hVdef
  have hband : ∀ i q, |(q : ℝ × ℝ).2| ≤ r → V (G i q) = bandField G r (G i q) := fun i q hq => by
    simp [hVdef, show χ (G i q) = 0 from hχC (hG.mem_compact_strip i hq)]
  have hrest : ∀ k ∉ range e, ∀ p ∈ range (a k) ∪ range (b k), V p = W p := fun k hk p hp => by
    have h1 : χ p = 1 := hχD (mem_biUnion hk hp)
    have h0 : bandField G r p = 0 := by
      rw [bandField, dif_neg]
      rintro ⟨⟨i, q⟩, hq, rfl⟩
      exact hoff k hk i q hq hp
    simp [hVdef, h1, h0]
  refine ⟨V, fun φ hφ => ?_, fun k t => ?_, fun k t => ?_,
    fun i q hq => (hband i q hq.le).symm ▸ hG.bandField_ne_zero hr.le i hq⟩
  · refine ((hG.isContinuousField_bandField hr φ hφ).add
      (((Complex.continuous_ofReal.comp χ.continuous).continuousOn).mul (hW φ hφ))).congr ?_
    intro p _
    simp [hVdef, TransverseField.component, mul_add, mul_left_comm]
  · by_cases hk : k ∈ range e
    · obtain ⟨i, rfl⟩ := hk
      obtain ⟨s, rfl⟩ := Circle.exp_surjective t
      have h := hG.im_velocity_bandField_ne_zero hv hr.le i (Circle.exp s)
      rw [hG.bandCurve_exp (hv.trans hr), ← hband i _ ((abs_wave_le v s).trans hv.le)] at h
      rwa [hae, hG.bandCurve_exp (hv.trans hr)]
    · rw [hrest k hk _ (Or.inl (mem_range_self t))]
      exact fun h => by simpa [h] using hWa k t
  · by_cases hk : k ∈ range e
    · obtain ⟨i, rfl⟩ := hk
      obtain ⟨s, rfl⟩ := Circle.exp_surjective t
      have h := hG.im_velocity_bandField_ne_zero hv' hr.le i (Circle.exp s)
      rw [hG.bandCurve_exp (hv'.trans hr), ← hband i _ ((abs_wave_le v' s).trans hv'.le)] at h
      rwa [hbe, hG.bandCurve_exp (hv'.trans hr)]
    · rw [hrest k hk _ (Or.inr (mem_range_self t))]
      exact fun h => by simpa [h] using hWb k t

/-- A common point of the tori has its entries in the bands at crossings of the waves and the
others on common points of the other curves. -/
theorem IsBandFamily.exists_entries_of_mem_torus {ι : Type*} {G : ι → ℝ × ℝ → S}
    (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1)
    {a b : Fin d → Circle → S} {e : ι → Fin d} (hae : ∀ i, a (e i) = bandCurve G v i)
    (hbe : ∀ i, b (e i) = bandCurve G v' i)
    (hoff : ∀ k ∉ range e, ∀ i q, |(q : ℝ × ℝ).2| < 1 → G i q ∉ range (a k) ∪ range (b k))
    {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a)) (hx' : x ∈ torus (range ∘ b)) :
    ∃ (p : Fin d → S) (σ : Equiv.Perm (Fin d)) (φ : ι → ℝ) (α β : Fin d → ℝ),
      SymmetricProductSpace.mk p = x ∧ (∀ k, p k = a k (Circle.exp (α k))) ∧
      (∀ k, p k = b (σ k) (Circle.exp (β (σ k)))) ∧ (∀ i, σ (e i) = e i) ∧
      ∀ i, p (e i) = G i (φ i, wave v (φ i)) ∧ wave (v - v') (φ i) = 0 := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨p', hp', he⟩ := hx'
  obtain ⟨σ, hσ⟩ := (mk_fibres p' p).1 he
  choose u hu using fun k => show p k ∈ range (a k) from hp k
  choose u' hu' using fun k => show p' k ∈ range (b k) from hp' k
  choose α hα using fun k => Circle.exp_surjective (u k)
  choose β hβ using fun k => Circle.exp_surjective (u' k)
  have hpb : ∀ k, p k = b (σ k) (Circle.exp (β (σ k))) := fun k => by
    rw [hβ, hu', hσ]
    rfl
  have hpa : ∀ k, p k = a k (Circle.exp (α k)) := fun k => by rw [hα, hu]
  have key : ∀ i, σ (e i) = e i ∧
      ∃ φ, p (e i) = G i (φ, wave v φ) ∧ wave (v - v') φ = 0 := fun i => by
    have h1 : p (e i) = waveGraph G v i (α (e i)) := by
      rw [hpa, hae, hG.bandCurve_exp hv]
      rfl
    by_cases hk : σ (e i) ∈ range e
    · obtain ⟨j, hj⟩ := hk
      have h2 : p (e i) = waveGraph G v' j (β (σ (e i))) := by
        rw [hpb, ← hj, hbe, hG.bandCurve_exp hv']
        rfl
      obtain ⟨rfl, ⟨m, hm⟩, h0⟩ := hG.exists_eq_of_mem hv hv' (h1.symm.trans h2)
      exact ⟨hj.symm, α (e i), h1, by rw [hm, (periodic_wave _).int_mul m]; exact h0⟩
    · exact absurd (Or.inr ⟨_, (hpb (e i)).symm.trans h1⟩)
        (hoff _ hk i _ ((abs_wave_le v (α (e i))).trans_lt hv))
  choose hσe φ hφ using key
  exact ⟨p, σ, φ, α, β, rfl, hpa, hpb, hσe, hφ⟩

/-- **Periodic classes in some of the bands.**  Let two crossing families be two different small
waves in some bands and let their other curves miss these bands.  At a common point of the tori
are classes of index zero whose domains vanish off the curves outside the bands, jump by `n k`
across the waves of the first family and by `-n k` across those of the second, and do not jump
across the other curves. -/
theorem IsBandFamily.exists_periodicClass_of_bands [Nonempty S] {ι : Type*} [Finite ι]
    {G : ι → ℝ × ℝ → S} (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) {a b : Fin d → Circle → S}
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : CurveFamily.Crosses a b) {e : ι → Fin d} (he : Injective e)
    (hae : ∀ i, a (e i) = bandCurve G v i) (hbe : ∀ i, b (e i) = bandCurve G v' i)
    (hoff : ∀ k ∉ range e, ∀ i q, |(q : ℝ × ℝ).2| < 1 → G i q ∉ range (a k) ∪ range (b k))
    {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a)) (hx' : x ∈ torus (range ∘ b))
    (n : Fin d → ℤ) (hn : ∀ k ∉ range e, n k = 0) :
    ∃ (c : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (f : S → ℤ),
      IsDomain (range ∘ a) (range ∘ b) c f ∧ IsMaslovIndex (range ∘ a) (range ∘ b) c 0 ∧
      (∀ p ∈ offCurves (range ∘ a) (range ∘ b),
        (∀ i q, |(q : ℝ × ℝ).2| < 1 → G i q ≠ p) → f p = 0) ∧
      (∀ k t, (∀ j, a k (Circle.exp t) ∉ range (b j)) → HasJump f (a k) t (n k)) ∧
      ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (a j)) → HasJump f (b k) t (-n k) := by
  classical
  obtain ⟨p, σ, φ, α, β, rfl, hpa, hpb, hσe, hφ⟩ :=
    hG.exists_entries_of_mem_torus hv hv' hae hbe hoff hx hx'
  set ψ : ι → ℝ := fun i => φ i + n (e i) * (2 * π) with hψdef
  have hψ : ∀ i, wave (v - v') (ψ i) = 0 := fun i => by
    rw [hψdef, (periodic_wave _).int_mul, (hφ i).2]
  -- the entries of the disc
  set P : ℂ → Fin d → S := fun z => Function.extend e
    (fun i => G i (sweepAngle (φ i) (ψ i) z, sweepHeight v v' (φ i) (ψ i) z)) p with hP
  set va : Fin d → ℂ → ℝ := fun k z =>
    Function.extend e (fun i => sweepAngle (φ i) (ψ i) z) α k with hvadef
  set vb : Fin d → ℂ → ℝ := fun k z =>
    Function.extend e (fun i => sweepAngle (φ i) (ψ i) z) β k with hvbdef
  have hσ' : ∀ {k}, k ∉ range e → σ k ∉ range e := fun {k} hk ⟨i, hi⟩ =>
    hk ⟨i, σ.injective ((hσe i).trans hi)⟩
  have hPc : Continuous fun z => SymmetricProductSpace.mk (P z) :=
    SymmetricProductSpace.isQuotientMap_mk.continuous.comp (continuous_pi fun k => by
      by_cases hk : k ∈ range e
      · obtain ⟨i, rfl⟩ := hk
        simp only [hP, he.extend_apply]
        exact (hG.isBand i).contMDiff.continuous.comp
          ((continuous_sweepAngle _ _).prodMk (continuous_sweepHeight _ _ _ _))
      · simp only [hP, Function.extend_apply' _ _ _ hk]
        exact continuous_const)
  have hcont : ∀ γ k, Continuous fun z =>
      Function.extend e (fun i => sweepAngle (φ i) (ψ i) z) γ k := fun γ k => by
    by_cases hk : k ∈ range e
    · obtain ⟨i, rfl⟩ := hk
      simp only [he.extend_apply]
      exact continuous_sweepAngle _ _
    · simp only [Function.extend_apply' _ _ _ hk]
      exact continuous_const
  set u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) :=
    ⟨fun z => SymmetricProductSpace.mk (P z), hPc.comp continuous_subtype_val⟩
  have hval : ∀ z ∈ closedBall (0 : ℂ) 1,
      SymmetricProductSpace.mk (P z) = diskExtension u z := fun z hz => by
    rw [diskExtension, dif_pos hz]
    rfl
  have hright : ∀ z : ℂ, 0 ≤ z.re → P z = fun k => a k (Circle.exp (va k z)) := fun z hz => by
    funext k
    by_cases hk : k ∈ range e
    · obtain ⟨i, rfl⟩ := hk
      simp only [hP, hvadef, he.extend_apply, hae, hG.bandCurve_exp hv,
        sweepHeight_of_nonneg hz]
    · simp only [hP, hvadef, Function.extend_apply' _ _ _ hk, hpa]
  have hleft : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 →
      P z = fun k => b (σ k) (Circle.exp (vb (σ k) z)) := fun z hn hz => by
    funext k
    by_cases hk : k ∈ range e
    · obtain ⟨i, rfl⟩ := hk
      rw [hσe]
      simp only [hP, hvbdef, he.extend_apply, hbe, hG.bandCurve_exp hv',
        sweepHeight_of_nonpos (hφ i).2 (hψ i) hn hz]
    · simp only [hP, hvbdef, Function.extend_apply' _ _ _ hk,
        Function.extend_apply' _ _ _ (hσ' hk), hpb]
  have hperm : ∀ z, SymmetricProductSpace.mk (fun k => b (σ k) (Circle.exp (vb (σ k) z))) =
      SymmetricProductSpace.mk fun k => b k (Circle.exp (vb k z)) := fun z =>
    ((mk_fibres (fun k => b k (Circle.exp (vb k z))) _).2 ⟨σ, rfl⟩).symm
  have hend : ∀ z : ℂ, z = -Complex.I ∨ z = Complex.I → SymmetricProductSpace.mk (P z) =
      SymmetricProductSpace.mk p := fun z hz => by
    refine congrArg _ (funext fun k => ?_)
    by_cases hk : k ∈ range e
    · obtain ⟨i, rfl⟩ := hk
      simp only [hP, he.extend_apply]
      rcases hz with rfl | rfl
      · rw [sweepHeight_of_nonneg (by simp), (hφ i).1]
        simp [sweepAngle]
      · rw [sweepHeight_of_nonneg (by simp),
          show sweepAngle (φ i) (ψ i) Complex.I = ψ i by simp [sweepAngle]; ring, hψdef,
          (hG.isBand i).periodic_int, (periodic_wave v).int_mul, (hφ i).1]
    · simp only [hP, Function.extend_apply' _ _ _ hk]
  have hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b))
      (SymmetricProductSpace.mk p) (SymmetricProductSpace.mk p) u := by
    refine ⟨fun z hz => hend z (Or.inl hz), fun z hz => hend z (Or.inr hz),
      fun z _ hre => ⟨P z, fun k => ?_, rfl⟩,
      fun z hn hre => ⟨fun k => b k (Circle.exp (vb k z)), fun k => mem_range_self _, ?_⟩⟩
    · rw [hright _ hre]
      exact mem_range_self _
    · rw [← hperm, ← hleft _ hn hre]
      rfl
  -- the boundary angles
  have harc : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
  have hla : IsBoundaryLift a u (-(π / 2)) (π / 2)
      fun k t => va k (Complex.exp (t * Complex.I)) :=
    ⟨fun k => ((hcont α k).comp (by fun_prop)).continuousOn, fun t ht => by
      rw [← hval _ (harc t), hright]
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht⟩
  have hlb : IsBoundaryLift b u (π / 2) (3 * π / 2)
      fun k t => vb k (Complex.exp (t * Complex.I)) :=
    ⟨fun k => ((hcont β k).comp (by fun_prop)).continuousOn, fun t ht => by
      rw [← hval _ (harc t), hleft _ (Complex.norm_exp_ofReal_mul_I t), hperm]
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])⟩
  -- the passages
  have hpass : ∀ γ k t,
      crossCount t (Function.extend e (fun i => sweepAngle (φ i) (ψ i) (-Complex.I)) γ k)
        (Function.extend e (fun i => sweepAngle (φ i) (ψ i) Complex.I) γ k) = n k := fun γ k t => by
    by_cases hk : k ∈ range e
    · obtain ⟨i, rfl⟩ := hk
      simp only [he.extend_apply]
      rw [show sweepAngle (φ i) (ψ i) (-Complex.I) = φ i by simp [sweepAngle],
        show sweepAngle (φ i) (ψ i) Complex.I = ψ i by simp [sweepAngle]; ring, hψdef,
        DomainDetermines.crossCount_add_int_mul]
    · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk, crossCount_self,
        hn k hk]
  obtain ⟨f, hf⟩ := exists_isDomain (Quot.mk _ ⟨u, hu⟩ :
    WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) _ _)
  refine ⟨_, f, hf, ?_, fun s hs hsG => ?_, fun k t ht => ?_, fun k t ht => ?_⟩
  · -- the index
    set r := (1 + max (|v.1| + |v.2|) (|v'.1| + |v'.2|)) / 2 with hr
    have hvr : |v.1| + |v.2| < r := by
      rw [hr]
      linarith [le_max_left (|v.1| + |v.2|) (|v'.1| + |v'.2|)]
    have hv'r : |v'.1| + |v'.2| < r := by
      rw [hr]
      linarith [le_max_right (|v.1| + |v.2|) (|v'.1| + |v'.2|)]
    have hr1 : r < 1 := by
      rw [hr]
      linarith [max_lt hv hv']
    obtain ⟨V, hV, hVa, hVb, hVG⟩ :=
      hG.exists_field_of_bands hr1 hvr hv'r ha hb hab hae hbe hoff
    refine IND.isMaslovIndex_zero_of_lift ha hb hab hV hVa hVb hu fun z hz =>
      ⟨P z, fun k l h => ?_, hval z hz, fun k => ?_⟩
    · have hband : ∀ i, |sweepHeight v v' (φ i) (ψ i) z| < 1 := fun i =>
        abs_sweepHeight_lt hv hv' _ _ _
      by_cases hk : k ∈ range e <;> by_cases hl : l ∈ range e
      · obtain ⟨i, rfl⟩ := hk
        obtain ⟨j, rfl⟩ := hl
        simp only [hP, he.extend_apply] at h
        rw [hG.eq_of_apply_eq i j _ _ (hband i) (hband j) h]
      · obtain ⟨i, rfl⟩ := hk
        simp only [hP, he.extend_apply, Function.extend_apply' _ _ _ hl] at h
        exact absurd (Or.inl ⟨_, (h.trans (hpa l)).symm⟩) (hoff l hl i _ (hband i))
      · obtain ⟨j, rfl⟩ := hl
        simp only [hP, he.extend_apply, Function.extend_apply' _ _ _ hk] at h
        exact absurd (Or.inl ⟨_, (h.symm.trans (hpa k)).symm⟩) (hoff k hk j _ (hband j))
      · simp only [hP, Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hl,
          hpa] at h
        by_contra hne
        exact Set.disjoint_left.1 (ha.disjoint hne) ⟨_, rfl⟩ ⟨_, h.symm⟩
    · by_cases hk : k ∈ range e
      · obtain ⟨i, rfl⟩ := hk
        simp only [hP, he.extend_apply]
        exact hVG i _ (abs_sweepHeight_lt hvr hv'r _ _ _)
      · simp only [hP, Function.extend_apply' _ _ _ hk, hpa]
        intro h
        exact hVa k (Circle.exp (α k)) (by rw [h, mul_zero, Complex.zero_im])
  · -- no entry at a point off the bands and the curves
    refine ((hf s hs 0).1 ⟨u, hu, rfl, ∅, fun _ => 0, fun z hz => ?_, by simp, by simp⟩).symm
    simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    intro q hq k hk
    obtain ⟨τ, hτ⟩ := (mk_fibres _ _).1 ((hval z hz).trans hq.symm)
    have hks : P z (τ k) = s := (congrFun hτ k).symm.trans hk
    by_cases hk' : τ k ∈ range e
    · obtain ⟨i, hi⟩ := hk'
      rw [← hi] at hks
      simp only [hP, he.extend_apply] at hks
      exact hsG i _ (abs_sweepHeight_lt hv hv' _ _ _) hks
    · simp only [hP, Function.extend_apply' _ _ _ hk', hpa] at hks
      exact (notMem_of_mem_offCurves hs).1 _ ⟨_, hks⟩
  · have h := hasJump_lower ha hb hu hla (fun w => hasWindingAt_of_isDomain hu hf) k t ht
    simp only [ModelDisk.exp_neg_pi_div_two_mul_I, ModelDisk.exp_pi_div_two_mul_I'] at h
    rwa [hpass] at h
  · have h := hasJump_upper ha hb hu hlb (fun w => hasWindingAt_of_isDomain hu hf) k t ht
    simp only [ModelDisk.exp_three_pi_div_two_mul_I, ModelDisk.exp_pi_div_two_mul_I'] at h
    rwa [crossCount_swap, hpass] at h

/-- **Periodic classes.**  At a common point `x` of the tori of two different small waves there
are classes of index zero whose domains vanish outside the bands and jump by `n k` across the
first wave of the band `k` and by `-n k` across the second. -/
theorem IsBandFamily.exists_periodicClass [Nonempty S] (hG : IsBandFamily K G)
    (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v')
    {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ bandCurve G v))
    (hx' : x ∈ torus (range ∘ bandCurve G v')) (n : Fin d → ℤ) :
    ∃ (c : WhitneyClass (torus (range ∘ bandCurve G v)) (torus (range ∘ bandCurve G v')) x x)
      (f : S → ℤ), IsDomain (range ∘ bandCurve G v) (range ∘ bandCurve G v') c f ∧
      IsMaslovIndex (range ∘ bandCurve G v) (range ∘ bandCurve G v') c 0 ∧
      (∀ p, (∀ i q, |(q : ℝ × ℝ).2| < 1 → G i q ≠ p) → f p = 0) ∧
      (∀ k t, (∀ j, bandCurve G v k (Circle.exp t) ∉ range (bandCurve G v' j)) →
        HasJump f (bandCurve G v k) t (n k)) ∧
      ∀ k t, (∀ j, bandCurve G v' k (Circle.exp t) ∉ range (bandCurve G v j)) →
        HasJump f (bandCurve G v' k) t (-n k) := by
  obtain ⟨c, f, hf, hμ, hout, hj, hj'⟩ := hG.exists_periodicClass_of_bands hv hv'
    (hG.isCurveFamily_bandCurve hv) (hG.isCurveFamily_bandCurve hv')
    (fun i j s t hst => (hG.isTransverse_waveGraph hv hv' hne).velocity_circleDescent
      (hG.isCircleSystem_waveGraph hv) (hG.isCircleSystem_waveGraph hv') i j s t hst)
    (e := id) injective_id (fun _ => rfl) (fun _ => rfl) (fun k hk => absurd ⟨k, rfl⟩ hk) hx hx' n
    fun k hk => absurd ⟨k, rfl⟩ hk
  refine ⟨c, f, hf, hμ, fun p hp => hout p ?_ hp, hj, hj'⟩
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, comp_apply,
    hG.range_bandCurve, mem_range, not_or, not_exists]
  exact ⟨fun i t => hp i _ ((abs_wave_le v t).trans_lt hv),
    fun i t => hp i _ ((abs_wave_le v' t).trans_lt hv')⟩

/-- **Classes of the quadruple of a band model.**  Every generator of the pair `(1, 2)` has
periodic classes of index zero with all jumps. -/
theorem IsBandModel.hasPrescribedJumps {D : PointedDiagram} {z Q : Set D.Surface}
    {G : Fin D.d → ℝ × ℝ → D.Surface} {v : Fin 3 → ℝ × ℝ} (h : IsBandModel D z Q G v)
    (θ : (bandQuadruple h).Generator 1 2) : HS.HasPrescribedJumps (bandQuadruple h) θ := by
  have key := h.bands.exists_periodicClass (h.small 0) (h.small 1)
    (h.wave_ne (show (0 : Fin 3) ≠ 1 by decide)) (x := θ.1) θ.2.1 θ.2.2
  have hw : ∀ (f : D.Surface → ℤ),
      (∀ p, (∀ i q, |(q : ℝ × ℝ).2| < 1 → G i q ≠ p) → f p = 0) → ∀ i, f (D.w i) = 0 :=
    fun f hf i => hf _ fun j q hq he =>
      h.bands.notMem j q hq (he ▸ Or.inl (Or.inl (mem_range_self i)))
  refine ⟨fun n => ?_, fun n => ?_⟩
  · obtain ⟨c, f, hf, hμ, hout, hj, -⟩ := key n
    exact ⟨c, f, hf, hμ, hw f hout, hj⟩
  · obtain ⟨c, f, hf, hμ, hout, -, hj⟩ := key fun k => -n k
    exact ⟨c, f, hf, hμ, hw f hout, fun k t ht => by
      have hjk := hj k t ht
      rw [neg_neg] at hjk
      exact hjk⟩

end Isotopy

end FloerAnalysis
