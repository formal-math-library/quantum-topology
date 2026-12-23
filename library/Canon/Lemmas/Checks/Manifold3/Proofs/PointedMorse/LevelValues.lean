/-
Critical values prescribed with one level kept.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.OrderedValues

/-!
# Prescribed critical values with one level kept

The critical values of a function with a gradient-like field can be prescribed if they increase
along the connecting orbits.  A regular level is kept if no critical point changes its side.

## Main result

* `Checks.MorseDiagrams.exists_prescribed_level`: the new function.
-/

noncomputable section

open Set Filter Canon Real
open scoped Manifold ContDiff Topology

namespace Checks.MorseDiagrams

/-- The value `v` where the height `u` and `v` are negative, cut off at zero. -/
private def lowPart (k u v : ℝ) : ℝ :=
  smoothTransition (-(k * u)) * (v * smoothTransition (-(k * v) - 1))

private theorem lowPart_nonpos {k : ℝ} (hk : 0 < k) (u v : ℝ) : lowPart k u v ≤ 0 := by
  refine mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg _) ?_
  rcases le_total v 0 with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg h (smoothTransition.nonneg _)
  · rw [smoothTransition.zero_of_nonpos (by nlinarith), mul_zero]

private theorem lowPart_mono {k : ℝ} (hk : 0 < k) {u u' v v' : ℝ} (hu : u ≤ u') (hv : v ≤ v') :
    lowPart k u v ≤ lowPart k u' v' := by
  rcases le_total v' 0 with h | h
  · have h1 : smoothTransition (-(k * u')) ≤ smoothTransition (-(k * u)) :=
      smoothTransition.monotone (by nlinarith)
    have h2 : smoothTransition (-(k * v') - 1) ≤ smoothTransition (-(k * v) - 1) :=
      smoothTransition.monotone (by nlinarith)
    have h3 := smoothTransition.nonneg (-(k * u'))
    have h4 := smoothTransition.nonneg (-(k * v') - 1)
    have h5 : v * smoothTransition (-(k * v) - 1) ≤ v' * smoothTransition (-(k * v') - 1) := by
      nlinarith
    have h6 : v * smoothTransition (-(k * v) - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hv.trans h) (smoothTransition.nonneg _)
    unfold lowPart
    nlinarith
  · refine (lowPart_nonpos hk u v).trans (le_of_eq ?_)
    rw [lowPart, smoothTransition.zero_of_nonpos (by nlinarith : -(k * v') - 1 ≤ 0), mul_zero,
      mul_zero]

private theorem lowPart_eq {k u v : ℝ} (hu : 1 ≤ -(k * u)) (hv : 2 ≤ -(k * v)) :
    lowPart k u v = v := by
  rw [lowPart, smoothTransition.one_of_one_le hu, smoothTransition.one_of_one_le (by linarith),
    one_mul, mul_one]

private theorem lowPart_zero {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (v : ℝ) : lowPart k u v = 0 := by
  rw [lowPart, smoothTransition.zero_of_nonpos (by nlinarith), zero_mul]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}

/-- **Critical values prescribed with one level kept.**  Values which increase strictly along the
connecting orbits of a gradient-like field, and which lie on the same side of `r` as the old ones,
are the critical values of a Morse function with the same critical points, indices and level `r` for
which the field is gradient-like. -/
theorem exists_prescribed_level (hf : IsMorseFunction (𝓡 n) f) (hX : IsGradientLike f X)
    (hφ : IsFlowOf φ X) {r : ℝ} {v : M → ℝ}
    (hv : ∀ x a b, IsCriticalPoint (𝓡 n) f a → IsCriticalPoint (𝓡 n) f b → a ≠ b →
      Tendsto (fun t => φ t x) atBot (𝓝 a) → Tendsto (fun t => φ t x) atTop (𝓝 b) → v a < v b)
    (hr : ∀ p, IsCriticalPoint (𝓡 n) f p → f p < r ∧ v p < r ∨ r < f p ∧ r < v p) :
    ∃ h : M → ℝ, IsMorseFunction (𝓡 n) h ∧ IsGradientLike h X ∧
      (∀ x, (h x ≤ r ↔ f x ≤ r) ∧ (r ≤ h x ↔ r ≤ f x)) ∧
      (∀ p, IsCriticalPoint (𝓡 n) h p ↔ IsCriticalPoint (𝓡 n) f p) ∧
      ∀ p, IsCriticalPoint (𝓡 n) f p → h p = v p ∧
        ∀ i, HasMorseIndex n f p i → HasMorseIndex n h p i := by
  have hfin := hf.finite_setOf_isCriticalPoint
  -- a small multiple of the old function is kept
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, (∀ a, IsCriticalPoint (𝓡 n) f a →
      ∀ b, IsCriticalPoint (𝓡 n) f b → v a < v b → v a - ε * f a < v b - ε * f b) ∧
      ∀ p, IsCriticalPoint (𝓡 n) f p → ε * |f p - r| < |v p - r| := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ a, IsCriticalPoint (𝓡 n) f a →
        ∀ b, IsCriticalPoint (𝓡 n) f b → v a < v b → v a - ε * f a < v b - ε * f b :=
      (eventually_all_finite hfin).2 fun a _ => (eventually_all_finite hfin).2 fun b _ => by
        by_cases hab : v a < v b
        · filter_upwards [(by fun_prop : ContinuousAt (fun ε : ℝ => v a - ε * f a) 0).eventually_lt
            (by fun_prop : ContinuousAt (fun ε : ℝ => v b - ε * f b) 0) (by simpa)] with ε h _
            using h
        · exact Eventually.of_forall fun _ h => absurd h hab
    have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p, IsCriticalPoint (𝓡 n) f p → ε * |f p - r| < |v p - r| :=
      (eventually_all_finite hfin).2 fun p hp =>
        (by fun_prop : ContinuousAt (fun ε : ℝ => ε * |f p - r|) 0).eventually_lt
          continuousAt_const (by
            rw [zero_mul, abs_pos, sub_ne_zero]
            exact (hr p hp).elim (fun h => h.2.ne) fun h => h.2.ne')
    obtain ⟨ε, ⟨h3, h4⟩, h5⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi 0))).exists
    exact ⟨ε, h5, h3, h4⟩
  obtain ⟨g, hg, hgX, hgc, ε', hε', hgp⟩ := HandleCalculus.exists_prescribed_isGradientLike hf hX hφ
    (fun p => v p - r - ε * (f p - r)) fun x a b ha hb hab h1 h2 => by
      linarith [hε1 a ha b hb (hv x a b ha hb hab h1 h2)]
  have hside : ∀ p, IsCriticalPoint (𝓡 n) f p → f p < r ∧ g p < 0 ∨ r < f p ∧ 0 < g p := by
    intro p hp
    have h := hε2 p hp
    rw [(hgp p hp).1]
    rcases hr p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_neg (sub_neg.2 h1), abs_of_neg (sub_neg.2 h2)] at h
      exact .inl ⟨h1, by linarith⟩
    · rw [abs_of_pos (sub_pos.2 h1), abs_of_pos (sub_pos.2 h2)] at h
      exact .inr ⟨h1, by linarith⟩
  obtain ⟨k, hk, hk1⟩ : ∃ k > 0, ∀ p, IsCriticalPoint (𝓡 n) f p →
      1 < k * |f p - r| ∧ 2 < k * |g p| := by
    have h1 : ∀ᶠ k in (atTop : Filter ℝ), ∀ p, IsCriticalPoint (𝓡 n) f p →
        1 < k * |f p - r| ∧ 2 < k * |g p| :=
      (eventually_all_finite hfin).2 fun p hp =>
        ((tendsto_id.atTop_mul_const (abs_pos.2 (sub_ne_zero.2 ((hside p hp).elim (fun h => h.1.ne)
          fun h => h.1.ne')))).eventually_gt_atTop 1).and ((tendsto_id.atTop_mul_const
            (abs_pos.2 ((hside p hp).elim (fun h => h.2.ne) fun h => h.2.ne'))).eventually_gt_atTop
              2)
    obtain ⟨k, h2, h3⟩ := (h1.and (eventually_gt_atTop 0)).exists
    exact ⟨k, h3, h2⟩
  set h : M → ℝ := fun x => r + ε * (f x - r) + lowPart k (f x - r) (g x) -
    lowPart k (-(f x - r)) (-g x) with hh
  have hlt : ∀ x, f x < r → h x < r := fun x hx => by
    have h1 := lowPart_nonpos hk (f x - r) (g x)
    simp only [hh, lowPart_zero hk (by linarith : 0 ≤ -(f x - r))]
    nlinarith
  have hgt : ∀ x, r < f x → r < h x := fun x hx => by
    have h1 := lowPart_nonpos hk (-(f x - r)) (-g x)
    simp only [hh, lowPart_zero hk (by linarith : 0 ≤ f x - r)]
    nlinarith
  have heq : ∀ x, f x = r → h x = r := fun x hx => by
    simp [hh, hx, lowPart_zero hk]
  have hlow : ContDiff ℝ ∞ fun q : ℝ × ℝ => lowPart k q.1 q.2 := by
    unfold lowPart
    exact (smoothTransition.contDiff.comp (by fun_prop)).mul
      (contDiff_snd.mul (smoothTransition.contDiff.comp (by fun_prop)))
  have hhs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        r + ε * (q.1 - r) + lowPart k (q.1 - r) q.2 - lowPart k (-(q.1 - r)) (-q.2) :=
      (((contDiff_const.add (contDiff_const.mul (contDiff_fst.sub contDiff_const))).add
        (hlow.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd))).sub
        (hlow.comp ((contDiff_fst.sub contDiff_const).neg.prodMk contDiff_snd.neg)))
    exact h1.contMDiff.comp (hf.1.prodMk_space hg.1)
  have hpos : ∀ x, ¬IsCriticalPoint (𝓡 n) f x → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x) := by
    intro x hx
    have h1 := hφ.hasDerivAt_comp (hhs.mdifferentiable (by simp)) x 0
    have h2 := hφ.hasDerivAt_comp (hf.1.mdifferentiable (by simp)) x 0
    have h3 : Monotone fun t => h (φ t x) - ε * f (φ t x) := fun s t hst => by
      have hfm := hX.monotone_height hφ hf.1 x hst
      have hgm := hgX.monotone_height hφ hg.1 x hst
      simp only at hfm hgm
      have h4 := lowPart_mono hk (by linarith : f (φ s x) - r ≤ f (φ t x) - r) hgm
      have h5 := lowPart_mono hk (by linarith : -(f (φ t x) - r) ≤ -(f (φ s x) - r))
        (neg_le_neg hgm)
      simp only [hh]
      linarith
    have h4 := h3.deriv_nonneg (x := 0)
    rw [(h1.fun_sub (h2.const_mul ε)).deriv, hφ.map_zero] at h4
    have := mul_pos hε (hX.2.1 x hx)
    linarith
  have hnear : ∀ p, IsCriticalPoint (𝓡 n) f p → h =ᶠ[𝓝 p] fun x =>
      v p - (ε + ε') * f p + (ε + ε') * f x := by
    intro p hp
    have h1 := hk1 p hp
    have hfc := (hf.1.continuous.tendsto p)
    have hgc := (hg.1.continuous.tendsto p)
    have h2 : ∀ᶠ x in 𝓝 p, h x = r + ε * (f x - r) + g x := by
      rcases hside p hp with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [abs_of_neg (sub_neg.2 h3), abs_of_neg h4] at h1
        filter_upwards [((hfc.sub_const r).const_mul k).neg.eventually_const_lt
          (by linarith [h1.1] : (1 : ℝ) < _), (hgc.const_mul k).neg.eventually_const_lt
          (by linarith [h1.2] : (2 : ℝ) < _), hfc.eventually_lt_const h3] with x h5 h6 h7
        simp only [hh, lowPart_eq h5.le h6.le, lowPart_zero hk (by linarith : 0 ≤ -(f x - r)),
          sub_zero]
      · rw [abs_of_pos (sub_pos.2 h3), abs_of_pos h4] at h1
        filter_upwards [((hfc.sub_const r).const_mul k).eventually_const_lt h1.1,
          (hgc.const_mul k).eventually_const_lt h1.2, hfc.eventually_const_lt h3] with x h5 h6 h7
        simp only [hh, lowPart_zero hk (by linarith : 0 ≤ f x - r),
          lowPart_eq (k := k) (u := -(f x - r)) (v := -g x) (by linarith) (by linarith)]
        ring
    filter_upwards [h2, (hgp p hp).2.1] with x h3 h4
    rw [h3, h4]
    ring
  have hchart : ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ i χ, IsMorseChart h p i χ ∧
      ∀ x ∈ χ.source, ∀ l, differential (𝓡 n) (𝓡 n) χ x (X x) l = morseSign i l * χ x l :=
    fun p hp => by
      obtain ⟨i, ψ, hψ, hlin⟩ := hX.2.2 p hp
      exact ⟨i, HandleCalculus.exists_linear_morseChart_of_affine hψ hlin (add_pos hε hε')
        (hnear p hp)⟩
  have hnd : ∀ p, IsCriticalPoint (𝓡 n) f p → IsNondegenerateCriticalPoint (𝓡 n) h p :=
    fun p hp => by
      obtain ⟨i, χ, hχ, -⟩ := hchart p hp
      exact hχ.isNondegenerateCriticalPoint (hhs.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
  have hcrit : ∀ p, IsCriticalPoint (𝓡 n) h p ↔ IsCriticalPoint (𝓡 n) f p := fun p => by
    refine ⟨fun hp => ?_, fun hp => (hnd p hp).2.2.1⟩
    by_contra hc
    have := hpos p hc
    rw [show differential (𝓡 n) 𝓘(ℝ, ℝ) h p = 0 from hp.2] at this
    exact lt_irrefl _ this
  refine ⟨h, ⟨hhs, fun p hp => hnd p ((hcrit p).1 hp)⟩, ⟨hX.1, fun x hx => hpos x fun hc => hx
    ((hcrit x).2 hc), fun p hp => hchart p ((hcrit p).1 hp)⟩, fun x => ?_, hcrit, fun p hp =>
      ⟨?_, fun i hi => ?_⟩⟩
  · rcases lt_trichotomy (f x) r with h1 | h1 | h1
    · exact ⟨iff_of_true (hlt x h1).le h1.le, iff_of_false (hlt x h1).not_ge h1.not_ge⟩
    · exact ⟨iff_of_true (heq x h1).le h1.le, iff_of_true (heq x h1).ge h1.ge⟩
    · exact ⟨iff_of_false (hgt x h1).not_ge h1.not_ge, iff_of_true (hgt x h1).le h1.le⟩
  · rw [(hnear p hp).eq_of_nhds]
    ring
  · obtain ⟨hi', χ, hχ⟩ := hi.affine (v p - (ε + ε') * f p) (add_pos hε hε')
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (hnear p hp)
    exact ⟨hi', _, hχ.restr hUo hpU hU⟩

end Checks.MorseDiagrams
