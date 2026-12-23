/-
Annular tangles with non-degenerate turning points at different heights.
-/
import Canon.Lemmas.AnnularIsotopy.Closing
import Canon.Lemmas.AnnularIsotopy.Proofs.SteepBeside
import Canon.Lemmas.MicrolocalSheaf.Geometry.Cutoff

/-!
# Annular tangles in Morse position

After a small vertical motion all points at which an annular tangle is horizontal are
non-degenerate maxima and minima of its height, and they lie at different heights.

## Main definitions and results

* `ComparisonTheorems.AnnularIsotopy.GeometricTangle.IsTurningAt`: non-degenerate turning points.
* `ComparisonTheorems.AnnularIsotopy.GeometricTangle.exists_isIsotopic_turning`: every horizontal point
  becomes a turning point.
* `ComparisonTheorems.AnnularIsotopy.GeometricTangle.exists_isIsotopic_heights`: the turning points get
  different heights.
-/

open Set Filter Topology AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB TangleB MeasureTheory
open scoped ContDiff

namespace ComparisonTheorems.AnnularIsotopy

variable {a b : ShadedObj}

namespace GeometricTangle

variable {T : GeometricTangle a b}

/-! ### Small vertical motions -/

/-- A displacement that is a given function of the abscissa near all points at which the tangle is
horizontal, and that vanishes near the boundary of the annulus and at the heights of the hole. -/
theorem exists_displacement (hT : ∀ p ∈ T.curve, p.im ∈ Icc (0 : ℝ) 1 → T.IsSteepAt p) {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) :
    ∃ k : ℂ → ℝ, ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧
      (∀ p, p ∈ frontier (annulus a.weight b.weight) ∨ p.im ∈ Icc (0 : ℝ) 1 →
        ∀ᶠ z in 𝓝 p, k z = 0) ∧
      ∀ p ∈ T.curve, ¬ T.IsSteepAt p → ∀ᶠ z in 𝓝 p, k z = κ z.re := by
  obtain ⟨f, hf, hfc, hfO, hf1, -⟩ := MicrolocalSheaf.exists_cutoff_eq_one_nhdsSet
    T.isCompact_setOf_not_isSteepAt
    (O := (frontier (annulus a.weight b.weight) ∪ Complex.im ⁻¹' Icc (0 : ℝ) 1)ᶜ)
    (isClosed_frontier.union (isClosed_Icc.preimage Complex.continuous_im)).isOpen_compl (by
      rintro p ⟨hp, hps⟩ (h | h)
      · exact hps (T.exists_graph (T.inter_frontier.subset ⟨hp, h⟩))
      · exact hps (hT p hp h))
  refine ⟨fun z => f z * κ z.re, hf.mul (hκ.comp Complex.reCLM.contDiff), hfc.mul_right,
    fun p hp => ?_, fun p hp hps => ?_⟩
  · have h1 : p ∉ tsupport f := fun h => hfO h hp
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with z hz
    rw [hz, Pi.zero_apply, zero_mul]
  · filter_upwards [hf1.filter_mono (nhds_le_nhdsSet (show p ∈ {p ∈ T.curve | ¬ T.IsSteepAt p} from
      ⟨hp, hps⟩))] with z hz
    rw [hz, one_mul]

/-- A small multiple of a displacement gives a vertical motion. -/
theorem eventually_exists_isIsotopic (T : GeometricTangle a b) {k : ℂ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hkc : HasCompactSupport k)
    (hfr : ∀ p ∈ frontier (annulus a.weight b.weight), ∀ᶠ z in 𝓝 p, k z = 0) :
    ∀ᶠ α : ℝ in 𝓝 0, (∀ x, StrictMono fun y => y + α * k ⟨x, y⟩) ∧
      ∃ T' : GeometricTangle a b, T.IsIsotopic T' ∧
        T'.curve = (fun z => (⟨z.re, z.im + α * k z⟩ : ℂ)) '' T.curve := by
  obtain ⟨C, hC⟩ := (hk.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hkc.fderiv (𝕜 := ℝ))
  have h1 : Tendsto (fun α : ℝ => |α| * C) (𝓝 0) (𝓝 0) := by
    have h2 : Continuous fun α : ℝ => |α| * C := by fun_prop
    simpa using h2.tendsto 0
  filter_upwards [h1.eventually_lt_const one_pos] with α hα
  have h2 : ∀ z, -1 < α * fderiv ℝ k z Complex.I := fun z => by
    have h3 : |α * fderiv ℝ k z Complex.I| ≤ |α| * C := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
      have h4 := (fderiv ℝ k z).le_opNorm Complex.I
      rw [Complex.norm_I, mul_one] at h4
      exact h4.trans (hC z)
    linarith [neg_abs_le (α * fderiv ℝ k z Complex.I)]
  have hmono : ∀ x, StrictMono fun y => y + α * k ⟨x, y⟩ := fun x => by
    refine strictMono_of_deriv_pos fun y => ?_
    have h3 : HasDerivAt (fun y : ℝ => (⟨x, y⟩ : ℂ)) Complex.I y :=
      Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    have h4 : HasDerivAt (fun y => y + α * k ⟨x, y⟩)
        (1 + α * fderiv ℝ k ⟨x, y⟩ Complex.I) y :=
      (hasDerivAt_id' y).add (((hk.differentiable (by simp)
        (⟨x, y⟩ : ℂ)).hasFDerivAt.comp_hasDerivAt y h3).const_mul α)
    rw [h4.deriv]
    linarith [h2 ⟨x, y⟩]
  refine ⟨hmono, T.exists_isIsotopic_vertical (k := fun z => α * k z)
    (fun p hp => by simp only [(hfr p hp).self_of_nhds, mul_zero])
    (fun p hp => (hfr p (annulusMarks_subset_frontier hp)).mono fun z hz => by rw [hz, mul_zero])
    hmono fun p _ => ⟨fun z => α * k z, contDiff_const.mul hk, Eventually.of_forall fun _ => rfl,
      ?_⟩⟩
  rw [fderiv_const_mul (hk.differentiable (by simp) p)]
  exact h2 p

/-- A tangle stays steep at a point if the height grows along the moved string. -/
theorem IsSteepAt.image {p : ℂ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgp : g p.im = p.re)
    (h : ∀ᶠ z in 𝓝 p, z ∈ T.curve ↔ z ∈ annulus a.weight b.weight ∧ z.re = g z.im)
    (hp : p ∈ T.curve) {m : ℂ → ℝ} (hm : ∀ z ∈ annulusMarks a.weight b.weight, m z = 0) {c : ℝ}
    (hc : HasDerivAt (fun s => s + m ⟨g s, s⟩) c p.im) (hc0 : c ≠ 0) {T' : GeometricTangle a b}
    (hT' : T'.curve = (fun z => (⟨z.re, z.im + m z⟩ : ℂ)) '' T.curve) :
    T'.IsSteepAt ⟨p.re, p.im + m p⟩ := by
  by_cases hpm : p ∈ annulusMarks a.weight b.weight
  · rw [hm p hpm, add_zero]
    exact T'.exists_graph hpm
  · have h1 : Tendsto (fun s : ℝ => (⟨g s, s⟩ : ℂ)) (𝓝 p.im) (𝓝 p) := by
      have h2 := (contDiff_mk hg contDiff_id).continuous.tendsto p.im
      simpa [hgp] using h2
    have h2 := isSteepAt_of_curve (T := T') (hg.differentiable (by simp) p.im).hasDerivAt hc hc0 (by
      filter_upwards [h1.eventually h, h1.eventually (annulus_mem_nhds hp hpm)] with s h2 h3
      rw [hT']
      exact ⟨⟨g s, s⟩, h2.2 ⟨h3, rfl⟩, rfl⟩)
    rwa [hgp] at h2

/-- Under small vertical motions a tangle stays steep near a point at which it is steep. -/
theorem IsSteepAt.eventually_image {p : ℂ} (h : T.IsSteepAt p) {k : ℂ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hm : ∀ z ∈ annulusMarks a.weight b.weight, k z = 0) :
    ∀ᶠ x : ℝ × ℂ in 𝓝 0 ×ˢ 𝓝 p, x.2 ∈ T.curve → ∀ T' : GeometricTangle a b,
      T'.curve = (fun z => (⟨z.re, z.im + x.1 * k z⟩ : ℂ)) '' T.curve →
      T'.IsSteepAt ⟨x.2.re, x.2.im + x.1 * k x.2⟩ := by
  obtain ⟨g, hg, -, h⟩ := h
  have hK : ContDiff ℝ ∞ fun s : ℝ => k ⟨g s, s⟩ := hk.comp (contDiff_mk hg contDiff_id)
  have h1 : Continuous fun x : ℝ × ℂ => 1 + x.1 * deriv (fun s : ℝ => k ⟨g s, s⟩) x.2.im :=
    continuous_const.add (continuous_fst.mul ((hK.continuous_deriv (by simp)).comp
      (Complex.continuous_im.comp continuous_snd)))
  have h2 : ∀ᶠ x : ℝ × ℂ in 𝓝 0 ×ˢ 𝓝 p,
      1 + x.1 * deriv (fun s : ℝ => k ⟨g s, s⟩) x.2.im ≠ 0 := by
    rw [← nhds_prod_eq]
    exact h1.continuousAt.eventually_ne (by simp)
  filter_upwards [h2, h.eventually_nhds.prod_inr _] with x h3 h4 hx T' hT'
  exact IsSteepAt.image hg (h4.self_of_nhds.1 hx).2.symm h4 hx
    (m := fun z => x.1 * k z) (fun z hz => by rw [hm z hz, mul_zero])
    ((hasDerivAt_id' _).add ((hK.differentiable (by simp) x.2.im).hasDerivAt.const_mul x.1)) h3 hT'

/-- A vertical motion that fixes the heights of the hole keeps a tangle steep there. -/
theorem isSteepAt_of_im_mem {T' : GeometricTangle a b} {m : ℂ → ℝ}
    (hT : ∀ p ∈ T.curve, p.im ∈ Icc (0 : ℝ) 1 → T.IsSteepAt p)
    (hm : ∀ p, p ∈ frontier (annulus a.weight b.weight) ∨ p.im ∈ Icc (0 : ℝ) 1 →
      ∀ᶠ z in 𝓝 p, m z = 0) (hmono : ∀ x, StrictMono fun y => y + m ⟨x, y⟩)
    (hT' : T'.curve = (fun z => (⟨z.re, z.im + m z⟩ : ℂ)) '' T.curve) :
    ∀ p ∈ T'.curve, p.im ∈ Icc (0 : ℝ) 1 → T'.IsSteepAt p := by
  intro q hq hqI
  rw [hT'] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  beta_reduce at hqI ⊢
  have h1 : p.im = p.im + m p := by
    refine (hmono p.re).injective ?_
    rw [(hm ⟨p.re, p.im + m p⟩ (Or.inr hqI)).self_of_nhds, add_zero]
  have hpI : p.im ∈ Icc (0 : ℝ) 1 := by rw [h1]; exact hqI
  obtain ⟨g, hg, hgp, h⟩ := hT p hp hpI
  have h2 : Tendsto (fun s : ℝ => (⟨g s, s⟩ : ℂ)) (𝓝 p.im) (𝓝 p) := by
    have h2 := (contDiff_mk hg contDiff_id).continuous.tendsto p.im
    simpa [hgp] using h2
  refine IsSteepAt.image hg hgp h hp
    (fun z hz => (hm z (Or.inl (annulusMarks_subset_frontier hz))).self_of_nhds) (c := 1) ?_
    one_ne_zero hT'
  refine (hasDerivAt_id' p.im).congr_of_eventuallyEq ?_
  filter_upwards [h2.eventually (hm p (Or.inr hpI))] with s hs
  rw [hs, add_zero]

/-! ### Turning points -/

/-- The tangle turns at the point `p`: there it is the graph of a smooth function over the
horizontal axis with a non-degenerate critical point. -/
def IsTurningAt (T : GeometricTangle a b) (p : ℂ) : Prop :=
  ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f p.re = p.im ∧ deriv f p.re = 0 ∧ deriv (deriv f) p.re ≠ 0 ∧
    ∀ᶠ z in 𝓝 p, z ∈ T.curve ↔ z.im = f z.re

/-- Where the graph of a function whose second derivative does not vanish at its critical points
lies in a tangle, the tangle is steep or turns. -/
theorem isSteepAt_or_isTurningAt {y : ℝ → ℝ} {t : ℝ} (hy : ContDiff ℝ ∞ y)
    (h2 : deriv y t = 0 → deriv (deriv y) t ≠ 0) (hT : ∀ᶠ s in 𝓝 t, (⟨s, y s⟩ : ℂ) ∈ T.curve) :
    deriv y t ≠ 0 ∧ T.IsSteepAt ⟨t, y t⟩ ∨ deriv y t = 0 ∧ T.IsTurningAt ⟨t, y t⟩ := by
  by_cases h0 : deriv y t = 0
  · exact Or.inr ⟨h0, y, hy, rfl, h0, h2 h0, eventually_mem_iff_of_curve hy h0 hT⟩
  · exact Or.inl ⟨h0, isSteepAt_of_curve (hasDerivAt_id' t)
      (hy.differentiable (by simp) t).hasDerivAt h0 hT⟩

/-- **Turning points.** A tangle that is steep at the heights of the hole is isotopic to one whose
horizontal points are turning points. -/
theorem exists_isIsotopic_turning (hT : ∀ p ∈ T.curve, p.im ∈ Icc (0 : ℝ) 1 → T.IsSteepAt p) :
    ∃ T' : GeometricTangle a b, T.IsIsotopic T' ∧
      (∀ p ∈ T'.curve, p.im ∈ Icc (0 : ℝ) 1 → T'.IsSteepAt p) ∧
      ∀ p ∈ T'.curve, T'.IsSteepAt p ∨ T'.IsTurningAt p := by
  obtain ⟨k, hk, hkc, hk0, hk1⟩ := exists_displacement hT contDiff_id
  have h1 := T.eventually_exists_isIsotopic hk hkc fun p hp => hk0 p (Or.inl hp)
  have h2 : ∀ᶠ α : ℝ in 𝓝 0 ⊓ ae volume, ∀ p ∈ T.curve, p ∈ T.curve →
      ∀ T' : GeometricTangle a b,
        T'.curve = (fun z => (⟨z.re, z.im + α * k z⟩ : ℂ)) '' T.curve →
        T'.IsSteepAt ⟨p.re, p.im + α * k p⟩ ∨ T'.IsTurningAt ⟨p.re, p.im + α * k p⟩ := by
    refine eventually_forall_of_isCompact T.isCompact fun p hp => ?_
    by_cases hps : T.IsSteepAt p
    · refine ((hps.eventually_image hk fun z hz => (hk0 z (Or.inl
        (annulusMarks_subset_frontier hz))).self_of_nhds).filter_mono
        (prod_mono_left _ inf_le_left)).mono fun x hx hxT T' hT' => Or.inl (hx hxT T' hT')
    · obtain ⟨-, f, hf, -, -, h⟩ := (isSteepAt_or hp).resolve_left hps
      have hf' : ContDiff ℝ ∞ fun s => -deriv f s := (contDiff_infty_iff_deriv.1 hf).2.neg
      filter_upwards [((ae_forall_deriv_ne_zero hf').filter_mono inf_le_right).prod_mk
        (h.and (hk1 p hp hps)).eventually_nhds] with x ⟨hx1, hx2⟩ hxT T' hT'
      have h3 : f x.2.re = x.2.im := (hx2.self_of_nhds.1.1 hxT).symm
      have h4 : Tendsto (fun s : ℝ => (⟨s, f s⟩ : ℂ)) (𝓝 x.2.re) (𝓝 x.2) := by
        have h5 := (contDiff_mk contDiff_id hf).continuous.tendsto x.2.re
        simpa [h3] using h5
      have hy : ContDiff ℝ ∞ fun s => f s + x.1 * s := hf.add (contDiff_const.mul contDiff_id)
      have hy' : deriv (fun s => f s + x.1 * s) = fun s => deriv f s + x.1 := funext fun s => by
        have h5 : HasDerivAt (fun s => f s + x.1 * s) (deriv f s + x.1 * 1) s :=
          (hf.differentiable (by simp) s).hasDerivAt.add ((hasDerivAt_id' s).const_mul x.1)
        rw [h5.deriv, mul_one]
      have h5 := isSteepAt_or_isTurningAt (T := T') (t := x.2.re) hy (fun h0 => by
          rw [hy'] at h0 ⊢
          have h6 := hx1 x.2.re (by linarith)
          rw [deriv.fun_neg, neg_ne_zero] at h6
          rwa [deriv_add_const]) (by
        filter_upwards [h4.eventually hx2] with s hs
        rw [hT']
        have hs2 : k ⟨s, f s⟩ = s := hs.2
        exact ⟨⟨s, f s⟩, hs.1.2 rfl, by simp only [hs2]⟩)
      have h6 : f x.2.re + x.1 * x.2.re = x.2.im + x.1 * k x.2 := by
        rw [h3, show k x.2 = x.2.re from hx2.self_of_nhds.2]
      rw [h6] at h5
      exact h5.imp And.right And.right
  have hne : (𝓝 (0 : ℝ) ⊓ ae volume).NeBot := by
    refine inf_neBot_iff.2 fun {s} hs {t} ht => ?_
    obtain ⟨x, hx⟩ := (Measure.dense_of_ae (μ := volume) (p := fun x => x ∈ t)
      ht).inter_nhds_nonempty hs
    exact ⟨x, hx.2, hx.1⟩
  obtain ⟨α, ⟨hmono, T', hi, hT'⟩, h3⟩ := ((h1.filter_mono inf_le_left).and h2).exists
  refine ⟨T', hi, isSteepAt_of_im_mem hT (m := fun z => α * k z)
    (fun p hp => (hk0 p hp).mono fun z hz => by rw [hz, mul_zero]) hmono hT', fun q hq => ?_⟩
  rw [hT'] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  exact h3 p hp hp T' hT'

/-! ### Different heights -/

/-- Near a turning point there is no other horizontal point. -/
theorem IsTurningAt.eventually {p : ℂ} (h : T.IsTurningAt p) :
    ∀ᶠ q in 𝓝 p, q ∈ T.curve → ¬ T.IsSteepAt q → q = p := by
  obtain ⟨f, hf, hfp, h0, h2, h⟩ := h
  have h3 : ∀ᶠ s in 𝓝 p.re, deriv f s = 0 → s = p.re := by
    have h4 := (((contDiff_infty_iff_deriv.1 hf).2.differentiable (by simp) p.re).hasDerivAt
      |>.eventually_ne (c := 0) h2)
    filter_upwards [eventually_nhdsWithin_iff.1 h4] with s hs h5
    exact by_contra fun hne => hs hne h5
  filter_upwards [h.eventually_nhds, Complex.continuous_re.continuousAt.eventually h3] with q hq hq3
    hqT hqs
  have h4 : f q.re = q.im := (hq.self_of_nhds.1 hqT).symm
  have h5 : q.re = p.re := hq3 (by
    by_contra h6
    have h7 : Tendsto (fun s : ℝ => (⟨s, f s⟩ : ℂ)) (𝓝 q.re) (𝓝 q) := by
      have h8 := (contDiff_mk contDiff_id hf).continuous.tendsto q.re
      simpa [h4] using h8
    have h8 := isSteepAt_of_curve (T := T) (hasDerivAt_id' q.re)
      (hf.differentiable (by simp) q.re).hasDerivAt h6
      ((h7.eventually hq).mono fun s hs => hs.2 rfl)
    rw [h4] at h8
    exact hqs h8)
  exact Complex.ext h5 (by rw [← h4, h5, hfp])

/-- A tangle whose horizontal points are turning points has finitely many of them. -/
theorem finite_setOf_not_isSteepAt (h : ∀ p ∈ T.curve, T.IsSteepAt p ∨ T.IsTurningAt p) :
    {p ∈ T.curve | ¬ T.IsSteepAt p}.Finite := by
  obtain ⟨t, -, ht⟩ := T.isCompact_setOf_not_isSteepAt.elim_nhds_subcover
    (fun p => {q | q ∈ T.curve → ¬ T.IsSteepAt q → q = p})
    fun p hp => ((h p hp.1).resolve_left hp.2).eventually
  refine t.finite_toSet.subset fun q hq => ?_
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (ht hq)
  rw [hqp hq.1 hq.2]
  exact hp

/-- **Different heights.** A tangle that is steep at the heights of the hole and whose horizontal
points are turning points is isotopic to one whose turning points lie at different heights. -/
theorem exists_isIsotopic_heights (hT : ∀ p ∈ T.curve, p.im ∈ Icc (0 : ℝ) 1 → T.IsSteepAt p)
    (hturn : ∀ p ∈ T.curve, T.IsSteepAt p ∨ T.IsTurningAt p) :
    ∃ T' : GeometricTangle a b, T.IsIsotopic T' ∧
      (∀ p ∈ T'.curve, p.im ∈ Icc (0 : ℝ) 1 → T'.IsSteepAt p) ∧
      (∀ p ∈ T'.curve, T'.IsSteepAt p ∨ T'.IsTurningAt p) ∧
      InjOn Complex.im {p ∈ T'.curve | ¬ T'.IsSteepAt p} := by
  have hfin := finite_setOf_not_isSteepAt hturn
  -- a function of the abscissa that is constant near the turning points
  obtain ⟨e, he, -, he', -⟩ := exists_contDiff_germs (hfin.image Complex.re).toFinset
    (f := fun x s => x - s) (fun x _ => ⟨contDiff_const.sub contDiff_id, sub_self x⟩) one_pos
  obtain ⟨k, hk, hkc, hk0, hk1⟩ := exists_displacement hT (contDiff_id.add he)
  have hk2 : ∀ p ∈ T.curve, ¬ T.IsSteepAt p → ∀ᶠ z in 𝓝 p, k z = p.re := fun p hp hps => by
    filter_upwards [hk1 p hp hps, Complex.continuous_re.continuousAt.eventually
      (he' p.re (by simpa using ⟨p, ⟨hp, hps⟩, rfl⟩))] with z hz hz'
    rw [hz, hz', id, add_sub_cancel]
  have h1 := T.eventually_exists_isIsotopic hk hkc fun p hp => hk0 p (Or.inl hp)
  have h2 : ∀ᶠ α : ℝ in 𝓝 0, ∀ p ∈ T.curve, p ∈ T.curve → ∀ T' : GeometricTangle a b,
        T'.curve = (fun z => (⟨z.re, z.im + α * k z⟩ : ℂ)) '' T.curve →
        T'.IsSteepAt ⟨p.re, p.im + α * k p⟩ ∨
          ¬ T.IsSteepAt p ∧ T'.IsTurningAt ⟨p.re, p.im + α * k p⟩ := by
    refine eventually_forall_of_isCompact T.isCompact fun p hp => ?_
    by_cases hps : T.IsSteepAt p
    · exact (hps.eventually_image hk fun z hz => (hk0 z (Or.inl
        (annulusMarks_subset_frontier hz))).self_of_nhds).mono fun x hx hxT T' hT' =>
        Or.inl (hx hxT T' hT')
    · obtain ⟨f, hf, -, -, hf2, h⟩ := (hturn p hp).resolve_left hps
      have hf' := (contDiff_infty_iff_deriv.1 hf).2
      have h2 := (hf'.continuous_deriv (by simp)).continuousAt.eventually_ne hf2
      filter_upwards [((h.and (hk2 p hp hps)).eventually_nhds.and
        (Complex.continuous_re.continuousAt.eventually h2)).prod_inr _] with x ⟨hx1, hx2⟩ hxT T' hT'
      have h3 : f x.2.re = x.2.im := (hx1.self_of_nhds.1.1 hxT).symm
      have h4 : Tendsto (fun s : ℝ => (⟨s, f s⟩ : ℂ)) (𝓝 x.2.re) (𝓝 x.2) := by
        have h5 := (contDiff_mk contDiff_id hf).continuous.tendsto x.2.re
        simpa [h3] using h5
      have hy' : deriv (fun s => f s + x.1 * p.re) = deriv f := funext fun s => deriv_add_const _
      have h5 := isSteepAt_or_isTurningAt (T := T') (t := x.2.re)
        (hf.add (contDiff_const (c := x.1 * p.re))) (fun _ => by rwa [hy']) (by
        filter_upwards [h4.eventually hx1] with s hs
        rw [hT']
        exact ⟨⟨s, f s⟩, hs.1.2 rfl, by simp only [hs.2]⟩)
      rw [hy', h3, ← show k x.2 = p.re from hx1.self_of_nhds.2] at h5
      refine h5.imp And.right fun h6 => ⟨fun h7 => ?_, h6.2⟩
      refine not_isSteepAt_of_curve hf h6.1 ((h4.eventually hx1).mono fun s hs => hs.1.2 rfl) ?_
      rwa [h3]
  have h3 : ∀ᶠ α : ℝ in 𝓝[≠] 0, ∀ p ∈ {p ∈ T.curve | ¬ T.IsSteepAt p},
      ∀ q ∈ {p ∈ T.curve | ¬ T.IsSteepAt p}, p.im + α * p.re = q.im + α * q.re → p = q := by
    refine (eventually_all_finite hfin).2 fun p _ => (eventually_all_finite hfin).2 fun q _ => ?_
    by_cases hpq : p.im = q.im
    · filter_upwards [self_mem_nhdsWithin] with α hα h
      rw [hpq] at h
      exact Complex.ext (mul_left_cancel₀ hα (add_left_cancel h)) hpq
    · have h4 : Continuous fun α : ℝ => p.im + α * p.re - (q.im + α * q.re) := by fun_prop
      filter_upwards [nhdsWithin_le_nhds ((h4.continuousAt (x := 0)).eventually_ne (y := 0) (by
        simpa [sub_eq_zero] using hpq))] with α hα h
      exact absurd (sub_eq_zero.2 h) hα
  obtain ⟨α, ⟨⟨hmono, T', hi, hT'⟩, h4⟩, h5⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and h3).exists
  have h6 : ∀ q ∈ T'.curve, ¬ T'.IsSteepAt q →
      ∃ p ∈ {p ∈ T.curve | ¬ T.IsSteepAt p}, q = ⟨p.re, p.im + α * p.re⟩ := by
    intro q hq hqs
    rw [hT'] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have h7 := (h4 p hp hp T' hT').resolve_left hqs
    exact ⟨p, ⟨hp, h7.1⟩, by simp only [(hk2 p hp h7.1).self_of_nhds]⟩
  refine ⟨T', hi, isSteepAt_of_im_mem hT (m := fun z => α * k z)
    (fun p hp => (hk0 p hp).mono fun z hz => by rw [hz, mul_zero]) hmono hT', fun q hq => ?_,
    fun p hp q hq hpq => ?_⟩
  · rw [hT'] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact (h4 p hp hp T' hT').imp_right And.right
  · obtain ⟨p, hp', rfl⟩ := h6 p hp.1 hp.2
    obtain ⟨q, hq', rfl⟩ := h6 q hq.1 hq.2
    rw [h5 p hp' q hq' hpq]

end GeometricTangle

end ComparisonTheorems.AnnularIsotopy
