/-
Tests for pseudo-Anosov structures and for isotopy of measured foliations.
-/
import Canon.Lemmas.Topology.Isotopy
import Canon.FurtherTheorems.PseudoAnosov
import Canon.Surface.MeasuredFoliationPair.Sanity
import Canon.Surface.PseudoAnosovClass.Sanity

/-!
# Tests for pseudo-Anosov structures

* Isotopy up to scaling is an equivalence relation.  A pair of foliations is isotopic up to scaling to
  every pair with the same leaves and scaled measures, and to the pair with the opposite orientation.
* In the plane the pair of horizontal and vertical lines is isotopic to that of vertical and
  horizontal lines, by rotations, but not to a pair with a singular point.
* On the torus the two foliations of a pseudo-Anosov homeomorphism cannot be exchanged by an isotopy,
  whatever the scale of the measures.
* If `φ` is pseudo-Anosov with the pair `F`, and `F'` is isotopic to `F` up to scaling, then a
  homeomorphism isotopic to `φ` is pseudo-Anosov with the pair `F'` and the same stretch factor.
* A homeomorphism is pseudo-Anosov in the sense of `Surface.IsPseudoAnosovMap` exactly when it is so
  with some pair and some stretch factor.  It multiplies the transverse measure of the first
  foliation and divides that of the second, so the two cannot change places.  Positive powers and
  inverses of pseudo-Anosov homeomorphisms are pseudo-Anosov.
* The matrix with rows `(2, 1)` and `(1, 1)` is pseudo-Anosov on the torus with the stretch factor
  `(3 + √5) / 2`; the identity is not, and no homeomorphism of the plane is.
-/

namespace FurtherTheorems.PseudoAnosov.Sanity

open Complex Filter Manifold Set Surface Surface.MeasuredFoliationSanity
open scoped Topology

noncomputable section

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {F F' F'' : TransverseMeasuredFoliations ι} {φ : S ≃ₜ S} {a b a' b' c c' : ℝ}

/-! ### Diagonal maps in coordinates -/

/-- Along the filter `l` the function `q` is obtained from `p` by `(x, y) ↦ (± a x + u, ± b y + v)`. -/
def IsDiagonal {X : Type*} (l : Filter X) (p q : X → ℂ) (a b : ℝ) : Prop :=
  ∃ (σ τ : ℤˣ) (u v : ℝ), ∀ᶠ w in l,
    (q w).re = (σ : ℤ) * a * (p w).re + u ∧ (q w).im = (τ : ℤ) * b * (p w).im + v

theorem IsDiagonal.trans {X : Type*} {l : Filter X} {p q r : X → ℂ} (h : IsDiagonal l p q a b)
    (h' : IsDiagonal l q r a' b') : IsDiagonal l p r (a * a') (b * b') := by
  obtain ⟨σ, τ, u, v, h⟩ := h
  obtain ⟨σ', τ', u', v', h'⟩ := h'
  refine ⟨σ' * σ, τ' * τ, (σ' : ℤ) * a' * u + u', (τ' : ℤ) * b' * v + v', ?_⟩
  filter_upwards [h, h'] with w h h'
  simp only [h.1, h.2, h'.1, h'.2, Units.val_mul, Int.cast_mul]
  constructor <;> ring

theorem IsDiagonal.symm {X : Type*} {l : Filter X} {p q : X → ℂ} (ha : 0 < a) (hb : 0 < b)
    (h : IsDiagonal l p q a b) : IsDiagonal l q p a⁻¹ b⁻¹ := by
  obtain ⟨σ, τ, u, v, h⟩ := h
  refine ⟨σ, τ, -((σ : ℤ) * a⁻¹ * u), -((τ : ℤ) * b⁻¹ * v), h.mono fun w h => ?_⟩
  rw [h.1, h.2]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] <;>
    constructor <;> field_simp <;> ring

theorem IsDiagonal.comp {X Y : Type*} {l : Filter X} {l' : Filter Y} {p q : X → ℂ} {k : Y → X}
    (h : IsDiagonal l p q a b) (hk : Tendsto k l' l) : IsDiagonal l' (p ∘ k) (q ∘ k) a b :=
  let ⟨σ, τ, u, v, h⟩ := h
  ⟨σ, τ, u, v, hk.eventually h⟩

/-! ### Isotopy up to scaling -/

/-- Every pair is isotopic to itself. -/
theorem isIsotopicUpToScaling_refl (F : TransverseMeasuredFoliations ι) :
    IsIsotopicUpToScaling F F := by
  refine ⟨.refl S, 1, 1, .refl _, one_pos, one_pos, image_id _, fun e he e' he' x hx hx' => ?_⟩
  obtain ⟨σ, c, hev⟩ := F.compatible e he e' he' x ⟨hx, hx'⟩
  refine ⟨σ, σ, c.re, c.im, hev.mono fun w hw => ?_⟩
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [hw]

/-- Isotopy up to scaling is symmetric. -/
theorem isIsotopicUpToScaling_symm (H : IsIsotopicUpToScaling F F') : IsIsotopicUpToScaling F' F := by
  obtain ⟨h, a, b, hiso, ha, hb, hs, hc⟩ := H
  refine ⟨h.symm, a⁻¹, b⁻¹, ?_, inv_pos.2 ha, inv_pos.2 hb, ?_, fun e he e' he' x hx hx' => ?_⟩
  · have := hiso.symm.trans_homeomorph (.refl h.symm)
    rwa [h.self_trans_symm] at this
  · simp [← hs, image_image]
  have h1 : IsDiagonal (𝓝 (h.symm x)) e' (e ∘ h) a b := hc e' he' e he _ hx' (by simpa using hx)
  have h2 := (h1.symm ha hb).comp h.symm.continuous.continuousAt
  rwa [Function.comp_assoc, h.self_comp_symm, Function.comp_id] at h2

/-- The singular points of the first pair go to those of the second. -/
theorem apply_notMem_singular {h : S ≃ₜ S} (hs : h '' F.singular = F'.singular) {x : S}
    (hx : x ∉ F.singular) : h x ∉ F'.singular := fun hx' =>
  let ⟨_, hy, hyx⟩ := hs.symm.subset hx'
  hx (h.injective hyx ▸ hy)

/-- Isotopy up to scaling is transitive. -/
theorem isIsotopicUpToScaling_trans (H : IsIsotopicUpToScaling F F')
    (K : IsIsotopicUpToScaling F' F'') : IsIsotopicUpToScaling F F'' := by
  obtain ⟨h, a, b, hiso, ha, hb, hs, hc⟩ := H
  obtain ⟨k, a', b', kiso, ha', hb', ks, kc⟩ := K
  refine ⟨h.trans k, a * a', b * b', hiso.trans_homeomorph kiso, mul_pos ha ha', mul_pos hb hb', ?_,
    fun e he e'' he'' x hx hx'' => ?_⟩
  · rw [← ks, ← hs, image_image]
    rfl
  obtain ⟨e', he', hx'⟩ := F'.exists_chart _
    (apply_notMem_singular hs (disjoint_left.1 (F.disjoint_singular e he) hx))
  exact IsDiagonal.trans (hc e he e' he' x hx hx')
    (IsDiagonal.comp (kc e' he' e'' he'' _ hx' hx'') h.continuous.continuousAt)

/-- Isotopy up to scaling is an equivalence relation. -/
theorem equivalence_isIsotopicUpToScaling :
    Equivalence (IsIsotopicUpToScaling : TransverseMeasuredFoliations ι → _ → Prop) :=
  ⟨isIsotopicUpToScaling_refl, isIsotopicUpToScaling_symm, isIsotopicUpToScaling_trans⟩

/-- Isotopic pairs have the same number of singular points. -/
theorem ncard_singular_eq (H : IsIsotopicUpToScaling F F') : F.singular.ncard = F'.singular.ncard := by
  obtain ⟨h, a, b, -, -, -, hs, -⟩ := H
  rw [← hs, ncard_image_of_injective _ h.injective]

/-- A pair is isotopic up to scaling to a pair with the same leaves whose measures are those of the
first one multiplied by positive constants. -/
theorem isIsotopicUpToScaling_of_scale (ha : 0 < a) (hb : 0 < b) (hs : F'.singular = F.singular)
    (hc : ∀ e' ∈ F'.charts, ∃ e ∈ F.charts, e'.source ⊆ e.source ∧
      ∀ w ∈ e'.source, e' w = ⟨a * (e w).re, b * (e w).im⟩) : IsIsotopicUpToScaling F F' := by
  refine ⟨.refl S, a, b, .refl _, ha, hb, (image_id _).trans hs.symm,
    fun e he e' he' x hx hx' => ?_⟩
  obtain ⟨e₁, he₁, hsub, hval⟩ := hc e' he'
  obtain ⟨σ, c, hev⟩ := F.compatible e he e₁ he₁ x ⟨hx, hsub hx'⟩
  refine ⟨σ, σ, a * c.re, b * c.im, ?_⟩
  filter_upwards [hev, e'.open_source.mem_nhds hx'] with w hw hw'
  show (e' w).re = _ ∧ (e' w).im = _
  rw [hval w hw', hw]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp <;> constructor <;> ring

/-- The pair with the conjugate natural coordinates: the same foliations and the opposite
orientation. -/
def conjugate (F : TransverseMeasuredFoliations ι) : TransverseMeasuredFoliations ι where
  t2Space := F.t2Space
  isOpenEmbedding := F.isOpenEmbedding
  finite_punctures := F.finite_punctures
  singular := F.singular
  charts := (fun e => e.transHomeomorph conjCLE.toHomeomorph) '' F.charts
  finite_singular := F.finite_singular
  disjoint_singular := by
    rintro _ ⟨e, he, rfl⟩
    exact F.disjoint_singular e he
  exists_chart x hx := by
    obtain ⟨e, he, hxe⟩ := F.exists_chart x hx
    exact ⟨_, mem_image_of_mem _ he, hxe⟩
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx
    obtain ⟨σ, c, h⟩ := F.compatible e he e' he' x hx
    refine ⟨σ, conjCLE c, h.mono fun w hw => ?_⟩
    show conjCLE (e' w) = _ * conjCLE (e w) + _
    simp [hw]
  prongs q hq := by
    obtain ⟨p, h, hp, hp3, hs, h0, hev⟩ := F.prongs q hq
    refine ⟨p, h.transHomeomorph conjCLE.toHomeomorph, hp, hp3, hs, ?_, ?_⟩
    · show conjCLE (h q) = 0
      rw [h0, map_zero]
    · rintro _ ⟨e, he, rfl⟩ x hx hxh
      obtain ⟨a, ha⟩ := hev e he x hx hxh
      refine ⟨conjCLE a, ha.mono fun w hw => ?_⟩
      show (conjCLE (e w) - conjCLE a) ^ 2 = conjCLE (h (ι w)) ^ p
      simpa using congrArg conjCLE hw

/-- A pair is isotopic to the pair with the opposite orientation: only the foliations and their
measures count. -/
theorem isIsotopicUpToScaling_conjugate (F : TransverseMeasuredFoliations ι) :
    IsIsotopicUpToScaling F (conjugate F) := by
  refine ⟨.refl S, 1, 1, .refl _, one_pos, one_pos, image_id _, ?_⟩
  rintro e he _ ⟨e', he', rfl⟩ x hx hx'
  obtain ⟨σ, c, hev⟩ := F.compatible e he e' he' x ⟨hx, hx'⟩
  refine ⟨σ, -σ, c.re, -c.im, hev.mono fun w hw => ?_⟩
  show (conjCLE (e' w)).re = _ ∧ (conjCLE (e' w)).im = _
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [hw]

/-! ### The plane -/

/-- In the plane the rotations carry the pair of horizontal and vertical lines to that of vertical and
horizontal lines. -/
theorem isIsotopicUpToScaling_planePair_exchange :
    IsIsotopicUpToScaling planePair (exchange planePair) := by
  refine ⟨Homeomorph.mulLeft₀ I I_ne_zero, 1, 1, (Homeomorph.isotopic_iff.2
    ⟨⟨fun p => Complex.exp ((p.1 : ℝ) * (Real.pi / 2 * I)) * p.2, by fun_prop⟩, fun x => by simp,
      fun x => by simp [Complex.exp_pi_div_two_mul_I], fun t => (Homeomorph.mulLeft₀
        (Complex.exp ((t : ℝ) * (Real.pi / 2 * I))) (Complex.exp_ne_zero _)).isHomeomorph⟩).symm,
    one_pos, one_pos,
    image_empty _, ?_⟩
  rintro e he _ ⟨e', he', rfl⟩ x _ _
  have he : e = OpenPartialHomeomorph.refl ℂ := he
  have he' : e' = OpenPartialHomeomorph.refl ℂ := he'
  subst he he'
  exact ⟨-1, -1, 0, 0, Eventually.of_forall fun w => by simp⟩

/-- The pair of horizontal and vertical lines of the plane is not isotopic to a pair with a singular
point. -/
theorem exists_not_isIsotopicUpToScaling_planePair :
    ∃ F : TransverseMeasuredFoliations (id : ℂ → ℂ), ¬ IsIsotopicUpToScaling planePair F := by
  obtain ⟨F, hF, -⟩ := exists_pair_singular 3 le_rfl
  refine ⟨F, fun H => ?_⟩
  have := ncard_singular_eq H
  rw [hF, ncard_singleton] at this
  exact zero_ne_one ((ncard_empty ℂ).symm.trans this)

/-! ### Pseudo-Anosov homeomorphisms -/

/-- **Pseudo-Anosov structures move along isotopies.**  If `φ` is pseudo-Anosov with the pair `F`, and
`F'` is isotopic to `F` up to scaling, then a homeomorphism isotopic to `φ` is pseudo-Anosov with the
pair `F'` and the same stretch factor. -/
theorem exists_isPseudoAnosovWith_of_isIsotopicUpToScaling (H : IsPseudoAnosovWith F φ c)
    (K : IsIsotopicUpToScaling F F') :
    ∃ ψ : S ≃ₜ S, ψ.IsotopicB φ ∧ IsPseudoAnosovWith F' ψ c := by
  obtain ⟨h, a, b, hiso, ha, hb, hs, hc⟩ := K
  have hsymm : h.symm.IsotopicB (.refl S) := by
    have := hiso.symm.trans_homeomorph (.refl h.symm)
    rwa [h.self_trans_symm] at this
  refine ⟨(h.symm.trans φ).trans h, (hsymm.trans_homeomorph (.refl φ)).trans_homeomorph hiso, H.1,
    H.2.1, ?_, fun e he e' he' x hx hx' => ?_⟩
  · show (fun x => h (φ (h.symm x))) '' F'.singular = F'.singular
    rw [← hs]
    simp only [image_image, h.symm_apply_apply]
    conv_rhs => rw [← H.2.2.1, image_image]
  obtain ⟨y, rfl⟩ := h.surjective x
  have hy : y ∉ F.singular := fun hy =>
    disjoint_left.1 (F'.disjoint_singular e he) hx (hs ▸ mem_image_of_mem h hy)
  have hx' : h (φ y) ∈ e'.source := by simpa using hx'
  obtain ⟨f, hf, hyf⟩ := F.exists_chart y hy
  obtain ⟨f', hf', hyf'⟩ := F.exists_chart _ (apply_notMem_singular H.2.2.1 hy)
  have h1 : IsDiagonal (𝓝 y) f (e ∘ h) a b := hc f hf e he y hyf hx
  have h2 : IsDiagonal (𝓝 y) f (f' ∘ φ) c⁻¹ c⁻¹⁻¹ := H.2.2.2 f hf f' hf' y hyf hyf'
  have h3 : IsDiagonal (𝓝 (φ y)) f' (e' ∘ h) a b := hc f' hf' e' he' _ hyf' hx'
  have h4 := ((h1.symm ha hb).trans (h2.trans (h3.comp φ.continuous.continuousAt))).comp
    (k := h.symm) (l' := 𝓝 (h y)) (by simpa using h.symm.continuous.tendsto (h y))
  rw [Function.comp_assoc, h.self_comp_symm, Function.comp_id, mul_comm c⁻¹,
    inv_mul_cancel_left₀ ha.ne', mul_comm c⁻¹⁻¹, inv_mul_cancel_left₀ hb.ne'] at h4
  exact h4

/-- A homeomorphism is pseudo-Anosov exactly when it is so with some pair of foliations and some
stretch factor. -/
theorem isPseudoAnosovMap_iff_exists_isPseudoAnosovWith :
    IsPseudoAnosovMap ι φ ↔
      ∃ (F : TransverseMeasuredFoliations ι) (c : ℝ), IsPseudoAnosovWith F φ c :=
  ⟨fun ⟨hS, c, F, hc, hφ⟩ => ⟨exchange F, c, hS, hc, isStretchedBy_exchange hφ⟩,
    fun ⟨F, c, hS, hc, hφ⟩ => ⟨hS, c, exchange F, hc, inv_inv c ▸ isStretchedBy_exchange hφ⟩⟩

/-- Two affine functions of the coordinates `x` and `y` that agree near a point have the same
slopes. -/
theorem slopes_eq {z₀ : ℂ} {s s' t t' u u' v v' : ℝ}
    (H : ∀ᶠ z in 𝓝 z₀, s * z.re + u = s' * z.re + u' ∧ t * z.im + v = t' * z.im + v') :
    s = s' ∧ t = t' := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 H
  have h0 := hball (show dist z₀ z₀ < ε by simpa using hε)
  have hn : ‖((ε / 4 : ℝ) : ℂ) + ((ε / 4 : ℝ) : ℂ) * I‖ < ε :=
    (norm_add_le _ _).trans_lt <| by
      rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  have h1 := hball (show dist (z₀ + (((ε / 4 : ℝ) : ℂ) + ((ε / 4 : ℝ) : ℂ) * I)) z₀ < ε by
    rwa [dist_eq_norm, add_sub_cancel_left])
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add] at h1
  have hs : (s - s') * (ε / 4) = 0 := by linarith [h0.1, h1.1]
  have ht : (t - t') * (ε / 4) = 0 := by linarith [h0.2, h1.2]
  have hε' : ε / 4 ≠ 0 := by positivity
  exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 hs).resolve_right hε'),
    sub_eq_zero.1 ((mul_eq_zero.1 ht).resolve_right hε')⟩

/-- A sign times a positive number determines the number. -/
theorem eq_of_sign_mul_eq {σ σ' : ℤˣ} (ha : 0 < a) (ha' : 0 < a')
    (H : ((σ : ℤ) : ℝ) * a = ((σ' : ℤ) : ℝ) * a') : a = a' := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or σ' with rfl | rfl <;>
    push_cast at H <;> linarith

/-- The stretch factor is determined by the homeomorphism and the pair of foliations. -/
theorem stretchFactor_eq [Infinite S] (H : IsPseudoAnosovWith F φ c)
    (H' : IsPseudoAnosovWith F φ c') : c = c' := by
  obtain ⟨x, hx⟩ := F.finite_singular.infinite_compl.nonempty
  obtain ⟨e, he, hxe⟩ := F.exists_chart x hx
  obtain ⟨e', he', hxe'⟩ := F.exists_chart _ (apply_notMem_singular H.2.2.1 hx)
  obtain ⟨σ, τ, u, v, h1⟩ := H.2.2.2 e he e' he' x hxe hxe'
  obtain ⟨σ', τ', u', v', h2⟩ := H'.2.2.2 e he e' he' x hxe hxe'
  refine inv_injective (eq_of_sign_mul_eq (inv_pos.2 (zero_lt_one.trans H.2.1))
    (inv_pos.2 (zero_lt_one.trans H'.2.1))
    (slopes_eq (z₀ := e x) (s := (σ : ℤ) * c⁻¹) (s' := (σ' : ℤ) * c'⁻¹) (u := u) (u' := u')
      (t := (τ : ℤ) * c⁻¹⁻¹) (t' := (τ' : ℤ) * c'⁻¹⁻¹) (v := v) (v' := v') ?_).1)
  filter_upwards [(e.tendsto_symm hxe).eventually (h1.and h2),
    e.open_target.mem_nhds (e.map_source hxe)] with z hz hzt
  rw [e.right_inv hzt] at hz
  exact ⟨hz.1.1.symm.trans hz.2.1, hz.1.2.symm.trans hz.2.2⟩

/-- A pseudo-Anosov homeomorphism multiplies the measure `|dy|` of the first foliation by the
stretch factor and divides the measure `|dx|` of the second by it. -/
theorem eventually_measures_eq (H : IsPseudoAnosovWith F φ c) {e e' : OpenPartialHomeomorph S ℂ}
    (he : e ∈ F.charts) (he' : e' ∈ F.charts) {x : S} (hx : x ∈ e.source) (hx' : φ x ∈ e'.source) :
    ∀ᶠ w in 𝓝 x, |(e' (φ w)).im - (e' (φ x)).im| = c * |(e w).im - (e x).im| ∧
      |(e' (φ w)).re - (e' (φ x)).re| = |(e w).re - (e x).re| / c := by
  obtain ⟨σ, τ, u, v, h⟩ := H.2.2.2 e he e' he' x hx hx'
  have h0 := h.self_of_nhds
  have hc := zero_lt_one.trans H.2.1
  have hsign : ∀ (σ : ℤˣ) (a t t' u : ℝ), 0 < a →
      |(σ : ℤ) * a * t + u - ((σ : ℤ) * a * t' + u)| = a * |t - t'| := fun σ a t t' u ha => by
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos ha]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  filter_upwards [h] with w hw
  rw [hw.1, hw.2, h0.1, h0.2, hsign _ _ _ _ _ (inv_pos.2 hc),
    hsign _ _ _ _ _ (inv_pos.2 (inv_pos.2 hc)), inv_inv]
  exact ⟨rfl, inv_mul_eq_div _ _⟩

/-- The two foliations cannot change places. -/
theorem not_isPseudoAnosovWith_exchange [Infinite S] (H : IsPseudoAnosovWith F φ c) :
    ¬ IsPseudoAnosovWith (exchange F) φ c' := fun H' => by
  obtain ⟨x, hx⟩ := F.finite_singular.infinite_compl.nonempty
  obtain ⟨e, he, hxe⟩ := F.exists_chart x hx
  obtain ⟨e', he', hxe'⟩ := F.exists_chart _ (apply_notMem_singular H.2.2.1 hx)
  have h1 := eventually_measures_eq H he he' hxe hxe'
  have h2 := eventually_measures_eq H' (mem_image_of_mem _ he) (mem_image_of_mem _ he') hxe hxe'
  have h3 : Tendsto (fun t : ℝ => e x + t * I) (𝓝[≠] 0) (𝓝 (e x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  obtain ⟨t, ⟨⟨h1, -⟩, -, h2⟩, ht, h0⟩ := ((((e.tendsto_symm hxe).comp h3).eventually
    (h1.and h2)).and ((h3.eventually (e.open_target.mem_nhds (e.map_source hxe))).and
      self_mem_nhdsWithin)).exists
  replace h2 : |(I * e' (φ (e.symm (e x + t * I)))).re - (I * e' (φ x)).re| =
      |(I * e (e.symm (e x + t * I))).re - (I * e x).re| / c' := h2
  rw [Function.comp_apply] at h1
  rw [I_mul_re, I_mul_re, neg_sub_neg, abs_sub_comm, h1, I_mul_re, I_mul_re, neg_sub_neg,
    abs_sub_comm (e x).im, e.right_inv ht] at h2
  simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, mul_one, add_zero,
    add_sub_cancel_left] at h2
  have ht := abs_pos.2 h0
  have hc := zero_lt_one.trans H'.2.1
  rw [eq_div_iff hc.ne', mul_right_comm] at h2
  nlinarith [one_lt_mul_of_lt_of_le H.2.1 H'.2.1.le]

/-- The positive powers of a pseudo-Anosov homeomorphism are pseudo-Anosov with the same pair of
foliations and the powers of the stretch factor. -/
theorem isPseudoAnosovWith_pow (H : IsPseudoAnosovWith F φ c) {n : ℕ} (hn : 0 < n) :
    IsPseudoAnosovWith F (φ ^ n) (c ^ n) := by
  refine ⟨H.1, one_lt_pow₀ H.2.1 hn.ne', ?_⟩
  rw [← inv_pow]
  induction n, hn using Nat.le_induction with
  | base => simpa using H.2.2
  | succ n _ ih =>
    rw [pow_succ, pow_succ, mul_comm (c⁻¹ ^ n)]
    exact PseudoAnosovClassSanity.isStretchedBy_trans H.2.2 ih

/-- The inverse of a pseudo-Anosov homeomorphism is pseudo-Anosov with the two foliations
exchanged and the same stretch factor. -/
theorem isPseudoAnosovWith_symm (H : IsPseudoAnosovWith F φ c) :
    IsPseudoAnosovWith (exchange F) φ.symm c := by
  have := isStretchedBy_exchange
    (isStretchedBy_symm (inv_ne_zero (zero_lt_one.trans H.2.1).ne') H.2.2)
  rw [inv_inv] at this
  exact ⟨H.1, H.2.1, this⟩

/-- The identity is not pseudo-Anosov, with any pair of foliations and any stretch factor. -/
theorem not_isPseudoAnosovWith_refl [Infinite S] : ¬ IsPseudoAnosovWith F (Homeomorph.refl S) c :=
  fun H => not_isPseudoAnosovMap_refl ι
    (isPseudoAnosovMap_iff_exists_isPseudoAnosovWith.2 ⟨F, c, H⟩)

/-- The identity of the torus is not pseudo-Anosov, with any pair of foliations and any stretch
factor. -/
theorem not_isPseudoAnosovWith_refl_torus :
    ¬ ∃ (F : TransverseMeasuredFoliations (id : FlatTorus 2 → FlatTorus 2)) (c : ℝ),
      IsPseudoAnosovWith F (Homeomorph.refl _) c := fun H =>
  not_isPseudoAnosovMap_refl_torus (isPseudoAnosovMap_iff_exists_isPseudoAnosovWith.2 H)

/-- The surface of a pseudo-Anosov homeomorphism is closed, apart from the punctures. -/
theorem compactSpace_of_isPseudoAnosovWith (H : IsPseudoAnosovWith F φ c) : CompactSpace Sbar :=
  H.1.choose_spec.choose_spec.1.compactSpace

/-- The plane has no pseudo-Anosov homeomorphism, although it has stretches of a pair of
foliations. -/
theorem not_isPseudoAnosovWith_plane :
    ¬ ∃ (F : TransverseMeasuredFoliations (id : ℂ → ℂ)) (φ : ℂ ≃ₜ ℂ) (c : ℝ),
      IsPseudoAnosovWith F φ c := fun ⟨_, _, _, H⟩ =>
  not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℂ) (compactSpace_of_isPseudoAnosovWith H)

/-- The map of the matrix with rows `(2, 1)` and `(1, 1)` on the torus is pseudo-Anosov with the
stretch factor `(3 + √5) / 2`. -/
theorem exists_isPseudoAnosovWith_torus :
    ∃ (F : TransverseMeasuredFoliations (id : FlatTorus 2 → FlatTorus 2))
      (φ : FlatTorus 2 ≃ₜ FlatTorus 2),
      (∀ x, φ x = FlatTorus.matrixMap !![2, 1; 1, 1] x) ∧
        IsPseudoAnosovWith F φ ((3 + Real.sqrt 5) / 2) := by
  refine ⟨exchange (torusPair id isPuncturedSurface_torus.2.1 isPuncturedSurface_torus.2.2.1),
    catHomeo, fun _ => rfl, ⟨1, 0, isPuncturedSurface_torus⟩, one_lt_factor,
    isStretchedBy_exchange ⟨image_empty _, fun e he e' he' x hx hx' => ?_⟩⟩
  let n : ℂ := eigen (eigen.symm (e' (catHomeo x)) -
    FlatTorus.latticeMap catMatrix.1 (eigen.symm (e x)))
  refine ⟨1, 1, n.re, n.im, ?_⟩
  have hp : ∀ᶠ w in 𝓝 x, FlatTorus.proj (FlatTorus.latticeMap catMatrix.1 (eigen.symm (e w))) =
      FlatTorus.proj (eigen.symm (e' (catHomeo w))) := by
    filter_upwards [e.open_source.mem_nhds hx,
      catHomeo.continuous.continuousAt.eventually (e'.open_source.mem_nhds hx')] with w h1 h2
    rw [← FlatTorus.matrixMap_proj, he w h1, he' _ h2]
    rfl
  filter_upwards [eventually_eq_add _ _
    ((FlatTorus.latticeMap catMatrix.1).continuous.continuousAt.comp (continuousAt_lift hx))
    ((continuousAt_lift hx').comp catHomeo.continuous.continuousAt) hp] with w hw
  have := congrArg eigen hw
  simp only [Function.comp_apply, eigen.apply_symm_apply, eigen_add, eigen_latticeMap] at this
  rw [this]
  simp [n, factor]

/-! ### Foliations of the torus that are not isotopic -/

/-- No homeomorphism of the torus isotopic to the identity is pseudo-Anosov. -/
theorem not_isPseudoAnosovMap_of_isotopicB_refl {φ : FlatTorus 2 ≃ₜ FlatTorus 2}
    (h : φ.IsotopicB (.refl _)) : ¬ IsPseudoAnosovMap (id : FlatTorus 2 → FlatTorus 2) φ := by
  obtain ⟨G, h0, h1, -⟩ := Homeomorph.isotopic_iff.1 h.symm
  refine not_isPseudoAnosovMap_torus_of_homotopy φ 0 G (fun y => ?_) h1
  rw [h0, show planeShear ((0 : ℤ) : ℝ) y = y by ext i; fin_cases i <;> simp [planeShear]]
  rfl

/-- On the torus a pair of foliations of a pseudo-Anosov homeomorphism is not isotopic to one of its
inverse, whatever the scale of the measures. -/
theorem not_isIsotopicUpToScaling_torus
    {F F' : TransverseMeasuredFoliations (id : FlatTorus 2 → FlatTorus 2)}
    {φ : FlatTorus 2 ≃ₜ FlatTorus 2} (H : IsPseudoAnosovWith F φ c)
    (H' : IsPseudoAnosovWith F' φ.symm c') : ¬ IsIsotopicUpToScaling F F' := fun K => by
  obtain ⟨ψ, hψ, hF'⟩ := exists_isPseudoAnosovWith_of_isIsotopicUpToScaling H K
  refine not_isPseudoAnosovMap_of_isotopicB_refl (φ := ψ.trans φ.symm) ?_
    (isPseudoAnosovMap_iff_exists_isPseudoAnosovWith.2
      ⟨F', c * c', H.1, one_lt_mul_of_lt_of_le H.2.1 H'.2.1.le, ?_⟩)
  · have := hψ.trans_homeomorph (.refl φ.symm)
    rwa [φ.self_trans_symm] at this
  · rw [mul_inv]
    exact PseudoAnosovClassSanity.isStretchedBy_trans hF'.2.2 H'.2.2

/-- On the torus the two foliations of a pseudo-Anosov homeomorphism cannot be exchanged by an
isotopy. -/
theorem not_isIsotopicUpToScaling_exchange
    {F : TransverseMeasuredFoliations (id : FlatTorus 2 → FlatTorus 2)}
    {φ : FlatTorus 2 ≃ₜ FlatTorus 2} (H : IsPseudoAnosovWith F φ c) :
    ¬ IsIsotopicUpToScaling F (exchange F) :=
  not_isIsotopicUpToScaling_torus H (isPseudoAnosovWith_symm H)

end

end FurtherTheorems.PseudoAnosov.Sanity
