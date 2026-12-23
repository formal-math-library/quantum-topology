/-
Ordering the critical values in a band by the index.
-/
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Band
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Morse.OrderedValues

/-!
# Ordered values in a band

A Morse function is changed inside a band, keeping its critical points and their indices, until
the values at the critical points of the band increase with the index.  Along a gradient-like
field in general position the values are prescribed on the closed manifold, squeezed between the
levels and blended with the old function near the levels; near the lower level the new values are
higher and near the upper one lower, so the field still raises the blend.

## Main results

* `HandleCalculus.IsHeightBand.exists_field_levelled`: one field for all values prescribed by the index.
* `HandleCalculus.IsHeightBand.exists_levelled`: values prescribed by the index, with a field.
* `HandleCalculus.IsHeightBand.exists_ordered`: the ordered function.
-/

noncomputable section

open Set Function Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.IsHeightBand

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ} {O : Set M} {b c : ℝ}

/-- A Morse function is changed inside a band until its value at a critical point there is an
increasing affine function of the index plus a prescribed number in `(0, 1)`: one gradient-like
field serves for every choice of these numbers, and raises all the new functions; critical
points, indices and the values outside the band stay. -/
theorem exists_field_levelled (hband : IsHeightBand n f O b c) (hf : IsMorseFunction (𝓡 n) f)
    (hidx : ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ i, HasMorseIndex n f p i) :
    ∃ X : M → EuclideanSpace ℝ (Fin n), IsGradientLike f X ∧
      ∀ θ : M → ℝ, (∀ p ∈ O, θ p ∈ Ioo (0 : ℝ) 1) → ∃ (g : M → ℝ) (C B : ℝ),
      IsMorseFunction (𝓡 n) g ∧ IsGradientLike g X ∧ IsHeightBand n g O b c ∧
      (∀ z ∉ O, g =ᶠ[𝓝 z] f) ∧ (∀ p, IsCriticalPoint (𝓡 n) g p ↔ IsCriticalPoint (𝓡 n) f p) ∧
      (∀ p i, IsCriticalPoint (𝓡 n) f p → HasMorseIndex n f p i → HasMorseIndex n g p i) ∧
      0 < B ∧ b < C ∧ C + B * ((n : ℝ) + 1) < c ∧
      ∀ p ∈ O, ∀ i, IsCriticalPoint (𝓡 n) f p → HasMorseIndex n f p i →
        g p = C + B * ((i : ℝ) + θ p) := by
  classical
  have hbc := hband.lt
  have hfs := hf.1
  obtain ⟨X₀, hX₀⟩ := exists_isGradientLike_of_forall_isMorseChart hf fun q hq =>
    let ⟨i, hi⟩ := hidx q hq; ⟨i, hi.2⟩
  obtain ⟨X, hX, -, hnear, -, hgen⟩ := GeneralPosition.exists_isPseudoGradient_generic_of_isLinearZero
    hf (isPseudoGradient_of_isGradientLike hX₀) (fun _ hp => hX₀.exists_isLinearZero hp)
    isClosed_empty fun _ _ => notMem_empty _
  have hgl : IsGradientLike f X := by
    refine ⟨hX.contMDiff_field, hX.pos, fun p hp => ?_⟩
    obtain ⟨i, χ, hχ, hl⟩ := hX₀.2.2 p hp
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (hnear p hp)
    refine ⟨i, χ.restr U, hχ.restr hUo hpU fun _ _ => rfl, fun x hx l => ?_⟩
    rw [χ.restr_source' U hUo] at hx
    rw [hU x hx.2]
    exact hl x hx.1 l
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hgl.1
  refine ⟨X, hgl, fun θ hθ => ?_⟩
  choose! ι hι using hidx
  have huniq : ∀ {p i}, IsCriticalPoint (𝓡 n) f p → HasMorseIndex n f p i → ι p = i :=
    fun {p i} hp hi => (hgl.isLinearZero_of_hasMorseIndex hp (hι p hp)).unique
      (hgl.isLinearZero_of_hasMorseIndex hp hi)
  -- the prescribed values
  set v : M → ℝ := fun p => if p ∈ O then (ι p : ℝ) + θ p
    else if f p ≤ b then f p - b - 1 else f p - b + (n + 2) with hv
  obtain ⟨g₀, hg₀, hg₀X, -, ε, hε, hg₀p⟩ := exists_prescribed_isGradientLike hf hgl hφ v
    fun x a d ha hd had h1 h2 => by
      have hx : ¬IsCriticalPoint (𝓡 n) f x := fun hxc => had <| by
        simp only [hgl.flow_eq_self hφ hxc, tendsto_const_nhds_iff] at h1 h2
        exact h1.symm.trans h2
      have hmono := hgl.monotone_height hφ hfs x
      have hsm := hgl.strictMono_height hφ hfs hx
      have hla : ∀ s, f a < f (φ s x) := fun s =>
        (hmono.le_of_tendsto ((hfs.continuous.tendsto _).comp h1) (s - 1)).trans_lt
          (hsm (by linarith))
      have hld : ∀ s, f (φ s x) < f d := fun s =>
        (hsm (show s < s + 1 by linarith)).trans_le
          (hmono.ge_of_tendsto ((hfs.continuous.tendsto _).comp h2) (s + 1))
      have had' : f a < f d := (hla 0).trans (hld 0)
      by_cases haO : a ∈ O <;> by_cases hdO : d ∈ O <;> simp only [hv, haO, hdO, if_true, if_false]
      · have hij : ι a < ι d := by
          by_contra hle
          have hxd := hgen φ hφ x a d _ _ (hgl.isLinearZero_of_hasMorseIndex ha (hι a ha))
            (hgl.isLinearZero_of_hasMorseIndex hd (hι d hd)) (not_lt.1 hle) h1 h2
          exact hx (hxd ▸ hd)
        have h3 : (ι a : ℝ) + 1 ≤ ι d := by exact_mod_cast hij
        linarith [(hθ a haO).2, (hθ d hdO).1]
      · have hfd : ¬f d ≤ b := by linarith [(hband.mem_Ioo a haO).1]
        rw [if_neg hfd]
        have h3 : (ι a : ℝ) ≤ n := by exact_mod_cast (hι a ha).1
        linarith [(hθ a haO).2]
      · have hfa : f a ≤ b := by
          by_contra hab
          obtain ⟨s, hs⟩ := (h2.eventually (hband.isOpen.eventually_mem hdO)).exists
          have hsub := hband.subset_of_isPreconnected (isPreconnected_range
            (hφ.continuous.comp (continuous_id.prodMk continuous_const) :
              Continuous fun t => φ t x)) (by
              rintro _ ⟨t, rfl⟩
              exact ⟨(not_le.1 hab).trans (hla t), (hld t).trans (hband.mem_Ioo d hdO).2⟩)
            ⟨_, ⟨s, rfl⟩, hs⟩
          exact haO (hband.mem_of_isCriticalPoint
            (mem_closure_of_tendsto h1 (Eventually.of_forall fun t => hsub ⟨t, rfl⟩)) ha)
        rw [if_pos hfa]
        have h3 : (0 : ℝ) ≤ ι d := Nat.cast_nonneg _
        linarith [(hθ d hdO).1]
      · have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        split_ifs <;> linarith
  -- the levels
  obtain ⟨η, hη, hη4, hηC⟩ : ∃ η > 0, 4 * η < c - b ∧
      ∀ p ∈ {z | IsCriticalPoint (𝓡 n) f z} ∩ O, f p ∈ Ioo (b + 2 * η) (c - 2 * η) := by
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 4 * η < c - b :=
      nhdsWithin_le_nhds <| (continuous_const.mul continuous_id).continuousAt.eventually_lt
        continuousAt_const (by simpa using hbc)
    have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p ∈ {z | IsCriticalPoint (𝓡 n) f z} ∩ O,
        f p ∈ Ioo (b + 2 * η) (c - 2 * η) := by
      refine (hf.finite_setOf_isCriticalPoint.subset inter_subset_left).eventually_all.2
        fun p hp => ?_
      obtain ⟨h3, h4⟩ := hband.mem_Ioo p hp.2
      exact nhdsWithin_le_nhds <| ((continuous_const.add (continuous_const.mul
        continuous_id)).continuousAt.eventually_lt continuousAt_const (by simpa using h3)).and
        (continuousAt_const.eventually_lt (continuous_const.sub (continuous_const.mul
          continuous_id)).continuousAt (by simpa using h4))
    obtain ⟨η, ⟨h3, h4⟩, hη⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨η, hη, h3, h4⟩
  obtain ⟨R, hR, hRg, hRn⟩ : ∃ R > 0, (∀ x, |g₀ x| ≤ R) ∧ (n : ℝ) + 2 ≤ R := by
    obtain ⟨R, hR⟩ := (isCompact_range hg₀.1.continuous).isBounded.subset_closedBall 0
    refine ⟨max R (n + 2), lt_max_of_lt_right (by positivity), fun x => ?_, le_max_right _ _⟩
    have := hR ⟨x, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  set B := ((c - b) / 2 - 2 * η) / R with hBdef
  have hB : 0 < B := div_pos (by linarith) hR
  have hBR : B * R = (c - b) / 2 - 2 * η := div_mul_cancel₀ _ hR.ne'
  set u : M → ℝ := fun x => (b + c) / 2 + B * g₀ x with hudef
  have hu : ∀ x, u x ∈ Icc (b + 2 * η) (c - 2 * η) := fun x => by
    have h1 := abs_le.1 (hRg x)
    constructor <;> simp only [hudef] <;>
      nlinarith [mul_le_mul_of_nonneg_left h1.1 hB.le, mul_le_mul_of_nonneg_left h1.2 hB.le]
  have hus : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u :=
    contMDiff_const.add (contMDiff_const.mul hg₀.1)
  -- the blend
  set σ : ℝ → ℝ := fun s => Real.smoothTransition ((s - (b + η / 2)) / (η / 2))
  set τ : ℝ → ℝ := fun s => Real.smoothTransition ((c - η / 2 - s) / (η / 2))
  set ρ : ℝ → ℝ := fun s => σ s * τ s
  have hρs : ContDiff ℝ ∞ ρ := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hρ01 : ∀ s, ρ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hσ1 : ∀ s, b + η ≤ s → σ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hτ1 : ∀ s, s ≤ c - η → τ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hρ0 : ∀ s, s ≤ b + η / 2 ∨ c - η / 2 ≤ s → ρ s = 0 := fun s hs => by
    rcases hs with hs | hs
    · simp only [ρ, σ]
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
    · simp only [ρ, τ]
      rw [Real.smoothTransition.zero_of_nonpos (x := (c - η / 2 - s) / (η / 2))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]
  -- the steps of the blend push the right way
  have hsign : ∀ s, ∀ y ∈ Icc (b + 2 * η) (c - 2 * η), 0 ≤ deriv ρ s * (y - s) := fun s y hy => by
    rcases lt_or_ge s (b + 2 * η) with h1 | h1
    · have he : ρ =ᶠ[𝓝 s] σ := by
        filter_upwards [eventually_lt_nhds (show s < c - η by linarith)] with r hr
        simp [ρ, hτ1 r hr.le]
      have hm : Monotone σ := fun r r' hr => Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (by linarith) (by linarith))
      rw [he.deriv_eq]
      exact mul_nonneg hm.deriv_nonneg (by linarith [hy.1])
    rcases le_or_gt s (c - 2 * η) with h2 | h2
    · have he : ρ =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [eventually_gt_nhds (show b + η < s by linarith),
          eventually_lt_nhds (show s < c - η by linarith)] with r hr hr'
        simp [ρ, hσ1 r hr.le, hτ1 r hr'.le]
      rw [he.deriv_eq, deriv_const, zero_mul]
    · have he : ρ =ᶠ[𝓝 s] τ := by
        filter_upwards [eventually_gt_nhds (show b + η < s by linarith)] with r hr
        simp [ρ, hσ1 r hr.le]
      have hm : Antitone τ := fun r r' hr => Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (by linarith) (by linarith))
      rw [he.deriv_eq]
      exact mul_nonneg_of_nonpos_of_nonpos hm.deriv_nonpos (by linarith [hy.2])
  set F : M → ℝ := fun x => f x + ρ (f x) * (u x - f x)
  have hFs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ F :=
    hfs.add ((hρs.contMDiff.comp hfs).mul (hus.sub hfs))
  set g : M → ℝ := fun x => if x ∈ O then F x else f x
  set K := closure O ∩ f ⁻¹' Icc (b + η / 2) (c - η / 2)
  have hKO : K ⊆ O := fun x hx =>
    hband.mem_of_mem_closure hx.1 ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hgout : ∀ x ∉ K, g =ᶠ[𝓝 x] f := fun x hx =>
    eventuallyEq_of_mem ((isClosed_closure.inter
      (isClosed_Icc.preimage hfs.continuous)).isOpen_compl.mem_nhds hx) fun y hy => by
      by_cases hyO : y ∈ O
      · show g y = f y
        have hy' : f y ∉ Icc (b + η / 2) (c - η / 2) := fun h => hy ⟨subset_closure hyO, h⟩
        simp only [g, if_pos hyO, F]
        rw [hρ0 _ ((not_and_or.1 hy').imp (fun h => (not_le.1 h).le) fun h => (not_le.1 h).le),
          zero_mul, add_zero]
      · exact if_neg hyO
  have hgin : ∀ {x}, x ∈ O → g =ᶠ[𝓝 x] F := fun hx =>
    eventuallyEq_of_mem (hband.isOpen.mem_nhds hx) fun y hy => if_pos hy
  have hgs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g := fun x => by
    by_cases hx : x ∈ O
    · exact hFs.contMDiffAt.congr_of_eventuallyEq (hgin hx)
    · exact hfs.contMDiffAt.congr_of_eventuallyEq (hgout x fun h => hx (hKO h))
  have hpos : ∀ x, ¬IsCriticalPoint (𝓡 n) f x →
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) F x (X x) := fun x hx => by
    have hd : ∀ {w : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w →
        HasDerivAt (fun t => w (φ t x)) (differential (𝓡 n) 𝓘(ℝ, ℝ) w x (X x)) 0 := fun hw => by
      have := hφ.hasDerivAt_comp (hw.mdifferentiable (by simp)) x 0
      simpa only [hφ.map_zero] using this
    have hρd : HasDerivAt ρ (deriv ρ (f x)) (f (φ 0 x)) := by
      rw [hφ.map_zero]
      exact ((hρs.differentiable (by simp)) _).hasDerivAt
    have e := hφ.differential_eq_of_hasDerivAt hFs (x := x)
      ((hd hfs).add ((hρd.comp (0 : ℝ) (hd hfs)).mul
        (((hd hg₀.1).const_mul B |>.const_add ((b + c) / 2)).sub (hd hfs))))
    rw [e]
    simp only [Function.comp_apply, Pi.sub_apply, hφ.map_zero]
    have h1 := hgl.2.1 x hx
    have h2 := hg₀X.2.1 x fun hc => hx <|
      hgl.isCriticalPoint_of_field_eq_zero (hg₀X.field_eq_zero hc)
    have h3 := mul_nonneg h1.le (hsign (f x) (u x) (hu x))
    obtain ⟨h4, h5⟩ := hρ01 (f x)
    simp only [hudef] at h3
    set A := differential (𝓡 n) 𝓘(ℝ, ℝ) f x (X x)
    set A' := differential (𝓡 n) 𝓘(ℝ, ℝ) g₀ x (X x)
    have h6 : 0 < (1 - ρ (f x)) * A + ρ (f x) * (B * A') := by
      rcases eq_or_lt_of_le h5 with h | h
      · rw [h]; linarith [mul_pos hB h2]
      · linarith [mul_pos (sub_pos.2 h) h1, mul_nonneg h4 (mul_pos hB h2).le]
    nlinarith [h3, h6]
  -- at the critical points of the band the blend is the squeezed function
  have hgerm : ∀ {p}, IsCriticalPoint (𝓡 n) f p → p ∈ O → g =ᶠ[𝓝 p] u := fun {p} hp hpO => by
    obtain ⟨h1, h2⟩ := hηC p ⟨hp, hpO⟩
    filter_upwards [hgin hpO,
      hfs.continuous.continuousAt.eventually (eventually_gt_nhds (show b + η < f p by linarith)),
      hfs.continuous.continuousAt.eventually (eventually_lt_nhds (show f p < c - η by linarith))]
      with y h hy hy'
    rw [h]
    simp [F, ρ, hσ1 _ hy.le, hτ1 _ hy'.le]
  have hiff : ∀ p, IsCriticalPoint (𝓡 n) g p → IsCriticalPoint (𝓡 n) f p := fun p hp => by
    by_contra hpf
    by_cases hpO : p ∈ O
    · rw [isCriticalPoint_iff_of_eventuallyEq (hgin hpO)] at hp
      have h0 : differential (𝓡 n) 𝓘(ℝ, ℝ) F p (X p) = 0 := by
        show mfderiv (𝓡 n) 𝓘(ℝ, ℝ) F p (X p) = 0
        rw [hp.2]; rfl
      exact lt_irrefl _ (h0 ▸ hpos p hpf)
    · exact hpf ((isCriticalPoint_iff_of_eventuallyEq (hgout p fun h => hpO (hKO h))).1 hp)
  have hnd : ∀ p, IsCriticalPoint (𝓡 n) f p →
      IsNondegenerateCriticalPoint (𝓡 n) g p ∧ ∀ i, HasMorseIndex n f p i →
        HasMorseIndex n g p i := fun p hp => by
    by_cases hpO : p ∈ O
    · have hpg₀ : IsNondegenerateCriticalPoint (𝓡 n) g₀ p :=
        hg₀.2 p (hg₀X.isCriticalPoint_of_field_eq_zero (hgl.field_eq_zero hp))
      exact ⟨isNondegenerateCriticalPoint_const_add_mul hB.ne' hpg₀ (hgerm hp hpO),
        fun i hi => ((hg₀p p hp).2.2 i hi).of_eventuallyEq_affine hB (hgerm hp hpO)⟩
    · have he := hgout p fun h => hpO (hKO h)
      exact ⟨(hf.2 p hp).congr_of_eventuallyEq he, fun i hi => (Cerf.hasMorseIndex_congr he).2 hi⟩
  have hgM : IsMorseFunction (𝓡 n) g := ⟨hgs, fun p hp => (hnd p (hiff p hp)).1⟩
  have hval : ∀ {p}, p ∈ O → IsCriticalPoint (𝓡 n) f p →
      g p = (b + c) / 2 + B * ((ι p : ℝ) + θ p) := fun {p} hpO hp => by
    rw [(hgerm hp hpO).eq_of_nhds, hudef]
    simp only [(hg₀p p hp).1, hv, if_pos hpO]
  have hX' : IsGradientLike g X := by
    refine ⟨hgl.1, fun x hx => ?_, fun p hp => ?_⟩
    · have hxf : ¬IsCriticalPoint (𝓡 n) f x := fun h => hx (hnd x h).1.2.2.1
      by_cases hxO : x ∈ O
      · rw [show differential (𝓡 n) 𝓘(ℝ, ℝ) g x = differential (𝓡 n) 𝓘(ℝ, ℝ) F x from
          (hgin hxO).mfderiv_eq]
        exact hpos x hxf
      · rw [show differential (𝓡 n) 𝓘(ℝ, ℝ) g x = differential (𝓡 n) 𝓘(ℝ, ℝ) f x from
          (hgout x fun h => hxO (hKO h)).mfderiv_eq]
        exact hgl.2.1 x hxf
    · by_cases hpO : p ∈ O
      · obtain ⟨i, ψ, hψ, hlin⟩ := hg₀X.2.2 p
          (hg₀X.isCriticalPoint_of_field_eq_zero (hgl.field_eq_zero (hiff p hp)))
        exact ⟨i, exists_linear_morseChart_of_affine hψ hlin hB (hgerm (hiff p hp) hpO)⟩
      · obtain ⟨i, χ, hχ, hl⟩ := hgl.2.2 p (hiff p hp)
        obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (hgout p fun h => hpO (hKO h))
        refine ⟨i, χ.restr U, hχ.restr hUo hpU hU, fun x hx l => ?_⟩
        rw [χ.restr_source' U hUo] at hx
        exact hl x hx.1 l
  refine ⟨g, (b + c) / 2, B, hgM, hX',
    hband.congr hgM hKO hgout (fun x hxO hx => ?_), fun z hz => hgout z fun h => hz (hKO h),
    fun p => ⟨hiff p, fun hp => (hnd p hp).1.2.2.1⟩, fun p i hp hi => (hnd p hp).2 i hi, hB,
    by linarith, ?_, fun p hpO i hp hi => by rw [hval hpO hp, huniq hp hi]⟩
  · rw [(hgerm (hiff x hx) hxO).eq_of_nhds]
    exact ⟨by linarith [(hu x).1], by linarith [(hu x).2]⟩
  · have h1 : B * ((n : ℝ) + 1) ≤ B * R := mul_le_mul_of_nonneg_left (by linarith) hB.le
    linarith

/-- A Morse function is changed inside a band until its value at a critical point there is an
increasing affine function of the index plus a prescribed number in `(0, 1)`, with a field that
raises it; critical points, indices and the values outside the band stay. -/
theorem exists_levelled (hband : IsHeightBand n f O b c) (hf : IsMorseFunction (𝓡 n) f)
    (hidx : ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ i, HasMorseIndex n f p i) (θ : M → ℝ)
    (hθ : ∀ p ∈ O, θ p ∈ Ioo (0 : ℝ) 1) :
    ∃ (g : M → ℝ) (X : M → EuclideanSpace ℝ (Fin n)) (C B : ℝ),
      IsMorseFunction (𝓡 n) g ∧ IsGradientLike g X ∧ IsHeightBand n g O b c ∧
      (∀ z ∉ O, g =ᶠ[𝓝 z] f) ∧ (∀ p, IsCriticalPoint (𝓡 n) g p ↔ IsCriticalPoint (𝓡 n) f p) ∧
      (∀ p i, IsCriticalPoint (𝓡 n) f p → HasMorseIndex n f p i → HasMorseIndex n g p i) ∧
      0 < B ∧ b < C ∧ C + B * ((n : ℝ) + 1) < c ∧
      ∀ p ∈ O, ∀ i, IsCriticalPoint (𝓡 n) f p → HasMorseIndex n f p i →
        g p = C + B * ((i : ℝ) + θ p) := by
  obtain ⟨X, -, h⟩ := hband.exists_field_levelled hf hidx
  obtain ⟨g, C, B, hg⟩ := h θ hθ
  exact ⟨g, X, C, B, hg⟩

/-- A Morse function is changed inside a band until its values at the critical points there are
separated by levels according to the index; critical points, indices and the values outside the
band stay. -/
theorem exists_ordered (hband : IsHeightBand n f O b c) (hf : IsMorseFunction (𝓡 n) f)
    (hinj : InjOn f ({z | IsCriticalPoint (𝓡 n) f z} ∩ O))
    (hidx : ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ i, HasMorseIndex n f p i) :
    ∃ (g : M → ℝ) (t : ℕ → ℝ), IsMorseFunction (𝓡 n) g ∧ IsHeightBand n g O b c ∧
      (∀ z ∉ O, g =ᶠ[𝓝 z] f) ∧ (∀ p, IsCriticalPoint (𝓡 n) g p ↔ IsCriticalPoint (𝓡 n) f p) ∧
      (∀ p i, IsCriticalPoint (𝓡 n) f p → HasMorseIndex n f p i → HasMorseIndex n g p i) ∧
      InjOn g ({z | IsCriticalPoint (𝓡 n) g z} ∩ O) ∧ StrictMono t ∧ b < t 0 ∧ t (n + 1) < c ∧
      ∀ p ∈ O, ∀ i, IsCriticalPoint (𝓡 n) f p → HasMorseIndex n f p i →
        g p ∈ Ioo (t i) (t (i + 1)) := by
  have hbc := hband.lt
  have hθ : ∀ p ∈ O, 1 / 4 + (f p - b) / (2 * (c - b)) ∈ Ioo (0 : ℝ) 1 := fun p hp => by
    obtain ⟨h1, h2⟩ := hband.mem_Ioo p hp
    have h3 : 0 < (f p - b) / (2 * (c - b)) := div_pos (by linarith) (by linarith)
    have h4 : (f p - b) / (2 * (c - b)) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    constructor <;> linarith
  obtain ⟨g, X, C, B, hg, -, hgband, hgout, hiff, hgidx, hB, hbC, hCc, hval⟩ :=
    hband.exists_levelled hf hidx _ hθ
  refine ⟨g, fun k => C + B * k, hg, hgband, hgout, hiff, hgidx, ?_,
    fun k l hkl => by have := mul_lt_mul_of_pos_left (Nat.cast_lt (α := ℝ).2 hkl) hB; linarith,
    by simp; linarith, by push_cast; linarith, fun p hpO i hp hi => ?_⟩
  · rintro p ⟨hp, hpO⟩ q ⟨hq, hqO⟩ e
    obtain ⟨i, hi⟩ := hidx p ((hiff p).1 hp)
    obtain ⟨j, hj⟩ := hidx q ((hiff q).1 hq)
    rw [hval p hpO i ((hiff p).1 hp) hi, hval q hqO j ((hiff q).1 hq) hj, add_right_inj,
      mul_right_inj' hB.ne'] at e
    obtain rfl : i = j := by
      rcases lt_trichotomy i j with h | h | h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        linarith [(hθ p hpO).2, (hθ q hqO).1]
      · exact h
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        linarith [(hθ q hqO).2, (hθ p hpO).1]
    refine hinj ⟨(hiff p).1 hp, hpO⟩ ⟨(hiff q).1 hq, hqO⟩ ?_
    have h3 : (f p - b) / (2 * (c - b)) = (f q - b) / (2 * (c - b)) := by linarith
    rw [div_left_inj' (by linarith : 2 * (c - b) ≠ 0)] at h3
    linarith
  · rw [hval p hpO i hp hi]
    obtain ⟨h1, h2⟩ := hθ p hpO
    push_cast
    constructor <;> nlinarith

end HandleCalculus.IsHeightBand
