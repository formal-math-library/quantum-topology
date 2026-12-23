/-
The cusps of a disc with one added point inside and one on its circle.
-/
import Canon.Lemmas.FareySet.LiftedArc
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The lift of a punctured disc

A map `e` of the closed disc into a compactified surface which meets the added points exactly at
`0` and `1` lifts along `exp` from the half-plane without the points `2 π i k` to the universal
cover. Far left the lift runs into one cusp `β`, fixed by the deck transformation `g` of the
translation by `2 π i`, and at `2 π i k` into the cusp `g ^ k • μ`. So a path in the disc between
`0` and `1` lifts to an arc between `β` and a translate of `μ`, and the circle to one between `μ`
and `g • μ`.

* `FareySet.IdealTriangulation.exists_lift_puncturedDisc`.
* `FareySet.exists_isLiftedArc_puncturedDisc`, `isLiftedArc_circle`.
-/

open Filter Topology Set Metric Complex
open scoped unitInterval Real

noncomputable section

namespace FareySet

/-- The half-plane without the preimages of `1` under `exp`. -/
def strip : Set ℂ := {w | w.re ≤ 0 ∧ Complex.exp w ≠ 1}

/-- The exponential map from the strip onto the disc without `0` and `1`. -/
def discExp (w : strip) : closedBall (0 : ℂ) 1 :=
  ⟨Complex.exp w, mem_closedBall_zero_iff.2 (by
    rw [Complex.norm_exp, Real.exp_le_one_iff]; exact w.2.1)⟩

/-- The end of the strip far to the left. -/
def leftEnd : Filter strip := comap (fun w : strip => (w : ℂ).re) atBot

/-- The end of the strip at `2 π i k`. -/
def vertexEnd (k : ℤ) : Filter strip := comap Subtype.val (𝓝 ((k : ℂ) * (2 * π * Complex.I)))

/-- The exponential map from the strip to the punctured disc is continuous. -/
theorem continuous_discExp : Continuous discExp :=
  (Complex.continuous_exp.comp continuous_subtype_val).subtype_mk _

/-- The multiples of `2πi` are purely imaginary. -/
theorem re_mul_two_pi_I (k : ℤ) : ((k : ℂ) * (2 * π * Complex.I)).re = 0 := by simp

/-- The exponential of an integral multiple of `2πi` is `1`. -/
theorem exp_mul_two_pi_I (k : ℤ) : Complex.exp ((k : ℂ) * (2 * π * Complex.I)) = 1 :=
  Complex.exp_eq_one_iff.2 ⟨k, rfl⟩

/-- A point with negative real part is in the strip. -/
theorem mem_strip_of_re_neg {w : ℂ} (h : w.re < 0) : w ∈ strip :=
  ⟨h.le, fun e => (Real.exp_lt_one_iff.2 h).ne (by rw [← Complex.norm_exp, e, norm_one])⟩

/-- The strip is star-shaped about `-1`. -/
theorem starConvex_strip : StarConvex ℝ (-1 : ℂ) strip := by
  intro w hw a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    simpa [hab] using hw
  · refine mem_strip_of_re_neg ?_
    have : b * w.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hw.1
    simp
    linarith

instance : ContractibleSpace strip :=
  starConvex_strip.contractibleSpace ⟨-1, mem_strip_of_re_neg (by simp)⟩

instance : LocallyPathConnectedSpace strip := by
  have : LocallyPathConnectedSpace {w : ℂ | w.re ≤ 0} :=
    (convex_halfSpace_re_le 0).locallyPathConnectedSpace
  refine Topology.IsOpenEmbedding.locallyPathConnectedSpace
    (e := fun w : strip => (⟨w, w.2.1⟩ : {w : ℂ | w.re ≤ 0})) ?_
  refine IsOpenEmbedding.inclusion (fun w hw => hw.1) ?_
  convert (isOpen_compl_singleton (x := (1 : ℂ))).preimage
    (Complex.continuous_exp.comp continuous_subtype_val) using 1
  ext w
  exact ⟨fun h => h.2, fun h => ⟨w.2, h⟩⟩

/-- The end far to the left is proper and has a basis of connected sets. -/
theorem neBot_and_isPreconnected_leftEnd :
    leftEnd.NeBot ∧ ∀ s ∈ leftEnd, ∃ t ∈ leftEnd, t ⊆ s ∧ IsPreconnected t := by
  refine ⟨comap_neBot fun t ht => ?_, fun s hs => ?_⟩
  · obtain ⟨r, hr⟩ := mem_atBot_sets.1 ht
    exact ⟨⟨(min r (-1) : ℝ), mem_strip_of_re_neg (by simp)⟩, hr _ (by simp)⟩
  · obtain ⟨t, ht, hts⟩ := mem_comap.1 hs
    obtain ⟨r, hr⟩ := mem_atBot_sets.1 ht
    refine ⟨{w | (w : ℂ).re < min r 0}, preimage_mem_comap (Iio_mem_atBot _),
      fun w hw => hts (hr _ (hw.le.trans (min_le_left _ _))), ?_⟩
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert (convex_halfSpace_re_lt (min r 0)).isPreconnected
    ext w
    exact ⟨fun ⟨v, hv, e⟩ => e ▸ hv,
      fun h => ⟨⟨w, mem_strip_of_re_neg (h.trans_le (min_le_right _ _))⟩, h, rfl⟩⟩

/-- The end at a preimage of `1` is proper and has a basis of connected sets. -/
theorem neBot_and_isPreconnected_vertexEnd (k : ℤ) :
    (vertexEnd k).NeBot ∧ ∀ s ∈ vertexEnd k, ∃ t ∈ vertexEnd k, t ⊆ s ∧ IsPreconnected t := by
  set c : ℂ := (k : ℂ) * (2 * π * Complex.I) with hc
  have hcre : c.re = 0 := re_mul_two_pi_I k
  constructor
  · refine mem_closure_iff_comap_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
    refine ⟨c - (ε / 2 : ℝ), mem_strip_of_re_neg (by simp [hcre]; linarith), ?_⟩
    rw [dist_eq_norm, sub_sub_cancel, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  · intro s hs
    obtain ⟨u, hu, hus⟩ := mem_comap.1 hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
    set r := min ε 1
    have hr : 0 < r := lt_min hε one_pos
    refine ⟨Subtype.val ⁻¹' ball c r, preimage_mem_comap (ball_mem_nhds c hr),
      fun w hw => hus (hball (ball_subset_ball (min_le_left _ _) hw)), ?_⟩
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
    have hmemc : c - (r / 2 : ℝ) ∈ strip ∩ ball c r :=
      ⟨mem_strip_of_re_neg (by simp [hcre]; linarith), by simp [abs_of_pos hr]; linarith⟩
    refine (StarConvex.isPathConnected ?_ hmemc).isConnected.isPreconnected
    intro w hw a b ha hb hab
    refine ⟨?_, convex_ball c r hmemc.2 hw.2 ha hb hab⟩
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      simpa [hab] using hw.1
    · refine mem_strip_of_re_neg ?_
      have : b * w.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hw.1.1
      have : 0 < a * (r / 2) := by positivity
      simp [hcre]
      linarith

/-- A lift along `exp` of a path into `0` runs to the far left, one into `1` to one of the
preimages of `1`. -/
theorem tendsto_strip_of_tendsto_discExp {A : Type*} [TopologicalSpace A] {l : Filter A}
    [l.NeBot] (hl : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) {s : A → strip}
    (hs : Continuous s) {z : ℂ} (hz : Tendsto (fun a => (discExp (s a) : ℂ)) l (𝓝 z)) :
    (z = 0 → Tendsto s l leftEnd) ∧ (z = 1 → ∃ k, Tendsto s l (vertexEnd k)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
  · refine tendsto_comap_iff.2 (Real.tendsto_exp_comp_nhds_zero.1 ?_)
    simpa [discExp, Complex.norm_exp] using hz.norm
  have hev : ∀ᶠ a in l, (discExp (s a) : ℂ) ∈ Complex.slitPlane :=
    hz.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨t, ht, hts, htc⟩ := hl _ hev
  obtain ⟨a₀, ha₀⟩ := Filter.nonempty_of_mem ht
  let f : A → ℂ := fun a => (s a : ℂ) - Complex.log (discExp (s a))
  have hexp : ∀ a ∈ t, Complex.exp (f a) = 1 := fun a ha => by
    rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (hts ha))]
    exact div_self (Complex.exp_ne_zero _)
  have hf : ContinuousOn f t := (continuous_subtype_val.comp hs).continuousOn.sub
    ((continuous_subtype_val.comp (continuous_discExp.comp hs)).continuousOn.clog
      fun a ha => hts ha)
  have hconst : ∀ a ∈ t, f a = f a₀ := fun a ha =>
    htc.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * π * Complex.I : ℂ) : Set ℂ))
      ⟨NormedSpace.discreteTopology_zmultiples _⟩ hf
      (fun b hb => by
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (hexp b hb)
        exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, by rw [zsmul_eq_mul, ← hk]⟩) ha ha₀
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (hexp a₀ ha₀)
  refine ⟨k, tendsto_comap_iff.2 ?_⟩
  have hlog : Tendsto (fun a => Complex.log (discExp (s a)) + (k : ℂ) * (2 * π * Complex.I)) l
      (𝓝 ((k : ℂ) * (2 * π * Complex.I))) := by
    have := ((continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp hz).add_const
      ((k : ℂ) * (2 * π * Complex.I))
    simpa using this
  refine hlog.congr' ?_
  filter_upwards [ht] with a ha
  rw [← hk, ← hconst a ha]
  simp [f]

/-- The translation of the strip by `2 π i k`. -/
def stripShift (k : ℤ) (w : strip) : strip :=
  ⟨(w : ℂ) + (k : ℂ) * (2 * π * Complex.I), by simpa using w.2.1, by
    rw [Complex.exp_add, exp_mul_two_pi_I, mul_one]; exact w.2.2⟩

/-- A translation of the strip by a multiple of `2πi` is continuous. -/
theorem continuous_stripShift (k : ℤ) : Continuous (stripShift k) :=
  (continuous_subtype_val.add continuous_const).subtype_mk _

/-- The exponential map is invariant under the translations by multiples of `2πi`. -/
theorem discExp_stripShift (k : ℤ) (w : strip) : discExp (stripShift k w) = discExp w :=
  Subtype.ext (show Complex.exp ((w : ℂ) + _) = _ by
    rw [Complex.exp_add, exp_mul_two_pi_I, mul_one]; rfl)

variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K] {P : Set K} {E : Type*}
  [TopologicalSpace E] {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : K // x ∉ P}} {cusp : C → Filter E}
  {e : closedBall (0 : ℂ) 1 → K}

namespace IdealTriangulation

/-- **The lift of a disc with one added point inside and one on its circle.** -/
theorem exists_lift_puncturedDisc (T : IdealTriangulation G p cusp ι) (hP : P.Finite)
    (he : Continuous e) (hmem : ∀ z, e z ∈ P ↔ (z : ℂ) = 0 ∨ (z : ℂ) = 1)
    {z₀ z₁ : closedBall (0 : ℂ) 1} (h0 : (z₀ : ℂ) = 0) (h1 : (z₁ : ℂ) = 1) :
    ∃ (Φ : strip → E) (g : G) (β μ : C), Continuous Φ ∧ (∀ w, (p (Φ w)).1 = e (discExp w)) ∧
      Tendsto Φ leftEnd (cusp β) ∧ (∀ k : ℤ, Tendsto Φ (vertexEnd k) (cusp (g ^ k • μ))) ∧
      g • β = β ∧ T.cuspPoint hP β = e z₀ ∧ T.cuspPoint hP μ = e z₁ := by
  have hnot : ∀ w : strip, e (discExp w) ∉ P := fun w h => by
    rcases (hmem _).1 h with h | h
    · exact Complex.exp_ne_zero _ h
    · exact w.2.2 h
  let f : C(strip, {x : K // x ∉ P}) :=
    ⟨fun w => ⟨e (discExp w), hnot w⟩, (he.comp continuous_discExp).subtype_mk _⟩
  let w₀ : strip := ⟨-1, mem_strip_of_re_neg (by simp)⟩
  obtain ⟨x₀, hx₀⟩ := T.isQuotientCoveringMap.surjective (f w₀)
  obtain ⟨Φ, ⟨-, hΦ⟩, -⟩ :=
    T.isQuotientCoveringMap.isCoveringMap.existsUnique_continuousMap_lifts f w₀ x₀ hx₀
  have hp : ∀ w, (p (Φ w)).1 = e (discExp w) := fun w => congrArg Subtype.val (congrFun hΦ w)
  -- the two kinds of ends
  have hleft : Tendsto (fun w => e (discExp w)) leftEnd (𝓝 (e z₀)) := by
    refine (he.tendsto z₀).comp (tendsto_subtype_rng.2 ?_)
    rw [h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [discExp, Complex.norm_exp]
    exact Real.tendsto_exp_atBot.comp tendsto_comap
  have hvert : ∀ k, Tendsto (fun w => e (discExp w)) (vertexEnd k) (𝓝 (e z₁)) := fun k => by
    refine (he.tendsto z₁).comp (tendsto_subtype_rng.2 ?_)
    rw [h1, ← exp_mul_two_pi_I k]
    exact (Complex.continuous_exp.tendsto _).comp tendsto_comap
  obtain ⟨hn, hb⟩ := neBot_and_isPreconnected_leftEnd
  obtain ⟨β, hβ, -⟩ := T.existsUnique_tendsto_cusp hb Φ.continuous
    (tendsto_cocompact_of_tendsto ((hmem z₀).2 (Or.inl h0))
      (hleft.congr fun w => (hp w).symm))
  have hμ : ∀ k, ∃ c, Tendsto Φ (vertexEnd k) (cusp c) := fun k => by
    have := (neBot_and_isPreconnected_vertexEnd k).1
    obtain ⟨c, hc, -⟩ := T.existsUnique_tendsto_cusp (neBot_and_isPreconnected_vertexEnd k).2
      Φ.continuous (tendsto_cocompact_of_tendsto ((hmem z₁).2 (Or.inr h1))
        ((hvert k).congr fun w => (hp w).symm))
    exact ⟨c, hc⟩
  choose μ hμ using hμ
  obtain ⟨g, hg⟩ := T.exists_smul_eq_lift Φ.continuous
    (Φ.continuous.comp (continuous_stripShift 1)) fun w => Subtype.ext (by
      show _ = (p (Φ (stripShift 1 w))).1
      rw [hp, hp, discExp_stripShift])
  have hsucc : ∀ k, g • μ k = μ (k + 1) := fun k => by
    have := (neBot_and_isPreconnected_vertexEnd k).1
    refine T.eq_of_tendsto_cusp (T.tendsto_smul_cusp g (hμ k)) (((hμ (k + 1)).comp ?_).congr
      fun w => (hg w).symm)
    refine tendsto_comap_iff.2 ?_
    have := (tendsto_comap (f := (Subtype.val : strip → ℂ))
      (x := 𝓝 ((k : ℂ) * (2 * π * Complex.I)))).add_const (((1 : ℤ) : ℂ) * (2 * π * Complex.I))
    rwa [← add_mul, ← Int.cast_add] at this
  have hpow : ∀ k : ℤ, g ^ k • μ 0 = μ k := fun k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [← hsucc, ← ih, ← mul_smul, ← zpow_one_add, add_comm]
    | pred n ih =>
      refine smul_left_cancel g ?_
      rw [hsucc, ← mul_smul, ← zpow_one_add, show (-(n : ℤ) - 1 + 1) = -n by ring,
        show (1 + (-(n : ℤ) - 1)) = -n by ring, ih]
  refine ⟨Φ, g, β, μ 0, Φ.continuous, hp, hβ, fun k => hpow k ▸ hμ k, ?_, ?_, ?_⟩
  · refine T.eq_of_tendsto_cusp (T.tendsto_smul_cusp g hβ) ((hβ.comp ?_).congr
      fun w => (hg w).symm)
    refine tendsto_comap_iff.2 ((tendsto_comap (f := fun w : strip => (w : ℂ).re)).congr
      fun w => ?_)
    simp [stripShift]
  · exact T.cuspPoint_eq_of_tendsto hP hβ (hleft.congr fun w => (hp w).symm)
  · have := (neBot_and_isPreconnected_vertexEnd 0).1
    exact T.cuspPoint_eq_of_tendsto hP (hμ 0) ((hvert 0).congr fun w => (hp w).symm)

end IdealTriangulation

variable {Φ : strip → E} {g : G} {β μ : C} (hΦ : Continuous Φ)
  (hp : ∀ w, (p (Φ w)).1 = e (discExp w))

include hΦ hp

omit [CompactSpace K] [T2Space K] [TopologicalSpace K] [CircularOrder C] [MulAction G E]
  [SimplyConnectedSpace E] in
/-- A path in the disc between `0` and `1` lifts to an arc into the cusp `β` at an end at `0` and
into a translate of `μ` at an end at `1`. -/
theorem exists_isLiftedArc_puncturedDisc (hβ : Tendsto Φ leftEnd (cusp β))
    (hμ : ∀ k : ℤ, Tendsto Φ (vertexEnd k) (cusp (g ^ k • μ)))
    {δ : I → closedBall (0 : ℂ) 1} (hδ : Continuous δ)
    (hint : ∀ t, t ≠ 0 → t ≠ 1 → (δ t : ℂ) ≠ 0 ∧ (δ t : ℂ) ≠ 1)
    (h0 : (δ 0 : ℂ) = 0 ∨ (δ 0 : ℂ) = 1) (h1 : (δ 1 : ℂ) = 0 ∨ (δ 1 : ℂ) = 1) :
    ∃ u a b, IsLiftedArc p cusp (e ∘ δ) u a b ∧
      ((δ 0 : ℂ) = 0 ∧ a = β ∨ (δ 0 : ℂ) = 1 ∧ ∃ k : ℤ, a = g ^ k • μ) ∧
      ((δ 1 : ℂ) = 0 ∧ b = β ∨ (δ 1 : ℂ) = 1 ∧ ∃ k : ℤ, b = g ^ k • μ) := by
  let t₀ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have : ContractibleSpace (Ioo (0 : ℝ) 1) := (convex_Ioo 0 1).contractibleSpace ⟨t₀, t₀.2⟩
  have : LocallyPathConnectedSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyPathConnectedSpace
  have hne : ∀ t, (δ (toUnitInterval t) : ℂ) ≠ 0 ∧ (δ (toUnitInterval t) : ℂ) ≠ 1 := fun t =>
    hint _ (toUnitInterval_ne_zero t) (toUnitInterval_ne_one t)
  let f : C(Ioo (0 : ℝ) 1, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨δ (toUnitInterval t), (hne t).1⟩,
      (continuous_subtype_val.comp (hδ.comp continuous_toUnitInterval)).subtype_mk _⟩
  obtain ⟨lg, ⟨-, hlg⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f t₀
    (Complex.log (δ (toUnitInterval t₀))) (Subtype.ext (Complex.exp_log (hne t₀).1))
  have hexp : ∀ t, Complex.exp (lg t) = δ (toUnitInterval t) :=
    fun t => congrArg Subtype.val (congrFun hlg t)
  have hmem : ∀ t, lg t ∈ strip := fun t => ⟨by
    rw [← Real.exp_le_one_iff, ← Complex.norm_exp, hexp]
    exact mem_closedBall_zero_iff.1 (δ _).2, by rw [hexp]; exact (hne t).2⟩
  let s : Ioo (0 : ℝ) 1 → strip := fun t => ⟨lg t, hmem t⟩
  have hs : Continuous s := lg.continuous.subtype_mk _
  have hsδ : ∀ t, discExp (s t) = δ (toUnitInterval t) := fun t => Subtype.ext (hexp t)
  have key : ∀ {x : ℝ} {x' : I} (l : Filter (Ioo (0 : ℝ) 1)) [l.NeBot],
      l = comap Subtype.val (𝓝 x) → (∀ A ∈ l, ∃ B ∈ l, B ⊆ A ∧ IsPreconnected B) →
      Tendsto toUnitInterval l (𝓝 x') → ((δ x' : ℂ) = 0 ∨ (δ x' : ℂ) = 1) →
      ∃ c, Tendsto (Φ ∘ s) l (cusp c) ∧
        ((δ x' : ℂ) = 0 ∧ c = β ∨ (δ x' : ℂ) = 1 ∧ ∃ k : ℤ, c = g ^ k • μ) := by
    intro x x' l _ _ hl htu hx'
    have hlim : Tendsto (fun t => (discExp (s t) : ℂ)) l (𝓝 (δ x' : ℂ)) := by
      simp only [hsδ]
      exact ((continuous_subtype_val.comp hδ).tendsto x').comp htu
    obtain ⟨e0, e1⟩ := tendsto_strip_of_tendsto_discExp hl hs hlim
    rcases hx' with h | h
    · exact ⟨β, hβ.comp (e0 h), Or.inl ⟨h, rfl⟩⟩
    · obtain ⟨k, hk⟩ := e1 h
      exact ⟨_, (hμ k).comp hk, Or.inr ⟨h, k, rfl⟩⟩
  have := neBot_comap_zero
  have := neBot_comap_one
  obtain ⟨a, ha, ha'⟩ := key _ rfl (fun _ => exists_isPreconnected_comap_zero)
    tendsto_toUnitInterval_zero h0
  obtain ⟨b, hb, hb'⟩ := key _ rfl (fun _ => exists_isPreconnected_comap_one)
    tendsto_toUnitInterval_one h1
  exact ⟨Φ ∘ s, a, b, ⟨hΦ.comp hs, fun t => by rw [Function.comp_apply, hp, hsδ]; rfl, ha, hb⟩,
    ha', hb'⟩

omit [CompactSpace K] [T2Space K] [TopologicalSpace K] [CircularOrder C] [MulAction G E]
  [SimplyConnectedSpace E] in
/-- The circle lifts to an arc from `μ` to `g • μ`. -/
theorem isLiftedArc_circle (hμ : ∀ k : ℤ, Tendsto Φ (vertexEnd k) (cusp (g ^ k • μ)))
    {δ : I → closedBall (0 : ℂ) 1}
    (hδ : ∀ t : I, (δ t : ℂ) = Complex.exp ((t : ℝ) * (2 * π * Complex.I))) :
    ∃ u, IsLiftedArc p cusp (e ∘ δ) u μ (g • μ) := by
  have hmem : ∀ t : Ioo (0 : ℝ) 1, ((t : ℝ) : ℂ) * (2 * π * Complex.I) ∈ strip := fun t => by
    refine ⟨by simp, fun h => ?_⟩
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
    have e : ((t : ℝ) : ℂ) = (k : ℂ) := mul_right_cancel₀ Complex.two_pi_I_ne_zero hk
    have e' : (t : ℝ) = (k : ℝ) := by exact_mod_cast e
    have h0 : (0 : ℝ) < k := e' ▸ t.2.1
    have h1 : (k : ℝ) < 1 := e' ▸ t.2.2
    norm_cast at h0 h1
    omega
  let s : Ioo (0 : ℝ) 1 → strip := fun t => ⟨_, hmem t⟩
  have hs : Continuous s :=
    ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const).subtype_mk _
  have hlim : ∀ k : ℤ, Tendsto s (comap Subtype.val (𝓝 (k : ℝ))) (vertexEnd k) := fun k => by
    refine tendsto_comap_iff.2 ?_
    have := ((Complex.continuous_ofReal.tendsto (k : ℝ)).comp
      (tendsto_comap (f := (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)))).mul_const (2 * (π : ℂ) * Complex.I)
    simpa [s, Function.comp_def] using this
  refine ⟨Φ ∘ s, hΦ.comp hs, fun t => ?_, ?_, ?_⟩
  · rw [Function.comp_apply, hp]
    exact congrArg e (Subtype.ext (hδ (toUnitInterval t)).symm)
  · have := (hμ 0).comp (hlim 0)
    simpa using this
  · have := (hμ 1).comp (hlim 1)
    simpa using this

end FareySet
