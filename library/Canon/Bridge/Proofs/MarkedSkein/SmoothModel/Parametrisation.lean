/-
A smooth parametrisation of a curve which is straight in charts, for the smooth models of marked
surfaces.
-/
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.ParametrisationWindows
import Canon.Lemmas.Analysis.SmoothReparametrisation
import Canon.Other.Proofs.Skein.Marked.Lamination

/-!
# Straight irreducible curves are smooth diagrams

A connected irreducible curve of a marked surface which is a straight line in a chart at each
unmarked point and a star of straight rays at each marked one is the image of a crossingless
diagram of one curve.  The coordinates along the lines differ smoothly from each other, so one
change of parameter makes all of them smooth and regular; the two ends of an arc at one point lie
on different rays.

## Main results

* `Canon.MarkedSurface.exists_curveDiagram_image_eq`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.MarkedSurface

variable {T : Canon.MarkedSurface}

/-- `γ` runs near the parameter, along the filter, on a line in a chart, with position `r`. -/
def RunsOnLine (γ : ℝ → T.carrier) (c : OpenPartialHomeomorph T.carrier (EuclideanHalfSpace 2))
    (p w : (EuclideanSpace ℝ (Fin 2))) (r : ℝ → ℝ) (l : Filter ℝ) : Prop :=
  ∀ᶠ u in l, γ u ∈ c.source ∧ c.extend (𝓡∂ 2) (γ u) = p + r u • w

lemma RunsOnLine.comp {γ γ' : ℝ → T.carrier}
    {c : OpenPartialHomeomorph T.carrier (EuclideanHalfSpace 2)} {p w : (EuclideanSpace ℝ (Fin 2))}
        {r : ℝ → ℝ}
    {l l' : Filter ℝ} {f : ℝ → ℝ} (h : RunsOnLine γ c p w r l) (hf : Tendsto f l' l)
    (hγ : ∀ᶠ y in l', γ' y = γ (f y)) : RunsOnLine γ' c p w (fun y => r (f y)) l' := by
  filter_upwards [hf.eventually h, hγ] with y hy hy'
  rw [hy']
  exact hy

/-- An increasing homeomorphism of the line fixing `0` and `1` keeps the domains of parameters. -/
lemma mem_paramDomain_iff {τ : ℝ ≃ₜ ℝ} (hτ : StrictMono τ) (h0 : τ 0 = 0) (h1 : τ 1 = 1)
    (b : Bool) (x : ℝ) :
    (τ x ∈ paramDomain b ↔ x ∈ paramDomain b) ∧ (τ x ∈ innerDomain b ↔ x ∈ innerDomain b) := by
  cases b
  · exact ⟨iff_of_true trivial trivial, iff_of_true trivial trivial⟩
  · simp only [paramDomain, innerDomain, cond_true, mem_Icc, mem_Ioo]
    constructor
    · conv_lhs => rw [← h0, ← h1, hτ.le_iff_le, hτ.le_iff_le]
    · conv_lhs => rw [← h0, ← h1, hτ.lt_iff_lt, hτ.lt_iff_lt]

/-- **A diagram from compatible coordinates along a parametrised curve.** -/
lemma exists_curveDiagram_of_windows {C : Set T.carrier} {b : Bool} {h H : ℝ → T.carrier}
    (hper : b = false → Periodic h 1) (himg : h '' paramDomain b = C)
    (hmark : b = true → ∀ e, h (endParam e) ∈ T.marked)
    (hint : ∀ p ∈ C, p ∉ T.marked → (𝓡∂ 2).IsInteriorPoint p)
    (hin : ∀ s ∈ innerDomain b, h s ∈ C \ (T.marked : Set T.carrier))
    (hinj : ∀ s ∈ innerDomain b, ∀ t ∈ innerDomain b, h s = h t → ∃ k : ℤ, t = s + k)
    (hH : Periodic H 1) (hHh : ∀ s ∈ innerDomain b, H =ᶠ[𝓝 s] h)
    (hH0 : b = true → H 0 ∈ T.marked) {r : ℝ → ℝ → ℝ} {δ : ℝ → ℝ}
    (hδ : ∀ t ∈ Ico (0 : ℝ) 1, 0 < δ t ∧ δ t ≤ 1 / 4)
    (hrc : ∀ t ∈ Ico (0 : ℝ) 1, ContinuousOn (r t) (Icc (t - δ t) (t + δ t)))
    (hrm : ∀ t ∈ Ico (0 : ℝ) 1, StrictMonoOn (r t) (Icc (t - δ t) (t + δ t)))
    (hwin : ∀ t ∈ Ico (0 : ℝ) 1, ∀ s ∈ Ioo (t - δ t) (t + δ t),
      (b = true ∧ t = 0 ∧ s = 0) ∨ (H s ∈ C \ (T.marked : Set T.carrier) ∧
        ∃ c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier, ∃ p w : (EuclideanSpace ℝ (Fin 2)), w ≠ 0
            ∧
          RunsOnLine H c p w (r t) (𝓝 s)))
    (hend : b = true → ∃ c₀ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier,
      ∃ c₁ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier, ∃ p₀ v₀ p₁ v₁ : (EuclideanSpace ℝ (Fin 2)),
          v₀ ≠ 0 ∧ v₁ ≠ 0 ∧
        ((𝓡∂ 2).IsBoundaryPoint (h 0) → v₀ 0 ≠ 0) ∧ ((𝓡∂ 2).IsBoundaryPoint (h 1) → v₁ 0 ≠ 0) ∧
        (h 0 = h 1 → c₀ = c₁ ∧ ∀ a : ℝ, 0 < a → v₀ ≠ a • v₁) ∧
        RunsOnLine h c₀ p₀ v₀ (r 0) (𝓝[≥] 0) ∧
        RunsOnLine (fun u => h (1 + u)) c₁ p₁ (-v₁) (r 0) (𝓝[≤] 0)) :
    ∃ D : CurveDiagram T, D.numCurves = 1 ∧ D.IsCrossingless ∧ D.image = C := by
  have hH' : ∀ (x : ℝ) (k : ℤ), H (x + k) = H x := fun x k => by
    simpa using hH.int_mul k x
  have hend0 : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 → ∀ {s : ℝ}, s ∈ Ioo (t - δ t) (t + δ t) →
      H s ∈ T.marked → b = true ∧ t = 0 ∧ s = 0 := fun ht s hs hsM =>
    (hwin _ ht s hs).resolve_right fun h => h.1.2 hsM
  obtain ⟨τ, hτ, hτ0, hτk, hτx⟩ := Real.exists_periodic_reparam r δ hδ hrc hrm
    fun t ht t' ht' s hs m hsm => by
      rcases hwin t ht s hs with ⟨hb, rfl, rfl⟩ | ⟨hsC, c, hc, p, w, hw, hev⟩
      · obtain ⟨-, ht'0, hm⟩ := hend0 ht' hsm (by rw [hH']; exact hH0 hb)
        have hm0 : m = 0 := by exact_mod_cast (zero_add (m : ℝ)).symm.trans hm
        exact ⟨id, contDiffAt_id, Eventually.of_forall fun u => by simp [hm0, ht'0]⟩
      · obtain ⟨-, c', hc', p', w', hw', hev'⟩ := (hwin t' ht' _ hsm).resolve_left fun h0 =>
          hsC.2 (by rw [← hH' s m, h0.2.2]; exact hH0 h0.1)
        exact exists_transition hc hc' (hint _ hsC.1 hsC.2) hw' hev
          (hev'.comp ((continuous_add_const (m : ℝ)).tendsto s)
            (Eventually.of_forall fun u => (hH' u m).symm))
  have hτ1 : τ 1 = 1 := by simpa [hτ0] using hτk 0 1
  have hdom := fun x => mem_paramDomain_iff hτ hτ0 hτ1 b x
  -- interior parameters
  have hreg : ∀ x ∈ innerDomain b,
      ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (h ∘ τ) (paramDomain b) x ∧
        curveVelocityWithin T b (h ∘ τ) x ≠ 0 := by
    intro x hx
    obtain ⟨t, ht, k, hk, hψ, hψ'⟩ := hτx x
    have hτin : τ x ∈ innerDomain b := (hdom x).2.2 hx
    rcases hwin t ht _ hk with ⟨hb, -, hk0⟩ | ⟨-, c, hc, p, w, hw, hev⟩
    · exfalso
      refine (hin _ hτin).2 ?_
      rw [← (hHh _ hτin).self_of_nhds, ← hH' _ k, hk0]
      exact hH0 hb
    · have hev' : RunsOnLine (h ∘ τ) c p w (fun y => r t (τ y + k)) (𝓝[paramDomain b] x) :=
        hev.comp (((τ.continuous.add continuous_const).tendsto x).mono_left nhdsWithin_le_nhds)
          (((τ.continuous.tendsto x).eventually (hHh _ hτin)).filter_mono nhdsWithin_le_nhds |>.mono
            fun y hy => show h (τ y) = H (τ y + k) by rw [hH', hy])
      obtain ⟨h1, -, h2, -⟩ := regular_of_chart hc (innerDomain_subset b hx) hψ hψ'.ne' hw hev'
      exact ⟨h1, h2⟩
  -- the ends of an arc
  have hends : b = true → ∃ A : Bool → (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)),
      ∃ v : Bool → (EuclideanSpace ℝ (Fin 2)),
      (h 0 = h 1 → A false = A true ∧ Injective (A false) ∧ ∀ a : ℝ, 0 < a →
        v false ≠ a • v true ∧ v true ≠ a • v false) ∧
      ∀ e, ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (h ∘ τ) (paramDomain b) (endParam e) ∧
        curveVelocityWithin T b (h ∘ τ) (endParam e) ≠ 0 ∧
        ((𝓡∂ 2).IsBoundaryPoint (h (endParam e)) → endVelocity T (h ∘ τ) e 0 ≠ 0) ∧
        ∃ μ : ℝ, 0 < μ ∧ endVelocity T (h ∘ τ) e = μ • A e (v e) := by
    intro hb
    obtain ⟨c₀, hc₀, c₁, hc₁, p₀, v₀, p₁, v₁, hv₀, hv₁, hb₀, hb₁, hsame, he₀, he₁⟩ := hend hb
    subst hb
    refine ⟨fun e => bif e then coordDiff c₁ (h 1) else coordDiff c₀ (h 0),
      fun e => bif e then v₁ else v₀, fun he => ?_, fun e => ?_⟩
    · obtain ⟨rfl, hne⟩ := hsame he
      have hq : h 0 ∈ c₀.source := (he₀.self_of_nhdsWithin self_mem_Ici).1
      refine ⟨by simp [he], (hasFDerivWithinAt_coordChange hc₀
        (IsManifold.chart_mem_maximalAtlas (h 0)) hq (mem_chart_source _ _)).2.1,
        fun a ha => ⟨hne a ha, fun h' => hne a⁻¹ (inv_pos.2 ha) ?_⟩⟩
      simp only [cond_true, cond_false] at h'
      rw [h', smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    have hxM : ∀ k : ℤ, H k ∈ T.marked := fun k => by
      rw [← zero_add (k : ℝ), hH']
      exact hH0 rfl
    cases e
    · obtain ⟨t, ht, k, hk, hψ, hψ'⟩ := hτx 0
      obtain ⟨-, rfl, hk0⟩ := hend0 ht hk (by rw [hτ0, zero_add]; exact hxM k)
      obtain rfl : k = 0 := by rw [hτ0, zero_add] at hk0; exact_mod_cast hk0
      have hev : RunsOnLine (h ∘ τ) c₀ p₀ v₀ (fun y => r 0 (τ y + (0 : ℤ)))
          (𝓝[paramDomain true] 0) := by
        refine he₀.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
          (Eventually.of_forall fun y => by simp)
        · have h1 : Tendsto (fun y => τ y + ((0 : ℤ) : ℝ)) (𝓝 0) (𝓝 (τ 0 + ((0 : ℤ) : ℝ))) :=
            (τ.continuous.add continuous_const).tendsto 0
          simpa [hτ0] using h1.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y hy
          simpa using ((hdom y).1.2 hy).1
      obtain ⟨h1, h2, h3, h4⟩ := regular_of_chart hc₀ (left_mem_Icc.2 zero_le_one) hψ hψ'.ne'
        hv₀ hev
      simp only [comp_apply, hτ0] at h2 h4
      refine ⟨h1, h3, fun hB => ?_, _, hψ', ?_⟩
      · simpa [endVelocity, endParam] using h4 hB (hb₀ hB)
      · simpa [endVelocity, endParam] using h2
    · obtain ⟨t, ht, k, hk, hψ, hψ'⟩ := hτx 1
      obtain ⟨-, rfl, hk0⟩ := hend0 ht hk (by
        rw [hτ1, ← Int.cast_one, ← Int.cast_add]; exact hxM _)
      obtain rfl : k = -1 := by
        rw [hτ1] at hk0
        exact_mod_cast (by linarith : (k : ℝ) = -1)
      have hev : RunsOnLine (h ∘ τ) c₁ p₁ (-v₁) (fun y => r 0 (τ y + (-1 : ℤ)))
          (𝓝[paramDomain true] 1) := by
        refine he₁.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
          (Eventually.of_forall fun y => by simp)
        · have h1 : Tendsto (fun y => τ y + ((-1 : ℤ) : ℝ)) (𝓝 1)
              (𝓝 (τ 1 + ((-1 : ℤ) : ℝ))) :=
            (τ.continuous.add continuous_const).tendsto 1
          simpa [hτ1] using h1.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y hy
          simpa using ((hdom y).1.2 hy).2
      obtain ⟨h1, h2, h3, h4⟩ := regular_of_chart hc₁ (right_mem_Icc.2 zero_le_one) hψ hψ'.ne'
        (neg_ne_zero.2 hv₁) hev
      simp only [comp_apply, hτ1] at h2 h4
      refine ⟨h1, h3, fun hB => ?_, _, hψ', ?_⟩
      · simpa [endVelocity, endParam] using h4 hB (by simpa using hb₁ hB)
      · simp [endVelocity, endParam, h2]
  -- the diagram
  have hmem : ∀ x ∈ innerDomain b, h (τ x) ∈ C \ (T.marked : Set T.carrier) := fun x hx =>
    hin _ ((hdom x).2.2 hx)
  have hinjτ : ∀ s ∈ innerDomain b, ∀ t ∈ innerDomain b, h (τ s) = h (τ t) →
      ∃ k : ℤ, t = s + k := fun s hs t ht e => by
    obtain ⟨k, hk⟩ := hinj _ ((hdom s).2.2 hs) _ ((hdom t).2.2 ht) e
    exact ⟨k, τ.injective (by rw [hk, hτk])⟩
  have hpt : ∀ x ∈ paramDomain b, x ∈ innerDomain b ∨ b = true ∧ ∃ e, x = endParam e := by
    intro x hx
    cases b
    · exact .inl trivial
    · rcases hx.1.eq_or_lt with h0 | h0
      · exact .inr ⟨rfl, false, h0.symm⟩
      · rcases hx.2.eq_or_lt with h1 | h1
        · exact .inr ⟨rfl, true, h1⟩
        · exact .inl ⟨h0, h1⟩
  have hτe : ∀ e, τ (endParam e) = endParam e := fun e => by cases e <;> assumption
  have hall : ∀ x ∈ paramDomain b,
      ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (h ∘ τ) (paramDomain b) x ∧
        curveVelocityWithin T b (h ∘ τ) x ≠ 0 := fun x hx => by
    rcases hpt x hx with hi | ⟨hb, e, rfl⟩
    · exact hreg x hi
    · obtain ⟨A, v, -, he⟩ := hends hb
      exact ⟨(he e).1, (he e).2.1⟩
  refine ⟨⟨1, fun _ => b, fun _ => h ∘ τ, ?_⟩, rfl, ?_, ?_⟩
  · refine ⟨fun _ hb x => ?_, fun _ x hx => (hall x hx).1, fun _ x hx => (hall x hx).2,
      fun _ hb e => ?_, fun _ x hx => ⟨hint _ (hmem x hx).1 (hmem x hx).2, (hmem x hx).2⟩,
      fun i j s hs t ht e hne => absurd ⟨Subsingleton.elim i j, hinjτ s hs t ht e⟩ hne,
      fun i j k u hu s hs t _ e _ => .inl ⟨Subsingleton.elim i j, hinjτ u hu s hs e⟩,
      fun i j hb _ a a' e hne a₀ ha₀ he => ?_⟩
    · show h (τ (x + 1)) = h (τ x)
      rw [show τ (x + 1) = τ x + 1 by simpa using hτk x 1, hper hb]
    · obtain ⟨A, v, -, he⟩ := hends hb
      simp only [comp_apply, hτe]
      exact ⟨hmark hb e, (he e).2.2.1⟩
    · obtain ⟨A, v, hsame, hA⟩ := hends hb
      simp only [comp_apply, hτe] at e
      have haa : a ≠ a' := fun h' => hne ⟨Subsingleton.elim i j, h'⟩
      obtain ⟨μ, hμ, hμe⟩ := (hA a).2.2.2
      obtain ⟨μ', hμ', hμe'⟩ := (hA a').2.2.2
      rw [hμe, hμe', smul_smul] at he
      have h01 : h 0 = h 1 := by
        cases a <;> cases a' <;> first | exact absurd rfl haa | exact e | exact e.symm
      obtain ⟨hAA, hAi, hv⟩ := hsame h01
      have hAa : ∀ e', A e' = A false := fun e' => by
        cases e'
        · rfl
        · exact hAA.symm
      rw [hAa a, hAa a', ← map_smul, ← map_smul] at he
      have hva := congrArg (μ⁻¹ • ·) (hAi he)
      simp only [smul_smul, inv_mul_cancel₀ hμ.ne', one_smul] at hva
      cases a <;> cases a' <;> first
        | exact absurd rfl haa
        | exact (hv _ (by positivity)).1 hva
        | exact (hv _ (by positivity)).2 hva
  · exact fun i j s hs t ht e => ⟨Subsingleton.elim i j, hinjτ s hs t ht e⟩
  · simp only [CurveDiagram.image, CurveDiagram.component, iUnion_const, image_comp]
    rw [show τ '' paramDomain b = paramDomain b from ?_, himg]
    ext y
    refine ⟨fun ⟨x, hx, e⟩ => e ▸ (hdom x).1.2 hx, fun hy => ⟨τ.symm y, ?_, τ.apply_symm_apply y⟩⟩
    rw [← (hdom _).1, τ.apply_symm_apply]
    exact hy

/-- The two rays at which an arc from a point back to itself ends are different. -/
lemma ne_smul_of_ray_windows {h : ℝ → T.carrier} (hinj : InjOn h (Ioo 0 1))
    {c : OpenPartialHomeomorph T.carrier (EuclideanHalfSpace 2)} {p v₀ v₁ : (EuclideanSpace ℝ (Fin
        2))} {δ : ℝ}
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) {r₀ r₁ : ℝ → ℝ} (hr₀ : r₀ 0 = 0) (hr₁ : r₁ 0 = 0)
    (hc₀ : ContinuousOn r₀ (Icc 0 δ)) (hc₁ : ContinuousOn r₁ (Icc 0 δ))
    (hm₀ : StrictMonoOn r₀ (Icc 0 δ)) (hm₁ : StrictMonoOn r₁ (Icc 0 δ))
    (h₀ : ∀ u ∈ Icc 0 δ, h u ∈ c.source ∧ c.extend (𝓡∂ 2) (h u) = p + r₀ u • v₀)
    (h₁ : ∀ u ∈ Icc 0 δ, h (1 - u) ∈ c.source ∧ c.extend (𝓡∂ 2) (h (1 - u)) = p + r₁ u • v₁)
    {a : ℝ} (ha : 0 < a) : v₀ ≠ a • v₁ := by
  intro hv
  have hl := left_mem_Icc.2 hδ.le
  have hr := right_mem_Icc.2 hδ.le
  set m := min (a * r₀ δ) (r₁ δ)
  have hp₀ : 0 < a * r₀ δ := mul_pos ha (hr₀ ▸ hm₀ hl hr hδ)
  have hm : 0 < m := lt_min hp₀ (hr₁ ▸ hm₁ hl hr hδ)
  obtain ⟨u, hu, e₀⟩ := intermediate_value_Icc hδ.le (continuousOn_const.mul hc₀ :
    ContinuousOn (fun u => a * r₀ u) (Icc 0 δ))
    (show m ∈ Icc (a * r₀ 0) (a * r₀ δ) from ⟨by simp [hr₀, hm.le], min_le_left _ _⟩)
  obtain ⟨u', hu', e₁⟩ := intermediate_value_Icc hδ.le hc₁
    (show m ∈ Icc (r₁ 0) (r₁ δ) from ⟨by simp [hr₁, hm.le], min_le_right _ _⟩)
  have hu0 : 0 < u := hu.1.lt_of_ne fun e => hm.ne' (by rw [← e₀, ← e]; simp [hr₀])
  have hu'0 : 0 < u' := hu'.1.lt_of_ne fun e => hm.ne' (by rw [← e₁, ← e, hr₁])
  have heq : h u = h (1 - u') := (c.extend (𝓡∂ 2)).injOn
    (by rw [c.extend_source]; exact (h₀ u hu).1) (by rw [c.extend_source]; exact (h₁ u' hu').1)
    (by
      rw [(h₀ u hu).2, (h₁ u' hu').2, hv, smul_smul, mul_comm (r₀ u) a]
      simp only [Pi.mul_apply] at e₀
      rw [e₀, e₁])
  linarith [hinj ⟨hu0, by linarith [hu.2]⟩ ⟨by linarith [hu'.2], by linarith⟩ heq, hu.2, hu'.2]

/-- Gluing two coordinates which vanish and increase at `0` to one on both sides of `0`. -/
lemma continuousOn_strictMonoOn_glue {δ : ℝ} (hδ : 0 ≤ δ) {f g : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc 0 δ)) (hgc : ContinuousOn g (Icc 0 δ))
    (hf : StrictMonoOn f (Icc 0 δ)) (hg : StrictMonoOn g (Icc 0 δ)) :
    ContinuousOn (fun u => f (max u 0) - g (max (-u) 0)) (Icc (-δ) δ) ∧
      StrictMonoOn (fun u => f (max u 0) - g (max (-u) 0)) (Icc (-δ) δ) := by
  have h1 : MapsTo (fun u => max u 0) (Icc (-δ) δ) (Icc 0 δ) := fun u hu =>
    ⟨le_max_right _ _, max_le hu.2 hδ⟩
  have h2 : MapsTo (fun u => max (-u) 0) (Icc (-δ) δ) (Icc 0 δ) := fun u hu =>
    ⟨le_max_right _ _, max_le (by linarith [hu.1]) hδ⟩
  refine ⟨(hfc.comp (by fun_prop) h1).sub (hgc.comp (by fun_prop) h2), fun u hu v hv huv => ?_⟩
  have hle₁ := hf.monotoneOn (h1 hu) (h1 hv) (max_le_max_right 0 huv.le)
  have hle₂ := hg.monotoneOn (h2 hv) (h2 hu) (max_le_max_right 0 (neg_le_neg huv.le))
  show f (max u 0) - g (max (-u) 0) < f (max v 0) - g (max (-v) 0)
  rcases lt_or_ge 0 v with hv0 | hv0
  · have hlt := hf (h1 hu) (h1 hv) (show max u 0 < max v 0 by
      rw [max_eq_left hv0.le]; exact max_lt huv hv0)
    linarith
  · have hlt := hg (h2 hv) (h2 hu) (show max (-v) 0 < max (-u) 0 by
      rw [max_eq_left (neg_nonneg.2 hv0), max_eq_left (neg_nonneg.2 (huv.le.trans hv0))]
      linarith)
    linarith

/-- The curve as periodic map agrees with its parametrisation on the interior. -/
lemma eventuallyEq_comp_fract (h : ℝ → T.carrier) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    h ∘ Int.fract =ᶠ[𝓝 s] h := by
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
  rw [comp_apply, Int.fract_eq_self.2 ⟨hu.1.le, hu.2⟩]

/-- **A connected irreducible curve which is straight in charts is the image of a crossingless
diagram of one curve.** -/
theorem exists_curveDiagram_image_eq {C : Set T.carrier}
    (hC : _root_.MarkedSurface.IsIrreducible (T.marked : Set T.carrier) C)
    (hconn : IsConnected (C \ (T.marked : Set T.carrier)))
    (hline : ∀ p ∈ C, p ∉ T.marked → (𝓡∂ 2).IsInteriorPoint p ∧
      ∃ c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier, ∃ w : (EuclideanSpace ℝ (Fin 2)), w ≠ 0 ∧ p
          ∈ c.source ∧
        ∀ y ∈ c.source, y ∈ C ↔ ∃ r : ℝ, (𝓡∂ 2) (c y) = (𝓡∂ 2) (c p) + r • w)
    (hstar : ∀ p ∈ C, p ∈ T.marked → ∃ c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier,
      ∃ D : Finset (EuclideanSpace ℝ (Fin 2)), p ∈ c.source ∧ (∀ u ∈ D, u ≠ 0) ∧
        ((𝓡∂ 2).IsBoundaryPoint p → ∀ u ∈ D, 0 < u 0) ∧
        ∀ y ∈ c.source, y ≠ p → (y ∈ C ↔
          ∃ u ∈ D, ∃ r : ℝ, 0 < r ∧ (𝓡∂ 2) (c y) = (𝓡∂ 2) (c p) + r • u)) :
    ∃ D : CurveDiagram T, D.numCurves = 1 ∧ D.IsCrossingless ∧ D.image = C := by
  obtain ⟨b, h, hh, hper, hmark, himg, hin, hinj⟩ := exists_simple_param hC hconn
  have hint := fun p hp hpM => (hline p hp hpM).1
  have hline' : ∀ p ∈ C, p ∉ T.marked → (𝓡∂ 2).IsInteriorPoint p ∧
      ∃ c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier, p ∈ c.source ∧ ∃ w : (EuclideanSpace ℝ (Fin
          2)), w ≠ 0 ∧
        ∀ y ∈ c.source,
          (y ∈ C ↔ ∃ r : ℝ, c.extend (𝓡∂ 2) y = c.extend (𝓡∂ 2) p + r • w) := fun p hp hpM => by
    obtain ⟨hi, c, hc, w, hw, hpc, hcw⟩ := hline p hp hpM
    exact ⟨hi, c, hc, hpc, w, hw, hcw⟩
  have hwindow := fun t : innerDomain b => exists_line_window hline' hh hin hinj t.2
  choose δ r hδ0 hδ4 hsub hrc hrm c hc p w hw hcw using hwindow
  -- a point of a window has the coordinate of the window
  have hrun : ∀ (t : innerDomain b) (H : ℝ → T.carrier), ∀ s ∈ Ioo (t.1 - δ t) (t.1 + δ t),
      H =ᶠ[𝓝 s] h → H s ∈ C \ (T.marked : Set T.carrier) ∧
        ∃ c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier, ∃ p w : (EuclideanSpace ℝ (Fin 2)), w ≠ 0
            ∧
          RunsOnLine H c p w (r t) (𝓝 s) := fun t H s hs hH => by
    refine ⟨hH.self_of_nhds ▸ hin s (hsub t (Ioo_subset_Icc_self hs)), c t, hc t, p t, w t, hw t,
        ?_⟩
    filter_upwards [hH, Icc_mem_nhds hs.1 hs.2] with u hu hu'
    rw [hu]
    exact hcw t u hu'
  cases b
  · exact exists_curveDiagram_of_windows hper himg hmark hint hin hinj (H := h) (hper rfl)
      (fun s _ => EventuallyEq.rfl) (fun h => absurd h Bool.false_ne_true)
      (r := fun t => r ⟨t, trivial⟩) (δ := fun t => δ ⟨t, trivial⟩)
      (fun t _ => ⟨hδ0 _, hδ4 _⟩) (fun t _ => hrc _) (fun t _ => hrm _)
      (fun t _ s hs => .inr (hrun ⟨t, trivial⟩ h s hs EventuallyEq.rfl))
      (fun h => absurd h Bool.false_ne_true)
  have h0M : h 0 ∈ T.marked := hmark rfl false
  have h1M : h 1 ∈ T.marked := hmark rfl true
  have h0C : h 0 ∈ C := himg ▸ mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)
  have h1C : h 1 ∈ C := himg ▸ mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)
  have hinjOn : InjOn h (Ioo 0 1) := fun s hs t ht e => by
    obtain ⟨k, hk⟩ := hinj s hs t ht e
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by
      have hk1 : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      exact_mod_cast hk1)
    simp [hk, hk0]
  -- one chart at the ends if they agree
  obtain ⟨c₀, hc₀, D₀, hp₀, hD₀, hB₀, hcD₀⟩ := hstar _ h0C h0M
  obtain ⟨c₁, hc₁, D₁, hp₁, hD₁, hB₁, hcD₁, hsame⟩ :
      ∃ c₁ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier, ∃ D₁ : Finset (EuclideanSpace ℝ (Fin 2)), h
          1 ∈ c₁.source ∧
        (∀ u ∈ D₁, u ≠ 0) ∧ ((𝓡∂ 2).IsBoundaryPoint (h 1) → ∀ u ∈ D₁, 0 < u 0) ∧
        (∀ y ∈ c₁.source, y ≠ h 1 → (y ∈ C ↔
          ∃ u ∈ D₁, ∃ r : ℝ, 0 < r ∧ (𝓡∂ 2) (c₁ y) = (𝓡∂ 2) (c₁ (h 1)) + r • u)) ∧
        (h 0 = h 1 → c₀ = c₁) := by
    by_cases e : h 0 = h 1
    · rw [← e]
      exact ⟨c₀, hc₀, D₀, hp₀, hD₀, hB₀, hcD₀, fun _ => rfl⟩
    · obtain ⟨c₁, hc₁, D₁, h1, h2, h3, h4⟩ := hstar _ h1C h1M
      exact ⟨c₁, hc₁, D₁, h1, h2, h3, h4, fun h => absurd h e⟩
  have hin₁ : ∀ s ∈ Ioo (0 : ℝ) 1, h (1 - s) ∈ C \ (T.marked : Set T.carrier) := fun s hs =>
    hin _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hinj₁ : InjOn (fun u => h (1 - u)) (Ioo 0 1) := fun s hs t ht e => by
    linarith [hinjOn ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ e]
  obtain ⟨δ₀, v₀, hv₀, r₀, hδ₀, hδ₀4, hr₀, hrc₀, hrm₀, hcv₀⟩ :=
    exists_ray_window hh h0M hin hinjOn hp₀ D₀.finite_toSet hD₀ hcD₀
  obtain ⟨δ₁, v₁, hv₁, r₁, hδ₁, hδ₁4, hr₁, hrc₁, hrm₁, hcv₁⟩ :=
    exists_ray_window (g := fun u => h (1 - u)) (D := (D₁ : Set (EuclideanSpace ℝ (Fin 2)))) (c :=
        c₁) (by fun_prop)
      (by simpa using h1M) hin₁ hinj₁ (by simpa using hp₁) D₁.finite_toSet hD₁
      (fun y hy hne => by simpa using hcD₁ y hy (by simpa using hne))
  simp only [sub_zero] at hcv₁
  set d := min δ₀ δ₁
  have hd : 0 < d := lt_min hδ₀ hδ₁
  have hI₀ : Icc 0 d ⊆ Icc 0 δ₀ := Icc_subset_Icc_right (min_le_left _ _)
  have hI₁ : Icc 0 d ⊆ Icc 0 δ₁ := Icc_subset_Icc_right (min_le_right _ _)
  obtain ⟨hRc, hRm⟩ := continuousOn_strictMonoOn_glue hd.le (hrc₀.mono hI₀) (hrc₁.mono hI₁)
    (hrm₀.mono hI₀) (hrm₁.mono hI₁)
  set R : ℝ → ℝ := fun u => r₀ (max u 0) - r₁ (max (-u) 0) with hR
  have hRpos : ∀ u, 0 ≤ u → R u = r₀ u := fun u hu => by
    simp [hR, max_eq_left hu, max_eq_right (neg_nonpos.2 hu), hr₁]
  have hRneg : ∀ u ≤ (0 : ℝ), R u = -r₁ (-u) := fun u hu => by
    simp [hR, max_eq_right hu, max_eq_left (neg_nonneg.2 hu), hr₀]
  have hright : ∀ u, 0 ≤ u → u ≤ d →
      h u ∈ c₀.source ∧ c₀.extend (𝓡∂ 2) (h u) = c₀.extend (𝓡∂ 2) (h 0) + R u • v₀ := by
    intro u hu hud
    rw [hRpos u hu]
    exact hcv₀ u (hI₀ ⟨hu, hud⟩)
  have hleft : ∀ u, u ≤ 0 → -d ≤ u → h (1 + u) ∈ c₁.source ∧
      c₁.extend (𝓡∂ 2) (h (1 + u)) = c₁.extend (𝓡∂ 2) (h 1) + R u • -v₁ := by
    intro u hu hud
    rw [hRneg u hu, neg_smul_neg]
    simpa using hcv₁ (-u) (hI₁ ⟨neg_nonneg.2 hu, by linarith⟩)
  classical
  refine exists_curveDiagram_of_windows hper himg hmark hint hin hinj (H := h ∘ Int.fract)
    (fun x => by simp [Int.fract_add_one]) (fun s hs => eventuallyEq_comp_fract h hs)
    (fun _ => by simpa using h0M)
    (r := fun t => if ht : t ∈ Ioo (0 : ℝ) 1 then r ⟨t, ht⟩ else R)
    (δ := fun t => if ht : t ∈ Ioo (0 : ℝ) 1 then δ ⟨t, ht⟩ else d)
    (fun t _ => ?_) (fun t ht' => ?_) (fun t ht' => ?_) (fun t ht' s hs => ?_) fun _ => ?_
  · split_ifs with ht
    · exact ⟨hδ0 _, hδ4 _⟩
    · exact ⟨hd, (min_le_left _ _).trans hδ₀4⟩
  · split_ifs with ht
    · exact hrc ⟨t, ht⟩
    · obtain rfl : t = 0 := (ht'.1.eq_or_lt.resolve_right fun h0 => ht ⟨h0, ht'.2⟩).symm
      simpa using hRc
  · split_ifs with ht
    · exact hrm ⟨t, ht⟩
    · obtain rfl : t = 0 := (ht'.1.eq_or_lt.resolve_right fun h0 => ht ⟨h0, ht'.2⟩).symm
      simpa using hRm
  · split_ifs at hs ⊢ with ht
    · exact .inr (hrun ⟨t, ht⟩ _ s hs
        (eventuallyEq_comp_fract h (hsub ⟨t, ht⟩ (Ioo_subset_Icc_self hs))))
    obtain rfl : t = 0 := (ht'.1.eq_or_lt.resolve_right fun h0 => ht ⟨h0, ht'.2⟩).symm
    rw [zero_sub, zero_add] at hs
    have hd4 : d ≤ 1 / 4 := (min_le_left _ _).trans hδ₀4
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · have hs1 : 1 + s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
      have hfr : ∀ u, u ∈ Ioo (-1 : ℝ) 0 → Int.fract u = 1 + u := fun u hu => by
        rw [← Int.fract_add_one u, Int.fract_eq_self.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩,
          add_comm]
      refine .inr ⟨?_, c₁, hc₁, c₁.extend (𝓡∂ 2) (h 1), -v₁, neg_ne_zero.2 (hD₁ _ hv₁), ?_⟩
      · rw [comp_apply, hfr s ⟨by linarith [hs.1], hlt⟩]
        exact hin _ hs1
      · filter_upwards [Ioo_mem_nhds hs.1 hlt] with u hu
        rw [comp_apply, hfr u ⟨by linarith [hu.1], hu.2⟩]
        exact hleft u hu.2.le hu.1.le
    · exact .inl ⟨rfl, rfl, rfl⟩
    · have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hgt, by linarith [hs.2]⟩
      have hH := eventuallyEq_comp_fract h hs1
      refine .inr ⟨hH.self_of_nhds ▸ hin _ hs1, c₀, hc₀, c₀.extend (𝓡∂ 2) (h 0), v₀,
        hD₀ _ hv₀, ?_⟩
      filter_upwards [hH, Ioo_mem_nhds hgt hs.2] with u hu hu'
      rw [hu]
      exact hright u hu'.1.le hu'.2.le
  · have h0 : (0 : ℝ) ∉ Ioo (0 : ℝ) 1 := fun h => lt_irrefl _ h.1
    refine ⟨c₀, hc₀, c₁, hc₁, c₀.extend (𝓡∂ 2) (h 0), v₀, c₁.extend (𝓡∂ 2) (h 1), v₁,
      hD₀ _ hv₀, hD₁ _ hv₁, fun hB => (hB₀ hB v₀ hv₀).ne', fun hB => (hB₁ hB v₁ hv₁).ne',
      fun e => ?_, ?_, ?_⟩
    · obtain rfl := hsame e
      refine ⟨rfl, fun a ha => ne_smul_of_ray_windows hinjOn hd ((min_le_left _ _).trans hδ₀4)
        hr₀ hr₁ (hrc₀.mono hI₀) (hrc₁.mono hI₁) (hrm₀.mono hI₀) (hrm₁.mono hI₁)
        (fun u hu => hcv₀ u (hI₀ hu)) (fun u hu => ?_) ha⟩
      rw [e]
      exact hcv₁ u (hI₁ hu)
    · rw [dif_neg h0]
      filter_upwards [Icc_mem_nhdsGE hd] with u hu
      exact hright u hu.1 hu.2
    · rw [dif_neg h0]
      filter_upwards [Icc_mem_nhdsLE (neg_lt_zero.2 hd)] with u hu
      exact hleft u hu.2 hu.1

end Canon.MarkedSurface
