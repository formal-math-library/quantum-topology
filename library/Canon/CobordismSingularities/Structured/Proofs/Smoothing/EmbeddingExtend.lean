import Canon.CobordismSingularities.Structured.Proofs.Smoothing.EmbeddingBlend
import Mathlib.Topology.UrysohnsLemma

/-!
# Extending banded embeddings

A banded embedding over an open set of parameters into `ℝ^r` extends, from a neighbourhood of a
relatively closed set, to one over all parameters into more coordinates: it is blended with a copy
of the coordinates in spare ones by a cut-off function of the parameter.

## Main results

* `CobordismSingularities.StrataSmoothing.StrataCoords.IsBanded.exists_embedding_extend`.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {k M r : ℕ} {P : Type} [TopologicalSpace P]

/-- In an open set `D`, a cut-off for an open set around a relatively closed set, with a wider
one which is one where the first is not zero. -/
theorem exists_cutoff_pair [TopologicalSpace.MetrizableSpace P] {D U F : Set P}
    (hD : IsOpen D) (hU : IsOpen U) (hF : F ⊆ D ∩ U) (hFD : closure F ∩ D ⊆ F) :
    ∃ θ η : P → ℝ, ContinuousOn θ D ∧ ContinuousOn η D ∧
      (∀ s ∈ D, 0 ≤ θ s ∧ θ s ≤ 1) ∧ (∀ s ∈ D, 0 ≤ η s ∧ η s ≤ 1) ∧
      (∀ s ∈ D, θ s ≠ 0 → η s = 1 ∧ s ∈ U) ∧
      (∃ O, IsOpen O ∧ F ⊆ O ∧ O ⊆ D ∩ U ∧ ∀ s ∈ O, θ s = 1) ∧
      ∃ O, IsOpen O ∧ D ⊆ U ∪ O ∧ ∀ s ∈ O, θ s = 0 ∧ η s = 0 := by
  classical
  have hF' : IsClosed ((↑) ⁻¹' F : Set D) := by
    rw [show ((↑) ⁻¹' F : Set D) = (↑) ⁻¹' closure F from
      Set.ext fun s ↦ ⟨fun h ↦ subset_closure h, fun h ↦ hFD ⟨h, s.2⟩⟩]
    exact isClosed_closure.preimage continuous_subtype_val
  obtain ⟨g, hg0, hg1, hg⟩ := exists_continuous_zero_one_of_isClosed
    ((hU.preimage continuous_subtype_val).isClosed_compl) hF'
    (Set.disjoint_left.2 fun s hs hsF ↦ hs (hF hsF).2)
  let G : P → ℝ := fun s ↦ if h : s ∈ D then g ⟨s, h⟩ else 0
  have hGc : ContinuousOn G D := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine g.continuous.congr fun s ↦ ?_
    simp only [domRestrict_apply, G, dif_pos s.2]
  have hGU : ∀ s ∈ D, G s ≠ 0 → s ∈ U := fun s hs h ↦ by
    by_contra hn
    exact h ((dif_pos hs).trans (hg0 (show (⟨s, hs⟩ : D) ∈ ((↑) ⁻¹' U)ᶜ from hn)))
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hclamp : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have h01 : ∀ t, 0 ≤ clamp t ∧ clamp t ≤ 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hzero : ∀ {t}, t ≤ 0 → clamp t = 0 := fun h ↦
    max_eq_left ((min_le_right _ _).trans h)
  have hone : ∀ {t}, 1 ≤ t → clamp t = 1 := fun h ↦ by
    simp only [clamp, min_eq_left h, max_eq_right zero_le_one]
  refine ⟨fun s ↦ clamp (4 * G s - 2), fun s ↦ clamp (4 * G s - 1),
    hclamp.comp_continuousOn ((continuousOn_const.mul hGc).sub continuousOn_const),
    hclamp.comp_continuousOn ((continuousOn_const.mul hGc).sub continuousOn_const),
    fun s _ ↦ h01 _, fun s _ ↦ h01 _, fun s hs h ↦ ?_,
    ⟨D ∩ G ⁻¹' Ioi (3 / 4), hGc.isOpen_inter_preimage hD isOpen_Ioi, fun s hs ↦ ?_,
      fun s hs ↦ ⟨hs.1, hGU s hs.1 (ne_of_gt (lt_trans (by norm_num) (mem_Ioi.1 hs.2)))⟩,
      fun s hs ↦ hone (by have := hs.2; simp only [mem_preimage, mem_Ioi] at this; linarith)⟩,
    D ∩ G ⁻¹' Iio (1 / 4), hGc.isOpen_inter_preimage hD isOpen_Iio, fun s hs ↦ ?_,
    fun s hs ↦ by
      have := hs.2
      simp only [mem_preimage, mem_Iio] at this
      exact ⟨hzero (by linarith), hzero (by linarith)⟩⟩
  · have : 1 / 2 < G s := lt_of_not_ge fun hle ↦ h (hzero (by linarith))
    exact ⟨hone (by linarith), hGU s hs (by linarith)⟩
  · refine ⟨(hF hs).1, ?_⟩
    rw [mem_preimage, show G s = 1 from (dif_pos (hF hs).1).trans
      (hg1 (show (⟨s, (hF hs).1⟩ : D) ∈ (↑) ⁻¹' F from hs)), mem_Ioi]
    norm_num
  · by_cases h : G s = 0
    · exact Or.inr ⟨hs, by rw [mem_preimage, h, mem_Iio]; norm_num⟩
    · exact Or.inl (hGU s hs h)

namespace StrataCoords

variable {hM : k ≤ M} {hr : k ≤ r} {hT hT' : ∀ p ∈ (∅ : Set ℕ), k ≤ p}
  {d : Fin (k + 1) → ℕ} {S : Fin (k + 1) → Set ((Fin M → ℝ) × P)} {D U : Set P}
  {ε w₀ θ c : P → ℝ} {ι₀ : Fin (k + 1) → (Fin M → ℝ) × P → (Fin r → ℝ)}

/-- Blends are immersive on the members. -/
theorem IsBanded.immersive_blend (hS : (standardCoords hM ∅ hT).IsBanded d S D ε)
    (h₀ : (standardCoords hM ∅ hT).IsBandedEmbedding (standardCoords hr ∅ hT')
      (fun j ↦ S j ∩ Prod.snd ⁻¹' U) (D ∩ U) w₀ ι₀)
    (hθ : ∀ s ∈ D, 0 ≤ θ s ∧ θ s ≤ 1) (hc : ∀ s ∈ D, 0 < c s)
    (hθU : ∀ s ∈ D, θ s ≠ 0 → s ∈ U ∧ c s < w₀ s) (j : Fin (k + 1))
    (hsm : IsSmoothAlongFibres (blendMap θ c ι₀ j) (Prod.snd ⁻¹' D)) {q : (Fin M → ℝ) × P}
    (hq : q ∈ S j) :
    InjOn (fibreDeriv (blendMap θ c ι₀ j) q) (StrataCoords.tangent (S j) q) := by
  obtain ⟨e, s⟩ := q
  have hs : s ∈ D := hS.dom j _ hq
  have hd : HasFDerivAt (fun e ↦ blendMap θ c ι₀ j (e, s))
      (fibreDeriv (blendMap θ c ι₀ j) (e, s)) e := hsm.hasFDerivAt (q := (e, s)) hs
  by_cases h1 : θ s = 1
  · have hU := (hθU s hs (h1 ▸ one_ne_zero)).1
    have hd₁ : HasFDerivAt (fun e ↦ blendMap θ c ι₀ j (e, s))
        ((widenCoords r (blendBound k M r)).comp (fibreDeriv (ι₀ j) (e, s))) e := by
      simp only [blendMap, h1, one_smul, sub_self, zero_smul, add_zero]
      exact (widenCoords r (blendBound k M r)).hasFDerivAt.comp e
        ((h₀.smooth j).hasFDerivAt (q := (e, s)) ⟨hs, hU⟩)
    rw [hd.unique hd₁]
    have htan : StrataCoords.tangent (S j ∩ Prod.snd ⁻¹' U) (e, s) =
        StrataCoords.tangent (S j) (e, s) :=
      congrArg (fun A ↦ Submodule.span ℝ (tangentConeAt ℝ A e))
        (Set.ext fun e' ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hU⟩⟩)
    refine fun v hv v' hv' he ↦
      h₀.immersive j (e, s) ⟨hq, hU⟩ (htan.ge hv) (htan.ge hv') (extendZero_injective r ?_)
    have := congrArg (extendZero (blendBound k M r)) he
    simpa [extendZero_widenCoords (le_blendBound k M r).1] using this
  have h1' : 1 - θ s ≠ 0 := sub_ne_zero.2 fun h ↦ h1 h.symm
  intro v₁ hv₁ v₂ hv₂ he
  set v := v₁ - v₂ with hvdef
  have hv : v ∈ StrataCoords.tangent (S j) (e, s) := sub_mem hv₁ hv₂
  have hv0 : fibreDeriv (blendMap θ c ι₀ j) (e, s) v = 0 := by rw [map_sub, he, sub_self]
  have hp : ∀ p, HasFDerivAt (fun e ↦ extendZero (blendBound k M r) (blendMap θ c ι₀ j (e, s)) p)
      ((entry (blendBound k M r) p).comp (fibreDeriv (blendMap θ c ι₀ j) (e, s))) e := fun p ↦ by
    simp only [← entry_apply]
    exact (entry (blendBound k M r) p).hasFDerivAt.comp e hd
  have hslot : ∀ (t : ℕ ⊕ Fin k) (f : (Fin M → ℝ) → ℝ) (f' : (Fin M → ℝ) →L[ℝ] ℝ),
      (∀ e', spareValue k (c s) (extendZero M e') t = f e') → HasFDerivAt f f' e → f' v = 0 := by
    intro t f f' hf hf'
    have hle := le_spareSlot (k := k) (N := max r M) t
    have hfun : (fun e' ↦ extendZero (blendBound k M r) (blendMap θ c ι₀ j (e', s))
        (spareSlot k (max r M) t)) = fun e' ↦ (1 - θ s) * f e' := funext fun e' ↦ by
      rw [extendZero_blendMap, spareSeq_slot,
        extendZero_of_bound_le (show r ≤ spareSlot k (max r M) t by omega),
        extendZero_of_bound_le (show M ≤ spareSlot k (max r M) t by omega), hf]
      ring
    have hu := (hfun ▸ hp (spareSlot k (max r M) t)).unique (hf'.const_mul (1 - θ s))
    have := congrArg (fun L : (Fin M → ℝ) →L[ℝ] ℝ ↦ L v) hu
    simpa [hv0, h1'] using this.symm
  have hall : ∀ p, extendZero M v p = 0 := by
    intro p
    by_cases hpk : p < k
    · obtain ⟨i, -, rfl⟩ := exists_radialCoord_eq (k := k) (j := 0) (p := p) (by simpa using hpk)
      by_cases hji : j ≤ i.castSucc
      · rw [← entry_apply]
        by_cases hx : c s < |extendZero M e (radialCoord k i)|
        · have hb := hslot (.inr i) (fun e' ↦ beyond (c s) (entry M (radialCoord k i) e')) _
            (fun e' ↦ by rw [entry_apply]; rfl)
            (((contDiff_beyond (c s)).differentiable (by simp)
              (entry M (radialCoord k i) e)).hasFDerivAt.comp e (entry M _).hasFDerivAt)
          rw [ContinuousLinearMap.comp_apply] at hb
          exact fderiv_beyond_eq_zero (hc s hs).le (by rwa [entry_apply]) hb
        · have hev : (fun e' ↦ extendZero (blendBound k M r) (blendMap θ c ι₀ j (e', s))
              (radialCoord k i)) =ᶠ[𝓝[{e' | (e', s) ∈ S j}] e] entry M (radialCoord k i) := by
            have hnear : ∀ᶠ e' in 𝓝 e,
                θ s ≠ 0 → |extendZero M e' (radialCoord k i)| < w₀ s := by
              by_cases h0 : θ s = 0
              · exact Eventually.of_forall fun _ h ↦ absurd h0 h
              · have hcont : Continuous fun e' : Fin M → ℝ ↦
                    |extendZero M e' (radialCoord k i)| := by
                  simp only [← entry_apply]
                  exact (entry M (radialCoord k i)).continuous.abs
                filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds
                  ((not_lt.1 hx).trans_lt (hθU s hs h0).2)] with e' he' _
                exact he'
            filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
              with e' he' hmem
            rw [entry_apply]
            exact (hS.radial_blend h₀ hθ hc hθU hji hmem).1 he'
          have := fderiv_apply_eq_of_tangent (hp _) (entry M _).hasFDerivAt hev hq hv
          rw [ContinuousLinearMap.comp_apply, hv0, map_zero] at this
          exact this.symm
      · exact extendZero_eq_zero_of_proj_eq_self hM hT j (hS.proj_tangent hv) fun h ↦
          hji ((radialCoord_mem_stratumCoords_iff i.isLt j.is_le).1 h.1)
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hpk)
      rw [← entry_apply]
      exact hslot (.inl q) (entry M (k + q)) (entry M (k + q))
        (fun e' ↦ (entry_apply _ _).symm) (entry M (k + q)).hasFDerivAt
  refine sub_eq_zero.1 (extendZero_injective M (funext fun p ↦ (hall p).trans ?_))
  simp [extendZero]

/-- **The blend is a banded embedding** of width `c`. -/
theorem IsBanded.isBandedEmbedding_blend (hS : (standardCoords hM ∅ hT).IsBanded d S D ε)
    (hU : IsOpen U)
    (h₀ : (standardCoords hM ∅ hT).IsBandedEmbedding (standardCoords hr ∅ hT')
      (fun j ↦ S j ∩ Prod.snd ⁻¹' U) (D ∩ U) w₀ ι₀)
    (hθ : ∀ s ∈ D, 0 ≤ θ s ∧ θ s ≤ 1) (hc : ∀ s ∈ D, 0 < c s)
    (hθU : ∀ s ∈ D, θ s ≠ 0 → s ∈ U ∧ c s < w₀ s) (hθc : ContinuousOn θ D)
    (hcc : ContinuousOn c D) (hloc : ∃ O, IsOpen O ∧ D ⊆ U ∪ O ∧ ∀ s ∈ O, θ s = 0)
    (hR : k ≤ blendBound k M r) :
    (standardCoords hM ∅ hT).IsBandedEmbedding (standardCoords hR ∅ hT) S D c
      (blendMap θ c ι₀) := by
  have hsm := smooth_blend hS.isOpen_dom hU h₀.smooth hθc hcc hloc
  have hmul : ∀ {a b t : ℝ}, (t ≠ 0 → a = b) → t * a = t * b := fun {a b t} h ↦ by
    by_cases ht : t = 0
    · simp [ht]
    · rw [h ht]
  have hlt : ∀ i : Fin k, radialCoord k i < max r M + k := fun i ↦ by
    unfold radialCoord
    omega
  have hrad : ∀ (i : Fin k) (v : Fin M → ℝ),
      (standardCoords hM ∅ hT).radial i v = extendZero M v (radialCoord k i) :=
    radial_eq_extendZero hM hT
  refine ⟨hcc, hc, hsm, fun j s hs ↦ hS.injOn_blend h₀ hθ hc hθU j hs,
    fun j q hq ↦ hS.immersive_blend h₀ hθ hc hθU j (hsm j) hq, fun j q hq ↦ ?_,
    fun i j hji q hq ↦ ?_, fun i j hji q hq hx ↦ ?_, fun i j hji q hq hx ↦ ?_,
    fun i j hji q hq hx a ha ↦ ?_, fun i j hji q hq hx ↦ ?_⟩
  all_goals have hs := hS.dom j q hq
  · refine proj_eq_self hR hT j fun p hp ↦ ?_
    have hx : ∀ p, p ∉ stratumCoords k (j : ℕ) → extendZero M q.1 p = 0 := fun p hp ↦
      extendZero_eq_zero_of_proj_eq_self hM hT j (hS.support j q hq) fun h ↦ hp h.1
    have hp' : p ∉ stratumCoords k (j : ℕ) := fun h ↦ hp ⟨h, notMem_empty p⟩
    rw [extendZero_blendMap, hx p hp',
      spareSeq_eq_zero (hc _ hs).le j.is_le hx fun h ↦ hp' h.1,
      hmul (b := (0 : ℝ)) fun h ↦ extendZero_eq_zero_of_proj_eq_self hr hT' j
        (h₀.support j q ⟨hq, (hθU _ hs h).1⟩) fun h ↦ hp' h.1]
    ring
  · refine extendZero_injective _ (funext fun p ↦ ?_)
    rw [extendZero_flip hR hT, extendZero_blendMap, extendZero_blendMap, extendZero_flip hM hT,
      spareSeq_update_neg _ _ (by unfold radialCoord; omega),
      hmul fun h ↦ congrFun ((congrArg (extendZero r) (h₀.flip i j hji q
        ⟨hq, (hθU _ hs h).1⟩)).trans (extendZero_flip hr hT' i (ι₀ j q))) p]
    by_cases hp : p = radialCoord k i
    · subst hp
      rw [Function.update_self, Function.update_self, Function.update_self,
        spareSeq_eq_zero_of_lt (hlt i)]
      ring
    · rw [Function.update_of_ne hp, Function.update_of_ne hp, Function.update_of_ne hp,
        extendZero_blendMap]
  · rw [radial_eq_extendZero hR hT]
    exact (hS.radial_blend h₀ hθ hc hθU hji hq).2.2.2 (by rwa [← hrad])
  · rw [radial_eq_extendZero hR hT]
    rw [hrad] at hx
    obtain ⟨-, hpos, hneg, -⟩ := hS.radial_blend h₀ hθ hc hθU hji hq
    rcases le_abs.1 hx with h | h
    · exact (hpos h).trans (le_abs_self _)
    · exact (le_neg_of_le_neg (hneg (by linarith))).trans (neg_le_abs _)
  · rw [hrad] at hx
    refine extendZero_injective _ (funext fun p ↦ ?_)
    rw [extendZero_slide hR hT, extendZero_blendMap, extendZero_slide hM hT,
      spareSeq_update ha.le hx.le, hmul fun h ↦ congrFun ((congrArg (extendZero r)
        (h₀.slide i j hji q ⟨hq, (hθU _ hs h).1⟩ (by rw [hrad]; exact hx.trans (hθU _ hs h).2) a
          (ha.trans (hθU _ hs h).2))).trans (extendZero_slide hr hT' i a (ι₀ j q))) p]
    by_cases hp : p = radialCoord k i
    · subst hp
      rw [Function.update_self, Function.update_self, Function.update_self,
        spareSeq_eq_zero_of_lt (hlt i)]
      ring
    · rw [Function.update_of_ne hp, Function.update_of_ne hp, Function.update_of_ne hp,
        extendZero_blendMap]
  · rw [hrad] at hx
    refine extendZero_injective _ (funext fun p ↦ ?_)
    have hnone : ∀ {N : ℕ} (v : Fin N → ℝ), ∀ p ∈ (∅ : Set ℕ), extendZero N v p = 0 :=
      fun _ _ h ↦ h.elim
    rw [extendZero_proj hR hT _ (hnone _), extendZero_blendMap,
      extendZero_proj hM hT _ (hnone _), spareSeq_indicator (hc _ hs).le (Fin.is_le _),
      hmul fun h ↦ congrFun ((congrArg (extendZero r) (h₀.proj i j hji q ⟨hq, (hθU _ hs h).1⟩
        (by rw [hrad]; exact hx.trans (hθU _ hs h).2))).trans
          (extendZero_proj hr hT' _ (hnone _))) p]
    by_cases hp : p ∈ stratumCoords k ((i.succ : Fin (k + 1)) : ℕ)
    · simp only [indicator_of_mem hp, extendZero_blendMap]
    · simp only [indicator_of_notMem hp]
      ring

/-- **Extension of banded embeddings.** A banded embedding over an open set `U` of parameters,
given on a relatively closed set `F` of it, extends to one over all parameters into more
coordinates, equal to it extended by zero near `F`. -/
theorem IsBanded.exists_embedding_extend [TopologicalSpace.MetrizableSpace P]
    (hS : (standardCoords hM ∅ hT).IsBanded d S D ε) (hU : IsOpen U)
    (h₀ : (standardCoords hM ∅ hT).IsBandedEmbedding (standardCoords hr ∅ hT')
      (fun j ↦ S j ∩ Prod.snd ⁻¹' U) (D ∩ U) w₀ ι₀)
    {F : Set P} (hF : F ⊆ D ∩ U) (hFD : closure F ∩ D ⊆ F) :
    ∃ R, ∃ hR : k ≤ R, r ≤ R ∧ ∃ w ι,
      (standardCoords hM ∅ hT).IsBandedEmbedding (standardCoords hR ∅ hT) S D w ι ∧
      (∀ s ∈ D, w s ≤ ε s) ∧ ∃ O, IsOpen O ∧ F ⊆ O ∧ O ⊆ D ∩ U ∧
        ∀ q : (Fin M → ℝ) × P, q.2 ∈ O → w q.2 ≤ w₀ q.2 ∧
          ∀ j, extendZero R (ι j q) = extendZero r (ι₀ j q) := by
  obtain ⟨θ, η, hθc, hηc, hθ, hη, hθη, ⟨O₁, hO₁, hFO₁, hO₁U, hone⟩, O, hO, hcov, hzero⟩ :=
    exists_cutoff_pair hS.isOpen_dom hU hF hFD
  -- the given width inside, one outside
  let v : P → ℝ := fun s ↦ η s * w₀ s + (1 - η s)
  have hv : ContinuousOn v D := by
    have h₁ : ContinuousOn v (D ∩ U) := ((hηc.mono inter_subset_left).mul
      h₀.continuous_width).add (continuousOn_const.sub (hηc.mono inter_subset_left))
    have h₂ : ContinuousOn v (D ∩ O) := (continuousOn_const (c := (1 : ℝ))).congr fun s hs ↦ by
      simp [v, (hzero s hs.2).2]
    exact (h₁.union_of_isOpen h₂ (hS.isOpen_dom.inter hU) (hS.isOpen_dom.inter hO)).mono
      fun s hs ↦ (hcov hs).elim (fun h ↦ Or.inl ⟨hs, h⟩) fun h ↦ Or.inr ⟨hs, h⟩
  have hvpos : ∀ s ∈ D, 0 < v s := fun s hs ↦ by
    rcases hcov hs with h | h
    · rcases (hη s hs).1.eq_or_lt with h0 | h0
      · simp [v, ← h0]
      · have := h₀.width_pos s ⟨hs, h⟩
        have := (hη s hs).2
        show 0 < η s * w₀ s + (1 - η s)
        nlinarith
    · simp [v, (hzero s h).2]
  let w : P → ℝ := fun s ↦ min (v s / 2) (ε s)
  have hw : ∀ s ∈ D, 0 < w s := fun s hs ↦
    lt_min (half_pos (hvpos s hs)) (hS.width_pos s hs)
  have hwθ : ∀ s ∈ D, θ s ≠ 0 → s ∈ U ∧ w s < w₀ s := fun s hs h ↦ by
    obtain ⟨h1, hsU⟩ := hθη s hs h
    have := h₀.width_pos s ⟨hs, hsU⟩
    exact ⟨hsU, (min_le_left _ _).trans_lt (by simp [v, h1]; linarith)⟩
  obtain ⟨hrR, -, hR⟩ := le_blendBound k M r
  refine ⟨_, hR, hrR, w, blendMap θ w ι₀, hS.isBandedEmbedding_blend hU h₀ hθ hw hwθ hθc
    ((hv.div_const 2).inf hS.continuous_width) ⟨O, hO, hcov, fun s hs ↦ (hzero s hs).1⟩ hR,
    fun s _ ↦ min_le_right _ _, O₁, hO₁, hFO₁, hO₁U, fun q hq ↦ ?_⟩
  have h1 := hone _ hq
  refine ⟨((hwθ _ (hO₁U hq).1 (by rw [h1]; exact one_ne_zero)).2).le, fun j ↦ funext fun p ↦ ?_⟩
  rw [extendZero_blendMap, h1]
  ring

end StrataCoords

end CobordismSingularities.StrataSmoothing
