/-
Two late levels glued over the neck are a curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenCurveLevel
import Canon.Lemmas.BorderedFloer.Strips.Source.Transport

/-!
# Gluing two late levels

Two late levels, the equation being asked of the first below height `2` and of the second above
height `-2`, with the punctures at east infinity outside the band and agreeing over it, give an
embedded curve on the glued source, with the chords of the first followed by those of the second.

## Main results

* `BorderedFloer.Strips.isCurve_glued`: **the glued pair is a curve**.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Strips

open EuclideanHalfSpace DiscBranchedCover BorderedRiemannSurface StripCover

/-- Two labellings set by set at increasing heights, one below the other, are one labelling of the
union by the concatenated list. -/
theorem exists_append_labels {α A₁ A₂ Y : Type*} {l₁ l₂ : List (Finset α)} {t₁ : Fin l₁.length → ℝ}
    {t₂ : Fin l₂.length → ℝ} (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂)
    (hlt : ∀ i j, t₁ i < t₂ j) {lab₁ : A₁ → Fin l₁.length × α} {lab₂ : A₂ → Fin l₂.length × α}
    (h₁ : BijOn lab₁ univ {l | l.2 ∈ l₁[(l.1 : ℕ)]})
    (h₂ : BijOn lab₂ univ {l | l.2 ∈ l₂[(l.1 : ℕ)]}) (f₁ : A₁ → Y) (f₂ : A₂ → Y)
    (hf : Function.Injective (Sum.elim f₁ f₂)) :
    ∃ (t : Fin (l₁ ++ l₂).length → ℝ)
      (lab : ↥(range f₁ ∪ range f₂) → Fin (l₁ ++ l₂).length × α),
      StrictMono t ∧ BijOn lab univ {l | l.2 ∈ (l₁ ++ l₂)[(l.1 : ℕ)]} ∧
      ∀ y : ↥(range f₁ ∪ range f₂),
        (∃ q, f₁ q = y ∧ t (lab y).1 = t₁ (lab₁ q).1 ∧ (lab y).2 = (lab₁ q).2) ∨
        ∃ q, f₂ q = y ∧ t (lab y).1 = t₂ (lab₂ q).1 ∧ (lab y).2 = (lab₂ q).2 := by
  classical
  have hlen : (l₁ ++ l₂).length = l₁.length + l₂.length := List.length_append
  let t : Fin (l₁ ++ l₂).length → ℝ := fun i =>
    if h : (i : ℕ) < l₁.length then t₁ ⟨i, h⟩ else t₂ ⟨i - l₁.length, by omega⟩
  let i₁ : Fin l₁.length → Fin (l₁ ++ l₂).length := fun i => ⟨i, by omega⟩
  let i₂ : Fin l₂.length → Fin (l₁ ++ l₂).length := fun i => ⟨l₁.length + i, by omega⟩
  have ht1 : ∀ i, t (i₁ i) = t₁ i := fun i => by simp [t, i₁]
  have ht2 : ∀ i, t (i₂ i) = t₂ i := fun i => by simp [t, i₂]
  let F : A₁ ⊕ A₂ → Fin (l₁ ++ l₂).length × α :=
    Sum.elim (fun q => (i₁ (lab₁ q).1, (lab₁ q).2)) fun q => (i₂ (lab₂ q).1, (lab₂ q).2)
  have hex : ∀ y : ↥(range f₁ ∪ range f₂), ∃ q, Sum.elim f₁ f₂ q = y := by
    rintro ⟨y, ⟨q, rfl⟩ | ⟨q, rfl⟩⟩
    exacts [⟨.inl q, rfl⟩, ⟨.inr q, rfl⟩]
  choose pre hpre using hex
  have hpre' : ∀ q (h : Sum.elim f₁ f₂ q ∈ range f₁ ∪ range f₂), pre ⟨_, h⟩ = q :=
    fun q h => hf (hpre ⟨_, h⟩)
  have hmem : ∀ q, Sum.elim f₁ f₂ q ∈ range f₁ ∪ range f₂ := by
    rintro (q | q)
    exacts [.inl ⟨q, rfl⟩, .inr ⟨q, rfl⟩]
  have hFmem : ∀ q, (F q).2 ∈ (l₁ ++ l₂)[((F q).1 : ℕ)] := by
    rintro (q | q)
    · have := h₁.mapsTo (mem_univ q)
      simpa [F, i₁, List.getElem_append_left] using this
    · have := h₂.mapsTo (mem_univ q)
      simpa [F, i₂, List.getElem_append_right] using this
  have hFinj : Function.Injective F := by
    rintro (q | q) (q' | q') h <;>
      simp only [F, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, i₁, i₂, Fin.mk.injEq] at h
    · exact congrArg Sum.inl (h₁.injOn (mem_univ q) (mem_univ q') (Prod.ext (Fin.ext h.1) h.2))
    · omega
    · omega
    · exact congrArg Sum.inr (h₂.injOn (mem_univ q) (mem_univ q')
        (Prod.ext (Fin.ext (by omega)) h.2))
  refine ⟨t, fun y => F (pre y), fun i j hij => ?_,
    ⟨fun y _ => hFmem _, fun y _ y' _ h => ?_, fun l hl => ?_⟩, fun y => ?_⟩
  · have hij' : (i : ℕ) < j := hij
    simp only [t]
    split_ifs with hi hj hj
    · exact ht₁ (show (⟨i, hi⟩ : Fin l₁.length) < ⟨j, hj⟩ from hij')
    · exact hlt _ _
    · omega
    · exact ht₂ (show (⟨i - l₁.length, _⟩ : Fin l₂.length) < ⟨j - l₁.length, _⟩ from by
        simp only [Fin.mk_lt_mk]; omega)
  · exact Subtype.ext (by rw [← hpre y, ← hpre y', hFinj h])
  · by_cases hlt' : (l.1 : ℕ) < l₁.length
    · obtain ⟨q, -, hq⟩ := h₁.surjOn
        (show ((⟨l.1, hlt'⟩ : Fin l₁.length), l.2) ∈ {m | m.2 ∈ l₁[(m.1 : ℕ)]} by
          have h := hl
          simp only [mem_ofPred_eq, List.getElem_append_left hlt'] at h
          exact h)
      refine ⟨⟨_, hmem (.inl q)⟩, mem_univ _, ?_⟩
      show F (pre ⟨_, hmem (.inl q)⟩) = l
      rw [hpre' _ (hmem (.inl q))]
      simp [F, hq, i₁]
    · obtain ⟨q, -, hq⟩ := h₂.surjOn
        (show ((⟨l.1 - l₁.length, by omega⟩ : Fin l₂.length), l.2) ∈
            {m | m.2 ∈ l₂[(m.1 : ℕ)]} by
          have h := hl
          simp only [mem_ofPred_eq, List.getElem_append_right (not_lt.1 hlt')] at h
          exact h)
      refine ⟨⟨_, hmem (.inr q)⟩, mem_univ _, ?_⟩
      show F (pre ⟨_, hmem (.inr q)⟩) = l
      rw [hpre' _ (hmem (.inr q))]
      refine Prod.ext (Fin.ext ?_) (by simp [F, hq])
      simp [F, hq, i₂]
      omega
  · rcases h : pre y with q | q
    · exact .inl ⟨q, by rw [← hpre y, h]; rfl, by simp [h, F, ht1], by simp [h, F]⟩
    · exact .inr ⟨q, by rw [← hpre y, h]; rfl, by simp [h, F, ht2], by simp [h, F]⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  {J : H.StructureFamily} {V : Set H.Surface}

/-- On an open piece of a surface over the strip that carries a late level, the carried map is a
holomorphic immersed curve. -/
theorem IsLateLevel.holomorphic_piece [BorderedRiemannSurface Y] [CompactSpace Y] {Pm Pp E : Set X}
    {U : X → H.Surface} {d : X → ℂ} {O : Set X} (L : IsLateLevel H J Pm Pp E U d O)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {v : Y → ℂ} {A B : Set Y} (hv : IsStripMap v A B) {u : Y → H.Surface}
    (Φ : OpenPartialHomeomorph X Y)
    (hb : ∀ r ∈ Φ.source, Φ r ∈ (𝓡∂ 2).boundary Y ↔ r ∈ (𝓡∂ 2).boundary X)
    (hd : ∀ r ∈ Φ.source, r ∉ (𝓡∂ 2).boundary X → v (Φ r) = d r)
    (hu : ∀ r ∈ Φ.source, u (Φ r) = U r)
    (hO : ∀ r ∈ Φ.source, r ∉ (𝓡∂ 2).boundary X → r ∈ O)
    {e : OpenPartialHomeomorph Y (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) Y) {z : ℂ} (hz : 0 < z.im)
    (hzt : ofComplex z ∈ e.target) (hzΦ : param e z ∈ Φ.target) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (u ∘ param e) z ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ param e) z Complex.I =
          J (v (param e z)).re (u (param e z))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ param e) z (1 : ℂ)) ∧
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ param e) z (1 : ℂ) : ℂ) ≠ 0 ∨
          deriv (fun a => v (param e a)) z ≠ 0) := by
  have := L.source.1
  have := L.source.2
  have hb' : ∀ p ∈ Φ.target, Φ.symm p ∈ (𝓡∂ 2).boundary X ↔ p ∈ (𝓡∂ 2).boundary Y := fun p hp => by
    have h := hb _ (Φ.map_target hp)
    rw [Φ.right_inv hp] at h
    exact h.symm
  have hd' : ∀ p ∈ Φ.target, p ∉ (𝓡∂ 2).boundary Y → d (Φ.symm p) = v p := fun p hp hpb => by
    have h := hd _ (Φ.map_target hp) fun h => hpb ((hb' p hp).1 h)
    rw [Φ.right_inv hp] at h
    exact h.symm
  obtain ⟨e', he', G, t, ht, hzs, hG, hG0, hGt⟩ :=
    exists_localChange hv L.isStripMap Φ.symm hb' hd' he hz hzt hzΦ
  have hint : ∀ a ∈ t, param e a ∈ Φ.target ∧ param e a ∉ (𝓡∂ 2).boundary Y := fun a ha => by
    obtain ⟨⟨hp, hpt, hps⟩, -, -⟩ := hGt a ha
    refine ⟨hps, fun h => hp.ne' ?_⟩
    have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨hp.le, hpt⟩)).2 h
    rwa [coord_param e ⟨hp.le, hpt⟩] at h1
  have hpe : ∀ a ∈ t, param e' (G a) = Φ.symm (param e a) := fun a ha => (hGt a ha).2.2.symm
  have hcur := L.isSurfaceCurveOn hJ he'
  have hmaps : ∀ a ∈ t, G a ∈ {w | (0 < w.im ∧ ofComplex w ∈ e'.target) ∧ param e' w ∈ O} :=
    fun a ha => ⟨(hGt a ha).2.1, by
      rw [hpe a ha]
      exact hO _ (Φ.map_target (hint a ha).1) fun h =>
        (hint a ha).2 ((hb' _ (hint a ha).1).1 h)⟩
  have hcomp := hcur.comp_holomorphic ht hG hmaps
  have hU : (u ∘ param e) =ᶠ[𝓝 z] (U ∘ param e') ∘ G := by
    filter_upwards [ht.mem_nhds hzs] with a ha
    show u (param e a) = U (param e' (G a))
    rw [hpe a ha, ← hu _ (Φ.map_target (hint a ha).1), Φ.right_inv (hint a ha).1]
  have hW : (fun a => v (param e a)) =ᶠ[𝓝 z] (fun a => d (param e' a)) ∘ G := by
    filter_upwards [ht.mem_nhds hzs] with a ha
    show v (param e a) = d (param e' (G a))
    rw [hpe a ha, hd' _ (hint a ha).1 (hint a ha).2]
  refine ⟨((hcomp.smooth _ hzs).contMDiffAt (ht.mem_nhds hzs)).congr_of_eventuallyEq hU, ?_, ?_⟩
  · rw [hU.mfderiv_eq]
    have h1 := hU.self_of_nhds
    have h2 := hW.self_of_nhds
    simp only [Function.comp_apply] at h1 h2
    rw [h1, h2]
    exact hcomp.equation z hzs
  obtain ⟨hGd, hGs⟩ := hG.differentiableAt (ht.mem_nhds hzs), hmaps z hzs
  rcases (L.holomorphic e' he' (G z) hGs.1.1 hGs.1.2 hGs.2).2.2 with hne | hne
  · refine Or.inl ?_
    rw [hU.mfderiv_eq]
    exact hcur.mfderiv_comp_ne_zero hGd hG0 hGs hne
  · refine Or.inr ?_
    rw [hW.deriv_eq, deriv_comp z (hcur.holomorphic.differentiableAt
      (hcur.isOpen.mem_nhds hGs)) hGd]
    exact mul_ne_zero hne hG0

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [ChartedSpace (EuclideanHalfSpace 2) X₁] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  {d₁ : X₁ → ℂ} {d₂ : X₂ → ℂ} {Pm₁ Pp₁ E₁ : Set X₁} {Pm₂ Pp₂ E₂ : Set X₂}
  {U₁ : X₁ → H.Surface} {U₂ : X₂ → H.Surface} {φ : OpenPartialHomeomorph X₁ X₂} {g₁ : X₁ → Y}
  {g₂ : X₂ → Y} {v : Y → ℂ} {u : Y → H.Surface} {x y : H.Generator}
  {ρ₁ ρ₂ : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- **The glued pair is a curve.** -/
theorem isCurve_glued (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (L₁ : IsLateLevel H J Pm₁ Pp₁ E₁ U₁ d₁ (lowerPart d₁ Pm₁ Pp₁ 2 ∩ (Pm₁ ∪ Pp₁)ᶜ))
    (L₂ : IsLateLevel H J Pm₂ Pp₂ E₂ U₂ d₂ (upperPart d₂ Pm₂ Pp₂ (-2) ∩ (Pm₂ ∪ Pp₂)ᶜ))
    (hg : IsStripGluing d₁ Pm₁ Pp₁ d₂ Pm₂ Pp₂ 2 φ g₁ g₂ v)
    (hs : φ.source = {r | r ∉ Pm₁ ∪ Pp₁ ∧ |(d₁ r).im| < 2})
    (ht : φ.target = {r | r ∉ Pm₂ ∪ Pp₂ ∧ |(d₂ r).im| < 2})
    (hu : Continuous u) (hu₁ : ∀ r ∈ lowerPart d₁ Pm₁ Pp₁ 2, u (g₁ r) = U₁ r)
    (hu₂ : ∀ r ∈ upperPart d₂ Pm₂ Pp₂ (-2), u (g₂ r) = U₂ r)
    (hE₁ : ∀ q ∈ E₁, (d₁ q).im < -2) (hE₂ : ∀ q ∈ E₂, 2 < (d₂ q).im)
    (hx : InjOn U₁ Pm₁ ∧ U₁ '' Pm₁ = x.1) (hy : InjOn U₂ Pp₂ ∧ U₂ '' Pp₂ = y.1)
    (hne : ∀ ρ ∈ ρ₁ ++ ρ₂, ρ.Nonempty)
    (hch₁ : ∃ (t : Fin ρ₁.length → ℝ)
      (lab : E₁ → Fin ρ₁.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono t ∧ (∀ l, t l < -2) ∧ BijOn lab univ {l | l.2 ∈ ρ₁[(l.1 : ℕ)]} ∧
        ∀ q : E₁, d₁ q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord U₁ q (lab q).2)
    (hch₂ : ∃ (t : Fin ρ₂.length → ℝ)
      (lab : E₂ → Fin ρ₂.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono t ∧ (∀ l, 2 < t l) ∧ BijOn lab univ {l | l.2 ∈ ρ₂[(l.1 : ℕ)]} ∧
        ∀ q : E₂, d₂ q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord U₂ q (lab q).2) :
    H.IsEmbeddedCurve J x y (ρ₁ ++ ρ₂) (g₁ '' Pm₁) (g₂ '' Pp₂) (g₁ '' E₁ ∪ g₂ '' E₂) u v := by
  obtain ⟨hYc, hY⟩ := hg.source
  have := L₁.source.1
  have := L₁.source.2
  have := L₂.source.1
  have := L₂.source.2
  have hv := hg.isStripMap
  have hP₁ : ∀ {r}, r ∈ E₁ → r ∉ Pm₁ ∪ Pp₁ := fun hr h => disjoint_left.1 L₁.disjoint h hr
  have hP₂ : ∀ {r}, r ∈ E₂ → r ∉ Pm₂ ∪ Pp₂ := fun hr h => disjoint_left.1 L₂.disjoint h hr
  have hlow : ∀ {r}, r ∉ Pm₁ ∪ Pp₁ → (d₁ r).im < 2 → r ∈ lowerPart d₁ Pm₁ Pp₁ 2 :=
    fun hr hlt => .inr ⟨fun h => hr (.inr h), hlt⟩
  have hupp : ∀ {r}, r ∉ Pm₂ ∪ Pp₂ → -2 < (d₂ r).im → r ∈ upperPart d₂ Pm₂ Pp₂ (-2) :=
    fun hr hlt => .inr ⟨fun h => hr (.inl h), hlt⟩
  have hE₁l : E₁ ⊆ lowerPart d₁ Pm₁ Pp₁ 2 := fun q hq => hlow (hP₁ hq) (by linarith [hE₁ q hq])
  have hE₂u : E₂ ⊆ upperPart d₂ Pm₂ Pp₂ (-2) := fun q hq =>
    hupp (hP₂ hq) (by linarith [hE₂ q hq])
  have hl0 : ∀ {r}, r ∈ lowerPart d₁ Pm₁ Pp₁ 2 → r ∉ Pm₁ → r ∉ Pm₁ ∪ Pp₁ := fun hr hP h =>
    h.elim hP (hr.resolve_left hP).1
  -- a point of the first part is a puncture at east infinity only as one of the first
  have hE₁iff : ∀ r ∈ lowerPart d₁ Pm₁ Pp₁ 2, (g₁ r ∈ g₁ '' E₁ ∪ g₂ '' E₂ ↔ r ∈ E₁) :=
    fun r hr => by
      refine ⟨?_, fun h => .inl ⟨r, h, rfl⟩⟩
      rintro (⟨q, hq, e⟩ | ⟨q, hq, e⟩)
      · exact hg.injOn_lower (hE₁l hq) hr e ▸ hq
      · obtain ⟨hrs, hrq⟩ := (hg.eq_iff r hr q (hE₂u hq)).1 e.symm
        have h := (ht.subset (φ.map_source hrs)).2
        rw [hrq] at h
        linarith [(abs_lt.1 h).2, hE₂ q hq]
  have hE₂iff : ∀ r ∈ upperPart d₂ Pm₂ Pp₂ (-2), (g₂ r ∈ g₁ '' E₁ ∪ g₂ '' E₂ ↔ r ∈ E₂) :=
    fun r hr => by
      refine ⟨?_, fun h => .inr ⟨r, h, rfl⟩⟩
      rintro (⟨q, hq, e⟩ | ⟨q, hq, e⟩)
      · obtain ⟨hqs, -⟩ := (hg.eq_iff q (hE₁l hq) r hr).1 e
        linarith [(abs_lt.1 (hs.subset hqs).2).1, hE₁ q hq]
      · exact hg.injOn_upper (hE₂u hq) hr e ▸ hq
  have hpieces : ∀ q, q ∉ g₁ '' Pm₁ ∪ g₂ '' Pp₂ →
      (∃ r, r ∉ Pm₁ ∪ Pp₁ ∧ (d₁ r).im < 2 ∧ g₁ r = q) ∨
      ∃ r, r ∉ Pm₂ ∪ Pp₂ ∧ -2 < (d₂ r).im ∧ g₂ r = q := fun q hq => by
    rcases lt_or_ge (v q).im 2 with h | h
    · exact .inl (hg.exists_lower_of_lt hs ht two_pos hq h)
    · exact .inr (hg.exists_upper_of_gt hs ht hq (by linarith))
  -- on each part the equation holds
  have hhol : ∀ e ∈ atlas (EuclideanHalfSpace 2) Y, ∀ z : ℂ, 0 < z.im → ofComplex z ∈ e.target →
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (u ∘ param e) z ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ param e) z Complex.I =
          J (v (param e z)).re (u (param e z))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ param e) z (1 : ℂ)) ∧
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ param e) z (1 : ℂ) : ℂ) ≠ 0 ∨
          deriv (fun a => v (param e a)) z ≠ 0) := fun e he z hz hzt => by
    have hzb : param e z ∉ (𝓡∂ 2).boundary Y := fun h => by
      have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨hz.le, hzt⟩)).2 h
      rw [coord_param e ⟨hz.le, hzt⟩] at h1
      exact hz.ne' h1
    rcases hpieces _ (fun h => hzb (hv.subset_boundary h)) with ⟨r, hr, hlt,
      hrz⟩ | ⟨r, hr, hlt, hrz⟩
    · obtain ⟨Φ, hΦs, hΦ⟩ := hg.exists_lower r (hlow hr hlt)
      refine L₁.holomorphic_piece hJ hv Φ (fun p hp => hΦ ▸ hg.boundary_lower p (hΦs ▸ hp))
        (fun p hp _ => hΦ ▸ hg.proj_lower p (hΦs ▸ hp)) (fun p hp => hΦ ▸ hu₁ p (hΦs ▸ hp))
        (fun p hp hpb => ⟨hΦs ▸ hp, fun h => hpb (L₁.isStripMap.subset_boundary h)⟩) he hz hzt ?_
      rw [← hrz, ← hΦ]
      exact Φ.map_source (hΦs ▸ hlow hr hlt)
    · obtain ⟨Φ, hΦs, hΦ⟩ := hg.exists_upper r (hupp hr hlt)
      refine L₂.holomorphic_piece hJ hv Φ (fun p hp => hΦ ▸ hg.boundary_upper p (hΦs ▸ hp))
        (fun p hp hpb => hΦ ▸ hg.proj_upper p (hΦs ▸ hp) fun h =>
          hpb (L₂.isStripMap.subset_boundary (.inr h)))
        (fun p hp => hΦ ▸ hu₂ p (hΦs ▸ hp))
        (fun p hp hpb => ⟨hΦs ▸ hp, fun h => hpb (L₂.isStripMap.subset_boundary h)⟩) he hz hzt ?_
      rw [← hrz, ← hΦ]
      exact Φ.map_source (hΦs ▸ hupp hr hlt)
  have hbd : ∀ q ∈ (𝓡∂ 2).boundary Y, u q ∈ H.alphaSet ∪ H.betaSet := fun q hq => by
    rcases hg.cover q with ⟨r, hr, -, rfl⟩ | ⟨r, hr, -, rfl⟩
    · rw [hu₁ r hr]
      exact L₁.mem_curves r ((hg.boundary_lower r hr).1 hq)
    · rw [hu₂ r hr]
      exact L₂.mem_curves r ((hg.boundary_upper r hr).1 hq)
  have hopen : ∀ q, u q ∉ H.alphaSet ∪ H.betaSet → range u ∈ 𝓝 (u q) := fun q hq =>
    range_mem_nhds_of_notMem hu (v := v) (J := J)
      (fun e he =>
        { path := hJ.1
          positive := fun t ht a w hw => (hJ.2 t ht).1 a w hw
          isOpen := (isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_preimage_target e)
          smooth := fun z hz => (hhol e he z hz.1 hz.2).1.contMDiffWithinAt
          holomorphic := hv.holomorphic e he
          strip := fun z hz => hv.re_mem_Ioo fun h => by
            have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨hz.1.le, hz.2⟩)).2 h
            rw [coord_param e ⟨hz.1.le, hz.2⟩] at h1
            exact hz.1.ne' h1
          equation := fun z hz => (hhol e he z hz.1 hz.2).2.1 })
      hbd (fun r => (hv.meets r).imp fun p hp => ⟨hp.1, hv.subset_boundary (.inl hp.2)⟩) hq
  have hmid : ∀ q, u q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ) := fun q => by
    rcases hg.cover q with ⟨r, hr, -, rfl⟩ | ⟨r, hr, -, rfl⟩
    exacts [hu₁ r hr ▸ L₁.ne_middle r, hu₂ r hr ▸ L₂.ne_middle r]
  refine
    { source := ⟨hYc, hY⟩
      punctures := ⟨?_, ?_, hv.disjoint, ?_⟩
      continuous := ⟨hu, hv.continuousOn⟩
      holomorphic := fun e he => ⟨fun z hz => (hhol e he z hz.1 hz.2).1.contMDiffWithinAt,
        hv.holomorphic e he, fun z hz => (hhol e he z hz.1 hz.2).2⟩
      strip := hv.strip
      boundary := fun q hq => ?_
      eq_puncture_iff := fun q => ?_
      tendsto := ⟨hv.tendsto_bot, hv.tendsto_top⟩
      asymptotic := ⟨⟨?_, ?_⟩, ?_, ?_⟩
      branchedCover := ?_
      monotone := fun t => ?_
      avoids := notMem_baseRegion_of_open hu hopen hmid
      embedded := fun a ha a' ha' haa => ?_
      nonempty_chords := hne
      chords := ?_ }
  · have hE₁f : E₁.Finite := by
      obtain ⟨t, lab, -, -, hl, -⟩ := hch₁
      exact @Set.toFinite X₁ E₁ (Finite.of_injective lab (injOn_univ.1 hl.injOn))
    have hE₂f : E₂.Finite := by
      obtain ⟨t, lab, -, -, hl, -⟩ := hch₂
      exact @Set.toFinite X₂ E₂ (Finite.of_injective lab (injOn_univ.1 hl.injOn))
    exact hv.finite.union ((hE₁f.image g₁).union (hE₂f.image g₂))
  · rintro q (hq | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    exacts [hv.subset_boundary hq, (hg.boundary_lower r (hE₁l hr)).2 (L₁.subset_boundary hr),
      (hg.boundary_upper r (hE₂u hr)).2 (L₂.subset_boundary hr)]
  · refine disjoint_left.2 fun q hq hq' => ?_
    rcases hq' with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact hg.lower_notMem ht (hP₁ hr) (by linarith [hE₁ r hr]) hq
    · exact hg.upper_notMem hs (hP₂ hr) (by linarith [hE₂ r hr]) hq
  · have hq' : q ∉ g₁ '' Pm₁ ∪ g₂ '' Pp₂ := fun h => hq.2 (.inl h)
    rcases hpieces q hq' with ⟨r, hr, hlt, rfl⟩ | ⟨r, hr, hlt, rfl⟩
    · rw [hg.proj_lower r (hlow hr hlt), hu₁ r (hlow hr hlt)]
      exact L₁.boundary r ⟨(hg.boundary_lower r (hlow hr hlt)).1 hq.1, fun h =>
        h.elim hr fun h => hq.2 (.inr ((hE₁iff r (hlow hr hlt)).2 h))⟩
    · rw [hg.proj_upper r (hupp hr hlt) fun h => hr (.inr h), hu₂ r (hupp hr hlt)]
      exact L₂.boundary r ⟨(hg.boundary_upper r (hupp hr hlt)).1 hq.1, fun h =>
        h.elim hr fun h => hq.2 (.inr ((hE₂iff r (hupp hr hlt)).2 h))⟩
  · rcases hg.cover q with ⟨r, hr, -, rfl⟩ | ⟨r, hr, -, rfl⟩
    · rw [hu₁ r hr, hE₁iff r hr, L₁.eq_puncture_iff]
    · rw [hu₂ r hr, hE₂iff r hr, L₂.eq_puncture_iff]
  · rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩ h
    rw [hu₁ r (.inl hr), hu₁ r' (.inl hr')] at h
    rw [hx.1 hr hr' h]
  · rw [image_image, ← hx.2]
    exact image_congr fun r hr => hu₁ r (.inl hr)
  · rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩ h
    rw [hu₂ r (.inl hr), hu₂ r' (.inl hr')] at h
    rw [hy.1 hr hr' h]
  · rw [image_image, ← hy.2]
    exact image_congr fun r hr => hu₂ r (.inl hr)
  · obtain ⟨d, hd, -, -, -, B, hB, hBd⟩ := hv.exists_degree
    have hdg : d = H.genus := by
      rw [← hd, (hg.injOn_lower.mono fun r hr => .inl hr).ncard_image, ← hx.1.ncard_image, hx.2,
        CurveProjection.ncard_generator]
    exact ⟨hv.meets, B, hB, fun w hw hwB => hdg ▸ hBd w (Ioo_subset_Icc_self hw) hwB⟩
  · -- monotonicity, on the part of the height
    rcases lt_or_ge t 2 with htt | htt
    · have him : ∀ {w : ℂ}, w = t * Complex.I ∨ w = 1 + t * Complex.I → w.im < 2 := by
        rintro w (rfl | rfl) <;> simpa using htt
      have hT : ∀ (w : ℂ) (T : Set H.Surface), w.im < 2 →
          (∃! r, r ∉ Pm₁ ∪ Pp₁ ∧ d₁ r = w ∧ U₁ r ∈ T) →
          ∃! q, q ∉ g₁ '' Pm₁ ∪ g₂ '' Pp₂ ∧ v q = w ∧ u q ∈ T :=
            fun w T hw ⟨r, ⟨hr, hd, hT⟩, hun⟩ => by
        have hm : r ∈ lowerPart d₁ Pm₁ Pp₁ 2 := hlow hr (hd ▸ hw)
        refine ⟨g₁ r, ⟨hg.lower_notMem ht hr (hd ▸ hw), (hg.proj_lower r hm).trans hd,
          (hu₁ r hm).symm ▸ hT⟩, fun q ⟨hq, hqv, hqT⟩ => ?_⟩
        obtain ⟨r', ⟨hr', hd'⟩, rfl⟩ := (hg.fibre_lower hs ht two_pos hw).subset ⟨hq, hqv⟩
        rw [hu₁ r' (hlow hr' (hd' ▸ hw))] at hqT
        rw [hun r' ⟨hr', hd', hqT⟩]
      refine ⟨fun j => hT _ _ (him (.inl rfl)) ((L₁.monotone t).1 j),
        fun i => hT _ _ (him (.inr rfl)) ((L₁.monotone t).2.1 i), fun i => ?_⟩
      rintro q ⟨hq, hqv, hqT⟩ q' ⟨hq', hqv', hqT'⟩
      obtain ⟨r, ⟨hr, hd⟩, rfl⟩ := (hg.fibre_lower hs ht two_pos (him (.inr rfl))).subset
        ⟨fun h => hq (.inl h), hqv⟩
      obtain ⟨r', ⟨hr', hd'⟩, rfl⟩ := (hg.fibre_lower hs ht two_pos (him (.inr rfl))).subset
        ⟨fun h => hq' (.inl h), hqv'⟩
      have hm := hlow hr (hd ▸ him (.inr rfl))
      have hm' := hlow hr' (hd' ▸ him (.inr rfl))
      rw [hu₁ r hm] at hqT
      rw [hu₁ r' hm'] at hqT'
      exact congrArg g₁ ((L₁.monotone t).2.2 i
        ⟨fun h => h.elim hr fun h => hq (.inr ((hE₁iff r hm).2 h)), hd, hqT⟩
        ⟨fun h => h.elim hr' fun h => hq' (.inr ((hE₁iff r' hm').2 h)), hd', hqT'⟩)
    · have him : ∀ {w : ℂ}, w = t * Complex.I ∨ w = 1 + t * Complex.I → -2 < w.im := by
        rintro w (rfl | rfl) <;> simp <;> linarith
      have hT : ∀ (w : ℂ) (T : Set H.Surface), -2 < w.im →
          (∃! r, r ∉ Pm₂ ∪ Pp₂ ∧ d₂ r = w ∧ U₂ r ∈ T) →
          ∃! q, q ∉ g₁ '' Pm₁ ∪ g₂ '' Pp₂ ∧ v q = w ∧ u q ∈ T :=
            fun w T hw ⟨r, ⟨hr, hd, hT⟩, hun⟩ => by
        have hm : r ∈ upperPart d₂ Pm₂ Pp₂ (-2) := hupp hr (hd ▸ hw)
        refine ⟨g₂ r, ⟨hg.upper_notMem hs hr (hd ▸ hw),
          (hg.proj_upper r hm fun h => hr (.inr h)).trans hd,
          (hu₂ r hm).symm ▸ hT⟩, fun q ⟨hq, hqv, hqT⟩ => ?_⟩
        obtain ⟨r', ⟨hr', hd'⟩, rfl⟩ := (hg.fibre_upper hs ht hw).subset ⟨hq, hqv⟩
        rw [hu₂ r' (hupp hr' (hd' ▸ hw))] at hqT
        rw [hun r' ⟨hr', hd', hqT⟩]
      refine ⟨fun j => hT _ _ (him (.inl rfl)) ((L₂.monotone t).1 j),
        fun i => hT _ _ (him (.inr rfl)) ((L₂.monotone t).2.1 i), fun i => ?_⟩
      rintro q ⟨hq, hqv, hqT⟩ q' ⟨hq', hqv', hqT'⟩
      obtain ⟨r, ⟨hr, hd⟩, rfl⟩ := (hg.fibre_upper hs ht (him (.inr rfl))).subset
        ⟨fun h => hq (.inl h), hqv⟩
      obtain ⟨r', ⟨hr', hd'⟩, rfl⟩ := (hg.fibre_upper hs ht (him (.inr rfl))).subset
        ⟨fun h => hq' (.inl h), hqv'⟩
      have hm := hupp hr (hd ▸ him (.inr rfl))
      have hm' := hupp hr' (hd' ▸ him (.inr rfl))
      rw [hu₂ r hm] at hqT
      rw [hu₂ r' hm'] at hqT'
      exact congrArg g₂ ((L₂.monotone t).2.2 i
        ⟨fun h => h.elim hr fun h => hq (.inr ((hE₂iff r hm).2 h)), hd, hqT⟩
        ⟨fun h => h.elim hr' fun h => hq' (.inr ((hE₂iff r' hm').2 h)), hd', hqT'⟩)
  · have hp : a ∉ g₁ '' Pm₁ ∪ g₂ '' Pp₂ := fun h => ha (.inl h)
    have hp' : a' ∉ g₁ '' Pm₁ ∪ g₂ '' Pp₂ := fun h => ha' (.inl h)
    simp only [Prod.mk.injEq] at haa
    rcases lt_or_ge (v a).im 2 with h2 | h2
    · obtain ⟨r, hr, hlt, rfl⟩ := hg.exists_lower_of_lt hs ht two_pos hp h2
      obtain ⟨r', hr', hlt', rfl⟩ := hg.exists_lower_of_lt hs ht two_pos hp' (haa.2 ▸ h2)
      rw [hu₁ r (hlow hr hlt), hu₁ r' (hlow hr' hlt'), hg.proj_lower r (hlow hr hlt),
        hg.proj_lower r' (hlow hr' hlt')] at haa
      exact congrArg g₁ (L₁.embedded
        (fun h => h.elim hr fun h => ha (.inr ((hE₁iff r (hlow hr hlt)).2 h)))
        (fun h => h.elim hr' fun h => ha' (.inr ((hE₁iff r' (hlow hr' hlt')).2 h)))
        (Prod.ext haa.1 haa.2))
    · obtain ⟨r, hr, hlt, rfl⟩ := hg.exists_upper_of_gt hs ht hp (by linarith)
      obtain ⟨r', hr', hlt', rfl⟩ := hg.exists_upper_of_gt hs ht hp' (by rw [← haa.2]; linarith)
      rw [hu₂ r (hupp hr hlt), hu₂ r' (hupp hr' hlt'),
        hg.proj_upper r (hupp hr hlt) fun h => hr (.inr h),
        hg.proj_upper r' (hupp hr' hlt') fun h => hr' (.inr h)] at haa
      exact congrArg g₂ (L₂.embedded
        (fun h => h.elim hr fun h => ha (.inr ((hE₂iff r (hupp hr hlt)).2 h)))
        (fun h => h.elim hr' fun h => ha' (.inr ((hE₂iff r' (hupp hr' hlt')).2 h)))
        (Prod.ext haa.1 haa.2))
  · obtain ⟨t₁, lab₁, hm₁, hb₁, hl₁, hc₁⟩ := hch₁
    obtain ⟨t₂, lab₂, hm₂, hb₂, hl₂, hc₂⟩ := hch₂
    have hinj : Function.Injective
        (Sum.elim (fun q : E₁ => g₁ q) fun q : E₂ => g₂ q) := by
      refine Function.Injective.sumElim (fun q q' h => Subtype.ext
        (hg.injOn_lower (hE₁l q.2) (hE₁l q'.2) h))
        (fun q q' h => Subtype.ext (hg.injOn_upper (hE₂u q.2) (hE₂u q'.2) h)) fun q q' h => ?_
      obtain ⟨hqs, -⟩ := (hg.eq_iff q (hE₁l q.2) q' (hE₂u q'.2)).1 h
      linarith [(abs_lt.1 (hs.subset hqs).2).1, hE₁ q q.2]
    obtain ⟨t, lab, htm, hlab, hch⟩ := exists_append_labels hm₁ hm₂
      (fun i j => by linarith [hb₁ i, hb₂ j]) hl₁ hl₂ _ _ hinj
    have hset : g₁ '' E₁ ∪ g₂ '' E₂ =
        range (fun q : E₁ => g₁ q) ∪ range fun q : E₂ => g₂ q := by
      rw [image_eq_range g₁, image_eq_range g₂]
    rw [hset]
    refine ⟨t, lab, htm, hlab, fun q => ?_⟩
    rcases hch q with ⟨p, hp, hte, hce⟩ | ⟨p, hp, hte, hce⟩
    · obtain ⟨Φ, hΦs, hΦ⟩ := hg.exists_lower p (hE₁l p.2)
      refine ⟨by rw [← hp, hg.proj_lower p (hE₁l p.2), (hc₁ p).1, hte], ?_⟩
      rw [← hp, hce]
      have hpt : g₁ p ∈ Φ.target := hΦ ▸ Φ.map_source (hΦs ▸ hE₁l p.2)
      refine HasChord.comp_openPartialHomeomorph (u' := U₁) Φ.symm (fun r hr => ?_) (fun r hr => ?_)
        hpt ?_
      · have h := hg.boundary_lower _ (hΦs ▸ Φ.map_target hr)
        rw [← hΦ, Φ.right_inv hr] at h
        exact h.symm
      · have h := hu₁ _ (hΦs ▸ Φ.map_target hr)
        rwa [← hΦ, Φ.right_inv hr] at h
      · rw [← hΦ, Φ.left_inv (hΦs ▸ hE₁l p.2)]
        exact (hc₁ p).2
    · obtain ⟨Φ, hΦs, hΦ⟩ := hg.exists_upper p (hE₂u p.2)
      refine ⟨by rw [← hp, hg.proj_upper p (hE₂u p.2) fun h =>
        hP₂ p.2 (.inr h), (hc₂ p).1, hte], ?_⟩
      rw [← hp, hce]
      have hpt : g₂ p ∈ Φ.target := hΦ ▸ Φ.map_source (hΦs ▸ hE₂u p.2)
      refine HasChord.comp_openPartialHomeomorph (u' := U₂) Φ.symm (fun r hr => ?_) (fun r hr => ?_)
        hpt ?_
      · have h := hg.boundary_upper _ (hΦs ▸ Φ.map_target hr)
        rw [← hΦ, Φ.right_inv hr] at h
        exact h.symm
      · have h := hu₂ _ (hΦs ▸ Φ.map_target hr)
        rwa [← hΦ, Φ.right_inv hr] at h
      · rw [← hΦ, Φ.left_inv (hΦs ▸ hE₂u p.2)]
        exact (hc₂ p).2

end BorderedFloer.Strips
