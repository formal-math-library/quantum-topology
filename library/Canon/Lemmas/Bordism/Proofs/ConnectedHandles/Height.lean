/-
Heights of bordisms which are the collar coordinates near the ends.
-/
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Double
import Canon.Lemmas.Bordism.MorseExistence
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LowPart.OneMinimum

/-!
# Collared heights of bordisms

Every bordism, of any dimension, has an adapted Morse function which is the collar coordinate `s`
near the incoming end and `1 - s` near the outgoing end and is far from `0` and `1` elsewhere.
In a connected bordism the points between two such levels form a connected set, since the collars
reach across the levels.

## Main definitions

* `BordismB.IsCollaredHeight W f δ`: the collar coordinates at width `δ`, far from `0, 1` beyond.

## Main results

* `BordismB.exists_isCollaredHeight`: an adapted Morse function which is a collared height;
* `BordismB.IsCollaredHeight.isPreconnected_between`: connectedness between two levels.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}

/-- A function which is `s` and `1 - s` at distance `s < δ` from the two ends and lies between `δ`
and `1 - δ` elsewhere. -/
structure IsCollaredHeight (W : BordismB M N) (f : W.carrier → ℝ) (δ : ℝ) : Prop where
  /-- The width is positive. -/
  pos : 0 < δ
  /-- The width is small. -/
  le_eighth : δ ≤ 1 / 8
  /-- The values on the incoming collar. -/
  inCollar : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < δ → f (W.inCollar p) = p.1.1 0
  /-- The values on the outgoing collar. -/
  outCollar : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < δ →
    f (W.outCollar p) = 1 - p.1.1 0
  /-- The values away from the collars. -/
  mem_Icc : ∀ x ∉ W.collarNhd δ, f x ∈ Icc δ (1 - δ)

namespace IsCollaredHeight

variable {f : W.carrier → ℝ} {δ b : ℝ}

/-- All values lie in the unit interval. -/
theorem mem_unitInterval (h : IsCollaredHeight W f δ) (x : W.carrier) : f x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ W.collarNhd δ
  · rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [h.inCollar p hp]
      exact ⟨p.1.2, by linarith [show p.1.1 0 < δ from hp, h.le_eighth]⟩
    · rw [h.outCollar p hp]
      exact ⟨by linarith [show p.1.1 0 < δ from hp, h.le_eighth], by linarith [show 0 ≤ p.1.1 0 from p.1.2]⟩
  · exact ⟨h.pos.le.trans (h.mem_Icc x hx).1, (h.mem_Icc x hx).2.trans (by linarith [h.pos])⟩

/-- Low points lie in the incoming collar. -/
theorem exists_inCollar (h : IsCollaredHeight W f δ) {x : W.carrier} (hx : f x < δ) :
    ∃ p, p.1.1 0 = f x ∧ W.inCollar p = x := by
  by_cases hc : x ∈ W.collarNhd δ
  · rcases hc with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact ⟨p, (h.inCollar p hp).symm, rfl⟩
    · rw [h.outCollar p hp] at hx
      linarith [show p.1.1 0 < δ from hp, h.le_eighth]
  · exact absurd (h.mem_Icc x hc).1 hx.not_ge

/-- High points lie in the outgoing collar. -/
theorem exists_outCollar (h : IsCollaredHeight W f δ) {x : W.carrier} (hx : 1 - δ < f x) :
    ∃ p, p.1.1 0 = 1 - f x ∧ W.outCollar p = x := by
  by_cases hc : x ∈ W.collarNhd δ
  · rcases hc with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [h.inCollar p hp] at hx
      linarith [show p.1.1 0 < δ from hp, h.le_eighth]
    · exact ⟨p, by rw [h.outCollar p hp, sub_sub_cancel], rfl⟩
  · exact absurd (h.mem_Icc x hc).2 hx.not_ge

/-- Between the levels near the ends there is no point of the boundary. -/
theorem isInteriorPoint (h : IsCollaredHeight W f δ) {x : W.carrier} (hx : f x ∈ Ioo (0 : ℝ) 1) :
    (𝓡∂ (m + 1)).IsInteriorPoint x := by
  refine ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hb => ?_
  replace hb : x ∈ (𝓡∂ (m + 1)).boundary W.carrier := hb
  rw [W.boundary_eq] at hb
  rcases hb with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · have hp0 : p.1.1 0 = 0 := hp
    rw [h.inCollar p (hp0.trans_lt h.pos), hp0] at hx
    exact lt_irrefl _ hx.1
  · have hp0 : p.1.1 0 = 0 := hp
    rw [h.outCollar p (hp0.trans_lt h.pos), hp0] at hx
    linarith [hx.2]

/-- In a connected bordism the points between two levels inside the collars form a connected
set. -/
theorem isPreconnected_between [ConnectedSpace W.carrier] (h : IsCollaredHeight W f δ)
    (hf : Continuous f) (hb : 0 < b) (hbδ : b < δ) :
    IsPreconnected {x | f x ∈ Ioo b (1 - b)} := by
  set O := {x | f x ∈ Ioo b (1 - b)}
  obtain ⟨s, hbs, hsδ⟩ := exists_between hbδ
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hOUV hUV
  have hnot : ∀ {x}, x ∈ O → x ∈ U → x ∈ V → False := fun {x} hx hxU hxV =>
    (hUV.subset ⟨hx, hxU, hxV⟩ : x ∈ (∅ : Set W.carrier))
  have hcoord : ∀ {t}, 0 ≤ t → (Manifold.halfLineMk t).1 0 = t := fun ht =>
    Manifold.halfLineCoord_mk_of_nonneg ht
  let σ : M.carrier → W.carrier := fun y => W.inCollar (Manifold.halfLineMk s, y)
  let τ : N.carrier → W.carrier := fun y => W.outCollar (Manifold.halfLineMk s, y)
  -- each collar goes to the side of its point at distance `s`
  let ext : Set W.carrier → Set W.carrier := fun T => (T ∩ O) ∪
    (W.inCollar '' ({p | p.1.1 0 < δ} ∩ (fun p => σ p.2) ⁻¹' T) ∪
      W.outCollar '' ({p | p.1.1 0 < δ} ∩ (fun p => τ p.2) ⁻¹' T))
  have hσ : ∀ y, σ y ∈ O := fun y => by
    have e := hcoord (hb.le.trans hbs.le)
    show f _ ∈ Ioo b (1 - b)
    rw [h.inCollar _ (e.symm ▸ hsδ), e]
    exact ⟨hbs, by linarith [h.le_eighth]⟩
  have hτ : ∀ y, τ y ∈ O := fun y => by
    have e := hcoord (hb.le.trans hbs.le)
    show f _ ∈ Ioo b (1 - b)
    rw [h.outCollar _ (e.symm ▸ hsδ), e]
    exact ⟨by linarith [h.le_eighth], by linarith⟩
  have hopen : ∀ T, IsOpen T → IsOpen (ext T) := fun T hT =>
    (hT.inter (isOpen_Ioo.preimage hf)).union ((W.isOpenEmbedding_inCollar.isOpenMap _
      ((isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const).inter
        (hT.preimage (W.continuous_inCollar.comp
          (continuous_const.prodMk continuous_snd))))).union
      (W.isOpenEmbedding_outCollar.isOpenMap _
      ((isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const).inter
        (hT.preimage (W.continuous_outCollar.comp (continuous_const.prodMk continuous_snd))))))
  -- along a collar the side does not change between the levels
  have hline : ∀ {γ : ℝ → W.carrier}, Continuous γ → (∀ t ∈ Ioo b δ, γ t ∈ O) →
      ∀ {t}, t ∈ Ioo b δ → (γ t ∈ U → γ s ∉ V) ∧ (γ t ∈ V → γ s ∉ U) := by
    intro γ hγ hγO t ht
    have hsub : γ '' Ioo b δ ⊆ O := by
      rintro _ ⟨u, hu, rfl⟩
      exact hγO u hu
    have hts := mem_image_of_mem γ ht
    have hss : γ s ∈ γ '' Ioo b δ := mem_image_of_mem γ ⟨hbs, hsδ⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_Ioo.image γ hγ.continuousOn)
      U V hU hV (hsub.trans hOUV) (eq_empty_of_subset_empty fun x hx =>
        hUV.subset ⟨hsub hx.1, hx.2⟩) with hh | hh
    · exact ⟨fun _ h' => hnot (hsub hss) (hh hss) h', fun h' => (hnot (hsub hts) (hh hts) h').elim⟩
    · exact ⟨fun h' => (hnot (hsub hts) h' (hh hts)).elim, fun _ h' => hnot (hsub hss) h' (hh hss)⟩
  have hin : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < δ → W.inCollar p ∈ O →
      (W.inCollar p ∈ U → σ p.2 ∉ V) ∧ (W.inCollar p ∈ V → σ p.2 ∉ U) := fun p hp hpO => by
    have hbp : b < p.1.1 0 := (h.inCollar p hp) ▸ (show f (W.inCollar p) ∈ Ioo b (1 - b) from hpO).1
    have := hline (γ := fun t => W.inCollar (Manifold.halfLineMk t, p.2))
      (W.continuous_inCollar.comp (Manifold.continuous_halfLineMk.prodMk continuous_const))
      (fun t ht => by
        have e := hcoord (hb.le.trans ht.1.le)
        show f _ ∈ Ioo b (1 - b)
        rw [h.inCollar _ (e.symm ▸ ht.2), e]
        exact ⟨ht.1, by linarith [ht.2, h.le_eighth]⟩) (t := p.1.1 0) ⟨hbp, hp⟩
    rwa [show Manifold.halfLineMk (p.1.1 0) = p.1 from Manifold.halfLineMk_coord _] at this
  have hout : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < δ → W.outCollar p ∈ O →
      (W.outCollar p ∈ U → τ p.2 ∉ V) ∧ (W.outCollar p ∈ V → τ p.2 ∉ U) := fun p hp hpO => by
    have hbp : b < p.1.1 0 := by
      have := (show f (W.outCollar p) ∈ Ioo b (1 - b) from hpO).2
      rw [h.outCollar p hp] at this
      linarith
    have := hline (γ := fun t => W.outCollar (Manifold.halfLineMk t, p.2))
      (W.continuous_outCollar.comp (Manifold.continuous_halfLineMk.prodMk continuous_const))
      (fun t ht => by
        have e := hcoord (hb.le.trans ht.1.le)
        show f _ ∈ Ioo b (1 - b)
        rw [h.outCollar _ (e.symm ▸ ht.2), e]
        exact ⟨by linarith [ht.2, h.le_eighth], by linarith [ht.1]⟩) (t := p.1.1 0) ⟨hbp, hp⟩
    rwa [show Manifold.halfLineMk (p.1.1 0) = p.1 from Manifold.halfLineMk_coord _] at this
  have hdisj : ∀ x ∈ ext U, x ∉ ext V := by
    rintro x (⟨hxU, hxO⟩ | ⟨p, ⟨hp, hpU⟩, rfl⟩ | ⟨p, ⟨hp, hpU⟩, rfl⟩)
      (⟨hxV, hxO'⟩ | ⟨q, ⟨hq, hqV⟩, e⟩ | ⟨q, ⟨hq, hqV⟩, e⟩)
    · exact hnot hxO hxU hxV
    · subst e
      exact (hin q hq hxO).1 hxU hqV
    · subst e
      exact (hout q hq hxO).1 hxU hqV
    · exact (hin p hp hxO').2 hxV hpU
    · obtain rfl := W.injective_inCollar e
      exact hnot (hσ _) hpU hqV
    · exact W.inCollar_ne_outCollar _ _ e.symm
    · exact (hout p hp hxO').2 hxV hpU
    · exact W.inCollar_ne_outCollar _ _ e
    · obtain rfl := W.injective_outCollar e
      exact hnot (hτ _) hpU hqV
  have hcover : univ ⊆ ext U ∪ ext V := fun x _ => by
    by_cases hx : x ∈ O
    · exact (hOUV hx).imp (fun hU => Or.inl ⟨hU, hx⟩) (fun hV => Or.inl ⟨hV, hx⟩)
    rcases not_and_or.1 hx with hx | hx
    · obtain ⟨p, hp, rfl⟩ := h.exists_inCollar ((not_lt.1 hx).trans_lt hbδ)
      have hp' : p.1.1 0 < δ := hp ▸ (not_lt.1 hx).trans_lt hbδ
      exact (hOUV (hσ p.2)).imp (fun hU => Or.inr (Or.inl ⟨p, ⟨hp', hU⟩, rfl⟩))
        fun hV => Or.inr (Or.inl ⟨p, ⟨hp', hV⟩, rfl⟩)
    · obtain ⟨p, hp, rfl⟩ := h.exists_outCollar (x := x) (by linarith [not_lt.1 hx])
      have hp' : p.1.1 0 < δ := by linarith [not_lt.1 hx]
      exact (hOUV (hτ p.2)).imp (fun hU => Or.inr (Or.inr ⟨p, ⟨hp', hU⟩, rfl⟩))
        fun hV => Or.inr (Or.inr ⟨p, ⟨hp', hV⟩, rfl⟩)
  rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ (ext U) (ext V) (hopen U hU)
    (hopen V hV) hcover
    (eq_empty_of_subset_empty fun x hx => (hdisj x hx.2.1 hx.2.2).elim) with hh | hh
  · exact Or.inl fun x hx => (hOUV hx).resolve_right fun hxV =>
      hdisj x (hh (mem_univ x)) (Or.inl ⟨hxV, hx⟩)
  · exact Or.inr fun x hx => (hOUV hx).resolve_left fun hxU =>
      hdisj x (Or.inl ⟨hxU, hx⟩) (hh (mem_univ x))

end IsCollaredHeight

/-- A continuous function with values inside the unit interval on a compact set of interior points
keeps away from the ends there. -/
private theorem exists_margin {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {h : X → ℝ} (hh : Continuous h) (hv : ∀ x ∈ K, h x ∈ Ioo (0 : ℝ) 1) :
    ∃ μ, 0 < μ ∧ μ ≤ 1 / 8 ∧ ∀ x ∈ K, h x ∈ Icc μ (1 - μ) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 8, by norm_num, le_rfl, fun x hx => hx.elim⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne
    ((hh.min (continuous_const.sub hh)).continuousOn (s := K) :
      ContinuousOn (fun x => min (h x) (1 - h x)) K)
  have h0 := hv x₀ hx₀
  refine ⟨min (min (h x₀) (1 - h x₀)) (1 / 8), lt_min (lt_min h0.1 (by linarith [h0.2]))
    (by norm_num), min_le_right _ _, fun x hx => ?_⟩
  have h1 : min (h x₀) (1 - h x₀) ≤ min (h x) (1 - h x) := hmin hx
  have h2 := min_le_left (min (h x₀) (1 - h x₀)) (1 / 8)
  exact ⟨by linarith [min_le_left (h x) (1 - h x)], by linarith [min_le_right (h x) (1 - h x)]⟩

variable (W) in
/-- Every bordism has an adapted Morse function which is a collared height. -/
theorem exists_isCollaredHeight :
    ∃ (f : W.carrier → ℝ) (δ : ℝ), Canon.IsAdaptedMorseFunction (𝓡∂ (m + 1)) f
      (W.inCollar '' {p | p.1.1 0 = 0}) (W.outCollar '' {p | p.1.1 0 = 0}) ∧
      IsCollaredHeight W f δ ∧
      ∀ x ∈ W.collarNhd δ, ¬Canon.IsCriticalPoint (𝓡∂ (m + 1)) f x := by
  let g := W.collarHeight
  have hin₀ : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < 1 / 8 →
      g (W.inCollar p) = 0 + p.1.1 0 := fun p hp => by
    show W.collarHeight _ = _
    rw [W.collarHeight_inCollar, collarHeightProfile_of_le hp.le, zero_add]
  have hout₀ : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < 1 / 8 →
      g (W.outCollar p) = 1 - p.1.1 0 := fun p hp => by
    show W.collarHeight _ = _
    rw [W.collarHeight_outCollar, collarHeightProfile_of_le hp.le]
  have hint : ∀ x ∈ (𝓡∂ (m + 1)).interior W.carrier, g x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    have hxb : x ∉ (𝓡∂ (m + 1)).boundary W.carrier := fun hb =>
      ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx hb
    rw [W.boundary_eq] at hxb
    by_cases hin : x ∈ range W.inCollar
    · obtain ⟨p, rfl⟩ := hin
      have hp : 0 < p.1.1 0 :=
        lt_of_le_of_ne p.1.2 fun e => hxb (Or.inl ⟨p, e.symm, rfl⟩)
      show W.collarHeight _ ∈ _
      rw [W.collarHeight_inCollar]
      exact ⟨lt_of_lt_of_le (lt_min hp one_half_pos)
          (le_collarHeightProfile (min_le_left _ _) (min_le_right _ _)),
        (collarHeightProfile_le_half _).trans_lt one_half_lt_one⟩
    by_cases hout : x ∈ range W.outCollar
    · obtain ⟨p, rfl⟩ := hout
      have hp : 0 < p.1.1 0 :=
        lt_of_le_of_ne p.1.2 fun e => hxb (Or.inr ⟨p, e.symm, rfl⟩)
      show W.collarHeight _ ∈ _
      rw [W.collarHeight_outCollar]
      have h1 := collarHeightProfile_le_half (p.1.1 0)
      have h2 : 0 < collarHeightProfile (p.1.1 0) := lt_of_lt_of_le (lt_min hp one_half_pos)
        (le_collarHeightProfile (min_le_left _ _) (min_le_right _ _))
      exact ⟨by linarith, by linarith⟩
    show W.collarHeight _ ∈ _
    rw [W.collarHeight_of_notMem_range hin hout]
    norm_num
  obtain ⟨f, hf, hfg⟩ := Canon.exists_isAdaptedMorseFunction_eq_near_boundary
    (I := 𝓡∂ (m + 1)) W.contMDiff_collarHeight W.boundary_eq
    (fun x ⟨p, (hp : p.1.1 0 = 0), e⟩ => by
      subst e; show g _ = 0; rw [hin₀ p (by rw [hp]; norm_num), hp, add_zero])
    (fun x ⟨p, (hp : p.1.1 0 = 0), e⟩ => by
      subst e; show g _ = 1; rw [hout₀ p (by rw [hp]; norm_num), hp, sub_zero])
    (fun x hx => eventually_of_mem ((W.isOpen_collarNhd (1 / 8)).mem_nhds
      (W.boundary_subset_collarNhd (by norm_num) hx)) fun y hy =>
        W.not_isCriticalPoint_of_mem_collarNhd hin₀ hout₀ hy) hint
  -- a collar on which nothing has changed
  obtain ⟨μ, hμ, hμ8, hμK⟩ := exists_margin
    (isOpen_setOfPred_eventually_nhds (p := fun y => f y = g y)).isClosed_compl.isCompact
    W.contMDiff_collarHeight.continuous fun x hx => hint x
      (((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hb => hx (hfg x hb))
  have heq : ∀ x ∈ W.collarNhd μ, f =ᶠ[𝓝 x] g := fun x hx => by
    by_contra hne
    have h1 := hμK x hne
    rcases hx with ⟨p, (hp : p.1.1 0 < μ), rfl⟩ | ⟨p, (hp : p.1.1 0 < μ), rfl⟩
    · have h2 : g (W.inCollar p) = 0 + p.1.1 0 := hin₀ p (by linarith)
      linarith [h1.1]
    · have h2 : g (W.outCollar p) = 1 - p.1.1 0 := hout₀ p (by linarith)
      linarith [h1.2]
  obtain ⟨ν, hν, hν8, hνK⟩ := exists_margin (W.isOpen_collarNhd μ).isClosed_compl.isCompact
    hf.isMorse.1.continuous fun x hx => by
      have hxb : x ∉ (𝓡∂ (m + 1)).boundary W.carrier := fun hb =>
        hx (W.boundary_subset_collarNhd hμ hb)
      rw [W.boundary_eq, ← hf.preimage_zero, ← hf.preimage_one, mem_union] at hxb
      have := hf.mem_Icc x
      exact ⟨lt_of_le_of_ne this.1 fun e => hxb (Or.inl e.symm),
        lt_of_le_of_ne this.2 fun e => hxb (Or.inr e)⟩
  have hsub : ∀ x ∈ W.collarNhd (min μ ν), x ∈ W.collarNhd μ := fun x hx => hx.imp
    (fun ⟨p, hp, e⟩ => ⟨p, lt_of_lt_of_le hp (min_le_left μ ν), e⟩)
    (fun ⟨p, hp, e⟩ => ⟨p, lt_of_lt_of_le hp (min_le_left μ ν), e⟩)
  have hfin : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < μ →
      f (W.inCollar p) = p.1.1 0 := fun p hp => by
    rw [(heq _ (Or.inl ⟨p, hp, rfl⟩)).eq_of_nhds, hin₀ p (by linarith), zero_add]
  have hfout : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < μ →
      f (W.outCollar p) = 1 - p.1.1 0 := fun p hp => by
    rw [(heq _ (Or.inr ⟨p, hp, rfl⟩)).eq_of_nhds, hout₀ p (by linarith)]
  refine ⟨f, min μ ν, hf, ⟨lt_min hμ hν, (min_le_left _ _).trans hμ8,
    fun p hp => hfin p (hp.trans_le (min_le_left _ _)),
    fun p hp => hfout p (hp.trans_le (min_le_left _ _)), fun x hx => ?_⟩, fun x hx => ?_⟩
  · by_cases hxμ : x ∈ W.collarNhd μ
    · rcases hxμ with ⟨p, (hp : p.1.1 0 < μ), rfl⟩ | ⟨p, (hp : p.1.1 0 < μ), rfl⟩
      · have : min μ ν ≤ p.1.1 0 := not_lt.1 fun h => hx (Or.inl ⟨p, h, rfl⟩)
        rw [hfin p hp]
        exact ⟨this, by linarith [min_le_left μ ν]⟩
      · have : min μ ν ≤ p.1.1 0 := not_lt.1 fun h => hx (Or.inr ⟨p, h, rfl⟩)
        rw [hfout p hp]
        exact ⟨by linarith [min_le_left μ ν], by linarith⟩
    · have := hνK x hxμ
      exact ⟨(min_le_right μ ν).trans this.1, by linarith [this.2, min_le_right μ ν]⟩
  · exact W.not_isCriticalPoint_of_mem_collarNhd (a := 0) (b := 1)
      (fun p hp => by rw [hfin p hp, zero_add]) hfout (hsub x hx)

end BordismB
