/-
Squeezing the collar of the outgoing end of a bordism with a Morse function.
-/
import Canon.Bordism.Elementary
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.CutMorse
import Canon.Lemmas.Bordism.FlowLine
import Canon.Lemmas.Bordism.MorseChart

/-!
# Squeezing the top collar

Let `g` be a Morse function with values in `[a, b]` on a two-dimensional bordism `V`, normalised
along the collars.  Near the outgoing end `g` is `b` minus the collar coordinate, so the strip
`g⁻¹ [t, b]` is a collar of this end when `t` is close to `b`, and `V` can be squeezed onto the
lower part `g⁻¹ [a, t]`: the squeeze is the identity below the strip and halves the distance to
the level `t` along the collar lines.  It is a homeomorphism of `V` onto `g⁻¹ [a, t]` which keeps
the level `a` and carries the level `b` to the level `t`.

Consequently the form of the part `g⁻¹ [a, t]`, in the sense of `BordismB.IsElementaryBetween`,
is the form of the whole of `V = g⁻¹ [a, b]`.  This is used for the last slab of a Morse
decomposition, whose upper level is the outgoing end itself.

## Main results

* `BordismB.image_connectedComponent_eq_of_injective`: a continuous injective self-map of a
  compact Hausdorff space carries components onto components of its range.
* `BordismB.HasFormBetween.of_squeeze`: transport of the form of a component along a squeeze.
* `BordismB.IsMorseOn.exists_squeeze`: the squeeze of the top collar.
* `BordismB.IsMorseOn.exists_lt_isElementaryBetween`: there is a level `t < b` above all critical
  values such that an elementary form of `g⁻¹ [a, t]` is an elementary form of `g⁻¹ [a, b]`.
-/

open scoped Manifold ContDiff
open Set Manifold

namespace BordismB

variable {M N M' N' : ClosedOrientedManifold 1}

/-- A continuous injective map of a compact Hausdorff space into itself carries the connected
component of a point onto the connected component of its image in the range of the map. -/
theorem image_connectedComponent_eq_of_injective {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {S : X → X} (hS : Continuous S) (hinj : Function.Injective S)
    (z : X) : S '' connectedComponent z = connectedComponentIn (range S) (S z) := by
  have hemb : Topology.IsClosedEmbedding S := hS.isClosedEmbedding hinj
  apply Subset.antisymm
  · have h1 := hS.continuousOn.image_connectedComponentIn_subset (s := univ) (mem_univ z)
    rwa [image_univ, connectedComponentIn_univ] at h1
  · set A : Set X := S ⁻¹' connectedComponentIn (range S) (S z) with hA
    have hSA : S '' A = connectedComponentIn (range S) (S z) :=
      image_preimage_eq_of_subset (connectedComponentIn_subset _ _)
    have hApre : IsPreconnected A := by
      rw [← hemb.isInducing.isPreconnected_image, hSA]
      exact isPreconnected_connectedComponentIn
    have hzA : z ∈ A := mem_connectedComponentIn (mem_range_self z)
    rw [← hSA]
    exact image_mono (hApre.subset_connectedComponent hzA)

/-- Transport of the form of a component along a squeeze.  Let `g` be a function with values in
`[a, b]` on a two-dimensional bordism `V` and let `S` be a continuous injective map of `V` onto
the part `g⁻¹ [a, t]` which keeps the level `a` and carries the level `b` to the level `t`.  If
the connected component of `S z` in `g⁻¹ [a, t]` has the form of `E`, then the connected
component of `z` in `V = g⁻¹ [a, b]` has the form of `E`. -/
theorem HasFormBetween.of_squeeze {V : BordismB M N} {g : V.carrier → ℝ} {a b t : ℝ}
    {S : V.carrier → V.carrier} (hS : Continuous S) (hinj : Function.Injective S)
    (hrange : range S = g ⁻¹' Icc a t) (hmem : ∀ z, g z ∈ Icc a b)
    (ha : ∀ z, g (S z) = a ↔ g z = a) (hb : ∀ z, g (S z) = t ↔ g z = b)
    {z : V.carrier} {E : BordismB M' N'} (hE : HasFormBetween V g a t (S z) E) :
    HasFormBetween V g a b z E := by
  have hemb : Topology.IsClosedEmbedding S := hS.isClosedEmbedding hinj
  -- the component of `z` goes onto the component of `S z`
  have himg : S '' connectedComponentIn (g ⁻¹' Icc a b) z =
      connectedComponentIn (g ⁻¹' Icc a t) (S z) := by
    have huniv : g ⁻¹' Icc a b = univ := eq_univ_of_forall hmem
    rw [huniv, connectedComponentIn_univ, image_connectedComponent_eq_of_injective hS hinj,
      hrange]
  let Φ : connectedComponentIn (g ⁻¹' Icc a b) z ≃ₜ
      connectedComponentIn (g ⁻¹' Icc a t) (S z) :=
    (hemb.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr himg)
  have hΦ : ∀ y, ((Φ y : connectedComponentIn (g ⁻¹' Icc a t) (S z)) : V.carrier) = S y :=
    fun y => rfl
  obtain ⟨e, hea, heb⟩ := hE
  have hlevel : ∀ (c c' : ℝ), (∀ y, g (S y) = c' ↔ g y = c) →
      (Φ.trans e) '' {y | g y = c} = e '' {w | g w = c'} := by
    intro c c' hc
    have h1 : (Φ.trans e) '' {y | g y = c} = e '' (Φ '' {y | g y = c}) := by
      rw [image_image]
      rfl
    rw [h1]
    congr 1
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      show g (Φ y) = c'
      rw [hΦ]
      exact (hc y).2 hy
    · intro hw
      refine ⟨Φ.symm w, ?_, Φ.apply_symm_apply w⟩
      have h2 : g (Φ (Φ.symm w)) = c' := by
        rw [Φ.apply_symm_apply]
        exact hw
      rw [hΦ] at h2
      exact (hc _).1 h2
  exact ⟨Φ.trans e, (hlevel a a ha).trans hea, (hlevel b t hb).trans heb⟩

/-- **The squeeze of the top collar.**  For a Morse function `g` with values in `[a, b]` on a
two-dimensional bordism `V`, normalised along the collars, there are `δ > 0` and a continuous
injective map `S` of `V` onto the part `g⁻¹ [a, b - δ]` which keeps the level `a`, carries the
level `b` to the level `b - δ`, and moves every point of `g⁻¹ [a, b - δ]` inside its connected
component of this part.  All critical values of `g` are at most `b - 2 δ`.

The map is the identity where `g ≤ b - 2 δ`, and on the out-collar, where `g = b - s` in the
collar coordinate `s`, it replaces `s < 2 δ` by `δ + s / 2`. -/
theorem IsMorseOn.exists_squeeze {V : BordismB M N} {g : V.carrier → ℝ} {a b : ℝ}
    (h : IsMorseOn V g a b) :
    ∃ (δ : ℝ) (S : V.carrier → V.carrier), 0 < δ ∧ a < b - 2 * δ ∧
      (∀ y ∈ criticalSet V g, g y ≤ b - 2 * δ) ∧
      Continuous S ∧ Function.Injective S ∧ range S = g ⁻¹' Icc a (b - δ) ∧
      (∀ z, g (S z) = a ↔ g z = a) ∧ (∀ z, g (S z) = b - δ ↔ g z = b) ∧
      ∀ z, g z ≤ b - δ → S z ∈ connectedComponentIn (g ⁻¹' Icc a (b - δ)) z := by
  obtain ⟨ε₀, hε₀, hg₀⟩ := h.outCollar
  obtain ⟨ε₁, hε₁, hcol₁⟩ := h.exists_outCollar_eq
  obtain ⟨ε₂, hε₂, hcrit₂⟩ := h.exists_outCollar_notMem_criticalSet
  have hab : a < b := h.lt
  -- one width `ε` for the three facts on the out-collar, and the width `δ` of the squeeze
  obtain ⟨ε, hε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ :=
    ⟨min ε₀ (min ε₁ ε₂), lt_min hε₀ (lt_min hε₁ hε₂), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨δ, hδ, hδε, hδab⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * δ ≤ ε ∧ 4 * δ ≤ b - a :=
    ⟨min (ε / 4) ((b - a) / 4), lt_min (by linarith) (by linarith),
      by linarith [min_le_left (ε / 4) ((b - a) / 4)],
      by linarith [min_le_right (ε / 4) ((b - a) / 4)]⟩
  have hg : ∀ q : EuclideanHalfSpace 1 × N.carrier, halfLineCoord q.1 < ε →
      g (V.outCollar q) = b - halfLineCoord q.1 := fun q hq => hg₀ q (lt_of_lt_of_le hq hε0)
  have hmem : ∀ z, g z ∈ Icc a b := h.apply_mem_Icc
  -- the points above the level `b - ε` lie in the collar
  have hcol : ∀ x, b - ε < g x → ∃ q : EuclideanHalfSpace 1 × N.carrier,
      halfLineCoord q.1 < ε ∧ V.outCollar q = x := by
    intro x hx
    obtain ⟨y, hy⟩ := hcol₁ x (by linarith)
    refine ⟨(halfLineMk (b - g x), y), ?_, hy⟩
    show halfLineCoord (halfLineMk (b - g x)) < ε
    rw [halfLineCoord_mk_of_nonneg (by linarith [(hmem x).2])]
    linarith
  -- the new collar coordinate
  set ρ : ℝ → ℝ := fun s => max s (δ + s / 2) with hρ
  have hρ_of_le : ∀ s, 2 * δ ≤ s → ρ s = s := fun s hs => max_eq_left (by linarith)
  have hρ_of_ge : ∀ s, s ≤ 2 * δ → ρ s = δ + s / 2 := fun s hs => max_eq_right (by linarith)
  have hρ_nonneg : ∀ s, 0 ≤ s → 0 ≤ ρ s := fun s hs => le_max_of_le_left hs
  have hρ_lt : ∀ s, s < ε → ρ s < ε := fun s hs => max_lt hs (by linarith)
  have hρ_ge : ∀ s, 0 ≤ s → δ ≤ ρ s := fun s hs => le_max_of_le_right (by linarith)
  have hρ_inj : ∀ s s', ρ s = ρ s' → s = s' := by
    intro s s' hss
    simp only [hρ] at hss
    rcases le_total s (δ + s / 2) with h1 | h1 <;> rcases le_total s' (δ + s' / 2) with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2] at hss
      linarith
    · rw [max_eq_right h1, max_eq_left h2] at hss
      linarith
    · rw [max_eq_left h1, max_eq_right h2] at hss
      linarith
    · rw [max_eq_left h1, max_eq_left h2] at hss
      exact hss
  -- the squeeze
  classical
  let S : V.carrier → V.carrier := fun x =>
    if hx : ∃ q : EuclideanHalfSpace 1 × N.carrier, halfLineCoord q.1 < ε ∧ V.outCollar q = x
    then V.outCollar (halfLineMk (ρ (halfLineCoord (Classical.choose hx).1)),
      (Classical.choose hx).2)
    else x
  have hSC : ∀ q : EuclideanHalfSpace 1 × N.carrier, halfLineCoord q.1 < ε →
      S (V.outCollar q) = V.outCollar (halfLineMk (ρ (halfLineCoord q.1)), q.2) := by
    intro q hq
    have hx : ∃ q' : EuclideanHalfSpace 1 × N.carrier,
        halfLineCoord q'.1 < ε ∧ V.outCollar q' = V.outCollar q := ⟨q, hq, rfl⟩
    have hq' : Classical.choose hx = q := V.injective_outCollar (Classical.choose_spec hx).2
    simp only [S, dif_pos hx, hq']
  have hSid : ∀ x, g x ≤ b - 2 * δ → S x = x := by
    intro x hx
    by_cases hq : ∃ q : EuclideanHalfSpace 1 × N.carrier,
        halfLineCoord q.1 < ε ∧ V.outCollar q = x
    · obtain ⟨q, hq, rfl⟩ := hq
      rw [hSC q hq, hρ_of_le _ (by rw [hg q hq] at hx; linarith), halfLineMk_coord]
    · simp only [S, dif_neg hq]
  have hgS : ∀ x, g (S x) = b - ρ (b - g x) := by
    intro x
    by_cases hx : b - ε < g x
    · obtain ⟨q, hq, rfl⟩ := hcol x hx
      have hq0 : 0 ≤ halfLineCoord q.1 := halfLineCoord_nonneg q.1
      rw [hSC q hq, hg q hq, sub_sub_cancel, hg]
      · show b - halfLineCoord (halfLineMk (ρ (halfLineCoord q.1))) = _
        rw [halfLineCoord_mk_of_nonneg (hρ_nonneg _ hq0)]
      · show halfLineCoord (halfLineMk (ρ (halfLineCoord q.1))) < ε
        rw [halfLineCoord_mk_of_nonneg (hρ_nonneg _ hq0)]
        exact hρ_lt _ hq
    · rw [hSid x (by linarith), hρ_of_le _ (by linarith)]
      ring
  -- continuity
  have hScont : Continuous S := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : g x < b - 2 * δ
    · have hev : S =ᶠ[nhds x] id := by
        filter_upwards [(isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds hx]
          with y hy
        exact hSid y (le_of_lt hy)
      exact (continuousAt_id.congr hev.symm)
    · obtain ⟨q, hq, rfl⟩ := hcol x (by linarith)
      rw [← V.isOpenEmbedding_outCollar.continuousAt_iff]
      have hev : (fun q' : EuclideanHalfSpace 1 × N.carrier =>
          V.outCollar (halfLineMk (ρ (halfLineCoord q'.1)), q'.2)) =ᶠ[nhds q]
            S ∘ V.outCollar := by
        filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
          continuous_const).mem_nhds hq] with q' hq'
        exact (hSC q' hq').symm
      refine ContinuousAt.congr ?_ hev
      refine (V.isOpenEmbedding_outCollar.continuous.comp ?_).continuousAt
      refine (continuous_halfLineMk.comp ?_).prodMk continuous_snd
      exact (continuous_halfLineCoord.comp continuous_fst).max
        (continuous_const.add ((continuous_halfLineCoord.comp continuous_fst).div_const 2))
  -- injectivity
  have hSinj : Function.Injective S := by
    intro z z' hzz
    have h1 : g z = g z' := by
      have h2 := congrArg g hzz
      rw [hgS, hgS] at h2
      have h3 := hρ_inj (b - g z) (b - g z') (by linarith)
      linarith
    by_cases hz : g z ≤ b - 2 * δ
    · rw [hSid z hz, hSid z' (h1 ▸ hz)] at hzz
      exact hzz
    · obtain ⟨q, hq, rfl⟩ := hcol z (by linarith)
      obtain ⟨q', hq', rfl⟩ := hcol z' (by linarith)
      rw [hg q hq, hg q' hq'] at h1
      have h4 : halfLineCoord q.1 = halfLineCoord q'.1 := by linarith
      rw [hSC q hq, hSC q' hq'] at hzz
      have h5 := congrArg Prod.snd (V.injective_outCollar hzz)
      have h6 : q.1 = q'.1 := by rw [← halfLineMk_coord q.1, h4, halfLineMk_coord]
      rw [Prod.ext h6 h5]
  refine ⟨δ, S, hδ, by linarith, ?_, hScont, hSinj, ?_, ?_, ?_, ?_⟩
  · -- the critical values
    intro y hy
    by_contra hlt
    obtain ⟨q, hq, rfl⟩ := hcol y (by linarith)
    exact hcrit₂ q (lt_of_lt_of_le hq hε2) hy
  · -- the image
    apply Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      refine ⟨(hmem _).1, ?_⟩
      rw [hgS]
      linarith [hρ_ge (b - g z) (by linarith [(hmem z).2])]
    · intro w hw
      by_cases hw2 : g w ≤ b - 2 * δ
      · exact ⟨w, hSid w hw2⟩
      · obtain ⟨q, hq, rfl⟩ := hcol w (by linarith)
        have hgq := hg q hq
        have hq1 : δ ≤ halfLineCoord q.1 := by linarith [hw.2]
        have hq2 : halfLineCoord q.1 < 2 * δ := by linarith
        refine ⟨V.outCollar (halfLineMk (2 * (halfLineCoord q.1 - δ)), q.2), ?_⟩
        have h0 : halfLineCoord (halfLineMk (2 * (halfLineCoord q.1 - δ))) =
            2 * (halfLineCoord q.1 - δ) := halfLineCoord_mk_of_nonneg (by linarith)
        rw [hSC _ (by show halfLineCoord (halfLineMk _) < ε; rw [h0]; linarith)]
        show V.outCollar (halfLineMk (ρ (halfLineCoord (halfLineMk _))), q.2) = _
        rw [h0, hρ_of_ge _ (by linarith)]
        have h7 : δ + 2 * (halfLineCoord q.1 - δ) / 2 = halfLineCoord q.1 := by ring
        rw [h7, halfLineMk_coord]
  · -- the level `a`
    intro z
    rw [hgS]
    have hz := hmem z
    constructor
    · intro h1
      have h2 : ρ (b - g z) = b - a := by linarith
      rcases le_total (2 * δ) (b - g z) with h3 | h3
      · rw [hρ_of_le _ h3] at h2
        linarith
      · rw [hρ_of_ge _ h3] at h2
        linarith
    · intro h1
      rw [h1, hρ_of_le _ (by linarith)]
      ring
  · -- the level `b`
    intro z
    rw [hgS]
    have hz := hmem z
    constructor
    · intro h1
      have h2 : ρ (b - g z) = δ := by linarith
      rcases le_total (2 * δ) (b - g z) with h3 | h3
      · rw [hρ_of_le _ h3] at h2
        linarith
      · rw [hρ_of_ge _ h3] at h2
        linarith
    · intro h1
      rw [h1, sub_self, hρ_of_ge _ (by linarith)]
      ring
  · -- a point of the lower part stays in its component
    intro z hz
    have hzF : z ∈ g ⁻¹' Icc a (b - δ) := ⟨(hmem z).1, hz⟩
    by_cases hz2 : g z ≤ b - 2 * δ
    · rw [hSid z hz2]
      exact mem_connectedComponentIn hzF
    · obtain ⟨q, hq, rfl⟩ := hcol z (by linarith)
      have hgq := hg q hq
      have hq1 : δ ≤ halfLineCoord q.1 := by linarith
      have hq2 : halfLineCoord q.1 < 2 * δ := by linarith
      rw [hSC q hq, hρ_of_ge _ hq2.le]
      -- the segment of the collar line from `q` to its image
      set γ : ℝ → V.carrier := fun r => V.outCollar (halfLineMk r, q.2) with hγ
      have hγc : Continuous γ :=
        V.isOpenEmbedding_outCollar.continuous.comp
          (continuous_halfLineMk.prodMk continuous_const)
      have hpre : IsPreconnected (γ '' Icc (halfLineCoord q.1) (δ + halfLineCoord q.1 / 2)) :=
        isPreconnected_Icc.image γ hγc.continuousOn
      have hγq : γ (halfLineCoord q.1) = V.outCollar q := by
        show V.outCollar (halfLineMk (halfLineCoord q.1), q.2) = V.outCollar q
        rw [halfLineMk_coord]
      have hsub : γ '' Icc (halfLineCoord q.1) (δ + halfLineCoord q.1 / 2) ⊆
          g ⁻¹' Icc a (b - δ) := by
        rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩
        refine ⟨(hmem _).1, ?_⟩
        have hr0 : halfLineCoord (halfLineMk r) = r := halfLineCoord_mk_of_nonneg (by linarith)
        show g (V.outCollar (halfLineMk r, q.2)) ≤ b - δ
        rw [hg _ (by show halfLineCoord (halfLineMk r) < ε; rw [hr0]; linarith)]
        show b - halfLineCoord (halfLineMk r) ≤ b - δ
        rw [hr0]
        linarith
      have hmemγ : V.outCollar q ∈ γ '' Icc (halfLineCoord q.1) (δ + halfLineCoord q.1 / 2) :=
        ⟨halfLineCoord q.1, ⟨le_rfl, by linarith⟩, hγq⟩
      exact hpre.subset_connectedComponentIn hmemγ hsub
        ⟨δ + halfLineCoord q.1 / 2, ⟨by linarith, le_rfl⟩, rfl⟩

/-- **Squeezing the top collar keeps the form of a part.**  For a Morse function `g` with values
in `[a, b]` on a two-dimensional bordism `V`, normalised along the collars, there is a level `t`
with `a < t < b`, above all critical values of `g`, such that whenever the part `g⁻¹ [a, t]` is an
elementary cobordism of the form `E` at the point `x`, so is the whole of `V = g⁻¹ [a, b]`: the
strip `g⁻¹ [t, b]` is a collar of the outgoing end and can be squeezed away. -/
theorem IsMorseOn.exists_lt_isElementaryBetween {V : BordismB M N} {g : V.carrier → ℝ} {a b : ℝ}
    (h : IsMorseOn V g a b) :
    ∃ t, a < t ∧ t < b ∧ (∀ y ∈ criticalSet V g, g y < t) ∧
      ∀ (M' N' : ClosedOrientedManifold 1) (E : BordismB M' N') (x : V.carrier),
        IsElementaryBetween V g a t x E → IsElementaryBetween V g a b x E := by
  obtain ⟨δ, S, hδ, haδ, hcrit, hS, hinj, hrange, ha, hb, hcomp⟩ := h.exists_squeeze
  refine ⟨b - δ, by linarith, by linarith, fun y hy => by linarith [hcrit y hy], ?_⟩
  rintro M' N' E x ⟨hx, hform, hcyl⟩
  have hmem := h.apply_mem_Icc
  -- the image of `x` lies in the component of `x`
  have hSx : connectedComponentIn (g ⁻¹' Icc a (b - δ)) (S x) =
      connectedComponentIn (g ⁻¹' Icc a (b - δ)) x :=
    (connectedComponentIn_eq (hcomp x hx.2)).symm
  refine ⟨hmem x, HasFormBetween.of_squeeze hS hinj hrange hmem ha hb ?_, fun y _ hy => ?_⟩
  · unfold HasFormBetween at hform ⊢
    rw [hSx]
    exact hform
  · refine HasFormBetween.of_squeeze hS hinj hrange hmem ha hb (hcyl (S y) ?_ ?_)
    · exact hrange.subset (mem_range_self y)
    · intro hSy
      apply hy
      rw [← hSx, ← hrange, ← image_connectedComponent_eq_of_injective hS hinj] at hSy
      obtain ⟨y', hy', hyy⟩ := hSy
      have huniv : g ⁻¹' Icc a b = univ := eq_univ_of_forall hmem
      rw [huniv, connectedComponentIn_univ, ← hinj hyy]
      exact hy'

end BordismB
