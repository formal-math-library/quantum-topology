/-
The vertical composite does not depend on the identification of two stacked segments with one.
-/
import Canon.Lemmas.Bordism.Unoriented.SegmentTransition
import Canon.Lemmas.Bordism.Unoriented.TwoSideTwist
import Canon.Lemmas.Bordism.Unoriented.TwoVGlue

/-!
# Vertical composition does not depend on the identification of the segments

The vertical composition of classes of bordisms between bordisms is defined for a pair of maps
`k₁`, `k₂` of the segment `[0, 1]` which identifies two stacked segments with one.  This file
proves that the composite is the same for every such pair.

Let `X` and `Y` be vertical gluings of the same bordisms `W₁` and `W₂`, for two pairs `k₁`, `k₂`
and `k₁'`, `k₂'`.  The map `X → Y` which respects the two pieces is a diffeomorphism, and it
respects the collars of the source and of the target; on the sides it differs from the collars
of `Y` by the map `(u, x) ↦ (ℓ u, x)` of the cylinders, where `ℓ ∘ k₁' = k₁` and
`ℓ ∘ k₂' = k₂`.  A diffeomorphism of `Y` supported near the sides undoes this
(`Unoriented.BordismB.TwoBordism.exists_inTwist`), so `X` and `Y` are equivalent.

## Main results

* `Unoriented.BordismB.TwoBordism.IsVGluing.exists_diffeomorph_of_segments`: the diffeomorphism
  `X → Y`, as the map which respects the pieces followed by two diffeomorphisms of `Y` supported
  in the collars of the sides.
* `Unoriented.BordismB.TwoBordism.IsVGluing.equiv_of_segments`: the two gluings are equivalent.
* `Unoriented.BordismB.TwoBordism.Class.IsVComp.of_segments`,
  `Unoriented.BordismB.TwoBordism.Class.isVComp_iff_of_isGluing`: the vertical composite of two
  classes is the same for all identifications of the segments.
-/

open scoped Manifold ContDiff
open Set Function Manifold

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- The maps `(u, x) ↦ (k u, x)` of the cylinder compose as the maps of the segment do. -/
theorem cylinderMap_cylinderMap (A : ClosedManifold m) (ℓ k : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
    (c : (cylinder A).carrier) :
    cylinderMap A ℓ (cylinderMap A k c) = cylinderMap A (ℓ ∘ k) c := by
  unfold cylinderMap
  rw [Diffeomorph.apply_symm_apply]
  rfl

namespace TwoBordism

variable {S T U : BordismB M N} {k₁ k₂ k₁' k₂' : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
  {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {X Y : TwoBordism S U}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {i₁ : W₁.carrier → Y.carrier} {i₂ : W₂.carrier → Y.carrier}

/-- Two vertical gluings of the same bordisms, for any two identifications of the segments, are
compared by a diffeomorphism which respects the two pieces. -/
theorem IsVGluing.exists_diffeomorph_comparison (h : IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂)
    (h' : IsVGluing k₁' k₂' W₁ W₂ Y i₁ i₂) :
    ∃ ψ : X.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Y.carrier,
      (∀ w, ψ (j₁ w) = i₁ w) ∧ ∀ w, ψ (j₂ w) = i₂ w := by
  obtain ⟨-, ⟨hj₁i, hj₂i⟩, ⟨hcov, hiff⟩, hloc₁, hloc₂, hbi, -⟩ := h
  obtain ⟨-, ⟨hi₁i, hi₂i⟩, ⟨hcov', hiff'⟩, hloc₁', hloc₂', hbi', -⟩ := h'
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_comparison_of_range_union (f₁ := i₁) (f₂ := i₂) hcov hj₁i hj₂i
    (fun a b hab => (hiff' a b).2 ((hiff a b).1 hab))
  obtain ⟨ψ', hψ'₁, hψ'₂⟩ := exists_comparison_of_range_union (f₁ := j₁) (f₂ := j₂) hcov' hi₁i
    hi₂i (fun a b hab => (hiff a b).2 ((hiff' a b).1 hab))
  have hbij : Bijective ψ :=
    bijective_of_comparison (_root_.Equiv.refl _) (_root_.Equiv.refl _) hcov hcov' hψ₁ hψ₂ hψ'₁
      hψ'₂
  have hseam : ∀ q : T.carrier,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ ψ
        (j₁ (W₁.targetCollar (halfLineMk 0, q))) := by
    intro q
    have hb0 : verticalBicollar W₁ W₂ j₁ j₂ (0, q) = j₁ (W₁.targetCollar (halfLineMk 0, q)) := by
      simp [verticalBicollar]
    rw [← hb0]
    refine isLocalDiffeomorphAt_of_eventually_comp_eq (hbi q) (hbi' q)
      (Filter.Eventually.of_forall fun p => ?_)
    simp only [verticalBicollar]
    split_ifs
    · exact hψ₁ _
    · exact hψ₂ _
  have hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ ψ := by
    intro x
    have hx : x ∈ range j₁ ∪ range j₂ := hcov ▸ mem_univ x
    rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ W₁.targetCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨q, rfl⟩ := (mem_image_halfLine_zero_iff W₁.targetCollar w).1 hw
        exact hseam q
      · exact isLocalDiffeomorphAt_of_eventually_comp_eq (hloc₁ w hw) (hloc₁' w hw)
          (Filter.Eventually.of_forall hψ₁)
    · by_cases hw : w ∈ W₂.sourceCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨q, rfl⟩ := (mem_image_halfLine_zero_iff W₂.sourceCollar w).1 hw
        rw [← (hiff _ _).2 ⟨q, rfl, rfl⟩]
        exact hseam q
      · exact isLocalDiffeomorphAt_of_eventually_comp_eq (hloc₂ w hw) (hloc₂' w hw)
          (Filter.Eventually.of_forall hψ₂)
  exact ⟨hloc.diffeomorphOfBijective hbij, hψ₁, hψ₂⟩

/-- A diffeomorphism of `Y` which respects the collars of the source, of the target and of the
side over `N`, and which turns the identification `k₁'`, `k₂'` of the segments of the side over
`M` into the identification `k₁`, `k₂`; it fixes every point outside the part of the collar of
the side over `M` below some level `r`. -/
theorem exists_inTwist_of_isGluing (Y : TwoBordism S U)
    (hk : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁) (cylinderMap M k₂))
    (hk' : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁') (cylinderMap M k₂')) :
    ∃ (e : Y.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Y.carrier)
      (ε : ℝ), 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
        e (Y.sourceCollar p) = Y.sourceCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × U.carrier, p.1.1 0 < ε →
        e (Y.targetCollar p) = Y.targetCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
        e (Y.inCollar (p.1, cylinderMap M k₁' p.2)) = Y.inCollar (p.1, cylinderMap M k₁ p.2)) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
        e (Y.inCollar (p.1, cylinderMap M k₂' p.2)) = Y.inCollar (p.1, cylinderMap M k₂ p.2)) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier,
        e (Y.outCollar p) = Y.outCollar p) ∧
      ∃ r : ℝ, ∀ y, y ∉ Y.inCollar '' {q | halfLineCoord q.1 ≤ r} → e y = y := by
  rcases isEmpty_or_nonempty M.carrier with hM | hM
  · have hcyl : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, False := fun p =>
      hM.false (cylinderDiffeomorph M p.2).2
    exact ⟨Diffeomorph.refl _ _ _, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl,
      fun p _ => (hcyl p).elim, fun p _ => (hcyl p).elim, fun _ => rfl, 0, fun _ _ => rfl⟩
  · obtain ⟨L, ℓ, δ, hL, hL', hδ, h0, h1, hℓ, hℓ₁, hℓ₂⟩ := exists_segment_transition hk hk'
    obtain ⟨e, ε, hε, hs, ht, hin, hout, hoff⟩ := Y.exists_inTwist hL hL' hδ h0 h1 hℓ
    refine ⟨e, ε, hε, hs, ht, fun p hp => ?_, fun p hp => ?_, hout, hoff⟩
    · rw [hin (p.1, cylinderMap M k₁' p.2) hp, cylinderMap_cylinderMap,
        show ℓ ∘ k₁' = k₁ from funext hℓ₁]
    · rw [hin (p.1, cylinderMap M k₂' p.2) hp, cylinderMap_cylinderMap,
        show ℓ ∘ k₂' = k₂ from funext hℓ₂]

/-- A diffeomorphism of `Y` which respects the collars of the source, of the target and of the
side over `M`, and which turns the identification `k₁'`, `k₂'` of the segments of the side over
`N` into the identification `k₁`, `k₂`; it fixes every point outside the part of the collar of
the side over `N` below some level `r`. -/
theorem exists_outTwist_of_isGluing (Y : TwoBordism S U)
    (hk : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
      (cylinderMap N k₁) (cylinderMap N k₂))
    (hk' : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
      (cylinderMap N k₁') (cylinderMap N k₂')) :
    ∃ (e : Y.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Y.carrier)
      (ε : ℝ), 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
        e (Y.sourceCollar p) = Y.sourceCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × U.carrier, p.1.1 0 < ε →
        e (Y.targetCollar p) = Y.targetCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier,
        e (Y.inCollar p) = Y.inCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
        e (Y.outCollar (p.1, cylinderMap N k₁' p.2)) =
          Y.outCollar (p.1, cylinderMap N k₁ p.2)) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
        e (Y.outCollar (p.1, cylinderMap N k₂' p.2)) =
          Y.outCollar (p.1, cylinderMap N k₂ p.2)) ∧
      ∃ r : ℝ, ∀ y, y ∉ Y.outCollar '' {q | halfLineCoord q.1 ≤ r} → e y = y := by
  rcases isEmpty_or_nonempty N.carrier with hN | hN
  · have hcyl : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, False := fun p =>
      hN.false (cylinderDiffeomorph N p.2).2
    exact ⟨Diffeomorph.refl _ _ _, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
      fun p _ => (hcyl p).elim, fun p _ => (hcyl p).elim, 0, fun _ _ => rfl⟩
  · obtain ⟨L, ℓ, δ, hL, hL', hδ, h0, h1, hℓ, hℓ₁, hℓ₂⟩ := exists_segment_transition hk hk'
    obtain ⟨e, ε, hε, hs, ht, hin, hout, hoff⟩ := Y.exists_outTwist hL hL' hδ h0 h1 hℓ
    refine ⟨e, ε, hε, hs, ht, hin, fun p hp => ?_, fun p hp => ?_, hoff⟩
    · rw [hout (p.1, cylinderMap N k₁' p.2) hp, cylinderMap_cylinderMap,
        show ℓ ∘ k₁' = k₁ from funext hℓ₁]
    · rw [hout (p.1, cylinderMap N k₂' p.2) hp, cylinderMap_cylinderMap,
        show ℓ ∘ k₂' = k₂ from funext hℓ₂]

/-- **The comparison of two vertical gluings for two identifications of the segments.**  If `X`
is a vertical gluing of `W₁` and `W₂` for the pair `k₁`, `k₂`, and `Y` is one for the pair `k₁'`,
`k₂'`, there are a diffeomorphism `ψ : X → Y` which respects the two pieces and diffeomorphisms
`a`, `b` of `Y`, which fix every point outside the parts of the collars of the sides over `M`
and over `N` below some level `r`, such that `b ∘ a ∘ ψ` respects the four collars near the
boundary. -/
theorem IsVGluing.exists_diffeomorph_of_segments (h : IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂)
    (h' : IsVGluing k₁' k₂' W₁ W₂ Y i₁ i₂) :
    ∃ (ψ : X.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Y.carrier)
      (a b : Y.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Y.carrier)
      (r ε : ℝ), ((∀ w, ψ (j₁ w) = i₁ w) ∧ ∀ w, ψ (j₂ w) = i₂ w) ∧
      ((∀ y, y ∉ Y.inCollar '' {q | halfLineCoord q.1 ≤ r} → a y = y) ∧
        ∀ y, y ∉ Y.outCollar '' {q | halfLineCoord q.1 ≤ r} → b y = y) ∧
      0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
        b (a (ψ (X.sourceCollar p))) = Y.sourceCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × U.carrier, p.1.1 0 < ε →
        b (a (ψ (X.targetCollar p))) = Y.targetCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
        b (a (ψ (X.inCollar p))) = Y.inCollar p) ∧
      ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
        b (a (ψ (X.outCollar p))) = Y.outCollar p := by
  obtain ⟨ψ, hψ₁, hψ₂⟩ := h.exists_diffeomorph_comparison h'
  obtain ⟨-, -, -, -, -, -, ⟨εs, hεs, hsrc⟩, ⟨εt, hεt, htgt⟩, hkM, hkN, εc, hεc, hin₁, hin₂,
    hout₁, hout₂⟩ := h
  obtain ⟨-, -, -, -, -, -, ⟨εs', hεs', hsrc'⟩, ⟨εt', hεt', htgt'⟩, hkM', hkN', εc', hεc', hin₁',
    hin₂', hout₁', hout₂'⟩ := h'
  obtain ⟨a, εa, hεa, has, hat, hain₁, hain₂, haout, ra, haoff⟩ :=
    exists_inTwist_of_isGluing Y hkM hkM'
  obtain ⟨b, εb, hεb, hbs, hbt, hbin, hbout₁, hbout₂, rb, hboff⟩ :=
    exists_outTwist_of_isGluing Y hkN hkN'
  refine ⟨ψ, a, b, max ra rb,
    min (min (min εs εs') (min εt εt')) (min (min εc εc') (min εa εb)), ⟨hψ₁, hψ₂⟩,
    ⟨fun y hy => haoff y fun ⟨q, hq, hqy⟩ => hy ⟨q, (le_max_of_le_left hq : _ ≤ max ra rb), hqy⟩,
      fun y hy => hboff y fun ⟨q, hq, hqy⟩ =>
        hy ⟨q, (le_max_of_le_right hq : _ ≤ max ra rb), hqy⟩⟩,
    lt_min (lt_min (lt_min hεs hεs') (lt_min hεt hεt')) (lt_min (lt_min hεc hεc') (lt_min hεa hεb)),
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have hp1 : p.1.1 0 < εs := lt_of_lt_of_le hp
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hp2 : p.1.1 0 < εs' := lt_of_lt_of_le hp
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hp3 : p.1.1 0 < εa := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hp4 : p.1.1 0 < εb := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    show b (a (ψ (X.sourceCollar p))) = Y.sourceCollar p
    rw [← hsrc p hp1, hψ₁, hsrc' p hp2, has p hp3, hbs p hp4]
  · have hp1 : p.1.1 0 < εt := lt_of_lt_of_le hp
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hp2 : p.1.1 0 < εt' := lt_of_lt_of_le hp
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hp3 : p.1.1 0 < εa := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hp4 : p.1.1 0 < εb := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    show b (a (ψ (X.targetCollar p))) = Y.targetCollar p
    rw [← htgt p hp1, hψ₂, htgt' p hp2, hat p hp3, hbt p hp4]
  · have hp1 : p.1.1 0 < εc := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hp2 : p.1.1 0 < εc' := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hp3 : p.1.1 0 < εa := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    show b (a (ψ (X.inCollar p))) = Y.inCollar p
    have hc : p.2 ∈ range (cylinderMap M k₁) ∪ range (cylinderMap M k₂) :=
      hkM.range_union ▸ mem_univ p.2
    rcases hc with ⟨c, hc⟩ | ⟨c, hc⟩
    · have e := hin₁ (p.1, c) hp1
      have e' := hin₁' (p.1, c) hp2
      have e'' := hain₁ (p.1, c) hp3
      simp only [hc] at e e''
      rw [← e, hψ₁, e', e'', hbin]
    · have e := hin₂ (p.1, c) hp1
      have e' := hin₂' (p.1, c) hp2
      have e'' := hain₂ (p.1, c) hp3
      simp only [hc] at e e''
      rw [← e, hψ₂, e', e'', hbin]
  · have hp1 : p.1.1 0 < εc := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hp2 : p.1.1 0 < εc' := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hp4 : p.1.1 0 < εb := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    show b (a (ψ (X.outCollar p))) = Y.outCollar p
    have hc : p.2 ∈ range (cylinderMap N k₁) ∪ range (cylinderMap N k₂) :=
      hkN.range_union ▸ mem_univ p.2
    rcases hc with ⟨c, hc⟩ | ⟨c, hc⟩
    · have e := hout₁ (p.1, c) hp1
      have e' := hout₁' (p.1, c) hp2
      have e'' := hbout₁ (p.1, c) hp4
      simp only [hc] at e e''
      rw [← e, hψ₁, e', haout, e'']
    · have e := hout₂ (p.1, c) hp1
      have e' := hout₂' (p.1, c) hp2
      have e'' := hbout₂ (p.1, c) hp4
      simp only [hc] at e e''
      rw [← e, hψ₂, e', haout, e'']

/-- **Vertical gluings for two identifications of the segments are equivalent.**  If `X` is a
vertical gluing of `W₁` and `W₂` for the pair `k₁`, `k₂`, and `Y` is one for the pair `k₁'`,
`k₂'`, then `X` and `Y` are equivalent bordisms. -/
theorem IsVGluing.equiv_of_segments (h : IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂)
    (h' : IsVGluing k₁' k₂' W₁ W₂ Y i₁ i₂) : X.Equiv Y := by
  obtain ⟨ψ, a, b, r, ε, -, -, hε, hs, ht, hin, hout⟩ := h.exists_diffeomorph_of_segments h'
  exact ⟨(ψ.trans a).trans b, ε, hε, hs, ht, hin, hout⟩

/-- A vertical composite for one identification of the segments is the vertical composite for
every other one: if `h` is the composite of `f` and `g` for the pair `k₁`, `k₂`, and the pair
`k₁'`, `k₂'` presents the cylinders over `M` and over `N` as gluings of two copies of themselves,
then `h` is the composite of `f` and `g` for `k₁'`, `k₂'`. -/
theorem Class.IsVComp.of_segments {f : Class S T} {g : Class T U} {h : Class S U}
    (H : Class.IsVComp k₁ k₂ f g h)
    (hM' : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁') (cylinderMap M k₂'))
    (hN' : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
      (cylinderMap N k₁') (cylinderMap N k₂')) : Class.IsVComp k₁' k₂' f g h := by
  obtain ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, rfl, hX⟩ := H
  obtain ⟨Y, i₁, i₂, hY⟩ := exists_isVGluing hM' hN' W₁ W₂
  exact ⟨W₁, W₂, Y, i₁, i₂, rfl, rfl, Class.mk_eq_mk_iff.2 (hY.equiv_of_segments hX), hY⟩

/-- **The vertical composite does not depend on the identification of the segments.**  If both
pairs `k₁`, `k₂` and `k₁'`, `k₂'` present the cylinders over `M` and over `N` as gluings of two
copies of themselves, a class is the vertical composite of two classes for the first pair
exactly when it is for the second. -/
theorem Class.isVComp_iff_of_isGluing
    (hM : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁) (cylinderMap M k₂))
    (hN : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
      (cylinderMap N k₁) (cylinderMap N k₂))
    (hM' : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁') (cylinderMap M k₂'))
    (hN' : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
      (cylinderMap N k₁') (cylinderMap N k₂'))
    (f : Class S T) (g : Class T U) (h : Class S U) :
    Class.IsVComp k₁ k₂ f g h ↔ Class.IsVComp k₁' k₂' f g h :=
  ⟨fun H => H.of_segments hM' hN', fun H => H.of_segments hM hN⟩

end TwoBordism

end BordismB

end

end Unoriented
