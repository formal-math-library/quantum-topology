/-
The horizontal gluing of bordisms between bordisms is associative.
-/
import Canon.Lemmas.Bordism.Unoriented.GluingAssoc
import Canon.Lemmas.Bordism.Unoriented.TwoGluingUnique
import Canon.Lemmas.Bordism.Unoriented.TwoCollar

/-!
# Associativity of the horizontal gluing

Let `W₁`, `W₂`, `W₃` be bordisms between bordisms, side by side: `W₁` between bordisms from `M`
to `N`, `W₂` between bordisms from `N` to `P`, and `W₃` between bordisms from `P` to `Q`.  Let
`X₁₂` be a horizontal gluing of `W₁` and `W₂`, let `X₂₃` be a horizontal gluing of `W₂` and
`W₃`, and let `Z` be a horizontal gluing of `X₁₂` and `W₃`.  Then `Z` is also a horizontal
gluing of `W₁` and `X₂₃`: the first piece is included through `X₁₂`, and the second by the map
which is the inclusion through `X₁₂` on `W₂` and the inclusion of `W₃` on `W₃`.  The source and
the target of `Z` are presented as the gluings of three bordisms bracketed to the right
(`Unoriented.BordismB.IsGluing.assoc`).

## Main results

* `Unoriented.BordismB.TwoBordism.IsHGluing.exists_assoc`: associativity of horizontal gluings.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

namespace Unoriented

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N P Q : ClosedManifold m}
  {S₁ T₁ : BordismB M N} {S₂ T₂ : BordismB N P} {S₃ T₃ : BordismB P Q}
  {A₁₂ B₁₂ : BordismB M P} {A₂₃ B₂₃ : BordismB N Q} {A B : BordismB M Q}
  {a₁ : S₁.carrier → A₁₂.carrier} {a₂ : S₂.carrier → A₁₂.carrier}
  {b₁ : T₁.carrier → B₁₂.carrier} {b₂ : T₂.carrier → B₁₂.carrier}
  {a₂' : S₂.carrier → A₂₃.carrier} {a₃' : S₃.carrier → A₂₃.carrier}
  {b₂' : T₂.carrier → B₂₃.carrier} {b₃' : T₃.carrier → B₂₃.carrier}
  {α₁₂ : A₁₂.carrier → A.carrier} {α₃ : S₃.carrier → A.carrier}
  {β₁₂ : B₁₂.carrier → B.carrier} {β₃ : T₃.carrier → B.carrier}
  {W₁ : TwoBordism S₁ T₁} {W₂ : TwoBordism S₂ T₂} {W₃ : TwoBordism S₃ T₃}
  {X₁₂ : TwoBordism A₁₂ B₁₂} {X₂₃ : TwoBordism A₂₃ B₂₃} {Z : TwoBordism A B}
  {i₁ : W₁.carrier → X₁₂.carrier} {i₂ : W₂.carrier → X₁₂.carrier}
  {l₂ : W₂.carrier → X₂₃.carrier} {l₃ : W₃.carrier → X₂₃.carrier}
  {k₁₂ : X₁₂.carrier → Z.carrier} {k₃ : W₃.carrier → Z.carrier}

/-- **Associativity of horizontal gluing.**  If `X₁₂` is a horizontal gluing of `W₁` and `W₂`,
`X₂₃` a horizontal gluing of `W₂` and `W₃`, and `Z` a horizontal gluing of `X₁₂` and `W₃`, then
`Z` is also a horizontal gluing of `W₁` and `X₂₃`, the second piece being included by a map `d`
which is `k₁₂ ∘ i₂` on `W₂` and `k₃` on `W₃`.  The source and the target of `Z` are presented
as gluings of the source of `W₁` and the source of `X₂₃`, and of the targets, by the maps of
`Unoriented.BordismB.IsGluing.assoc`. -/
theorem IsHGluing.exists_assoc (h₁₂ : IsHGluing W₁ W₂ X₁₂ a₁ a₂ b₁ b₂ i₁ i₂)
    (h₂₃ : IsHGluing W₂ W₃ X₂₃ a₂' a₃' b₂' b₃' l₂ l₃)
    (h : IsHGluing X₁₂ W₃ Z α₁₂ α₃ β₁₂ β₃ k₁₂ k₃) :
    ∃ d : X₂₃.carrier → Z.carrier, (∀ w, d (l₂ w) = k₁₂ (i₂ w)) ∧ (∀ w, d (l₃ w) = k₃ w) ∧
      IsHGluing W₁ X₂₃ Z (α₁₂ ∘ a₁) (h₂₃.1.1.desc (α₁₂ ∘ a₂) α₃) (β₁₂ ∘ b₁)
        (h₂₃.1.2.desc (β₁₂ ∘ b₂) β₃) (k₁₂ ∘ i₁) d := by
  have hAl := IsGluing.assocMap_left h₁₂.1.1 h₂₃.1.1 h.1.1
  have hAr := IsGluing.assocMap_right h₁₂.1.1 h₂₃.1.1 h.1.1
  have hBl := IsGluing.assocMap_left h₁₂.1.2 h₂₃.1.2 h.1.2
  have hBr := IsGluing.assocMap_right h₁₂.1.2 h₂₃.1.2 h.1.2
  have hA := h₁₂.1.1.assoc h₂₃.1.1 h.1.1
  have hB := h₁₂.1.2.assoc h₂₃.1.2 h.1.2
  have hAcov := h₂₃.1.1.range_union
  have hBcov := h₂₃.1.2.range_union
  have h₂₃' := h₂₃
  obtain ⟨-, ⟨hi₁c, hi₂c⟩, ⟨hi₁i, hi₂i⟩, ⟨hicov, hiiff⟩, hiloc₁, hiloc₂, hibi,
    ⟨εa, hεa, hisrc₁, hisrc₂, hitgt₁, hitgt₂⟩, ⟨εb, hεb, hiin⟩, εc, hεc, hiout⟩ := h₁₂
  obtain ⟨-, ⟨hl₂c, hl₃c⟩, ⟨hl₂i, hl₃i⟩, ⟨hlcov, hliff⟩, hlloc₂, hlloc₃, hlbi,
    ⟨εd, hεd, hlsrc₂, hlsrc₃, hltgt₂, hltgt₃⟩, ⟨εe, hεe, hlin⟩, εf, hεf, hlout⟩ := h₂₃'
  obtain ⟨-, ⟨hk₁₂c, hk₃c⟩, ⟨hk₁₂i, hk₃i⟩, ⟨hkcov, hkiff⟩, hkloc₁₂, hkloc₃, hkbi,
    ⟨εg, hεg, hksrc₁₂, hksrc₃, hktgt₁₂, hktgt₃⟩, ⟨εh, hεh, hkin⟩, εi, hεi, hkout⟩ := h
  -- the sides of the intermediate gluings
  have F₁ : ∀ c : (BordismB.cylinder P).carrier, i₂ (W₂.outCollar (halfLineMk 0, c)) =
      X₁₂.outCollar (halfLineMk 0, c) := fun c => hiout _ (halfLineMk_zero_lt hεc c)
  have F₂ : ∀ c : (BordismB.cylinder N).carrier, l₂ (W₂.inCollar (halfLineMk 0, c)) =
      X₂₃.inCollar (halfLineMk 0, c) := fun c => hlin _ (halfLineMk_zero_lt hεe c)
  -- the first piece does not meet the side over `P` of the first gluing
  have G₁ : ∀ w : W₁.carrier, i₁ w ∉ X₁₂.outCollar '' {p | p.1.1 0 = 0} := by
    intro w hw
    obtain ⟨c, hc⟩ := (mem_image_halfLine_zero_iff X₁₂.outCollar (i₁ w)).1 hw
    rw [← F₁ c] at hc
    obtain ⟨c', -, hc'⟩ := (hiiff _ _).1 hc
    exact W₂.inCollar_ne_outCollar _ _ hc'.symm
  -- a point of the second piece on the side over `P` of the first gluing
  have G₂ : ∀ w : W₂.carrier, i₂ w ∈ X₁₂.outCollar '' {p | p.1.1 0 = 0} →
      w ∈ W₂.outCollar '' {p | p.1.1 0 = 0} := by
    intro w hw
    obtain ⟨c, hc⟩ := (mem_image_halfLine_zero_iff X₁₂.outCollar (i₂ w)).1 hw
    rw [← F₁ c] at hc
    exact (mem_image_halfLine_zero_iff W₂.outCollar w).2 ⟨c, hi₂i hc⟩
  -- the comparison map
  have hcompat : ∀ a b, l₂ a = l₃ b → k₁₂ (i₂ a) = k₃ b := by
    intro a b hab
    obtain ⟨c, rfl, rfl⟩ := (hliff a b).1 hab
    rw [F₁ c]
    exact (hkiff _ _).2 ⟨c, rfl, rfl⟩
  obtain ⟨d, hd₂, hd₃⟩ := exists_comparison_of_range_union (f₁ := fun a => k₁₂ (i₂ a))
    (f₂ := k₃) hlcov hl₂i hl₃i hcompat
  have hdc : Continuous d := by
    refine continuous_iff_isClosed.2 fun C hC => ?_
    have key : d ⁻¹' C = l₂ '' ((fun a => k₁₂ (i₂ a)) ⁻¹' C) ∪ l₃ '' (k₃ ⁻¹' C) := by
      ext x
      have hx : x ∈ range l₂ ∪ range l₃ := hlcov ▸ mem_univ x
      constructor
      · intro hxC
        rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · exact Or.inl ⟨w, by simpa only [mem_preimage, hd₂] using hxC, rfl⟩
        · exact Or.inr ⟨w, by simpa only [mem_preimage, hd₃] using hxC, rfl⟩
      · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        · simpa only [mem_preimage, hd₂] using hw
        · simpa only [mem_preimage, hd₃] using hw
    rw [key]
    exact (hl₂c.isClosedMap _ (hC.preimage (hk₁₂c.comp hi₂c))).union
      (hl₃c.isClosedMap _ (hC.preimage hk₃c))
  have hdi : Injective d := by
    have key : ∀ (w : W₂.carrier) (w' : W₃.carrier), k₁₂ (i₂ w) = k₃ w' → l₂ w = l₃ w' := by
      intro w w' hww
      obtain ⟨c, hc, rfl⟩ := (hkiff _ _).1 hww
      rw [← F₁ c] at hc
      rw [hi₂i hc]
      exact (hliff _ _).2 ⟨c, rfl, rfl⟩
    intro x x' hxx
    have hx : x ∈ range l₂ ∪ range l₃ := hlcov ▸ mem_univ x
    have hx' : x' ∈ range l₂ ∪ range l₃ := hlcov ▸ mem_univ x'
    rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rcases hx' with ⟨w', rfl⟩ | ⟨w', rfl⟩
    · rw [hd₂, hd₂] at hxx
      exact congrArg l₂ (hi₂i (hk₁₂i hxx))
    · rw [hd₂, hd₃] at hxx
      exact key w w' hxx
    · rw [hd₃, hd₂] at hxx
      exact (key w' w hxx.symm).symm
    · rw [hd₃, hd₃] at hxx
      exact congrArg l₃ (hk₃i hxx)
  -- the comparison map at the seam between the middle and the last piece
  have hseam : ∀ c : (BordismB.cylinder P).carrier,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ d
        (l₂ (W₂.outCollar (halfLineMk 0, c))) := by
    intro c
    have hb0 : horizontalBicollar W₂ W₃ l₂ l₃ (0, c) =
        l₂ (W₂.outCollar (halfLineMk 0, c)) := by
      simp [horizontalBicollar]
    rw [← hb0]
    refine isLocalDiffeomorphAt_of_eventually_comp_eq (hlbi c) (hkbi c) ?_
    have hU : {u : ℝ × (BordismB.cylinder P).carrier | -εc < u.1} ∈ 𝓝 ((0 : ℝ), c) :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds (by simpa using hεc)
    filter_upwards [hU] with u hu
    simp only [horizontalBicollar]
    split_ifs with hs
    · rw [hd₂, hiout]
      rw [halfLineMk_coord_eq]
      have hu' : -εc < u.1 := hu
      exact max_lt (by linarith) hεc
    · rw [hd₃]
  refine ⟨d, hd₂, hd₃, ⟨hA, hB⟩, ⟨hk₁₂c.comp hi₁c, hdc⟩, ⟨hk₁₂i.comp hi₁i, hdi⟩, ⟨?_, ?_⟩, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- the two pieces cover
    refine eq_univ_of_forall fun x => ?_
    have hx : x ∈ range k₁₂ ∪ range k₃ := hkcov ▸ mem_univ x
    rcases hx with ⟨x₁₂, rfl⟩ | ⟨w₃, rfl⟩
    · have hx' : x₁₂ ∈ range i₁ ∪ range i₂ := hicov ▸ mem_univ x₁₂
      rcases hx' with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
      · exact Or.inl ⟨w₁, rfl⟩
      · exact Or.inr ⟨l₂ w₂, hd₂ w₂⟩
    · exact Or.inr ⟨l₃ w₃, hd₃ w₃⟩
  · -- the two pieces meet along the side over `N`
    intro w₁ x
    constructor
    · intro hx
      have hx' : x ∈ range l₂ ∪ range l₃ := hlcov ▸ mem_univ x
      rcases hx' with ⟨w₂, rfl⟩ | ⟨w₃, rfl⟩
      · rw [hd₂] at hx
        obtain ⟨c, rfl, rfl⟩ := (hiiff _ _).1 (hk₁₂i hx)
        exact ⟨c, rfl, F₂ c⟩
      · rw [hd₃] at hx
        obtain ⟨c, hc, -⟩ := (hkiff _ _).1 hx
        exact absurd ((mem_image_halfLine_zero_iff X₁₂.outCollar (i₁ w₁)).2 ⟨c, hc⟩) (G₁ w₁)
    · rintro ⟨c, rfl, rfl⟩
      rw [← F₂ c, hd₂]
      exact congrArg k₁₂ ((hiiff _ _).2 ⟨c, rfl, rfl⟩)
  · -- the first piece off its side over `N`
    intro w hw
    exact (hiloc₁ w hw).comp _ _ (hkloc₁₂ (i₁ w) (G₁ w))
  · -- the second piece off its side over `N`
    intro x hx
    have hx' : x ∈ range l₂ ∪ range l₃ := hlcov ▸ mem_univ x
    rcases hx' with ⟨w₂, rfl⟩ | ⟨w₃, rfl⟩
    · have hin : w₂ ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := by
        intro hw
        obtain ⟨c, rfl⟩ := (mem_image_halfLine_zero_iff W₂.inCollar w₂).1 hw
        exact hx ((mem_image_halfLine_zero_iff X₂₃.inCollar _).2 ⟨c, F₂ c⟩)
      by_cases hout : w₂ ∈ W₂.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨c, rfl⟩ := (mem_image_halfLine_zero_iff W₂.outCollar w₂).1 hout
        exact hseam c
      · exact isLocalDiffeomorphAt_of_eventually_comp_eq (hlloc₂ w₂ hout)
          ((hiloc₂ w₂ hin).comp _ _ (hkloc₁₂ (i₂ w₂) fun hw => hout (G₂ w₂ hw)))
          (Filter.Eventually.of_forall hd₂)
    · by_cases hin : w₃ ∈ W₃.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨c, rfl⟩ := (mem_image_halfLine_zero_iff W₃.inCollar w₃).1 hin
        rw [← (hliff _ _).2 ⟨c, rfl, rfl⟩]
        exact hseam c
      · exact isLocalDiffeomorphAt_of_eventually_comp_eq (hlloc₃ w₃ hin) (hkloc₃ w₃ hin)
          (Filter.Eventually.of_forall hd₃)
  · -- the bicollar of the side over `N`
    intro c
    have hk : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ k₁₂
        (horizontalBicollar W₁ W₂ i₁ i₂ ((0 : ℝ), c)) := by
      simp only [horizontalBicollar, le_refl, if_true]
      exact hkloc₁₂ _ (G₁ _)
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq ((hibi c).comp _ _ hk) ?_
    have hU : {u : ℝ × (BordismB.cylinder N).carrier | u.1 < εe} ∈ 𝓝 ((0 : ℝ), c) :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds (by simpa using hεe)
    filter_upwards [hU] with u hu
    simp only [horizontalBicollar, comp_apply]
    split_ifs with hs
    · rfl
    · rw [← hlin, hd₂]
      rw [halfLineMk_coord_eq]
      have hu' : u.1 < εe := hu
      exact max_lt hu' hεe
  · -- the collars of the source and of the target
    refine ⟨min εa (min εd εg), lt_min hεa (lt_min hεd hεg), fun p hp => ?_, fun p hp => ?_,
      fun p hp => ?_, fun p hp => ?_⟩
    · have hp₁ : p.1.1 0 < εa := lt_of_lt_of_le hp (min_le_left _ _)
      have hp₃ : p.1.1 0 < εg :=
        lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
      simp only [comp_apply]
      rw [hisrc₁ p hp₁, hksrc₁₂ (p.1, a₁ p.2) hp₃]
    · have hp₁ : p.1.1 0 < εa := lt_of_lt_of_le hp (min_le_left _ _)
      have hp₂ : p.1.1 0 < εd :=
        lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))
      have hp₃ : p.1.1 0 < εg :=
        lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
      have hc : p.2 ∈ range a₂' ∪ range a₃' := hAcov.symm ▸ mem_univ p.2
      obtain ⟨t, c⟩ := p
      rcases hc with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · rw [← hlsrc₂ (t, s) hp₂, hd₂, hisrc₂ (t, s) hp₁, hksrc₁₂ (t, a₂ s) hp₃, hAl]
      · rw [← hlsrc₃ (t, s) hp₂, hd₃, hksrc₃ (t, s) hp₃, hAr]
    · have hp₁ : p.1.1 0 < εa := lt_of_lt_of_le hp (min_le_left _ _)
      have hp₃ : p.1.1 0 < εg :=
        lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
      simp only [comp_apply]
      rw [hitgt₁ p hp₁, hktgt₁₂ (p.1, b₁ p.2) hp₃]
    · have hp₁ : p.1.1 0 < εa := lt_of_lt_of_le hp (min_le_left _ _)
      have hp₂ : p.1.1 0 < εd :=
        lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))
      have hp₃ : p.1.1 0 < εg :=
        lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
      have hc : p.2 ∈ range b₂' ∪ range b₃' := hBcov.symm ▸ mem_univ p.2
      obtain ⟨t, c⟩ := p
      rcases hc with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · rw [← hltgt₂ (t, s) hp₂, hd₂, hitgt₂ (t, s) hp₁, hktgt₁₂ (t, b₂ s) hp₃, hBl]
      · rw [← hltgt₃ (t, s) hp₂, hd₃, hktgt₃ (t, s) hp₃, hBr]
  · -- the collar of the side over `M`
    refine ⟨min εb εh, lt_min hεb hεh, fun p hp => ?_⟩
    rw [comp_apply, hiin p (lt_of_lt_of_le hp (min_le_left _ _)),
      hkin p (lt_of_lt_of_le hp (min_le_right _ _))]
  · -- the collar of the side over `Q`
    refine ⟨min εf εi, lt_min hεf hεi, fun p hp => ?_⟩
    rw [← hlout p (lt_of_lt_of_le hp (min_le_left _ _)), hd₃,
      hkout p (lt_of_lt_of_le hp (min_le_right _ _))]

end TwoBordism

end BordismB

end

end Unoriented
