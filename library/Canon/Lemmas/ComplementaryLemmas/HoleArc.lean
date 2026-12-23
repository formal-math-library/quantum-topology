/-
Arcs between holes as embedded lines.
-/
import Canon.Skein.Teichmuller.Higher.Lamination
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Arcs between holes as embedded lines

An arc between two holes of a punctured surface is the image of a closed embedding of the real line.
-/

open Set Topology

namespace ComplementaryLemmas

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {Sp : PuncturedSurface 𝓜 F}

theorem exists_isClosedEmbedding_of_isHoleArc {C : Set Sp.carrier} (hC : Sp.IsHoleArc C) :
    ∃ b : ℝ → Sp.carrier, IsClosedEmbedding b ∧ range b = C := by
  have := Sp.t2Space
  obtain ⟨a, hp, ha, hr⟩ := hC
  have h01 : ∀ s : ℝ, unitInterval.sigmoid s ≠ 0 ∧ unitInterval.sigmoid s ≠ 1 := fun s => by
    have h : unitInterval.sigmoid s ∈ Ioo 0 1 := unitInterval.range_sigmoid ▸ mem_range_self s
    exact ⟨h.1.ne', h.2.ne⟩
  have hb : ∀ s : ℝ, a (unitInterval.sigmoid s) ∈ Sp.carrier := fun s h =>
    ((hp _).1 h).elim (h01 s).1 (h01 s).2
  have ho : IsOpenEmbedding unitInterval.sigmoid :=
    ⟨isEmbedding_sigmoid, unitInterval.range_sigmoid ▸ isOpen_Ioo⟩
  have hex : ∀ t, a t ∈ Sp.carrier → ∃ s, unitInterval.sigmoid s = t := fun t ht => by
    have h : t ∈ Ioo 0 1 := ⟨unitInterval.pos_iff_ne_zero.2 fun h => ht ((hp t).2 (Or.inl h)),
      unitInterval.lt_one_iff_ne_one.2 fun h => ht ((hp t).2 (Or.inr h))⟩
    rwa [← unitInterval.range_sigmoid] at h
  refine ⟨fun s => ⟨a (unitInterval.sigmoid s), hb s⟩, .of_continuous_injective_isClosedMap
    ((a.continuous.comp ho.continuous).subtype_mk _) (fun s t h => ?_) fun A hA => ?_, ?_⟩
  · exact ho.injective ((ha _ _ (congrArg Subtype.val h)).resolve_right (hb s))
  · have h1 : IsClosed (unitInterval.sigmoid '' Aᶜ)ᶜ :=
      (ho.isOpenMap _ hA.isOpen_compl).isClosed_compl
    have h2 := (h1.isCompact.image a.continuous).isClosed.preimage
      (continuous_subtype_val (p := (· ∈ Sp.carrier)))
    convert h2 using 1
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, fun ⟨t, ht, h⟩ => ht (ho.injective h ▸ hs), rfl⟩
    · rintro ⟨t, ht, h⟩
      obtain ⟨s, rfl⟩ := hex t (h ▸ x.2)
      exact ⟨s, not_not.1 fun hs => ht ⟨s, hs, rfl⟩, Subtype.ext h⟩
  · refine Subtype.val_injective.image_injective (hr ▸ ?_)
    ext x
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨⟨_, rfl⟩, hb s⟩
    · rintro ⟨⟨t, rfl⟩, h⟩
      obtain ⟨s, rfl⟩ := hex t h
      exact ⟨_, ⟨s, rfl⟩, rfl⟩

end ComplementaryLemmas
