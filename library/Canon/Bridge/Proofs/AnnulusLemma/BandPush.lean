/-
Pushing out of the middle of a band whose core is left out.
-/
import Canon.Topology.UniversalCover
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Pushing out of the middle of a band

When a region contains a band less its core, it is pushed along the band out of the middle half of
the band. The push lifts to a covering: each point over the region is joined there to one over the
region outside that half, and two such are joined outside it when they are joined at all.

## Main results

* `AnnulusLemma.exists_band_push`: the points outside the middle of the band.
-/

open Set Topology Function

noncomputable section

namespace AnnulusLemma

variable {M T : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace T] {p : T → M}

/-- The push of a height: heights above one half stay, the others move away from zero. -/
theorem continuousAt_push {l t : ℝ} (ht : t ≠ 0) :
    ContinuousAt (fun z : ℝ × ℝ => if 0 < z.2 then max z.2 (z.1 / 2) else min z.2 (-z.1 / 2))
      (l, t) := by
  rcases ht.lt_or_gt with ht | ht
  · refine (by fun_prop : ContinuousAt (fun z : ℝ × ℝ => min z.2 (-z.1 / 2)) (l, t)).congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (Iio_mem_nhds ht)] with z hz
    rw [if_neg (not_lt.2 (le_of_lt (show z.2 < 0 from hz)))]
  · refine (by fun_prop : ContinuousAt (fun z : ℝ × ℝ => max z.2 (z.1 / 2)) (l, t)).congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (Ioi_mem_nhds ht)] with z hz
    rw [if_pos (show 0 < z.2 from hz)]

/-- **The push out of the middle of a band.** -/
theorem exists_band_push (hp : IsCoveringMap p) {η : Circle × ℝ → M} (hη : IsEmbedding η)
    {D : Set M} (hband : ∀ z, η z ∈ D ↔ z.2 ≠ 0)
    (hηo : IsOpen (Subtype.val ⁻¹' range η : Set D)) :
    (∀ x, p x ∈ D → ∃ x', p x' ∈ D \ η '' {z | |z.2| < 1 / 2} ∧ JoinedIn (p ⁻¹' D) x x') ∧
      ∀ x x', p x ∈ D \ η '' {z | |z.2| < 1 / 2} → p x' ∈ D \ η '' {z | |z.2| < 1 / 2} →
        JoinedIn (p ⁻¹' D) x x' → JoinedIn (p ⁻¹' (D \ η '' {z | |z.2| < 1 / 2})) x x' := by
  classical
  set O := η '' {z | |z.2| < 1 / 2} with hO
  let g : ℝ × ℝ → ℝ := fun z => if 0 < z.2 then max z.2 (z.1 / 2) else min z.2 (-z.1 / 2)
  have hg0 : ∀ t : ℝ, g (0, t) = t := fun t => by
    simp only [g]
    split_ifs with ht
    · simp [ht.le]
    · simp [not_lt.1 ht]
  have hgne : ∀ l : unitInterval, ∀ t : ℝ, t ≠ 0 → g (l, t) ≠ 0 := fun l t ht => by
    simp only [g]
    split_ifs with h
    · exact ((lt_max_iff.2 (Or.inl h))).ne'
    · exact ((min_lt_iff.2 (Or.inl (lt_of_le_of_ne (not_lt.1 h) ht)))).ne
  have hgfix : ∀ l : unitInterval, ∀ t : ℝ, 1 / 2 ≤ |t| → g (l, t) = t := fun l t ht => by
    simp only [g]
    split_ifs with h
    · rw [abs_of_pos h] at ht
      exact max_eq_left (by linarith [l.2.2])
    · rw [abs_of_nonpos (not_lt.1 h)] at ht
      exact min_eq_left (by linarith [l.2.2])
  have hg1 : ∀ t : ℝ, 1 / 2 ≤ |g (1, t)| := fun t => by
    simp only [g]
    split_ifs with h
    · rw [abs_of_pos (lt_max_iff.2 (Or.inl h))]
      exact le_max_right _ _
    · rw [abs_of_neg (min_lt_iff.2 (Or.inr (by norm_num)))]
      linarith [min_le_right t (-1 / 2 : ℝ)]
  -- the homotopy below
  let P : unitInterval × D → M := fun z => if h : z.2.1 ∈ range η then
    η (h.choose.1, g (z.1, h.choose.2)) else z.2.1
  have hPη : ∀ (l : unitInterval) (d : D) (c : Circle × ℝ), η c = d.1 →
      P (l, d) = η (c.1, g (l, c.2)) := fun l d c hc => by
    have h : d.1 ∈ range η := ⟨c, hc⟩
    simp only [P, dif_pos h]
    rw [hη.injective (h.choose_spec.trans hc.symm)]
  have hPout : ∀ (l : unitInterval) (d : D), d.1 ∉ η '' {z | |z.2| ≤ 1 / 2} → P (l, d) = d.1 :=
    fun l d hd => by
      by_cases h : d.1 ∈ range η
      · obtain ⟨c, hc⟩ := h
        rw [hPη l d c hc, hgfix l c.2 (le_of_lt (not_le.1 fun h' => hd ⟨c, h', hc⟩)), ← hc]
      · simp only [P, dif_neg h]
  have hmem : ∀ z : unitInterval × D, P z ∈ D := by
    rintro ⟨l, d⟩
    by_cases h : d.1 ∈ range η
    · obtain ⟨c, hc⟩ := h
      rw [hPη l d c hc, hband]
      exact hgne l _ ((hband c).1 (hc.symm ▸ d.2))
    · rw [hPout l d fun e => h (image_subset_range _ _ e)]
      exact d.2
  have hclosed : IsClosed (η '' {z | |z.2| ≤ 1 / 2}) := by
    have e : {z : Circle × ℝ | |z.2| ≤ 1 / 2} = univ ×ˢ Icc (-(1 / 2)) (1 / 2) := by
      ext z; simp [abs_le]
    rw [e]
    exact ((isCompact_univ.prod isCompact_Icc).image hη.continuous).isClosed
  have hP : Continuous P := by
    refine continuous_iff_continuousAt.2 fun ⟨l, d⟩ => ?_
    by_cases h : d.1 ∈ range η
    · let Ω : Set D := Subtype.val ⁻¹' range η
      have hc : ContinuousOn P (univ ×ˢ Ω) := by
        rw [continuousOn_iff_continuous_domRestrict]
        let inv : ↥(univ ×ˢ Ω : Set (unitInterval × D)) → Circle × ℝ := fun z =>
          hη.toHomeomorph.symm ⟨z.1.2.1, z.2.2⟩
        have hinvc : Continuous inv := by fun_prop
        have hinv : ∀ z, η (inv z) = z.1.2.1 := fun z =>
          congrArg Subtype.val (hη.toHomeomorph.apply_symm_apply ⟨z.1.2.1, z.2.2⟩)
        have : (fun z : ↥(univ ×ˢ Ω : Set (unitInterval × D)) => P z.1) =
            fun z => η ((inv z).1, g ((z.1.1 : ℝ), (inv z).2)) :=
          funext fun z => hPη _ _ _ (hinv z)
        show Continuous fun z : ↥(univ ×ˢ Ω : Set (unitInterval × D)) => P z.1
        rw [this]
        refine hη.continuous.comp (hinvc.fst.prodMk (continuous_iff_continuousAt.2 fun z => ?_))
        exact ContinuousAt.comp (g := fun z : ℝ × ℝ => g z)
          (f := fun z => ((z.1.1 : ℝ), (inv z).2)) (x := z)
          (continuousAt_push ((hband (inv z)).1 ((hinv z).symm ▸ z.1.2.2)))
          (by fun_prop : Continuous fun z : ↥(univ ×ˢ Ω : Set (unitInterval × D)) =>
            ((z.1.1 : ℝ), (inv z).2)).continuousAt
      exact hc.continuousAt ((isOpen_univ.prod hηo).mem_nhds ⟨trivial, h⟩)
    · refine (continuous_subtype_val.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
        (hclosed.isOpen_compl.mem_nhds fun e => h (image_subset_range _ _ e))] with z hz
      exact (hPout z.1 z.2 hz).symm
  -- its lift
  let H : C(unitInterval × (p ⁻¹' D), M) :=
    ⟨fun z => P (z.1, ⟨p z.2.1, z.2.2⟩), by have := hp.continuous; fun_prop⟩
  let ι : C(p ⁻¹' D, T) := ⟨Subtype.val, continuous_subtype_val⟩
  have hH0 : ∀ a, H (0, a) = p (ι a) := fun a => by
    by_cases h : p a.1 ∈ range η
    · obtain ⟨c, hc⟩ := h
      show P (0, _) = _
      rw [hPη 0 ⟨p a.1, a.2⟩ c hc, show ((0 : unitInterval) : ℝ) = 0 from rfl, hg0]
      exact hc
    · exact hPout 0 ⟨p a.1, a.2⟩ fun e => h (image_subset_range _ _ e)
  set F := hp.liftHomotopy H ι hH0
  have hF : ∀ z, p (F z) = H z := fun z => congrFun (hp.liftHomotopy_lifts H ι hH0) z
  have hend : ∀ a, p (F (1, a)) ∈ D \ O := fun a => by
    refine ⟨hF _ ▸ hmem _, ?_⟩
    rintro ⟨c, hc, he⟩
    by_cases h : p a.1 ∈ range η
    · obtain ⟨c', hc'⟩ := h
      rw [hF, show H (1, a) = _ from hPη 1 ⟨p a.1, a.2⟩ c' hc'] at he
      rw [hη.injective he] at hc
      exact absurd hc (not_lt.2 (hg1 c'.2))
    · rw [hF, show H (1, a) = _ from hPout 1 ⟨p a.1, a.2⟩ fun e => h (image_subset_range _ _ e)]
        at he
      exact h ⟨c, he⟩
  have hfix : ∀ a, p a.1 ∈ D \ O → F (1, a) = a.1 := fun a ha => by
    have hconst : ∀ l, H (l, a) = p a.1 := fun l => by
      by_cases h : p a.1 ∈ range η
      · obtain ⟨c, hc⟩ := h
        show P (l, _) = _
        rw [hPη l ⟨p a.1, a.2⟩ c hc, hgfix l c.2 (not_lt.1 fun h' => ha.2 ⟨c, h', hc⟩)]
        exact hc
      · exact hPout l ⟨p a.1, a.2⟩ fun e => h (image_subset_range _ _ e)
    have h1 := hp.eq_of_comp_eq (g₁ := fun l => F (l, a)) (g₂ := fun _ => a.1) (by fun_prop)
      continuous_const (funext fun l => (hF _).trans (hconst l)) 0
      (hp.liftHomotopy_zero H ι hH0 a)
    exact congrFun h1 1
  refine ⟨fun x hx => ⟨F (1, ⟨x, hx⟩), hend _, ?_⟩, fun x x' hx hx' hj => ?_⟩
  · exact ⟨⟨⟨fun l => F (l, ⟨x, hx⟩), by fun_prop⟩, hp.liftHomotopy_zero H ι hH0 _, rfl⟩,
      fun l => show p (F (l, ⟨x, hx⟩)) ∈ D from hF _ ▸ hmem _⟩
  · obtain ⟨Γ, hΓ⟩ := hj
    let a : unitInterval → p ⁻¹' D := fun u => ⟨Γ u, hΓ u⟩
    refine ⟨⟨⟨fun u => F (1, a u), by fun_prop⟩, ?_, ?_⟩, fun u => hend _⟩
    · show F (1, a 0) = x
      rw [show a 0 = ⟨x, hx.1⟩ from Subtype.ext Γ.source]
      exact hfix _ hx
    · show F (1, a 1) = x'
      rw [show a 1 = ⟨x', hx'.1⟩ from Subtype.ext Γ.target]
      exact hfix _ hx'

end AnnulusLemma
