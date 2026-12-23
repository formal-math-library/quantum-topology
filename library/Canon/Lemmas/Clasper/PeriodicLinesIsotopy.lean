/-
Isotopies of `ℝ × ℂ` that keep the periodic lines invariant, and two forest claspers for these
lines that are not isotopic with respect to them.
-/
import Canon.Lemmas.Clasper.CarriedOnto
import Canon.Lemmas.Clasper.ShiftedEdges

/-!
# Isotopies that keep the periodic lines invariant

An isotopy of `ℝ × ℂ` that keeps the set of the vertical lines over the integer multiples of
`26/5` invariant maps each of these lines onto itself and preserves the order of the points of
each line.  Hence it cannot move the edge between two disk-leaves from below a translate of
itself to above that translate, when a line crosses a disk-leaf of each.

## Main results

* `Clasper.snd_isotopy_apply_of_mem_periodicLines`: the isotopy maps each line into itself.
* `Clasper.fst_isotopy_apply_lt`: the isotopy preserves the order of the points of each line.
* `Clasper.ForestClasper.not_isIsotopicRel_edgeBelowEdge`: the edge below a translate of itself
  is not isotopic, with respect to the lines, to the edge above that translate.
-/

open Set
open scoped Manifold ContDiff Topology

namespace Clasper

/-- A continuous real function on the real line all of whose values are integers is constant. -/
theorem eq_of_continuous_of_forall_exists_int {r : ℝ → ℝ} (hr : Continuous r)
    (hint : ∀ t, ∃ n : ℤ, r t = n) (s t : ℝ) : r s = r t := by
  by_contra hne
  wlog hlt : r s < r t generalizing s t
  · exact this t s (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨n, hn⟩ := hint s
  obtain ⟨m, hm⟩ := hint t
  have hnm : n < m := by
    rw [hn, hm] at hlt
    exact_mod_cast hlt
  have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
  have hv : (n : ℝ) + 1 / 2 ∈ Icc (r s) (r t) := by
    rw [hn, hm]
    constructor <;> linarith
  obtain ⟨u, hu⟩ := intermediate_value_univ s t hr hv
  obtain ⟨k, hk⟩ := hint u
  rw [hk] at hu
  have h2 : (2 : ℝ) * k = 2 * n + 1 := by linarith
  have h3 : (2 : ℤ) * k = 2 * n + 1 := by exact_mod_cast h2
  omega

section Isotopy

variable {ψ : ℝ → (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ)}

/-- An isotopy of `ℝ × ℂ` that keeps the periodic lines invariant maps each of the lines into
itself. -/
theorem snd_isotopy_apply_of_mem_periodicLines
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun p : ℝ × (ℝ × ℂ) => ψ p.1 p.2))
    (h0 : ψ 0 = Diffeomorph.refl 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) ∞)
    (hγ : ∀ t, ψ t '' periodicLines = periodicLines) {x : ℝ × ℂ} (hx : x ∈ periodicLines)
    (t : ℝ) : (ψ t x).2 = x.2 := by
  have hmem : ∀ s, ψ s x ∈ periodicLines := fun s => hγ s ▸ mem_image_of_mem _ hx
  have hc : Continuous fun s : ℝ => ψ s x :=
    hψ.continuous.comp (continuous_id.prodMk continuous_const)
  have hr : Continuous fun s : ℝ => 5 / 26 * (ψ s x).2.re :=
    continuous_const.mul (Complex.continuous_re.comp (continuous_snd.comp hc))
  have hint : ∀ s, ∃ n : ℤ, 5 / 26 * (ψ s x).2.re = n := by
    intro s
    obtain ⟨n, hn⟩ := hmem s
    have hre : ((26 / 5 : ℂ) * (n : ℂ)).re = 26 / 5 * n := by simp
    refine ⟨n, ?_⟩
    rw [hn, hre]
    ring
  have hre := eq_of_continuous_of_forall_exists_int hr hint t 0
  have h0x : ψ 0 x = x := by
    rw [h0]
    rfl
  obtain ⟨n, hn⟩ := hmem t
  obtain ⟨m, hm⟩ := hx
  rw [h0x, hn, hm] at hre
  have h1 : (n : ℝ) = m := by simpa using hre
  have h2 : n = m := by exact_mod_cast h1
  rw [hn, hm, h2]

/-- An isotopy of `ℝ × ℂ` that keeps the periodic lines invariant preserves the order of the
points of each line. -/
theorem fst_isotopy_apply_lt
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun p : ℝ × (ℝ × ℂ) => ψ p.1 p.2))
    (h0 : ψ 0 = Diffeomorph.refl 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) ∞)
    (hγ : ∀ t, ψ t '' periodicLines = periodicLines) {x y : ℝ × ℂ} (hx : x ∈ periodicLines)
    (hxy : x.2 = y.2) (hlt : x.1 < y.1) (t : ℝ) : (ψ t x).1 < (ψ t y).1 := by
  have hy : y ∈ periodicLines := by
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, hxy ▸ hn⟩
  have hcx : Continuous fun s : ℝ => ψ s x :=
    hψ.continuous.comp (continuous_id.prodMk continuous_const)
  have hcy : Continuous fun s : ℝ => ψ s y :=
    hψ.continuous.comp (continuous_id.prodMk continuous_const)
  have hg : Continuous fun s : ℝ => (ψ s y).1 - (ψ s x).1 :=
    (continuous_fst.comp hcy).sub (continuous_fst.comp hcx)
  by_contra hnot
  have hle : (ψ t y).1 - (ψ t x).1 ≤ 0 := by linarith [not_lt.1 hnot]
  have h0g : 0 ≤ (ψ 0 y).1 - (ψ 0 x).1 := by
    rw [h0]
    exact (sub_pos.2 hlt).le
  obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hg ⟨hle, h0g⟩
  have h1 : (ψ s x).1 = (ψ s y).1 := by
    have hs' : (ψ s y).1 - (ψ s x).1 = 0 := hs
    linarith
  have h2 : (ψ s x).2 = (ψ s y).2 := by
    rw [snd_isotopy_apply_of_mem_periodicLines hψ h0 hγ hx s,
      snd_isotopy_apply_of_mem_periodicLines hψ h0 hγ hy s, hxy]
  have h3 : x = y := (ψ s).injective (Prod.ext h1 h2)
  rw [h3] at hlt
  exact lt_irrefl _ hlt

end Isotopy

namespace ForestClasper

open TreeClasper BoxedClasper

/-- The edge between two disk-leaves below a translate of itself is not isotopic, with respect
to the periodic lines, to the same edge above that translate: the line that crosses a disk-leaf
of each component meets the first component below the second before and above it after, and an
isotopy that keeps the lines invariant preserves the order of the points of each line. -/
theorem not_isIsotopicRel_edgeBelowEdge :
    ¬ edgeBelowEdge.toBoxedClasper.IsIsotopicRel edgeAboveEdge.toBoxedClasper := by
  rintro ⟨ψ, hψ, h0, hγ, hc⟩
  have himg : ψ 1 '' edgeBelowEdge.carrier = edgeAboveEdge.carrier := hc.image_carrier
  -- three points of the lower clasper on the lines
  have h00 : ((0 : ℝ), (0 : ℂ)) ∈ periodicEdge.carrier := zero_mem_carrier_periodicEdge
  have h01 : stdFlip false ((0 : ℝ), (0 : ℂ)) ∈ periodicEdge.carrier := by
    have hcE : periodicEdge.carrier = stdDisc ∪ stdFlip false '' stdDisc ∪ stdBand :=
      edgeTree_carrier periodicLines (exChart_mem_iff_of_segments
        mem_periodicLines_iff_of_mem_diskLeafDomain
        stdFlip_mem_periodicLines_iff_of_mem_diskLeafDomain)
    rw [hcE]
    exact Or.inl (Or.inr ⟨_, zero_mem_stdDisc, rfl⟩)
  set p₀ : ℝ × ℂ := shiftMap (periodVec 0 0) (0, 0) with hp₀
  set p₁ : ℝ × ℂ := shiftMap (periodVec 0 0) (stdFlip false (0, 0)) with hp₁
  set q₁ : ℝ × ℂ := shiftMap (periodVec 3 1) (0, 0) with hq₁
  have hp₀C : p₀ ∈ (periodicEdge.shift 0 0).carrier := by
    rw [carrier_shift]
    exact mem_image_of_mem _ h00
  have hp₁C : p₁ ∈ (periodicEdge.shift 0 0).carrier := by
    rw [carrier_shift]
    exact mem_image_of_mem _ h01
  have hq₁C : q₁ ∈ (periodicEdge.shift 3 1).carrier := by
    rw [carrier_shift]
    exact mem_image_of_mem _ h00
  have hp₀2 : p₀.2 = 0 := by
    show (0 : ℂ) + (26 / 5 : ℂ) * ((0 : ℤ) : ℂ) = 0
    simp
  have hp₁2 : p₁.2 = 26 / 5 := by
    rw [hp₁, stdFlip_false]
    show (26 / 5 : ℂ) - 0 + (26 / 5 : ℂ) * ((0 : ℤ) : ℂ) = 26 / 5
    simp
  have hq₁2 : q₁.2 = 26 / 5 := by
    show (0 : ℂ) + (26 / 5 : ℂ) * ((1 : ℤ) : ℂ) = 26 / 5
    simp
  have hp₁1 : p₁.1 = 0 := fst_eq_of_mem_carrier_shift hp₁C
  have hq₁1 : q₁.1 = 3 := fst_eq_of_mem_carrier_shift hq₁C
  have hp₀γ : p₀ ∈ periodicLines := ⟨0, by rw [hp₀2]; simp⟩
  have hp₁γ : p₁ ∈ periodicLines := ⟨1, by rw [hp₁2]; simp⟩
  have hq₁γ : q₁ ∈ periodicLines := ⟨1, by rw [hq₁2]; simp⟩
  -- the images of the points of the lower clasper lie in the upper one, at height `6` or `3`
  have hmaps : ∀ x ∈ edgeBelowEdge.carrier, (ψ 1 x).1 = 6 ∨ (ψ 1 x).1 = 3 := by
    intro x hx
    have : ψ 1 x ∈ edgeAboveEdge.carrier := himg ▸ mem_image_of_mem _ hx
    rw [edgeAboveEdge, carrier_slidEdges] at this
    exact this.imp fst_eq_of_mem_carrier_shift fst_eq_of_mem_carrier_shift
  have hsub : (periodicEdge.shift 0 0).carrier ⊆ edgeBelowEdge.carrier := by
    rw [edgeBelowEdge, carrier_slidEdges]
    exact subset_union_left
  have hsub' : (periodicEdge.shift 3 1).carrier ⊆ edgeBelowEdge.carrier := by
    rw [edgeBelowEdge, carrier_slidEdges]
    exact subset_union_right
  -- the image of the point of the first component on the line over `0` has height `6`
  have hp₀6 : (ψ 1 p₀).1 = 6 := by
    have hmem : ψ 1 p₀ ∈ edgeAboveEdge.carrier := himg ▸ mem_image_of_mem _ (hsub hp₀C)
    rw [edgeAboveEdge, carrier_slidEdges] at hmem
    rcases hmem with h | h
    · exact fst_eq_of_mem_carrier_shift h
    · exfalso
      rw [carrier_shift] at h
      obtain ⟨z, hz, hz'⟩ := h
      have h1 := (periodicEdge_carrier_subset hz).2
      have h2 : (ψ 1 p₀).2 = 0 := by
        rw [snd_isotopy_apply_of_mem_periodicLines hψ h0 hγ hp₀γ 1, hp₀2]
      have h3 : (ψ 1 p₀).2.re = z.2.re + 26 / 5 := by
        rw [← hz']
        show (z.2 + (26 / 5 : ℂ) * ((1 : ℤ) : ℂ)).re = _
        simp
      rw [h2] at h3
      simp at h3
      linarith
  -- the first component is connected, so that its image lies at one height
  have hconn : IsPreconnected (periodicEdge.shift 0 0).carrier :=
    (periodicEdge.shift 0 0).isTree.1.isPreconnected
  have hcont : Continuous fun x : ℝ × ℂ => (ψ 1 x).1 :=
    continuous_fst.comp (ψ 1).continuous
  have hp₁6 : (ψ 1 p₁).1 = 6 := by
    rcases hmaps p₁ (hsub hp₁C) with h | h
    · exact h
    · exfalso
      have hpre := hconn.image _ hcont.continuousOn
      have hmem : (9 / 2 : ℝ) ∈ (fun x : ℝ × ℂ => (ψ 1 x).1) '' (periodicEdge.shift 0 0).carrier :=
        hpre.Icc_subset ⟨p₁, hp₁C, h⟩ ⟨p₀, hp₀C, hp₀6⟩ ⟨by norm_num, by norm_num⟩
      obtain ⟨z, hz, hz1⟩ := hmem
      have hz1' : (ψ 1 z).1 = 9 / 2 := hz1
      rcases hmaps z (hsub hz) with h' | h' <;> rw [h'] at hz1' <;> norm_num at hz1'
  -- the image of the point of the second component on the line over `26/5` has height `3`
  have hq₁3 : (ψ 1 q₁).1 = 3 := by
    rcases hmaps q₁ (hsub' hq₁C) with h | h
    · exfalso
      have h2 : (ψ 1 q₁).2 = (ψ 1 p₁).2 := by
        rw [snd_isotopy_apply_of_mem_periodicLines hψ h0 hγ hq₁γ 1,
          snd_isotopy_apply_of_mem_periodicLines hψ h0 hγ hp₁γ 1, hq₁2, hp₁2]
      have h3 : q₁ = p₁ := (ψ 1).injective (Prod.ext (h.trans hp₁6.symm) h2)
      have h4 : q₁.1 = p₁.1 := congrArg Prod.fst h3
      rw [hq₁1, hp₁1] at h4
      norm_num at h4
    · exact h
  -- the order of the two points on the line over `26/5` is reversed
  have hlt := fst_isotopy_apply_lt hψ h0 hγ hp₁γ (hp₁2.trans hq₁2.symm)
    (by rw [hp₁1, hq₁1]; norm_num) 1
  rw [hp₁6, hq₁3] at hlt
  norm_num at hlt

end ForestClasper

end Clasper
