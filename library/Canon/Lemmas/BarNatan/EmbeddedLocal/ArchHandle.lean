/-
A tube about an arch over a sheet of a surface is a small handle.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.Arch
import Canon.Lemmas.BarNatan.EmbeddedLocal.ArchWindow
import Canon.Lemmas.BarNatan.EmbeddedLocal.SameCore

/-!
# Tubes about arches

Let a line leave a flat sheet of a surface and return to it, over a line of the sheet.  The tube
about the piece of the line between the two crossings is, up to isotopy, a small handle on the
sheet.

## Main result

* `RefinedNotions.EmbeddedLocal.isotopicIn_arch`: the theorem, in the window of a line.
-/

open Set Function Filter Topology FurtherNotions.AnnularCobordism
open ComparisonTheorems.WehrliEmbedded (isWindow_comp)
open scoped ContDiff

namespace RefinedNotions.EmbeddedLocal

/-- **A tube about an arch is a small handle.**  Let the surface `U` be the plane `t = 0` in the
window `e`, and let the planes `re z = i + 1` and `re z = i + 2` in the window `f` of a line belong
to this sheet.  If the piece of the line between them lies over a line of the sheet, then a tube
about it may be replaced by a small handle. -/
theorem isotopicIn_arch {Ω U : Set (ℂ × ℝ)} {e f : ℂ × ℝ → ℂ × ℝ} {a b : ℝ → ℝ} {m i : ℕ}
    (he : IsWindow Ω e) (hU : ∀ q, e q ∈ U ↔ q.2 = 0) (hf : IsWindow Ω f)
    (hfU : f ⁻¹' U = planes (m + 1)) (hi : i < m) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h : ∀ᶠ x : ℝ in 𝓝ˢ (Icc (i + 1) (i + 2)), ∃ y : ℝ, f (x, 0) = e (a y + y * Complex.I, b y)) :
    IsotopicIn Ω (implant f U (tubedPlanes (m + 1) i)) (implant f U (handledPlanes (m + 1) i)) := by
  -- the window of the two planes
  obtain ⟨g, hg, hgU, hgf, hgt, hgh⟩ := exists_partWindow hf hfU (j := i) (n := 1) (by omega)
  have h1 : ∀ᶠ x : ℝ in 𝓝ˢ (Icc 1 2), ∃ y : ℝ, g (x, 0) = e (a y + y * Complex.I, b y) := by
    have h2 : Tendsto (fun x : ℝ => x + i) (𝓝ˢ (Icc 1 2)) (𝓝ˢ (Icc (i + 1) (i + 2))) :=
      (continuous_add_const _).tendsto_nhdsSet fun x hx => by
        constructor <;> linarith [hx.1, hx.2]
    have h3 : Ioo (1 / 2 : ℝ) (5 / 2) ∈ 𝓝ˢ (Icc (1 : ℝ) 2) :=
      isOpen_Ioo.mem_nhdsSet.2 (Icc_subset_Ioo (by norm_num) (by norm_num))
    filter_upwards [h2.eventually h, h3] with x hx hx'
    rw [hgf _ ⟨hx'.1.le, by norm_num; linarith [hx'.2]⟩]
    simpa using hx
  -- the coordinates in which the arch is a parabola
  obtain ⟨G, hG, hG0, s, hs1, hs2, hs⟩ := exists_isWindow_arch he hU hg
    (fun q => (Set.ext_iff.1 hgU q).trans mem_planes_two) ha hb h1
  obtain ⟨F, hF, hF0, hFx, hFh⟩ := exists_arch
  have hGU : ∀ q, (e ∘ G) q ∈ U ↔ q.2 = 0 := fun q => (hU _).trans (hG0 q)
  have hGF : IsWindow Ω ((e ∘ G) ∘ F) := isWindow_comp hF isOpen_univ hG.contDiff.contDiffOn
    hG.injective.injOn (fun x _ => hG.bijective_fderiv x) fun q _ => hG.range_subset ⟨q, rfl⟩
  have hgF : ∀ x : ℝ, g (x, 0) = e (G (s x * Complex.I, 1 - s x ^ 2)) →
      g (x, 0) = ((e ∘ G) ∘ F) (((s x + 3) / 2 : ℝ), 0) := fun x hx => by
    rw [comp_apply, hFx, hx, comp_apply]
    ring_nf
  have h2 : IsotopicIn Ω (implant g U (tubedPlanes 2 0))
      (implant ((e ∘ G) ∘ F) U (tubedPlanes 2 0)) := by
    refine isotopicIn_implant_tube_two hg hGF hgU (Set.ext fun q => ?_) ?_ ?_ ?_
    · rw [mem_planes_two, ← hF0, ← hGU]
      rfl
    · filter_upwards [hs] with x hx using ⟨_, hgF x hx⟩
    · have := hgF 1 (hs.self_of_nhdsSet 1 ⟨le_rfl, one_le_two⟩)
      norm_num [hs1] at this
      exact this
    · have := hgF 2 (hs.self_of_nhdsSet 2 ⟨one_le_two, le_rfl⟩)
      norm_num [hs2] at this
      exact this
  -- the handle in the window of the line
  obtain ⟨e', he', he0, heU, heh⟩ := exists_planeWindow_handledPlanes hg hgU (i := 0) two_pos
  have h3 : e' 0 ∈ range e := by
    obtain ⟨y, hy⟩ := h1.self_of_nhdsSet 1 ⟨le_rfl, one_le_two⟩
    exact ⟨_, by rw [he0]; simpa using hy.symm⟩
  have h4 := hgt 0 one_pos
  have h5 := hgh 0 zero_le_one
  rw [add_zero] at h4 h5
  rw [← h4, ← h5, ← heh]
  refine h2.trans ?_
  rw [tubedPlanes_two_zero, implant_restrict hG.injective hF.injective
    (fun q => mem_implant hF.injective) fun q hq => (mem_implant_of_notMem hq).trans (hGU q).symm]
  exact (hFh.implant hG).trans
    ((isPlaneModel_handle.isotopicIn_implant_of_mem he hG hU hGU ⟨_, rfl⟩).symm.trans
      (isPlaneModel_handle.isotopicIn_implant_of_mem he he' hU heU h3))

end RefinedNotions.EmbeddedLocal
