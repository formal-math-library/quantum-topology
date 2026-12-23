/-
The two closed lenses of a band.
-/
import Canon.Lemmas.FloerAnalysis.ISO.LensClosure
import Canon.Lemmas.FloerAnalysis.ISO.LensFamily
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.RectangleCharts

/-!
# The closed lenses of a band

In a band two circles are the core and a graph crossing it twice.  Each of the two closed lenses is
in one chart and meets no other circle, and together they meet the circles only in the corners.

## Main results

* `FloerAnalysis.Isotopy.IsBand.exists_chart_closure_lenses`: the charts.
* `FarFloer.Signs.eq_of_mem_closure`: the circles that meet a closed lens.
* `FarFloer.Signs.exists_corner_of_mem_closure`: the common points of the closed lenses.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Isotopy

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The points of the closed lenses have coordinates on the side of the lens. -/
theorem IsBand.exists_eq_of_mem_closure_lenses {G : ℝ × ℝ → S} (hG : IsBand G) {s : Bool} {x : S}
    (hx : x ∈ closure (bandLenses G s)) :
    ∃ p : ℝ × ℝ, |p.2| ≤ 1 / 2 ∧ G p = x ∧ (s = true → 0 ≤ p.2) ∧ (s = false → p.2 ≤ 0) := by
  cases s with
  | true =>
    obtain ⟨p, hp, rfl⟩ := hG.closure_lens.subset hx
    obtain ⟨-, h1, h2⟩ := closure_lensModel_subset hp
    exact ⟨p, abs_le.2 ⟨by linarith, by linarith⟩, rfl, fun _ => h1, fun h => nomatch h⟩
  | false =>
    obtain ⟨p, hp, rfl⟩ := hG.flipBand.closure_lens.subset hx
    obtain ⟨-, h1, h2⟩ := closure_lensModel_subset hp
    exact ⟨(p.1 + π, -p.2), abs_le.2 ⟨by linarith, by linarith⟩, rfl, fun h => (nomatch h),
      fun _ => neg_nonpos.2 h1⟩

/-- A closed lens is in one chart. -/
theorem IsBand.exists_chart_closure_lenses [PreconnectedSpace S] {G : ℝ × ℝ → S} (hG : IsBand G)
    (s : Bool) : ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, closure (bandLenses G s) ⊆ φ.source := by
  have hpi := Real.pi_gt_three
  have key : ∀ {H : ℝ × ℝ → S}, IsBand H →
      ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, closure (bandLens H) ⊆ φ.source := fun {H} hH => by
    obtain ⟨φ, hφ, hK⟩ := exists_chart_of_injOn (G := H)
      (K := Icc (-1) (π + 1) ×ˢ Icc (-(1 / 2)) (1 / 2)) (isCompact_Icc.prod isCompact_Icc)
      ((convex_Icc _ _).prod (convex_Icc _ _))
      (by
        rw [interior_prod_eq, interior_Icc, interior_Icc]
        exact ⟨(0, 0), ⟨by norm_num, by linarith⟩, by norm_num, by norm_num⟩)
      hH.contMDiff.continuous.continuousOn
      (hH.injOn (fun p hp => (abs_le.2 hp.2).trans_lt (by norm_num)) fun p hp q hq => by
        rw [abs_lt]
        constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2])
    refine ⟨φ, hφ, (hH.closure_lens.subset.trans (image_mono fun p hp => ?_)).trans hK⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := closure_lensModel_subset hp
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  cases s
  exacts [key hG.flipBand, key hG]

end FloerAnalysis.Isotopy

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S} {ι : Type*} {G : ι → ℝ × ℝ → S} {j : ι} {i : Fin d} {s : Bool}
  (hl : IsLensFamily (curveUnion (range ∘ a)) (curveUnion (range ∘ b)) G)

include hl

/-- The closed lenses meet the circles together only in the corners. -/
theorem exists_corner_of_mem_closure {x : S} (hx : x ∈ closure (bandLenses (G j) s))
    (hxa : x ∈ curveUnion (range ∘ a) ∨ x ∈ closure (bandLenses (G j) !s))
    (hxb : x ∈ curveUnion (range ∘ b)) : ∃ t, G j (cornerAngle t, 0) = x := by
  obtain ⟨p, hp, rfl, h1, h2⟩ := (hl.isBand j).exists_eq_of_mem_closure_lenses hx
  refine (hl.mem_inter_iff hp).1 ⟨hxa.elim id fun h => (hl.mem_lower_iff j p hp).2 ?_, hxb⟩
  obtain ⟨q, hq, he, h3, h4⟩ := (hl.isBand j).exists_eq_of_mem_closure_lenses h
  have h5 := ((hl.isBand j).injective q p (hq.trans_lt (by norm_num)) (hp.trans_lt (by norm_num))
    he).1
  cases s
  · exact le_antisymm (h2 rfl) (h5 ▸ h3 rfl)
  · exact le_antisymm (h5 ▸ h4 rfl) (h1 rfl)

/-- A closed lens meets no circles but those of its band. -/
theorem eq_of_mem_closure (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hai : range (a i) = range fun u => G j (u, 0))
    (hbi : range (b i) = range fun u => G j (u, lensHeight u)) {x : S}
    (hx : x ∈ closure (bandLenses (G j) s)) {l : Fin d}
    (h : x ∈ range (a l) ∨ x ∈ range (b l)) : l = i := by
  by_contra hli
  obtain ⟨p, hp, rfl, -⟩ := (hl.isBand j).exists_eq_of_mem_closure_lenses hx
  rcases h with hm | hm
  · have h : p.2 = 0 := (hl.mem_lower_iff j p hp).1 (mem_iUnion.2 ⟨l, hm⟩)
    exact disjoint_left.1 (ha.disjoint hli) hm (hai.ge ⟨p.1, by simp only [← h]⟩)
  · have h : p.2 = lensHeight p.1 := (hl.mem_upper_iff j p hp).1 (mem_iUnion.2 ⟨l, hm⟩)
    exact disjoint_left.1 (hb.disjoint hli) hm (hbi.ge ⟨p.1, by simp only [← h]⟩)

end FarFloer.Signs

end
