/-
The triple points of the diagram of a surface-knot as points of three-space.
-/
import Canon.SurfaceKnot.StateSum
import Mathlib.Data.Set.Card

/-!
# Triple points in three-space

The triple points of the diagram of a surface-knot are the points of `ℝ³` over which there are
exactly three points of the surface: these have different heights, and so are the bottom, the middle
and the top of one triple point.

## Main results

* `SurfaceKnot.injective_triplePoint`, `SurfaceKnot.range_triplePoint`.
-/

open Set
open scoped Manifold ContDiff

namespace SurfaceKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] {K : SurfaceKnot M}

/-- Different points over one point of `ℝ³` have different heights. -/
theorem height_ne_of_shadow_eq {a b : M} (h : K.shadow a = K.shadow b) (hab : a ≠ b) :
    K.height a ≠ K.height b := fun h' => hab <| K.injective <| by
  ext k
  exact Fin.lastCases h' (fun k => congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x k) h) k

/-- Over a point of `ℝ³` there is at most one triple point. -/
theorem injective_triplePoint :
    Function.Injective fun τ : K.TriplePoint => K.shadow τ.bottom := fun τ τ' h => by
  have h1 := τ.middle_mem.2
  have h2 := τ.top_mem.2
  have h1' := τ'.middle_mem.2
  have h2' := τ'.top_mem.2
  have hm := τ'.middle_mem.1.trans h.symm
  rcases τ.eq_or _ h.symm with hb | hb | hb <;> rcases τ.eq_or _ hm with hm | hm | hm <;>
    rcases τ.eq_or _ (τ'.top_mem.1.trans (τ'.middle_mem.1.trans h.symm)) with ht | ht | ht <;>
    first
    | exact TriplePoint.ext hb.symm hm.symm ht.symm
    | rw [hb, hm] at h1'
      rw [hm, ht] at h2'
      linarith

/-- **Triple points** are the points of `ℝ³` over which there are exactly three points. -/
theorem range_triplePoint : (range fun τ : K.TriplePoint => K.shadow τ.bottom) =
    {x | (K.shadow ⁻¹' {x}).encard = 3} := by
  ext x
  simp only [mem_range, mem_ofPred_eq, encard_eq_three]
  constructor
  · rintro ⟨τ, rfl⟩
    have h1 := τ.middle_mem
    have h2 := τ.top_mem
    refine ⟨τ.bottom, τ.middle, τ.top, fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
    · exact absurd h1.2 (h ▸ lt_irrefl _)
    · exact absurd (h1.2.trans h2.2) (h ▸ lt_irrefl _)
    · exact absurd h2.2 (h ▸ lt_irrefl _)
    · refine Subset.antisymm (fun d hd => τ.eq_or d hd) ?_
      rintro _ (rfl | rfl | rfl)
      exacts [rfl, h1.1, h2.1.trans h1.1]
  · rintro ⟨a, b, c, hab, hac, hbc, h⟩
    have key : ∀ {a b c : M}, K.shadow ⁻¹' {x} = {a, b, c} → K.height a < K.height b →
        K.height b < K.height c → ∃ τ : K.TriplePoint, K.shadow τ.bottom = x := by
      intro a b c h hab hbc
      have ha : K.shadow a = x := (h.ge (by simp) : a ∈ K.shadow ⁻¹' {x})
      have hb : K.shadow b = x := (h.ge (by simp) : b ∈ K.shadow ⁻¹' {x})
      have hc : K.shadow c = x := (h.ge (by simp) : c ∈ K.shadow ⁻¹' {x})
      exact ⟨⟨a, b, c, ⟨hb.trans ha.symm, hab⟩, ⟨hc.trans hb.symm, hbc⟩, fun d hd =>
        h.le (hd.trans ha : d ∈ K.shadow ⁻¹' {x})⟩, ha⟩
    have hx : ∀ d ∈ ({a, b, c} : Set M), K.shadow d = x := fun d hd => h.ge hd
    have h1 := height_ne_of_shadow_eq ((hx a (by simp)).trans (hx b (by simp)).symm) hab
    have h2 := height_ne_of_shadow_eq ((hx a (by simp)).trans (hx c (by simp)).symm) hac
    have h3 := height_ne_of_shadow_eq ((hx b (by simp)).trans (hx c (by simp)).symm) hbc
    rcases h1.lt_or_gt with h1 | h1 <;> rcases h2.lt_or_gt with h2 | h2 <;>
      rcases h3.lt_or_gt with h3 | h3
    · exact key h h1 h3
    · exact key (h.trans (by rw [pair_comm b c])) h2 h3
    · exact absurd (h1.trans h3) h2.not_gt
    · exact key (h.trans (by rw [pair_comm b c, insert_comm a c])) h2 h1
    · exact key (h.trans (insert_comm a b _)) h1 h2
    · exact absurd (h3.trans h1) h2.not_gt
    · exact key (h.trans (by rw [insert_comm a b, pair_comm a c])) h3 h2
    · exact key (h.trans (by rw [pair_comm b c, insert_comm a c, pair_comm a b])) h3 h1

end SurfaceKnot
