/-
When two points of the band are equal.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Band.Push

/-!
# Coordinates in the band

Two points of the band are equal only at one level and at times that differ by a shift of their
corners, and in one square only at equal coordinates.  The push joins a point to its image in a
connected part of the surface, and what is pushed is above the band.

## Main results

* `FinePattern.Drawing.bandChart_eq_iff`, `FinePattern.Drawing.bandChart_injOn`.
* `FinePattern.Drawing.exists_isPreconnected_pushMap`.
-/

universe u v w

noncomputable section

open Set

namespace FinePattern.Drawing

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {X : Type w} {b : X → V}
  {σ : Equiv.Perm X} {W : Type*} [TopologicalSpace W] (D : Drawing (cliques G) W)
  (B : Collar G b σ)

/-- **Two points of the band.** -/
theorem bandChart_eq_iff {x x' : X} {z z' : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1)
    (hz' : z'.2 ∈ Icc (0 : ℝ) 1) : D.bandChart B x z = D.bandChart B x' z' ↔
      ∃ n : ℤ, (σ ^ n) x = x' ∧ z.1 = z'.1 + n ∧ z.2 = z'.2 := by
  have hh : ∀ r ∈ Icc (0 : ℝ) 1, r / 2 ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hbody : ∀ (v : X) (r : ℝ × ℝ), r.2 ∈ Icc (0 : ℝ) 1 →
      B.strip v (r.1, r.2 / 2) ∈ body (cliques G) := fun v r hr =>
    B.square_mem_body _ ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hh _ hr⟩
  constructor
  · intro h
    obtain ⟨hσ, hf, hs⟩ := (B.strip_eq_iff x (z := (z.1, z.2 / 2)) (z' := (z'.1, z'.2 / 2))
      (hh _ hz) (hh _ hz')).1 (D.injOn (hbody x z hz) (hbody x' z' hz') h)
    refine ⟨⌊z.1⌋ - ⌊z'.1⌋, ?_, ?_, by simpa using hs⟩
    · rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, hσ, ← Equiv.Perm.mul_apply, ← zpow_add,
        neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    · push_cast
      linarith [Int.floor_add_fract z.1, Int.floor_add_fract z'.1]
  · rintro ⟨n, rfl, h₁, h₂⟩
    rw [D.bandChart_shift, show z = (z'.1 + n, z'.2) from Prod.ext h₁ h₂]

/-- **In one square the chart is one to one.** -/
theorem bandChart_injOn (x : X) :
    InjOn (D.bandChart B x) (Icc 0 1 ×ˢ Icc (0 : ℝ) 1) := by
  intro z hz z' hz' h
  rw [D.bandChart_eq_map B hz, D.bandChart_eq_map B hz'] at h
  have hh : ∀ {r : ℝ × ℝ}, r ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1 →
      (r.1, r.2 / 2) ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1 := fun hr =>
    ⟨hr.1, by linarith [hr.2.1], by linarith [hr.2.2]⟩
  rcases (B.square_eq_iff x (hh hz) (hh hz')).1
    (D.injOn (B.square_mem_body _ (hh hz)) (B.square_mem_body _ (hh hz')) h) with
    ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    exact Prod.ext h₁ (by linarith)
  · exact absurd e.symm (B.induced.apply_ne x)
  · exact absurd e.symm (B.induced.apply_ne x)

/-- **A point is joined to its pushed point on the surface.** -/
theorem exists_isPreconnected_pushMap {z : W} (hz : z ∈ D.support) :
    ∃ C ⊆ D.support, IsPreconnected C ∧ z ∈ C ∧ D.pushMap B z ∈ C := by
  obtain ⟨y, hy, rfl⟩ := hz
  rw [D.pushMap_map B hy]
  rcases B.shrink_cases hy with ⟨x, z, hz, rfl, e⟩ | ⟨-, e⟩
  · refine ⟨(D.map ∘ B.square x) '' ({z.1} ×ˢ Icc (0 : ℝ) 1), ?_, ?_,
      ⟨z, ⟨rfl, hz.2⟩, rfl⟩, ⟨pushLevel z, ⟨rfl, (pushLevel_mem hz).2⟩, ?_⟩⟩
    · rintro _ ⟨r, ⟨hr₁, hr₂⟩, rfl⟩
      exact mem_image_of_mem _ (B.square_mem_body x ⟨(show r.1 = z.1 from hr₁) ▸ hz.1, hr₂⟩)
    · exact (isPreconnected_singleton.prod isPreconnected_Icc).image _
        ((D.continuousOn_map_square B x).mono (prod_mono_left (singleton_subset_iff.2 hz.1)))
    · exact congrArg D.map e.symm
  · refine ⟨{D.map y}, singleton_subset_iff.2 (mem_image_of_mem _ hy), isPreconnected_singleton,
      mem_singleton _, ?_⟩
    exact congrArg D.map e

variable {V' : Type v} {K : Set (Finset V')} (E : Drawing K W) (hE : E.support ⊆ D.support)
  [T2Space W] (h : D.LocallyFiniteCells)

/-- What is pushed is above the band. -/
theorem support_pushed_subset : (D.pushed B E hE h).support ⊆ (D.shrink B).support := by
  rw [D.support_pushed B E hE h, ← D.image_pushMap B]
  exact image_mono hE

end FinePattern.Drawing

end
