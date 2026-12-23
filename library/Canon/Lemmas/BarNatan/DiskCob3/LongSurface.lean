/-
Cobordisms in the cylinder, continued beyond it.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Components
import Canon.Lemmas.BarNatan.DiskCob3.Flat

/-!
# Cobordisms continued beyond the cylinder

A cobordism between two smoothings is continued to a closed locally flat surface in `ℂ × ℝ`: over
the rays outside of the cylinder, and over the two continued curves above and below it.

## Main definitions and results

* `BarNatan.DiskCob3.longSurface S S' C`: the surface.
* `BarNatan.DiskCob3.IsCobordism.exists_longSurface`: the shape of the surface near the boundary of
  the cylinder and outside of it.
* `BarNatan.DiskCob3.IsCobordism.hasFlatChartAt_longSurface`: it is locally flat.
-/

open Set Metric Topology
open TopManifold (HasFlatChartAt)

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)

variable {B : Set ℂ} {S S' : DiskCob3 B} {C : Set (ℂ × ℝ)}

theorem exists_continued_iff_rays (S : DiskCob3 B) :
    ∃ r < 1, 0 ≤ r ∧ ∀ z : ℂ, r < ‖z‖ → (z ∈ S.continued ↔ z ∈ rays B) := by
  obtain ⟨r, hr, h⟩ := exists_radial S
  refine ⟨max r 0, max_lt hr one_pos, le_max_right _ _, fun z hz => ?_⟩
  rcases le_total ‖z‖ 1 with hz1 | hz1
  · rw [mem_continued_of_le hz1, h z ((le_max_left _ _).trans_lt hz) hz1]
  · rw [mem_continued_of_ge hz1]

/-- A cobordism, continued over the rays outside of the cylinder and over the two curves above and
below it. -/
def longSurface (S S' : DiskCob3 B) (C : Set (ℂ × ℝ)) : Set (ℂ × ℝ) :=
  {p | (p.2 ≤ 0 ∧ p.1 ∈ S'.continued) ∨ (1 ≤ p.2 ∧ p.1 ∈ S.continued) ∨
    (1 ≤ ‖p.1‖ ∧ p.1 ∈ rays B) ∨ p ∈ C}

theorem isClosed_longSurface (hB : B.Finite) (S S' : DiskCob3 B) (hC : IsClosed C) :
    IsClosed (longSurface S S' C) :=
  ((isClosed_le continuous_snd continuous_const).inter
    ((isClosed_continued S' hB).preimage continuous_fst)).union
  (((isClosed_le continuous_const continuous_snd).inter
    ((isClosed_continued S hB).preimage continuous_fst)).union
  (((isClosed_le continuous_const continuous_fst.norm).inter
    ((isClosed_rays hB).preimage continuous_fst)).union hC))

theorem mem_longSurface_of_mem {p : ℂ × ℝ} (hp : p ∈ openCylinder) :
    p ∈ longSurface S S' C ↔ p ∈ C := by
  obtain ⟨h1, h2, h3⟩ := mem_openCylinder.1 (show (p.1, p.2) ∈ openCylinder from hp)
  simp [longSurface, h1.not_ge, h2.not_ge, h3.not_ge]

namespace IsCobordism

/-- The shape of the continued surface near the boundary of the cylinder and outside of it. -/
theorem exists_longSurface (hC : IsCobordism S S' C) : ∃ r < 1, 0 ≤ r ∧ ∃ ε > 0,
    (∀ z t, r < ‖z‖ → ((z, t) ∈ longSurface S S' C ↔ z ∈ rays B)) ∧
    (∀ z t, 1 - ε < t → ((z, t) ∈ longSurface S S' C ↔ z ∈ S.continued)) ∧
    ∀ z t, t < ε → ((z, t) ∈ longSurface S S' C ↔ z ∈ S'.continued) := by
  obtain ⟨r₁, hr₁, h₁⟩ := hC.exists_radial
  obtain ⟨r₂, hr₂, h₂0, h₂⟩ := exists_continued_iff_rays S
  obtain ⟨r₃, hr₃, -, h₃⟩ := exists_continued_iff_rays S'
  obtain ⟨ε₁, hε₁, ht⟩ := hC.exists_top
  obtain ⟨ε₂, hε₂, hb⟩ := hC.exists_bottom
  have hsub : ∀ z t, (z, t) ∈ C → ‖z‖ ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 := fun z t h =>
    EmbeddedCob3.mem_solidCylinder.1 (hC.subset_solidCylinder h)
  have hray : ∀ z ∈ rays B, 1 ≤ ‖z‖ → z ∈ S.continued ∧ z ∈ S'.continued := fun z hz h1 =>
    ⟨(h₂ z (hr₂.trans_le h1)).2 hz, (h₃ z (hr₃.trans_le h1)).2 hz⟩
  have hlong : ∀ T : DiskCob3 B, ∀ z ∈ T.continued, z ∈ T.curve ∨ 1 ≤ ‖z‖ ∧ z ∈ rays B :=
    fun T z hz => hz.imp_right And.symm
  refine ⟨max r₁ (max r₂ r₃), max_lt hr₁ (max_lt hr₂ hr₃),
    h₂0.trans ((le_max_left _ _).trans (le_max_right _ _)), min (1 / 2) (min ε₁ ε₂), by positivity,
    fun z t hz => ?_, fun z t hz => ?_, fun z t hz => ?_⟩
  · simp only [max_lt_iff] at hz
    obtain ⟨hz1, hz2, hz3⟩ := hz
    constructor
    · rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | h)
      · exact (h₃ z hz3).1 h
      · exact (h₂ z hz2).1 h
      · exact h
      · obtain ⟨h1, h2, h3⟩ := hsub z t h
        exact (h₁ z t hz1 h1 h2 h3).1 h
    · intro h
      rcases lt_or_ge ‖z‖ 1 with h1 | h1
      · rcases le_or_gt t 0 with h2 | h2
        · exact .inl ⟨h2, (h₃ z hz3).2 h⟩
        · rcases le_or_gt 1 t with h3 | h3
          · exact .inr (.inl ⟨h3, (h₂ z hz2).2 h⟩)
          · exact .inr (.inr (.inr ((h₁ z t hz1 h1.le h2.le h3.le).2 h)))
      · exact .inr (.inr (.inl ⟨h1, h⟩))
  · have h1 : 1 / 2 < t := by linarith [min_le_left (1 / 2) (min ε₁ ε₂)]
    have h2 : 1 - ε₁ < t := by
      linarith [min_le_right (1 / 2) (min ε₁ ε₂), min_le_left ε₁ ε₂]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, h'⟩ | h)
      · exact absurd h (by simp only [not_le]; linarith)
      · exact h
      · exact (hray z h' h).1
      · exact .inl ((ht z t h2 (hsub z t h).2.2).1 h)
    · intro h
      rcases le_or_gt 1 t with h3 | h3
      · exact .inr (.inl ⟨h3, h⟩)
      · exact .inr (.inr ((hlong S z h).symm.imp_right (ht z t h2 h3.le).2))
  · have h1 : t < 1 / 2 := hz.trans_le (min_le_left _ _)
    have h2 : t < ε₂ := hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, h'⟩ | h)
      · exact h
      · exact absurd h (by simp only [not_le]; linarith)
      · exact (hray z h' h).2
      · exact .inl ((hb z t (hsub z t h).2.1 h2).1 h)
    · intro h
      rcases le_or_gt t 0 with h3 | h3
      · exact .inl ⟨h3, h⟩
      · exact .inr (.inr ((hlong S' z h).symm.imp_right (hb z t h3.le h2).2))

/-- The continued surface is locally flat. -/
theorem hasFlatChartAt_longSurface (hB : B.Finite) (hB1 : ∀ b ∈ B, ‖b‖ = 1)
    (hC : IsCobordism S S' C) {p : ℂ × ℝ} (hp : p ∈ longSurface S S' C) :
    HasFlatChartAt 3 2 (longSurface S S' C) p := by
  obtain ⟨z, t⟩ := p
  obtain ⟨r, hr, hr0, ε, hε, hw, ht, hb⟩ := hC.exists_longSurface
  have key : ∀ (W : Set (ℂ × ℝ)) (T : Set ℂ), IsOpen W → (z, t) ∈ W → HasFlatChartAt 2 1 T z →
      (∀ w s, (w, s) ∈ W → ((w, s) ∈ longSurface S S' C ↔ w ∈ T)) →
      HasFlatChartAt 3 2 (longSurface S S' C) (z, t) := fun W T hW hzW hT h => by
    refine (hT.preimage_fst t).of_inter_eq hW hzW ?_
    ext q
    exact and_congr_left fun hq => (h q.1 q.2 hq).symm
  by_cases hz : r < ‖z‖
  · exact key {q | r < ‖q.1‖} _ (isOpen_lt continuous_const continuous_fst.norm) hz
      (hasFlatChartAt_rays hB hB1 ((hw z t hz).1 hp) (norm_pos_iff.1 (hr0.trans_lt hz)))
      fun w s h => hw w s h
  by_cases ht' : 1 - ε < t
  · exact key {q | 1 - ε < q.2} _ (isOpen_lt continuous_const continuous_snd) ht'
      (hasFlatChartAt_continued hB hB1 ((ht z t ht').1 hp)) fun w s h => ht w s h
  by_cases hb' : t < ε
  · exact key {q | q.2 < ε} _ (isOpen_lt continuous_snd continuous_const) hb'
      (hasFlatChartAt_continued hB hB1 ((hb z t hb').1 hp)) fun w s h => hb w s h
  have hp' : (z, t) ∈ openCylinder :=
    mem_openCylinder.2 ⟨(not_lt.1 hz).trans_lt hr, by linarith, by linarith⟩
  refine (hC.isFlat _ ((mem_longSurface_of_mem hp').1 hp) hp').of_inter_eq
    isOpen_openCylinder hp' ?_
  ext q
  exact and_congr_left fun hq => (mem_longSurface_of_mem hq).symm

end IsCobordism

end BarNatan.DiskCob3
