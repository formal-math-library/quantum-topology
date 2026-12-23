/-
The rims of the flat discs of numbers with the signed numbers of a band class.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandStages
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandClassMap
import Canon.Lemmas.LowDimensionalTopology.Tower.UnitLevel

/-!
# The rims of the surface of a band class

Numbers whose signed discs are a band class, with no more points on the edges in the frontier than
the class needs, have their flat discs meet the frontier in the middle level of the class, which
is the two rims.

## Main results

* `LowDimensionalTopology.Tower.abs_signedDiscs_le`: signed discs are no more than the points of an edge.
* `LowDimensionalTopology.Tower.image_placedBand_inter_frontier`: **the flat discs meet the frontier in the
  two rims**.

This file contains auxiliary lemmas only.
-/

open Set Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Signed discs are no more than the points of an edge. -/
theorem abs_signedDiscs_le {τ : Type} {y : τ × Fin 10 → ℕ} (hy : IsDiscNumbers y)
    {s : τ → Fin 7 → ℕ → ℝ} (hs : ∀ t k j, s t k j = 1 ∨ s t k j = -1) (t : τ) {a b : Fin 4}
    (hab : a ≠ b) : |signedDiscs y s t a b| + 1 ≤ (edgeGaps y t a b : ℝ) := by
  rw [edgeGaps_eq_sum_types hy hab, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ), Nat.cast_sum]
  refine add_le_add_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_)) _
  by_cases h : a ∈ separatedCorners k ↔ b ∈ separatedCorners k
  · rw [if_pos h, Nat.cast_zero]
    refine (Finset.sum_eq_zero fun j _ => ?_).le
    simp [h]
  · rw [if_neg h, ← Finset.card_range (y (t, k.castLE (by norm_num))), ← nsmul_one,
      ← Finset.sum_const, Finset.card_range]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases hs t k j with e | e <;> rw [e] <;> split_ifs <;> norm_num

/-- **The flat discs meet the frontier in the two rims.** -/
theorem image_placedBand_inter_frontier {B : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {h : ∀ x : X, FundamentalGroup X x} {d P z ρ}
    (hT : IsBandTriangulation B X d P) (hz : IsBandClass B X h d P z ρ)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {y : Fin (tetraList d).length × Fin 10 → ℕ} {s : Fin (tetraList d).length → Fin 7 → ℕ → ℝ}
    (hV : ∀ t, ∃ σ : Equiv.Perm (Fin 4), ∀ a,
      (V t a : ℕ) = cornerLabel (tetraList d) (t : Fin (tetraList d).length) (σ a))
    (hy : IsLabelledNumbers V y) (hs : ∀ t k j, s t k j = 1 ∨ s t k j = -1)
    (hsum : ∀ t a b, (z (V t a) (V t b) : ℝ) = signedDiscs y s t a b)
    (hgaps : ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X → ∀ t a b, a ≠ b → u (V t a) ≠ 0 →
      u (V t b) ≠ 0 → (edgeGaps y t a b : ℤ) ≤ |z (V t a) (V t b)| + 1) :
    P '' placedBand V y {0} ∩ frontier X = range (ρ 0) ∪ range (ρ 1) := by
  obtain ⟨W, hW, hWinj, -, hWmem, hWspace⟩ := exists_memberLabels hT.isList
  choose σ hσ using hV
  have hVW : V = fun t => W t ∘ σ t :=
    funext fun t => funext fun a => Fin.ext ((hσ t a).trans (hW t _))
  have hVinj : ∀ t, Function.Injective (V t) := fun t => by
    rw [hVW]
    exact (hWinj t).comp (σ t).injective
  have hplace : ∀ t, placeMap V t '' stdSimplex ℝ (Fin 4) =
      placeMap W t '' stdSimplex ℝ (Fin 4) := fun t => by
    rw [hVW, image_placeMap_comp]
  have hspace : ∀ u : Fin (d.1 + 1) → ℝ, u ∈ tetrahedraSpace d ↔
      ∃ t, ∃ v : stdSimplex ℝ (Fin 4), placeMap V t v = u := fun u => by
    rw [hWspace]
    constructor
    · rintro ⟨t, v, rfl⟩
      obtain ⟨v', hv', e⟩ := (hplace t).superset (mem_image_of_mem _ v.2)
      exact ⟨t, ⟨v', hv'⟩, e⟩
    · rintro ⟨t, v, rfl⟩
      obtain ⟨v', hv', e⟩ := (hplace t).subset (mem_image_of_mem _ v.2)
      exact ⟨t, ⟨v', hv'⟩, e⟩
  rw [← hz.rim_eq]
  have key : ∀ u : tetrahedraSpace d, P u ∈ frontier X →
      (u ∈ flatSet V y ↔ ∃ o, (u : Fin (d.1 + 1) → ℝ) o ≠ 0 ∧
        |∑ v, (u : Fin (d.1 + 1) → ℝ) v * (z o v : ℝ)| = 1 / 2) := fun u hu => by
    refine mem_flatSet_iff_middle hVinj hy u ((hspace u).1 u.2) ?_ fun t a b hab ha hb => ?_
    · obtain ⟨t, v, hv⟩ := (hspace u).1 u.2
      obtain ⟨l, hl, hlab⟩ := hWmem t
      have hin : ∀ a, (u : Fin (d.1 + 1) → ℝ) a ≠ 0 → (a : ℕ) ∈ l := fun a ha => by
        obtain ⟨c, rfl⟩ : ∃ c, V t c = a := by
          by_contra hno
          push Not at hno
          exact ha (by rw [← hv, placeMap_apply_of_notMem t _ hno])
        exact (hlab _).1 ⟨σ t c, by rw [hVW]; rfl⟩
      exact fun a b c ha hb hc => hz.cocycle l hl a b c (hin a ha) (hin b hb) (hin c hc)
    · refine ⟨hz.abs_frontier_le u u.2 hu _ _ ha hb,
        le_antisymm (hgaps u u.2 hu t a b hab ha hb) ?_⟩
      have := abs_signedDiscs_le hy.numbers hs t hab
      rw [← hsum] at this
      exact_mod_cast this
  ext p
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hp⟩
    obtain ⟨t, v, hv, rfl⟩ := mem_iUnion.1 hu
    have hu' := (hspace _).2 ⟨t, v, rfl⟩
    exact ⟨_, hu', rfl, hp, (key ⟨_, hu'⟩ hp).1 ⟨t, v, hv, rfl⟩⟩
  · rintro ⟨u, hu, rfl, hp, hmid⟩
    obtain ⟨t, v, hv, e⟩ := (key ⟨u, hu⟩ hp).2 hmid
    exact ⟨⟨u, mem_iUnion.2 ⟨t, v, hv, e⟩, rfl⟩, hp⟩

end LowDimensionalTopology.Tower
