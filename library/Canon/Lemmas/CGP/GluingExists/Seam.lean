/-
The bicollar of a gluing of bordisms.
-/
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Manifold.CollarSqueeze

/-!
# The bicollar of a gluing

In a gluing the bicollar of the middle surface is an injective local diffeomorphism from
`ℝ × N`, which lies in the first piece exactly at the parameters `s ≤ 0` and in the second
exactly at `0 ≤ s`.

## Main results

* `BordismB.IsGluing.isLocalDiffeomorph_bicollar`, `BordismB.IsGluing.injective_bicollar`
* `BordismB.IsGluing.bicollar_mem_range_left_iff`,
  `BordismB.IsGluing.bicollar_mem_range_right_iff`
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The bicollar at a non-positive parameter. -/
theorem bicollar_of_nonpos {s : ℝ} (hs : s ≤ 0) (y : N.carrier) :
    bicollar W₁ W₂ j₁ j₂ (s, y) = j₁ (W₁.outCollar (Manifold.halfLineMk (-s), y)) :=
  if_pos hs

/-- The bicollar at a positive parameter. -/
theorem bicollar_of_pos {s : ℝ} (hs : 0 < s) (y : N.carrier) :
    bicollar W₁ W₂ j₁ j₂ (s, y) = j₂ (W₂.inCollar (Manifold.halfLineMk s, y)) :=
  if_neg (not_le.2 hs)

namespace IsGluing

variable (h : IsGluing W₁ W₂ X j₁ j₂)
include h

/-- The bicollar meets the first piece at the non-positive parameters only. -/
theorem bicollar_mem_range_left_iff (p : ℝ × N.carrier) :
    bicollar W₁ W₂ j₁ j₂ p ∈ range j₁ ↔ p.1 ≤ 0 := by
  obtain ⟨s, y⟩ := p
  refine ⟨fun ⟨w, hw⟩ => ?_, fun hs => ⟨_, (bicollar_of_nonpos hs y).symm⟩⟩
  by_contra hs
  rw [BordismB.bicollar_of_pos (not_le.1 hs)] at hw
  obtain ⟨y', -, he⟩ := (h.eq_iff _ _).1 hw
  have h1 := congrArg Manifold.halfLineCoord (Prod.mk.inj (W₂.injective_inCollar he)).1
  rw [Manifold.halfLineCoord_mk_of_nonneg (not_le.1 hs).le,
    Manifold.halfLineCoord_mk_of_nonneg le_rfl] at h1
  exact hs h1.le

/-- The bicollar meets the second piece at the non-negative parameters only. -/
theorem bicollar_mem_range_right_iff (p : ℝ × N.carrier) :
    bicollar W₁ W₂ j₁ j₂ p ∈ range j₂ ↔ 0 ≤ p.1 := by
  obtain ⟨s, y⟩ := p
  refine ⟨fun ⟨w, hw⟩ => ?_, fun hs => ⟨_, (h.bicollar_of_nonneg hs y).symm⟩⟩
  by_contra hs
  rw [bicollar_of_nonpos (not_le.1 hs).le] at hw
  obtain ⟨y', he, -⟩ := (h.eq_iff _ _).1 hw.symm
  have h1 := congrArg Manifold.halfLineCoord (Prod.mk.inj (W₁.injective_outCollar he)).1
  have hs' : s < 0 := not_le.1 hs
  rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith),
    Manifold.halfLineCoord_mk_of_nonneg le_rfl] at h1
  linarith

/-- The bicollar of a gluing is injective. -/
theorem injective_bicollar : Injective (bicollar W₁ W₂ j₁ j₂) := by
  rintro ⟨s, y⟩ ⟨t, z⟩ he
  rcases le_or_gt s 0 with hs | hs
  · have ht : t ≤ 0 := (h.bicollar_mem_range_left_iff (t, z)).1
      (he ▸ (h.bicollar_mem_range_left_iff (s, y)).2 hs)
    rw [bicollar_of_nonpos hs, bicollar_of_nonpos ht] at he
    obtain ⟨h1, h2⟩ := Prod.mk.inj (W₁.injective_outCollar (h.injective_left he))
    have h3 := congrArg Manifold.halfLineCoord h1
    rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith),
      Manifold.halfLineCoord_mk_of_nonneg (by linarith)] at h3
    exact Prod.ext (by linarith) h2
  · have ht : 0 ≤ t := (h.bicollar_mem_range_right_iff (t, z)).1
      (he ▸ (h.bicollar_mem_range_right_iff (s, y)).2 hs.le)
    rw [h.bicollar_of_nonneg hs.le, h.bicollar_of_nonneg ht] at he
    obtain ⟨h1, h2⟩ := Prod.mk.inj (W₂.injective_inCollar (h.injective_right he))
    have h3 := congrArg Manifold.halfLineCoord h1
    rw [Manifold.halfLineCoord_mk_of_nonneg hs.le, Manifold.halfLineCoord_mk_of_nonneg ht] at h3
    exact Prod.ext h3 h2

/-- **The bicollar of a gluing is a local diffeomorphism.** -/
theorem isLocalDiffeomorph_bicollar :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (bicollar W₁ W₂ j₁ j₂) := by
  rintro ⟨s, y⟩
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hout : W₁.outCollar (Manifold.halfLineMk (0 - s), y) ∉
        W₁.outCollar '' {p | p.1.1 0 = 0} := by
      rw [mem_outSeam_iff]
      rintro ⟨y', he⟩
      have h1 := congrArg Manifold.halfLineCoord (Prod.mk.inj (W₁.injective_outCollar he)).1
      rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith),
        Manifold.halfLineCoord_mk_of_nonneg le_rfl] at h1
      linarith
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _
        (Manifold.isLocalDiffeomorphAt_prod_halfLineMk_sub (a := 0) (p := (s, y)) hs)
        (W₁.isLocalDiffeomorph_outCollar _))
      (h.isLocalDiffeomorphAt_left _ hout)) ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (show ((s, y) : ℝ × N.carrier).1 < 0 from hs)] with p hp
    rw [bicollar_of_nonpos (le_of_lt hp) p.2]
    simp
  · exact h.isLocalDiffeomorphAt_bicollar y
  · have hin : W₂.inCollar (Manifold.halfLineMk (0 + s), y) ∉
        W₂.inCollar '' {p | p.1.1 0 = 0} := by
      rw [mem_inSeam_iff]
      rintro ⟨y', he⟩
      have h1 := congrArg Manifold.halfLineCoord (Prod.mk.inj (W₂.injective_inCollar he)).1
      rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith),
        Manifold.halfLineCoord_mk_of_nonneg le_rfl] at h1
      linarith
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _
        (Manifold.isLocalDiffeomorphAt_prod_halfLineMk_add (a := 0) (p := (s, y))
          (show -(0 : ℝ) < s by linarith))
        (W₂.isLocalDiffeomorph_inCollar _))
      (h.isLocalDiffeomorphAt_right _ hin)) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show (0 : ℝ) < ((s, y) : ℝ × N.carrier).1 from hs)] with p hp
    rw [BordismB.bicollar_of_pos hp p.2]
    simp

end IsGluing

end BordismB
