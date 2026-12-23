/-
Width one at the rims.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Basic
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalFibred.Stretch

/-!
# Width one at the rims

The stretch of the slabs makes a set that is straight at the rims straight there of width one,
with the same meetings with the middle discs.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsRimStraight.exists_stretch`: width one at the rims.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- A set straight at the rims becomes so with width one, with the same crossings. -/
theorem IsRimStraight.exists_stretch [CompactSpace X] {T : Set X} (hR : D.IsRimStraight T) :
    ∃ h : I → X ≃ₜ X, KeepsSet P h ∧ D.IsRimStraight (h 1 '' T) ∧
      (∀ x ∈ D.middle, h 1 x = x) ∧ D.rimCrossings (h 1 '' T) = D.rimCrossings T ∧
      ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ 1 →
        (D.slab i (z, t) ∈ h 1 '' T ↔ D.slab i (z, 0) ∈ h 1 '' T) := by
  obtain ⟨ε, hε, hε'⟩ := hR.exists_width
  obtain ⟨e, he0, he1, hee⟩ : ∃ e : ℝ, 0 < e ∧ e < 1 ∧ e ≤ ε :=
    ⟨min ε (1 / 2), lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
      min_le_left _ _⟩
  obtain ⟨h, hh, hslab, -⟩ := D.exists_stretch (X := X) he0 he1
  have hfix : ∀ x ∈ D.middle, h 1 x = x := fun x hx => by
    obtain ⟨i, ⟨z, r⟩, hr, rfl⟩ := mem_iUnion.1 hx
    obtain rfl : r = 0 := hr
    rw [hslab, stretch_eq_self he0 (by rw [abs_zero]; positivity)]
  have hmid : ∀ x ∈ D.middle, (x ∈ h 1 '' T ↔ x ∈ T) := fun x hx => by
    conv_lhs => rw [← hfix x hx]
    exact (h 1).injective.mem_set_image
  have h0 : ∀ i z, D.slab i (z, 0) ∈ D.middle := fun i z => mem_iUnion.2 ⟨i, (z, 0), rfl, rfl⟩
  have hwid : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ 1 →
      (D.slab i (z, t) ∈ h 1 '' T ↔ D.slab i (z, 0) ∈ h 1 '' T) := fun i z t hz ht => by
    obtain ⟨u, rfl⟩ := surjective_stretch he0 he1 1 t
    rw [hmid _ (h0 i z), ← hslab, (h 1).injective.mem_set_image,
      hε' i z u hz (((abs_stretch_le_one_iff he0 he1).1 ht).trans hee)]
  have hcross : D.rimCrossings (h 1 '' T) = D.rimCrossings T := by
    ext x
    exact ⟨fun hx => ⟨⟨(hmid x hx.1.2).1 hx.1.1, hx.1.2⟩, hx.2⟩,
      fun hx => ⟨⟨(hmid x hx.1.2).2 hx.1.1, hx.1.2⟩, hx.2⟩⟩
  exact ⟨h, hh, ⟨hcross ▸ hR.finite, fun i z hz hc hm => hR.notMem_corner i z hz hc
    ((hmid _ (h0 i z)).1 hm), 1, one_pos, hwid⟩, hfix, hcross, hwid⟩

end SkeinStructure.Guts.DiscSystem

end
