/-
Windows in which a smoothing is one strand.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Interchange
import Canon.Lemmas.BarNatan.DiskCob3.PlaneMap

/-!
# Windows with one strand

## Main definitions

* `BarNatan.DiskCob3.IsStrand S g`: in the disc `g` the smoothing `S` is a diameter.
-/

open Set Metric Topology

namespace BarNatan.DiskCob3

variable {B : Set ℂ} {S S' : DiskCob3 B} {g k : ℂ ≃ₜ ℂ}

/-- Through the window `g` the smoothing `S` is seen as the real diameter of the unit disc. -/
structure IsStrand (S : DiskCob3 B) (g : ℂ ≃ₜ ℂ) : Prop where
  image_subset : g '' closedBall 0 1 ⊆ ball 0 1
  mem_iff : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ S.curve ↔ z.im = 0

namespace IsStrand

variable (hg : IsStrand S g)

include hg

/-- A homeomorphism of the disc carries windows with one strand to such windows. -/
theorem image (hk : Carries k S S') : IsStrand S' (g.trans k) where
  image_subset := by
    rintro _ ⟨w, hw, rfl⟩
    exact mem_ball_zero_iff.2 (hk.isInner.norm_lt_one
      (mem_ball_zero_iff.1 (hg.image_subset (mem_image_of_mem g hw))))
  mem_iff z hz := by
    rw [← hk.image_eq, Homeomorph.trans_apply, k.injective.mem_set_image, hg.mem_iff z hz]

/-- A cobordism that is vertical over a window with one strand has this strand at both ends. -/
theorem of_isVerticalOff {W : Set ℂ} {C : Set (ℂ × ℝ)} (hW : Disjoint W (g '' closedBall 0 1))
    (vC : IsVerticalOff W C) (hC : IsCobordism S S' C) : IsStrand S' g :=
  ⟨hg.image_subset, fun z hz => by
    rw [← hC.mem_curve_iff_of_isVerticalOff vC (disjoint_right.1 hW (mem_image_of_mem g hz)),
      hg.mem_iff z hz]⟩

/-- The points of the strand lie on one connected part of the smoothing. -/
theorem exists_isPreconnected {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w.im = 0) :
    ∃ A ⊆ S.curve, IsPreconnected A ∧ g w ∈ A ∧ g 0 ∈ A := by
  refine ⟨g '' (ball 0 1 ∩ {w | w.im = 0}), ?_, ?_, mem_image_of_mem g ⟨hw, hw0⟩,
    mem_image_of_mem g ⟨mem_ball_self one_pos, rfl⟩⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (hg.mem_iff v (ball_subset_closedBall hv.1)).2 hv.2
  · exact ((convex_ball (0 : ℂ) 1).inter
      (convex_hyperplane Complex.imLm.isLinear 0)).isPreconnected.image g g.continuous.continuousOn

/-- A window with one strand may be moved off the smoothing. -/
theorem trans (hk : ∀ z ∉ ball 0 1 \ S.curve, k z = z) : IsStrand S (g.trans k) := by
  have h1 : ∀ z, k z ∈ ball 0 1 \ S.curve ↔ z ∈ ball 0 1 \ S.curve := fun z => by
    refine ⟨fun h => by_contra fun hz => hz (hk z hz ▸ h), fun h => by_contra fun hz => ?_⟩
    rw [k.injective (hk _ hz)] at hz
    exact hz h
  constructor
  · rintro _ ⟨w, hw, rfl⟩
    by_cases h2 : g w ∈ ball 0 1 \ S.curve
    · exact ((h1 _).2 h2).1
    · exact (hk _ h2).symm ▸ hg.image_subset (mem_image_of_mem g hw)
  · intro w hw
    rw [← hg.mem_iff w hw, Homeomorph.trans_apply]
    by_cases h2 : g w ∈ ball 0 1 \ S.curve
    · exact iff_of_false ((h1 _).2 h2).2 h2.2
    · rw [hk _ h2]

end IsStrand

end BarNatan.DiskCob3
