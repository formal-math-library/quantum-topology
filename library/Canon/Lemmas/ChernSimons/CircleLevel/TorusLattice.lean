/-
The lattice of the four-torus and the angle of its twist.
-/
import Canon.Lemmas.Manifold.FlatTorus

/-!
# The lattice of the four-torus

The integral vectors of `ℝ⁴`, the angle `n₀ x₁ + n₂ x₃` by which a bundle over the four-torus is
twisted, and the sections of the projection on the torus that extend a local inverse.

## Main definitions

* `CircleLevel.TorusBundle.IsIntegral`, `CircleLevel.TorusBundle.twistAngle`,
  `CircleLevel.TorusBundle.localSection`.
-/

open Manifold
open scoped ContDiff

noncomputable section

namespace CircleLevel.TorusBundle

/-- The covering space of the base. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 4)

/-- The coordinates of a vector are integers. -/
def IsIntegral (n : Space) : Prop :=
  ∀ i, ∃ k : ℤ, n i = k

/-- The angle of the twist. -/
def twistAngle (n x : Space) : ℝ :=
  n 0 * x 1 + n 2 * x 3

/-- The angle of the twist depends smoothly on both points. -/
theorem contDiff_twistAngle : ContDiff ℝ ∞ fun p : Space × Space => twistAngle p.1 p.2 := by
  have h : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : Space => x i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  exact (((h 0).comp contDiff_fst).mul ((h 1).comp contDiff_snd)).add
    (((h 2).comp contDiff_fst).mul ((h 3).comp contDiff_snd))

/-- Integral vectors add. -/
theorem IsIntegral.add {n m : Space} (hn : IsIntegral n) (hm : IsIntegral m) :
    IsIntegral (n + m) := fun i => by
  obtain ⟨a, ha⟩ := hn i
  obtain ⟨b, hb⟩ := hm i
  exact ⟨a + b, by rw [PiLp.add_apply, ha, hb, Int.cast_add]⟩

/-- Integral vectors have integral negatives. -/
theorem IsIntegral.neg {n : Space} (hn : IsIntegral n) : IsIntegral (-n) := fun i => by
  obtain ⟨a, ha⟩ := hn i
  exact ⟨-a, by rw [PiLp.neg_apply, ha, Int.cast_neg]⟩

/-- A translation by an integral vector does not move the image in the torus. -/
theorem proj_add_integral {n : Space} (hn : IsIntegral n) (x : Space) :
    FlatTorus.proj (x + n) = FlatTorus.proj x := by
  refine (FlatTorus.proj_eq_proj_iff.2 fun i => ?_).symm
  obtain ⟨k, hk⟩ := hn i
  exact ⟨k, by simp [hk]⟩

/-- The difference of two points with one image in the torus is integral. -/
theorem isIntegral_sub {x y : Space} (h : FlatTorus.proj x = FlatTorus.proj y) :
    IsIntegral (y - x) := fun i => by
  obtain ⟨k, hk⟩ := FlatTorus.proj_eq_proj_iff.1 h i
  exact ⟨k, by simp [hk]⟩

/-- A local inverse of the projection of the torus, extended by its section. -/
def localSection (U : Set (FlatTorus 4)) (ψ : FlatTorus 4 → Space) (b : FlatTorus 4) : Space :=
  open Classical in if b ∈ U then ψ b else FlatTorus.lift b

end CircleLevel.TorusBundle
