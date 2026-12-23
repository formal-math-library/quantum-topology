/-
Signs of paths of frames.
-/
import Canon.Lemmas.BareCurves.Linear.Sign
import Canon.Lemmas.FundamentalGroup.CocyclePotential

/-!
# Signs of paths of frames

A spin structure gives the paths of frames multiplicative signs.  Frames along a space close up on
its loops if and only if these signs are the changes of a sign of the points.

## Main results

* `BareCurves.IsSpinTest.exists_isCocycleOn`: the signs of paths.
* `BareCurves.exists_isPotentialAlong_iff`: frames that close up.
-/

open Manifold Set
open scoped ContDiff

namespace BareCurves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- The signs of paths of frames. -/
theorem IsSpinTest.exists_isCocycleOn (hc : IsSpinTest closes) :
    ∃ s : ∀ x y : OrientedFrameBundle o, Path x y → ℤˣ, VanKampen.IsCocycleOn univ s ∧
      ∀ c, closes c ↔ s _ _ (FundamentalGroup.circleLoop c) = 1 := by
  obtain ⟨s, h1, h2, h3⟩ := hc.exists_pathSign
  refine ⟨s, ⟨fun p q _ _ => h2 _ _ _ p q, fun p q _ _ h => h1 _ _ p q ?_⟩, h3⟩
  exact Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
    (h.map ⟨Subtype.val, continuous_subtype_val⟩)

/-- Frames close up if the signs of paths are the changes of a sign of the points. -/
theorem exists_isPotentialAlong_iff {s : ∀ x y : OrientedFrameBundle o, Path x y → ℤˣ}
    (hs : VanKampen.IsCocycleOn univ s)
    (hc : ∀ c, closes c ↔ s _ _ (FundamentalGroup.circleLoop c) = 1) {Y : Type*}
    [TopologicalSpace Y] (f : C(Y, OrientedFrameBundle o)) :
    (∃ t, VanKampen.IsPotentialAlong s f t) ↔ ∀ c : C(Circle, Y), closes (f.comp c) :=
  ⟨fun ⟨_, ht⟩ c => (hc _).2 (ht.circleLoop_eq_one c),
    fun h => hs.exists_isPotentialAlong fun c => (hc _).1 (h c)⟩

end BareCurves
