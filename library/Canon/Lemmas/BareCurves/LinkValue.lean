/-
The class of a framed link in the skein satisfies the relations of the skein.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Count
import Canon.Homfly.SkeinPushMap
import Canon.Lemmas.BareCurves.SkeinValue

/-!
# The class of a framed link

The class of a framed link in the framed skein of a thickened surface is a function of the link
that satisfies the relations of the skein.

## Main results

* `BareCurves.isSkeinValue_mk`: the class in a skein over any ring.
* `BareCurves.isSkeinValue_linkClass`: the class that counts surfaces.
-/

open Homfly SkeinCount

noncomputable section

namespace BareCurves

/-- The class of a link in a framed skein satisfies its relations. -/
theorem isSkeinValue_mk {R : Type*} [CommRing R] (F : Set ℂ) (v : Rˣ) (z : R) :
    IsSkeinValue (F := F) (fun _ => ()) (fun _ => v⁻¹) z (ClosedSkein.mk 1 v z) := by
  have h0 {w : Quot (α := ClosedLink F) (FramedCurves.Isotopic _) →₀ R}
      (h : w ∈ skeinRelators (Homfly.thickening F) (IsSurfaceTangle F ∅ ∅) 1 v z ∪
        circleRelators F v z) : ClosedSkein.proj F 1 v z w = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)
  have h1 (r : R) (L : ClosedLink F) : ClosedSkein.proj F 1 v z (Finsupp.single (Quot.mk _ L) r) =
      r • ClosedSkein.mk 1 v z L := by
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, smul_eq_mul, mul_one]
    rfl
  refine ⟨⟨fun D D' h => ?_, fun φ T T' hφ h h' hT => ?_⟩,
    fun φ Tp Tm Tz hφ hp hm hz hpm hpz => ?_, fun φ T T' hφ h h' hT => ?_⟩
  · exact congrArg (fun q => ClosedSkein.proj F 1 v z (Finsupp.single q 1)) (Quot.sound h)
  · have h2 := h0 (.inl (.inr ⟨φ, T, T', hφ, h, h', hT, rfl⟩))
    simpa [h1, sub_eq_zero, Units.smul_def] using h2
  · have h2 := h0 (.inl (.inl ⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, hpm, hpz, rfl⟩))
    simpa [h1, sub_eq_zero] using h2
  · have h2 := h0 (.inr ⟨φ, T, T', hφ, h, h', hT, rfl⟩)
    rw [map_sub, h1, h1, sub_eq_zero] at h2
    simpa using h2.symm

/-- **The official class of a link** satisfies the relations of the skein. -/
theorem isSkeinValue_linkClass (F : Set ℂ) :
    IsSkeinValue (F := F) (fun _ => ()) (fun _ => framingVar) (↑rootVar - ↑rootVar⁻¹)
      linkClass := by
  have h := isSkeinValue_mk F framingVar⁻¹ (↑rootVar - ↑rootVar⁻¹)
  rwa [inv_inv] at h

end BareCurves
