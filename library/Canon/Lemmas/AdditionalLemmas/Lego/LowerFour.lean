/-
Paths in the lower half of the sphere with four holes.
-/
import Canon.FurtherNotions.SeamMoves.Witnesses.LowerHalf
import Canon.Surface.LegoGraph

/-!
# Paths below the holes of the sphere with four holes

The lower half of the standard sphere with four holes is a retract of the plane.  So paths there
with the same ends are homotopic.

## Main results

* `AdditionalLemmas.Lego.homotopic_of_im_nonpos_four`
-/

open Surface.Planar FurtherNotions.SeamMoves

namespace AdditionalLemmas.Lego

/-- Paths on and below the real axis with the same ends are homotopic in the sphere with four
holes. -/
theorem homotopic_of_im_nonpos_four {a b : holedDisc 4 fourHoles} {p q : Path a b}
    (hp : ∀ t, (p t : ℂ).im ≤ 0) (hq : ∀ t, (q t : ℂ).im ≤ 0) : p.Homotopic q := by
  have hr : ∀ x : holedDisc 4 fourHoles, (x : ℂ).im ≤ 0 → retract x = x := fun x h =>
    retract_eq ⟨x.2, h⟩
  refine ⟨⟨⟨⟨fun x => ⟨retract ((1 - (x.1 : ℝ) : ℝ) * p x.2 + (x.1 : ℝ) * q x.2),
    (retract_mem _).1⟩, ?_⟩, fun t => ?_, fun t => ?_⟩, ?_⟩⟩
  · have := continuous_retract
    fun_prop
  · exact Subtype.ext (by simpa using hr _ (hp t))
  · exact Subtype.ext (by simpa using hr _ (hq t))
  · have h : ∀ (s : unitInterval) (x : holedDisc 4 fourHoles), (x : ℂ).im ≤ 0 →
        retract ((1 - (s : ℝ) : ℝ) * x + (s : ℝ) * x) = x := fun s x hx => by
      rw [← add_mul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_mul, hr x hx]
    rintro s t (rfl | rfl)
    · exact Subtype.ext (by simpa using h s a (by simpa using hp 0))
    · exact Subtype.ext (by simpa using h s b (by simpa using hp 1))

end AdditionalLemmas.Lego
