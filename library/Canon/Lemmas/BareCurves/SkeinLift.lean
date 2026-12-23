/-
Functions of links with the relations of the skein are linear functions on the skein.
-/
import Canon.Lemmas.BareCurves.SkeinValue

/-!
# The universal property of the skein

## Main result

* `BareCurves.IsSkeinValue.exists_linearMap`: a function of links that satisfies the relations of
  the skein is a linear function on the skein.
-/

open Homfly

namespace BareCurves

/-- A function of links with the relations of the skein is a linear function on the skein. -/
theorem IsSkeinValue.exists_linearMap {F : Set ℂ} {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {a : Rˣ} {z : R} {P : ClosedLink F → V}
    (hP : IsSkeinValue (fun _ => ()) (fun _ => a) z P) :
    ∃ f : ClosedSkein F 1 a⁻¹ z →ₗ[R] V, ∀ D, f (ClosedSkein.mk 1 a⁻¹ z D) = P D := by
  let l := Finsupp.linearCombination R (Quot.lift P hP.isotopic)
  have hl (D : ClosedLink F) (r : R) : l (Finsupp.single (Quot.mk _ D) r) = r • P D :=
    Finsupp.linearCombination_single ..
  refine ⟨Submodule.liftQ _ l (Submodule.span_le.2 fun w hw => ?_), fun D =>
    (hl D 1).trans (one_smul R _)⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  rcases hw with (⟨φ, Tp, Tm, Tz, h0, h1, h2, h3, h4, h5, rfl⟩ | ⟨φ, T, T', h0, h1, h2, h3, rfl⟩) |
    ⟨φ, T, T', h0, h1, h2, h3, rfl⟩
  · simpa [hl, sub_eq_zero] using hP.crossing φ Tp Tm Tz h0 h1 h2 h3 h4 h5
  · simpa [hl, sub_eq_zero, Units.smul_def] using hP.curl φ T T' h0 h1 h2 h3
  · simpa [hl, sub_eq_zero, sub_smul] using (hP.circle φ T T' h0 h1 h2 h3).symm

end BareCurves
