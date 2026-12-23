/-
The Seifert resolution as the state that respects the directions of the strands.
-/
import Canon.Lemmas.Diagram.Vogel.Basic

/-!
# The Seifert resolution respects the directions

The Seifert resolution of an oriented diagram is defined by the signs of the crossings.  It is the
only way to smooth every crossing in agreement with the directions of the strands.

## Main results

* `Diagram.PD.eq_seifertResolution_iff`: the Seifert resolution by the directions of the strands.
-/

namespace Diagram.PD

variable {D : PD} {o : D.Orientation} {s : D.State}

/-- **The Seifert resolution by the directions of the strands**: it is the only state that joins at
every crossing each end at which a strand arrives to one at which a strand leaves. -/
theorem eq_seifertResolution_iff :
    s = D.seifertResolution o ↔ ∀ d, o.out (D.smooth s d) = !o.out d := by
  refine ⟨fun h d => h ▸ D.out_smooth_seifert o d, fun hs => funext fun c => ?_⟩
  by_contra hne
  have h := D.out_smooth_seifert o (c, 0)
  have hopp : D.smooth (D.seifertResolution o) (c, 0) = D.opp (D.smooth s (c, 0)) := by
    have hb : D.seifertResolution o c = !s c := by
      cases hc : s c <;> simpa [hc] using hne
    unfold smooth opp
    simp only [hb]
    cases D.isOver (c, 0) <;> cases s c <;>
      simp only [Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true,
        if_true, if_false] <;>
      exact congrArg (Prod.mk c) (by decide)
  rw [hopp, o.out_opp, hs] at h
  cases hb : o.out (c, 0) <;> simp [hb] at h

end Diagram.PD
