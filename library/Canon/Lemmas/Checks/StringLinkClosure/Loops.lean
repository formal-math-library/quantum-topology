/-
Loops that run along an arc, round a closed path and back along the arc.
-/
import Canon.Lemmas.FundamentalGroup.ConjLoop

/-!
# Loops along an arc

The meridians and longitudes of a string link are loops that run along an arc, then along a closed
path and back along the arc, with given speeds.  Their classes are the classes of the closed paths
with the base point carried back along the arc.

## Main results

* `Checks.StringLinkClosure.fromPath_of_thirds`, `Checks.StringLinkClosure.fromPath_of_quarters`
-/

open unitInterval FundamentalGroup

noncomputable section

namespace Checks.StringLinkClosure

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- A loop that runs along the path `A` in the first third of the time, along the closed path `c` in
the second and back along `A` in the last. -/
theorem fromPath_of_thirds (A : Path x y) (c : Path y y) (m : Path x x)
    (h : ∀ t : I, m t = if (t : ℝ) ≤ 1 / 3 then A.extend (3 * t)
      else if (t : ℝ) ≤ 2 / 3 then c.extend (3 * t - 1) else A.extend (3 * (1 - t))) :
    fromPath (Path.Homotopic.Quotient.mk m) =
      fundamentalGroupMulEquivOfPath A.symm (fromPath (Path.Homotopic.Quotient.mk c)) := by
  rw [← mk_trans_trans_symm]
  have hf : ∀ t : I, max (3 * (t : ℝ) / 4) ((3 * t - 1) / 2) ∈ I := fun t =>
    ⟨le_max_of_le_left (by linarith [t.2.1]), max_le (by linarith [t.2.2]) (by linarith [t.2.2])⟩
  let f : I → I := fun t => ⟨max (3 * (t : ℝ) / 4) ((3 * t - 1) / 2), hf t⟩
  have hfc : Continuous f := by fun_prop
  have hf0 : f 0 = 0 := Subtype.ext (by norm_num [f])
  have hf1 : f 1 = 1 := Subtype.ext (by norm_num [f])
  have hm : m = ((A.trans c).trans A.symm).reparam f hfc hf0 hf1 := by
    refine Path.ext (funext fun t => ?_)
    rw [h, Path.coe_reparam, Function.comp_apply, ← Path.extend_apply _ (f t).2]
    split_ifs with h1 h2
    · have e : ((f t : I) : ℝ) = 3 * t / 4 := max_eq_left (by linarith)
      rw [e, Path.extend_trans_of_le_half _ _ (by linarith),
        Path.extend_trans_of_le_half _ _ (by linarith)]
      congr 1
      ring
    · have e : ((f t : I) : ℝ) = 3 * t / 4 := max_eq_left (by linarith)
      rw [e, Path.extend_trans_of_le_half _ _ (by linarith),
        Path.extend_trans_of_half_le _ _ (by linarith)]
      congr 1
      ring
    · have e : ((f t : I) : ℝ) = (3 * t - 1) / 2 := max_eq_right (by linarith)
      rw [e, Path.extend_trans_of_half_le _ _ (by linarith), Path.extend_symm_apply]
      congr 1
      ring
  rw [hm]
  exact congrArg fromPath (Quotient.sound ⟨(Path.Homotopy.reparam _ f hfc hf0 hf1).symm⟩)

/-- A loop that runs along the path `A` in the first quarter of the time, along the closed path `c`
in the second, back along `A` in the third and along a null-homotopic loop `w` in the last. -/
theorem fromPath_of_quarters (A : Path x y) (c : Path y y) {w : Path x x}
    (hw : w.Homotopic (Path.refl x)) (l : Path x x)
    (h : ∀ t : I, l t = if (t : ℝ) ≤ 1 / 4 then A.extend (4 * t)
      else if (t : ℝ) ≤ 1 / 2 then c.extend (4 * t - 1)
      else if (t : ℝ) ≤ 3 / 4 then A.extend (3 - 4 * t) else w.extend (4 * t - 3)) :
    fromPath (Path.Homotopic.Quotient.mk l) =
      fundamentalGroupMulEquivOfPath A.symm (fromPath (Path.Homotopic.Quotient.mk c)) := by
  rw [← mk_trans_trans_symm]
  have hl : l = (A.trans c).trans (A.symm.trans w) := by
    refine Path.ext (funext fun t => ?_)
    rw [h, ← Path.extend_apply ((A.trans c).trans (A.symm.trans w)) t.2]
    split_ifs with h1 h2 h3
    · rw [Path.extend_trans_of_le_half _ _ (by linarith),
        Path.extend_trans_of_le_half _ _ (by linarith)]
      congr 1
      ring
    · rw [Path.extend_trans_of_le_half _ _ (by linarith),
        Path.extend_trans_of_half_le _ _ (by linarith)]
      congr 1
      ring
    · rw [Path.extend_trans_of_half_le _ _ (by linarith),
        Path.extend_trans_of_le_half _ _ (by linarith), Path.extend_symm_apply]
      congr 1
      ring
    · rw [Path.extend_trans_of_half_le _ _ (by linarith),
        Path.extend_trans_of_half_le _ _ (by linarith)]
      congr 1
      ring
  rw [hl]
  exact congrArg fromPath (Quotient.sound ((Path.Homotopic.refl _).hcomp
    (((Path.Homotopic.refl _).hcomp hw).trans ⟨Path.Homotopy.transRefl _⟩)))

end Checks.StringLinkClosure
