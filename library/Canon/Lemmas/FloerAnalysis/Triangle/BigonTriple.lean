/-
Triangles and disks of the plane between the real axis and, twice, the unit circle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerClasses
import Canon.Lemmas.FloerAnalysis.Triangle.PlaneSym
import Canon.Lemmas.HeegaardFloer.BigonDisk
import Canon.Lemmas.HeegaardFloer.BigonMultiplicity
import Canon.Lemmas.HeegaardFloer.SphereComplex

/-!
# A triple of curves with two corners

The real axis and the unit circle without `-i` meet at `-1` and `1`.  With the circle as the second
and the third family the multiplicity of a triangle or a disk above the real axis is half the
difference of its corners there, so it tells in which direction a disk runs.

## Main results

* `FloerAnalysis.BigonTriple.sub_of_isTriangleMultiplicity`,
  `FloerAnalysis.BigonTriple.sub_of_isClassMultiplicity`: triangles and disks with the axis.
* `FloerAnalysis.BigonTriple.eq_zero_of_isClassMultiplicity`: disks of the circle with itself.
* `FloerAnalysis.BigonTriple.nonempty_class`, `FloerAnalysis.BigonTriple.nonempty_triangleClass`: a
  disk from `-1` to `1` and a triangle at each of these points.
-/

open Complex Metric Set
open HeegaardFloer HeegaardFloer.PlaneModel HeegaardFloer.ModelDisk
open FloerAnalysis.TriangleModel

noncomputable section

namespace FloerAnalysis.BigonTriple

/-- The real axis. -/
def axis : Fin 1 → Set ℂ := single {w | w.im = 0}

/-- The unit circle without the point `-i`. -/
def arc : Fin 1 → Set ℂ := single {w | ‖w‖ = 1 ∧ w ≠ -I}

/-- A point of the upper half of the unit disc. -/
def above : ℂ := I / 2

/-- The point of the plane of a point of its first symmetric product. -/
def value (p : SymmetricProductSpace ℂ 1) : ℂ := planeSym.symm p 0

/-- The value of the point `w` is `w`. -/
theorem value_pt (w : ℂ) : value (pt w) = w := by
  rw [value, pt, ← planeSym_comp, Function.comp_apply, Diffeomorph.symm_apply_apply]

/-- The point above the axis lies on none of the curves. -/
theorem above_notMem : above ∉ ⋃ i, axis i ∪ arc i ∪ arc i := by
  simp [axis, arc, single, above]

/-- The multiplicity of a disk between the axis and the circle. -/
theorem sub_of_hasMultiplicity {x v : SymmetricProductSpace ℂ 1}
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1)}
    (hU : IsWhitneyDisk (torus axis) (torus arc) x v U) {n : ℤ}
    (h : HasMultiplicity SymmetricProductSpace.mk above U n) : value v - value x = 2 * n := by
  obtain ⟨u, rfl⟩ := exists_eq_symDisk U
  obtain ⟨hx, hv, ha, hb⟩ := hU
  have hu : ∀ z, value (symDisk u z) = u z := fun z => by rw [symDisk_apply, value_pt]
  have hW : IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} (value x) (value v) u :=
    ⟨fun z hz => by rw [← hu, hx z hz], fun z hz => by rw [← hu, hv z hz],
      fun z hz hre => (mk_mem_torus_single_iff _).1 (symDisk_apply u z ▸ ha z hz hre),
      fun z hz hre => (mk_mem_torus_single_iff _).1 (symDisk_apply u z ▸ hb z hz hre)⟩
  obtain ⟨b1, b2, b3, b4⟩ := boundary_of_isWhitneyDisk hW
  have hend : ∀ z : ℂ, ‖z‖ = 1 → z.re = 0 → diskExtension u z = 1 ∨ diskExtension u z = -1 :=
    fun z hz hre => eq_one_or_eq_neg_one_of_im_eq_zero (b1 z hz hre.ge) (b2 z hz hre.le).1
  obtain ⟨m, hm⟩ : ∃ m : ℤ, diskExtension u I - diskExtension u (-I) = 2 * m := by
    rcases hend I (by simp) (by simp) with e | e <;>
      rcases hend (-I) (by simp) (by simp) with e' | e' <;> rw [e, e']
    exacts [⟨0, by simp⟩, ⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨0, by simp⟩]
  have hn : above.im = 1 / 2 := by simp [above]
  have key := hasWinding_sub_of_im_pos (w₀ := above)
    ((continuousOn_diskExtension u).mono sphere_subset_closedBall) b1 b2
    (by norm_num [above]) (by rw [hn]; norm_num) hm
  rw [← b3, ← b4, hm, (hasWinding_of_hasMultiplicity (hasMultiplicity_symDisk_iff.1 h)).unique key]

/-- A disk between the axis and the circle has half the difference of its ends as multiplicity. -/
theorem sub_of_isClassMultiplicity {x v : SymmetricProductSpace ℂ 1}
    {φ : WhitneyClass (torus axis) (torus arc) x v} {n : ℤ}
    (h : IsClassMultiplicity axis arc above φ n) : value v - value x = 2 * n := by
  obtain ⟨U, hU, -, hn⟩ := h
  exact sub_of_hasMultiplicity hU hn

/-- A triangle has half the difference of the two corners on the axis as multiplicity. -/
theorem sub_of_isTriangleMultiplicity {x y v : SymmetricProductSpace ℂ 1}
    {ψ : TriangleClass (torus axis) (torus arc) (torus arc) x y v} {n : ℤ}
    (h : IsTriangleMultiplicity above ψ n) : value v - value x = 2 * n := by
  obtain ⟨U, ⟨hx, -, hv, ha, hb, hc⟩, -, hn⟩ := h
  exact sub_of_hasMultiplicity ⟨hx, hv, ha, fun z hz hre =>
    (le_total (z : ℂ).im 0).elim (hb z hz hre) (hc z hz hre)⟩ hn

/-- A disk of the circle with itself has no multiplicity: its boundary misses the ray below. -/
theorem eq_zero_of_isClassMultiplicity {y y' : SymmetricProductSpace ℂ 1}
    {φ : WhitneyClass (torus arc) (torus arc) y y'} {n : ℤ}
    (h : IsClassMultiplicity arc arc above φ n) : n = 0 := by
  obtain ⟨U, ⟨-, -, ha, hb⟩, -, hn⟩ := h
  obtain ⟨u, rfl⟩ := exists_eq_symDisk U
  have hu : ∀ z : ℂ, ‖z‖ = 1 → ‖diskExtension u z‖ = 1 ∧ diskExtension u z ≠ -I := fun z hz => by
    have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    rw [diskExtension_of_mem u hz']
    refine (mk_mem_torus_single_iff (A := {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) fun _ => u ⟨z, hz'⟩).1 ?_
    rw [← pt, ← symDisk_apply]
    exact (le_total 0 z.re).elim (ha ⟨z, hz'⟩ hz) (hb ⟨z, hz'⟩ hz)
  set g : ℂ → ℂ := fun z => -I * (diskExtension u z - above) with hg
  have hgc : ContinuousOn g (sphere 0 1) := continuousOn_const.mul
    (((continuousOn_diskExtension u).mono sphere_subset_closedBall).sub continuousOn_const)
  have hslit : ∀ z : ℂ, ‖z‖ = 1 → g z ∈ slitPlane := fun z hz => by
    obtain ⟨h1, h2⟩ := hu z hz
    rw [mem_slitPlane_iff, or_iff_not_imp_right, not_not]
    intro him
    have h0 : (diskExtension u z).re = 0 := by simpa [hg, above] using him
    have hsq := Complex.sq_norm (diskExtension u z)
    rw [h1, normSq_apply, h0] at hsq
    rcases eq_or_eq_neg_of_sq_eq_sq (diskExtension u z).im 1 (by linarith) with h4 | h4
    · simp only [hg, above, mul_re, neg_re, I_re, neg_im, I_im, sub_im, h4]
      norm_num
    · exact absurd (Complex.ext (by simp [h0]) (by simp [h4])) h2
  have h0 : HasWinding (fun z => exp (log (g z) / 2)) 0 :=
    hasWinding_of_re_pos (((hgc.clog fun z hz => hslit z (mem_sphere_zero_iff_norm.1 hz)).div_const
      2).cexp) fun z hz => by
        have := neg_pi_lt_arg (g z)
        have := (arg_le_pi (g z)).lt_of_ne (mem_slitPlane_iff_arg.1 (hslit z hz)).1
        rw [exp_re]
        refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
        simp only [div_ofNat_im, log_im, mem_Ioo]
        constructor <;> linarith
  have h1 := (h0.mul h0).congr (h := g) fun z hz => by
    rw [← Complex.exp_add, add_halves, exp_log (slitPlane_ne_zero (hslit z hz))]
  have h2 := (hasWinding_const (c := I) I_ne_zero).mul h1
  refine (hasWinding_of_hasMultiplicity (hasMultiplicity_symDisk_iff.1 hn)).unique
    (h2.congr fun z _ => ?_)
  simp only [hg]
  linear_combination (above - diskExtension u z) * I_mul_I

/-- There is a disk from `-1` to `1`. -/
theorem nonempty_class : Nonempty (WhitneyClass (torus axis) (torus arc) (pt (-1)) (pt 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := isWhitneyDisk_bigonDisk_punctured
  refine ⟨Quot.mk _ ⟨symDisk bigonDisk, fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_,
    fun z hz hre => ?_⟩⟩ <;> rw [symDisk_apply]
  · rw [h1 z hz]
  · rw [h2 z hz]
  · exact (mk_mem_torus_single_iff _).2 (h3 z hz hre)
  · exact (mk_mem_torus_single_iff _).2 (h4 z hz hre)

/-- At each of the two corners there is a triangle. -/
theorem nonempty_triangleClass {s : ℂ} (hs : s = 1 ∨ s = -1) :
    Nonempty (TriangleClass (torus axis) (torus arc) (torus arc) (pt s) (pt s) (pt s)) := by
  have ha : pt s ∈ torus axis :=
    (mk_mem_torus_single_iff _).2 (by rcases hs with rfl | rfl <;> simp)
  have hb : pt s ∈ torus arc := (mk_mem_torus_single_iff _).2 (by
    rcases hs with rfl | rfl <;> simp [Complex.ext_iff])
  exact ⟨Quot.mk _ ⟨ContinuousMap.const _ (pt s), fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => ha, fun _ _ _ _ => hb, fun _ _ _ _ => hb⟩⟩

end FloerAnalysis.BigonTriple

end
