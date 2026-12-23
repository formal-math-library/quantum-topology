import Canon.Lemmas.DiscEmbedding.Grope.TorusLoops
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Mathlib.Topology.Homotopy.Contractible

/-!
# A spare torus kills the meridian

On a once punctured dual torus the puncture loop is the commutator of the two lines, so it is
null-homotopic as soon as the second line is.  Only one of the two curves of a torus has to be
null-homotopic off the stages: the other one need only stay off them.
-/

open Set
open scoped unitInterval

noncomputable section

namespace DiscEmbedding

variable {Y : Type*} [TopologicalSpace Y]

/-- **A spare torus kills the puncture loop.** If the second line of a periodic map of the
punctured plane is a null-homotopic loop, so is the circle round the puncture. -/
theorem nullhomotopic_puncture {f : ℂ → Y} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4)
    (hf : ContinuousOn f (puncturedPlane r))
    (hper : ∀ z ∈ puncturedPlane r, ∀ l ∈ gaussLattice, f (z + l) = f z)
    {v circ : C(Circle, Y)}
    (hv : ∀ s : ℝ, v (Circle.exp (2 * Real.pi * s)) =
      f (-(1 + Complex.I) / 2 + (s : ℂ) * Complex.I))
    (hcirc : ∀ s : ℝ, circ (Circle.exp (2 * Real.pi * s)) = f (r * circlePoint s))
    (hnull : v.Nullhomotopic) : circ.Nullhomotopic := by
  set c : ℂ := -(1 + Complex.I) / 2 with hc
  have hIm : ∀ t : ℝ, c + (t : ℂ) ∈ puncturedPlane r := fun t l hl => by
    obtain ⟨-, k, hk⟩ := mem_gaussLattice.1 hl
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    have h : (c + (t : ℂ) - l).im = -(1 / 2) - k := by simp [hc, hk]; ring
    rw [h]
    rcases le_or_gt 0 k with h0 | h0
    · have : (0 : ℝ) ≤ k := by exact_mod_cast h0
      rw [abs_of_neg (by linarith)]; linarith
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
      rw [abs_of_pos (by linarith)]; linarith
  have hone : f (c + 1) = f c := by
    refine hper c (by simpa using hIm 0) 1 ?_
    exact mem_gaussLattice.2 ⟨⟨1, by simp⟩, 0, by simp⟩
  let u : Path (f c) (f c) :=
    { toFun := fun t => f (c + ((t : ℝ) : ℂ))
      continuous_toFun := hf.comp_continuous (by fun_prop) fun t => hIm t
      source' := by simp
      target' := by simpa using hone }
  let pv : Path (f c) (f c) :=
    { toFun := fun t => v (Circle.exp (2 * Real.pi * (t : ℝ)))
      continuous_toFun := by fun_prop
      source' := by rw [hv]; simp
      target' := by
        rw [show Circle.exp (2 * Real.pi * ((1 : I) : ℝ)) = Circle.exp (2 * Real.pi * (0 : ℝ)) by
          simp [Circle.exp_two_pi], hv]
        simp }
  let pc : Path (f r) (f r) :=
    { toFun := fun t => circ (Circle.exp (2 * Real.pi * (t : ℝ)))
      continuous_toFun := by fun_prop
      source' := by rw [hcirc]; simp [circlePoint]
      target' := by
        rw [show Circle.exp (2 * Real.pi * ((1 : I) : ℝ)) = Circle.exp (2 * Real.pi * (0 : ℝ)) by
          simp [Circle.exp_two_pi], hcirc]
        simp [circlePoint] }
  obtain ⟨w, hw⟩ := exists_whisker_puncture (u := u) (v := pv) (circ := pc) hr hr' hf hper rfl
    (fun t => rfl) (fun t => hv t) fun t => hcirc t
  have hV := (FundamentalGroup.representsLoop_fromPath pv v fun t => rfl).eq_one_iff_nullhomotopic.2
    hnull
  refine (FundamentalGroup.representsLoop_fromPath pc circ fun t => rfl).eq_one_iff_nullhomotopic.1 ?_
  have hv0 : pv.Homotopic (Path.refl _) := Path.Homotopic.Quotient.exact hV
  -- the commutator is trivial
  have h1 : ((u.trans pv).trans (u.symm.trans pv.symm)).Homotopic (Path.refl _) := by
    refine ((Path.Homotopic.refl u).hcomp hv0 |>.hcomp
      ((Path.Homotopic.refl u.symm).hcomp hv0.symm₂)).trans ?_
    refine Path.Homotopic.Quotient.exact ?_
    simp
  have h2 := h1.symm.trans hw
  have h3 : Path.Homotopic.Quotient.mk pc = Path.Homotopic.Quotient.mk (Path.refl _) := by
    have h4 : Path.Homotopic.Quotient.mk ((w.symm.trans ((w.trans pc).trans w.symm)).trans w) =
        Path.Homotopic.Quotient.mk ((w.symm.trans (Path.refl _)).trans w) :=
      Path.Homotopic.Quotient.eq.2 (((Path.Homotopic.refl _).hcomp h2.symm).hcomp
        (Path.Homotopic.refl _))
    simp [← Path.Homotopic.Quotient.trans_assoc] at h4
    rwa [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl] at h4
  exact h3

end DiscEmbedding
