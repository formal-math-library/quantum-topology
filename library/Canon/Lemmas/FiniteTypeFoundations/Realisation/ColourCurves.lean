import Canon.Lemmas.FurtherTheory.ClasperOrientation.Tripod

/-!
# The curves of the colours on the model surface

## Main results

* `FiniteTypeFoundations.exists_circles_colourCurve`
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- Points of the parallels of one surface agree only on one parallel and at one angle. -/
theorem eq_of_parallelPoint_eq {i j : Fin g} {s t : ℝ} (h : parallelPoint i s = parallelPoint j t) :
    i = j ∧ Circle.exp s = Circle.exp t := by
  have h1 := congrArg (handleCoord g i) h
  rw [parallelPoint, parallelPoint, handleCoord_handlePoint, handleCoord_handlePoint, sub_self,
    add_zero] at h1
  have hij : i = j := by
    by_contra hne
    have hd : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne (fun e : (i : ℕ) = j => hne (Fin.ext e)) with hlt | hlt
      · have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
        exact le_trans (by linarith) (le_abs_self _)
      · have : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hlt
        exact le_trans (by linarith) (neg_le_abs _)
    have hs := abs_le.1 (Real.abs_cos_le_one s)
    have ht := abs_le.1 (Real.abs_cos_le_one t)
    have : |((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)| ≤ 2 / 3 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  subst hij
  refine ⟨rfl, Circle.ext ?_⟩
  have hy : min 0 (Real.sin s / 3) = min 0 (Real.sin t / 3) := congrArg (· 1) h
  have hz : max 0 (Real.sin s / 3) = max 0 (Real.sin t / 3) := congrArg (· 2) h
  have hsin : Real.sin s = Real.sin t := by
    have := congrArg₂ (· + ·) hy hz
    simp only [min_add_max, zero_add] at this
    linarith
  have hcos : Real.cos s = Real.cos t := by linarith
  refine Complex.ext ?_ ?_ <;>
  simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hsin, hcos]

/-- Points of the meridians of one surface agree only on one meridian and at one angle. -/
theorem eq_of_meridianPoint_eq {i j : Fin g} {s t : ℝ} (h : meridianPoint i s = meridianPoint j t) :
    i = j ∧ Circle.exp s = Circle.exp t := by
  have h1 := congrArg (handleCoord g i) h
  rw [meridianPoint, meridianPoint, handleCoord_handlePoint, handleCoord_handlePoint, sub_self,
    add_zero, zero_add, eq_comm, sub_eq_zero, Nat.cast_inj] at h1
  have hy : Real.sin s / 12 = Real.sin t / 12 := congrArg (· 1) h
  have hz : 1 / 4 + Real.cos s / 12 = 1 / 4 + Real.cos t / 12 := congrArg (· 2) h
  refine ⟨Fin.ext h1.symm, Circle.ext (Complex.ext ?_ ?_)⟩ <;>
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> linarith

/-- **The curves of the colours are disjoint simple closed curves**.  The curve of the colour `j⁺`
has the class of the parallel `β_j` of the top surface, that of `j⁻` the class of the meridian `α_j`
of the bottom surface. -/
theorem exists_circles_colourCurve (g f : ℕ) :
    ∃ y : Fin g ⊕ Fin f → C(Circle, modelSurface g f),
      (∀ x t, y x (Circle.exp t) = colourCurve x t) ∧ (∀ x, IsEmbedding (y x)) ∧
      (Pairwise fun x x' => Disjoint (range (y x)) (range (y x'))) ∧
      (∀ j, firstHomologyMap (y (.inl j)) (loopClassInt (Circle.loop 0 1)) =
        firstHomologyMap (modelTop g f) (parallelClass j)) ∧
      ∀ j, firstHomologyMap (y (.inr j)) (loopClassInt (Circle.loop 0 1)) =
        firstHomologyMap (modelBottom g f) (meridianClass j) := by
  choose y hy using FurtherTheory.exists_colourCircle (g := g) (f := f)
  have key : ∀ {x x' : Fin g ⊕ Fin f} {s t : ℝ}, colourCurve x s = colourCurve x' t →
      x = x' ∧ Circle.exp s = Circle.exp t := by
    rintro (j | j) (j' | j') s t h
    · have := eq_of_parallelPoint_eq (congrArg Subtype.val (modelTop_injective h))
      exact ⟨congrArg _ this.1, this.2⟩
    · exact absurd h (modelTop_ne_modelBottom _ _)
    · exact absurd h.symm (modelTop_ne_modelBottom _ _)
    · have := eq_of_meridianPoint_eq (congrArg Subtype.val (modelBottom_injective h))
      exact ⟨congrArg _ this.1, this.2⟩
  have hl : ∀ x s, y x (Circle.loop 0 1 s) = colourCurve x (2 * Real.pi * s) := fun x s => by
    rw [← hy]
    refine congrArg (fun t => y x (Circle.exp t)) ?_
    push_cast
    ring
  refine ⟨y, hy, fun x => ((y x).continuous.isClosedEmbedding fun z z' h => ?_).isEmbedding,
    fun x x' hx => Set.disjoint_left.2 ?_, fun j => ?_, fun j => ?_⟩
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z'
    rw [hy, hy] at h
    exact (key h).2
  · rintro _ ⟨z, rfl⟩ ⟨z', h⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z'
    rw [hy, hy] at h
    exact hx (key h).1.symm
  · exact (firstHomologyMap_loopClassInt _ _).trans
      (firstHomologyMap_loopClassInt_of_forall _ fun s => (hl (.inl j) s).symm).symm
  · exact (firstHomologyMap_loopClassInt _ _).trans
      (firstHomologyMap_loopClassInt_of_forall _ fun s => (hl (.inr j) s).symm).symm

end FiniteTypeFoundations
