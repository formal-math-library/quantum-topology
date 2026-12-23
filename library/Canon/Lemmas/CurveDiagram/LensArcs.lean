/-
A segment and an arc of a parabola in the plane, which cross twice.
-/
import Canon.Skein.Diagram.Curve
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-!
# A lens in the plane

The curve diagram made of the segment of the real axis from `-3` to `3` and of the arc of the
parabola `y = 1 - x ^ 2` from `-3 - 8i` to `3 - 8i`, with the four ends marked.  The two arcs
cross twice, at `-1` and at `1`, and these are the two double points of the diagram.  Between
the crossings the two arcs bound a lens.

* `CurveDiagram.lensArcs`: the diagram.
* `CurveDiagram.cross_lensArcs`: its crossings are `1` and `-1`.
-/

open Set Complex
open scoped Manifold ContDiff

namespace CurveDiagram

/-- The heights of the two arcs of the lens above the point `x` of the real axis: `0` for the
arc `0`, the segment, and `1 - x ^ 2` for the arc `1`, the parabola. -/
noncomputable def lensHeight : Fin 2 → ℝ → ℝ := ![fun _ ↦ 0, fun x ↦ 1 - x ^ 2]

/-- The slopes of the two arcs of the lens above the point `x` of the real axis. -/
noncomputable def lensSlope : Fin 2 → ℝ → ℝ := ![fun _ ↦ 0, fun x ↦ -(2 * x)]

/-- The two arcs of the lens as paths: at the time `t` the arc `j` is above the point
`x = 6 t - 3` of the real axis, at the height `lensHeight j x`. -/
noncomputable def lensPath (c : Fin 2 ⊕ Fin 0) (t : ℝ) : ℂ :=
  c.elim (fun j ↦ ((6 * t - 3 : ℝ) : ℂ) + (lensHeight j (6 * t - 3) : ℝ) * I) Fin.elim0

/-- The arc `j` of the lens at the time `t`. -/
theorem lensPath_inl (j : Fin 2) (t : ℝ) :
    lensPath (.inl j) t = ((6 * t - 3 : ℝ) : ℂ) + (lensHeight j (6 * t - 3) : ℝ) * I :=
  rfl

/-- The real part of a point of an arc of the lens. -/
theorem re_lensPath (j : Fin 2) (t : ℝ) : (lensPath (.inl j) t).re = 6 * t - 3 := by
  simp [lensPath_inl]

/-- The imaginary part of a point of an arc of the lens. -/
theorem im_lensPath (j : Fin 2) (t : ℝ) :
    (lensPath (.inl j) t).im = lensHeight j (6 * t - 3) := by
  simp [lensPath_inl]

/-- The point of an arc of the lens at a given time, from its real and imaginary parts. -/
theorem lensPath_eq (j : Fin 2) (t : ℝ) {z : ℂ} (hre : z.re = 6 * t - 3)
    (him : z.im = lensHeight j (6 * t - 3)) : lensPath (.inl j) t = z :=
  Complex.ext ((re_lensPath j t).trans hre.symm) ((im_lensPath j t).trans him.symm)

/-- Two parameters of the arcs of the lens with one image are equal, or they are one time on
the two arcs, at which the arcs are above `1` or `-1`. -/
theorem lensPath_eq_cases {a b : (Fin 2 ⊕ Fin 0) × ℝ}
    (h : lensPath a.1 a.2 = lensPath b.1 b.2) :
    a = b ∨ a.2 = b.2 ∧ (6 * a.2 - 3) ^ 2 = 1 := by
  obtain ⟨i | i, s⟩ := a
  swap
  · exact i.elim0
  obtain ⟨j | j, t⟩ := b
  swap
  · exact j.elim0
  have hre := congrArg re h
  have him := congrArg im h
  simp only [re_lensPath, im_lensPath] at hre him
  obtain rfl : s = t := by linarith
  fin_cases i <;> fin_cases j
  · exact .inl rfl
  · refine .inr ⟨rfl, ?_⟩
    have h0 : (0 : ℝ) = 1 - (6 * s - 3) ^ 2 := him
    change (6 * s - 3) ^ 2 = 1
    linarith
  · refine .inr ⟨rfl, ?_⟩
    have h0 : 1 - (6 * s - 3) ^ 2 = (0 : ℝ) := him
    change (6 * s - 3) ^ 2 = 1
    linarith
  · exact .inl rfl

/-- Two distinct parameters of the arcs of the lens with one image lie over `1` or `-1`. -/
theorem lensPath_mem_of_ne {a b : (Fin 2 ⊕ Fin 0) × ℝ} (hne : a ≠ b)
    (h : lensPath a.1 a.2 = lensPath b.1 b.2) : lensPath a.1 a.2 ∈ ({1, -1} : Set ℂ) := by
  rcases lensPath_eq_cases h with h' | ⟨-, h1⟩
  · exact absurd h' hne
  obtain ⟨i | i, s⟩ := a
  swap
  · exact i.elim0
  simp only at h1
  have hx : 6 * s - 3 = 1 ∨ 6 * s - 3 = -1 := by
    rcases mul_eq_zero.1 (by linear_combination h1 : (6 * s - 3 - 1) * (6 * s - 3 + 1) = 0)
      with e | e
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  have hh : lensHeight i (6 * s - 3) = 0 := by
    fin_cases i
    · rfl
    · change 1 - (6 * s - 3) ^ 2 = 0
      linarith
  rw [lensPath_inl, hh, ofReal_zero, zero_mul, add_zero]
  rcases hx with e | e <;> rw [e] <;> simp

/-- The velocity of the arc `j` of the lens at the time `t`. -/
noncomputable def lensVelocity (j : Fin 2) (t : ℝ) : ℂ :=
  ((6 : ℝ) : ℂ) + ((lensSlope j (6 * t - 3) * 6 : ℝ) : ℂ) * I

/-- The arc `j` of the lens has the velocity `lensVelocity j t` at the time `t`. -/
theorem hasDerivAt_lensPath (j : Fin 2) (t : ℝ) :
    HasDerivAt (lensPath (.inl j)) (lensVelocity j t) t := by
  have h : HasDerivAt (fun t : ℝ ↦ 6 * t - 3) 6 t := by
    simpa using ((hasDerivAt_id t).const_mul 6).sub_const 3
  have hh : HasDerivAt (fun t : ℝ ↦ lensHeight j (6 * t - 3)) (lensSlope j (6 * t - 3) * 6) t := by
    fin_cases j
    · change HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) ((0 : ℝ) * 6) t
      rw [zero_mul]
      exact hasDerivAt_const t 0
    · change HasDerivAt (fun t : ℝ ↦ 1 - (6 * t - 3) ^ 2) (-(2 * (6 * t - 3)) * 6) t
      have e : -(2 * (6 * t - 3)) * 6 = -(((2 : ℕ) : ℝ) * (6 * t - 3) ^ (2 - 1) * 6) := by
        norm_num
      rw [e]
      exact (h.pow 2).const_sub 1
  exact h.ofReal_comp.add (hh.ofReal_comp.mul_const I)

/-- The arcs of the lens are smooth. -/
theorem contDiff_lensPath (c : Fin 2 ⊕ Fin 0) : ContDiff ℝ ∞ (lensPath c) := by
  rcases c with j | j
  · have h6 : ContDiff ℝ ∞ fun t : ℝ ↦ 6 * t - 3 :=
      (contDiff_const.mul contDiff_id).sub contDiff_const
    have hh : ContDiff ℝ ∞ (lensHeight j) := by
      fin_cases j
      · exact contDiff_const
      · exact contDiff_const.sub (contDiff_id.pow 2)
    exact (ofRealCLM.contDiff.comp h6).add
      ((ofRealCLM.contDiff.comp (hh.comp h6)).mul contDiff_const)
  · exact j.elim0

/-- The velocity of the arc `j` of the lens, as a manifold map. -/
theorem mfderiv_lensPath (j : Fin 2) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (lensPath (.inl j)) t (1 : ℝ) = lensVelocity j t := by
  rw [mfderiv_eq_fderiv, (hasDerivAt_lensPath j t).hasFDerivAt.fderiv]
  exact one_smul ℝ _

/-- The velocities of the arcs of the lens do not vanish. -/
theorem lensVelocity_ne_zero (j : Fin 2) (t : ℝ) : lensVelocity j t ≠ 0 := fun h ↦ by
  have h1 := congrArg re h
  simp [lensVelocity] at h1

/-- Where the two arcs of the lens cross, their velocities are independent over `ℝ`. -/
theorem linearIndependent_lensVelocity {i j : Fin 2} (hij : i ≠ j) {t : ℝ}
    (ht : (6 * t - 3) ^ 2 = 1) : LinearIndependent ℝ ![lensVelocity i t, lensVelocity j t] := by
  have hx : 6 * t - 3 ≠ 0 := fun h ↦ by
    rw [h] at ht
    norm_num at ht
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have hre := congrArg re hxy
  have him := congrArg im hxy
  fin_cases i <;> fin_cases j <;> simp [lensVelocity, lensSlope] at hre him hij
  · have hy : y = 0 := by
      rcases him with h | h
      · exact h
      · exact absurd h hx
    exact ⟨by linarith, hy⟩
  · have hx' : x = 0 := by
      rcases him with h | h
      · exact h
      · exact absurd h hx
    exact ⟨hx', by linarith⟩

variable [Fact (Module.finrank ℝ ℂ = 2)]

/-- The segment of the real axis from `-3` to `3` and the arc of the parabola `y = 1 - x ^ 2`
from `-3 - 8i` to `3 - 8i`, with their four ends marked: a curve diagram of two arcs with two
crossings, at `1` and at `-1`. -/
noncomputable def lensArcs :
    CurveDiagram 𝓘(ℝ, ℂ) ℂ ({3, -3, 3 - 8 * I, -3 - 8 * I} : Finset ℂ) where
  nA := 2
  nL := 0
  path := lensPath
  contMDiffOn c := (contDiff_lensPath c).contMDiff.contMDiffOn
  mfderivWithin_ne_zero c s hs := by
    rcases c with j | j
    swap
    · exact j.elim0
    intro h
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
      (uniqueDiffOn_Icc_zero_one s hs).uniqueMDiffWithinAt
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (lensPath (.inl j)) s :=
      (contDiff_lensPath (.inl j)).contMDiff.mdifferentiableAt (by simp)
    have h1 := mfderiv_lensPath j s
    rw [← mfderivWithin_eq_mfderiv hu hd] at h1
    change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (lensPath (.inl j)) (Icc 0 1) s = 0 at h
    rw [h] at h1
    exact lensVelocity_ne_zero j s h1.symm
  periodic j := j.elim0
  end_mem := Fin.forall_fin_two.2 ⟨by
    rw [lensPath_eq 0 0 (z := -3) (by norm_num) (by simp [lensHeight]),
      lensPath_eq 0 1 (z := 3) (by norm_num) (by simp [lensHeight])]
    simp, by
    rw [lensPath_eq 1 0 (z := -3 - 8 * I) (by norm_num) (by simp [lensHeight]; norm_num),
      lensPath_eq 1 1 (z := 3 - 8 * I) (by norm_num) (by simp [lensHeight]; norm_num)]
    simp⟩
  notMem c s hs := by
    rcases c with j | j
    swap
    · exact j.elim0
    have h0 : (0 : ℝ) < s := hs.1
    have h1 : s < 1 := hs.2
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, empty_union]
    intro hP
    have hre : (lensPath (.inl j) s).re = 3 ∨ (lensPath (.inl j) s).re = -3 := by
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hP
      rcases hP with e | e | e | e <;> rw [e] <;> simp
    rw [re_lensPath] at hre
    rcases hre with e | e <;> linarith
  simple a b d _ _ _ hab had := by
    rcases lensPath_eq_cases hab with h | ⟨h1, -⟩
    · exact Or.inl h
    rcases lensPath_eq_cases had with h | ⟨h2, -⟩
    · exact Or.inr (Or.inl h)
    obtain ⟨i | i, s⟩ := a
    swap
    · exact i.elim0
    obtain ⟨j | j, t⟩ := b
    swap
    · exact j.elim0
    obtain ⟨k | k, r⟩ := d
    swap
    · exact k.elim0
    simp only at h1 h2
    subst h1 h2
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  transverse a b _ _ hne hab := by
    rcases lensPath_eq_cases hab with h | ⟨h1, h2⟩
    · exact absurd h hne
    obtain ⟨i | i, s⟩ := a
    swap
    · exact i.elim0
    obtain ⟨j | j, t⟩ := b
    swap
    · exact j.elim0
    simp only at h1 h2
    subst h1
    rw [mfderiv_lensPath, mfderiv_lensPath]
    exact linearIndependent_lensVelocity (fun h ↦ hne (by rw [h])) h2
  doublePoints_finite := (toFinite ({1, -1} : Set ℂ)).subset
    fun x ⟨a, b, hne, _, _, hxa, hxb⟩ ↦ by
      rw [← hxa]
      exact lensPath_mem_of_ne hne (hxa.trans hxb.symm)

/-- The lens has two double points, `1` and `-1`. -/
theorem cross_lensArcs : lensArcs.cross = {1, -1} := by
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · change ∃ a b : (Fin 2 ⊕ Fin 0) × ℝ, a ≠ b ∧ a.2 ∈ openDom a.1 ∧ b.2 ∈ openDom b.1 ∧
      lensPath a.1 a.2 = x ∧ lensPath b.1 b.2 = x at hx
    obtain ⟨a, b, hne, -, -, hxa, hxb⟩ := hx
    rw [← hxa]
    exact lensPath_mem_of_ne hne (hxa.trans hxb.symm)
  · rintro x (rfl | rfl)
    · change ∃ a b : (Fin 2 ⊕ Fin 0) × ℝ, a ≠ b ∧ a.2 ∈ openDom a.1 ∧ b.2 ∈ openDom b.1 ∧
        lensPath a.1 a.2 = 1 ∧ lensPath b.1 b.2 = 1
      exact ⟨(.inl 0, 2 / 3), (.inl 1, 2 / 3), by simp, ⟨by norm_num, by norm_num⟩,
        ⟨by norm_num, by norm_num⟩,
        lensPath_eq 0 _ (by norm_num) (by simp [lensHeight]),
        lensPath_eq 1 _ (by norm_num) (by simp [lensHeight]; norm_num)⟩
    · change ∃ a b : (Fin 2 ⊕ Fin 0) × ℝ, a ≠ b ∧ a.2 ∈ openDom a.1 ∧ b.2 ∈ openDom b.1 ∧
        lensPath a.1 a.2 = -1 ∧ lensPath b.1 b.2 = -1
      exact ⟨(.inl 0, 1 / 3), (.inl 1, 1 / 3), by simp, ⟨by norm_num, by norm_num⟩,
        ⟨by norm_num, by norm_num⟩,
        lensPath_eq 0 _ (by norm_num) (by simp [lensHeight]),
        lensPath_eq 1 _ (by norm_num) (by simp [lensHeight]; norm_num)⟩

end CurveDiagram
