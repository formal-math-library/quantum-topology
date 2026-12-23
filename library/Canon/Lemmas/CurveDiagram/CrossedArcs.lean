import Canon.Skein.Diagram.Curve
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Two crossed arcs in the plane

The curve diagram made of the two diameters of the unit disc in the plane `ℂ`, the horizontal one
from `-1` to `1` and the vertical one from `-i` to `i`, with the four ends marked.  The two arcs
cross once, at `0`, and this is the one double point of the diagram.
-/

open Set Complex
open scoped Manifold ContDiff

namespace CurveDiagram

/-- The directions of the two crossed arcs: `1` for the arc `0` and `i` for the arc `1`. -/
noncomputable def crossedDir : Fin 2 → ℂ := ![1, I]

/-- The two crossed arcs as paths: the arc `j` is `t ↦ (2t - 1) • crossedDir j`. -/
noncomputable def crossedPath (c : Fin 2 ⊕ Fin 0) (t : ℝ) : ℂ :=
  c.elim (fun j => (2 * t - 1) • crossedDir j) Fin.elim0

theorem crossedDir_ne_zero (j : Fin 2) : crossedDir j ≠ 0 := by
  fin_cases j <;> simp [crossedDir]

theorem crossedPath_inl (j : Fin 2) (t : ℝ) :
    crossedPath (.inl j) t = (2 * t - 1) • crossedDir j := rfl

/-- Two parameters of the crossed arcs with one image are equal, or both lie over the crossing. -/
theorem crossedPath_eq_cases {a b : (Fin 2 ⊕ Fin 0) × ℝ}
    (h : crossedPath a.1 a.2 = crossedPath b.1 b.2) : a = b ∨ a.2 = 1 / 2 ∧ b.2 = 1 / 2 := by
  obtain ⟨i | i, s⟩ := a
  swap
  · exact i.elim0
  obtain ⟨j | j, t⟩ := b
  swap
  · exact j.elim0
  simp only [crossedPath_inl] at h
  have hre := congrArg re h
  have him := congrArg im h
  fin_cases i <;> fin_cases j <;> simp [crossedDir] at hre him
  · exact Or.inl (by rw [show s = t by linarith])
  · exact Or.inr ⟨by change s = 1 / 2; linarith, by change t = 1 / 2; linarith⟩
  · exact Or.inr ⟨by change s = 1 / 2; linarith, by change t = 1 / 2; linarith⟩
  · exact Or.inl (by rw [show s = t by linarith])

/-- Two distinct parameters of the crossed arcs with one image lie over the centre `0`. -/
theorem crossedPath_eq_zero_of_ne {a b : (Fin 2 ⊕ Fin 0) × ℝ} (hne : a ≠ b)
    (h : crossedPath a.1 a.2 = crossedPath b.1 b.2) : crossedPath a.1 a.2 = 0 := by
  rcases crossedPath_eq_cases h with h' | ⟨h1, -⟩
  · exact absurd h' hne
  obtain ⟨i | i, s⟩ := a
  swap
  · exact i.elim0
  simp only at h1
  subst h1
  simp [crossedPath]

theorem hasDerivAt_crossedPath (j : Fin 2) (t : ℝ) :
    HasDerivAt (crossedPath (.inl j)) ((2 : ℝ) • crossedDir j) t := by
  have h : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
  exact h.smul_const (crossedDir j)

theorem contDiff_crossedPath (c : Fin 2 ⊕ Fin 0) : ContDiff ℝ ∞ (crossedPath c) := by
  rcases c with j | j
  · change ContDiff ℝ ∞ fun t : ℝ => (2 * t - 1) • crossedDir j
    fun_prop
  · exact j.elim0

/-- The velocity of the arc `j` of the crossed arcs, as a manifold map. -/
theorem mfderiv_crossedPath (j : Fin 2) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (crossedPath (.inl j)) t (1 : ℝ) = (2 : ℝ) • crossedDir j := by
  rw [mfderiv_eq_fderiv, (hasDerivAt_crossedPath j t).hasFDerivAt.fderiv]
  exact one_smul ℝ _

/-- The velocities of the two crossed arcs are independent over `ℝ`. -/
theorem linearIndependent_crossedDir {i j : Fin 2} (hij : i ≠ j) :
    LinearIndependent ℝ ![(2 : ℝ) • crossedDir i, (2 : ℝ) • crossedDir j] := by
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have hre := congrArg re hxy
  have him := congrArg im hxy
  fin_cases i <;> fin_cases j <;> simp [crossedDir] at hre him hij <;>
    exact ⟨by linarith, by linarith⟩

variable [Fact (Module.finrank ℝ ℂ = 2)]

/-- The two diameters of the unit disc in the plane `ℂ`, from `-1` to `1` and from `-i` to `i`,
with their four ends marked: a curve diagram of two arcs with one crossing, at `0`. -/
noncomputable def crossedArcs : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({1, -1, I, -I} : Finset ℂ) where
  nA := 2
  nL := 0
  path := crossedPath
  contMDiffOn c := (contDiff_crossedPath c).contMDiff.contMDiffOn
  mfderivWithin_ne_zero c s hs := by
    rcases c with j | j
    swap
    · exact j.elim0
    intro h
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
      (uniqueDiffOn_Icc_zero_one s hs).uniqueMDiffWithinAt
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (crossedPath (.inl j)) s :=
      (contDiff_crossedPath (.inl j)).contMDiff.mdifferentiableAt (by simp)
    have h1 := mfderiv_crossedPath j s
    rw [← mfderivWithin_eq_mfderiv hu hd] at h1
    change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (crossedPath (.inl j)) (Icc 0 1) s = 0 at h
    rw [h] at h1
    exact smul_ne_zero two_ne_zero (crossedDir_ne_zero j) h1.symm
  periodic j := j.elim0
  end_mem j := by
    fin_cases j <;> simp [crossedPath, crossedDir] <;> norm_num
  notMem c s hs := by
    rcases c with j | j
    swap
    · exact j.elim0
    have h0 : (0 : ℝ) < s := hs.1
    have h1 : s < 1 := hs.2
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, empty_union]
    fin_cases j <;>
      simp [crossedPath, crossedDir, Complex.ext_iff] <;> constructor <;> intro h <;> linarith
  simple a b d _ _ _ hab had := by
    rcases crossedPath_eq_cases hab with h | ⟨h1, h2⟩
    · exact Or.inl h
    rcases crossedPath_eq_cases had with h | ⟨-, h3⟩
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
    simp only at h1 h2 h3
    subst h1 h2 h3
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  transverse a b _ _ hne hab := by
    rcases crossedPath_eq_cases hab with h | ⟨h1, h2⟩
    · exact absurd h hne
    obtain ⟨i | i, s⟩ := a
    swap
    · exact i.elim0
    obtain ⟨j | j, t⟩ := b
    swap
    · exact j.elim0
    simp only at h1 h2
    subst h1 h2
    rw [mfderiv_crossedPath, mfderiv_crossedPath]
    exact linearIndependent_crossedDir fun h => hne (by rw [h])
  doublePoints_finite := (finite_singleton (0 : ℂ)).subset fun x ⟨a, b, hne, _, _, hxa, hxb⟩ => by
    rw [mem_singleton_iff, ← hxa]
    exact crossedPath_eq_zero_of_ne hne (hxa.trans hxb.symm)

/-- The crossed arcs have one double point, the centre `0`. -/
theorem cross_crossedArcs : crossedArcs.cross = {(0 : ℂ)} := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · change ∃ a b : (Fin 2 ⊕ Fin 0) × ℝ, a ≠ b ∧ a.2 ∈ openDom a.1 ∧ b.2 ∈ openDom b.1 ∧
      crossedPath a.1 a.2 = x ∧ crossedPath b.1 b.2 = x at hx
    obtain ⟨a, b, hne, -, -, hxa, hxb⟩ := hx
    rw [mem_singleton_iff, ← hxa]
    exact crossedPath_eq_zero_of_ne hne (hxa.trans hxb.symm)
  · rintro x rfl
    change ∃ a b : (Fin 2 ⊕ Fin 0) × ℝ, a ≠ b ∧ a.2 ∈ openDom a.1 ∧ b.2 ∈ openDom b.1 ∧
      crossedPath a.1 a.2 = 0 ∧ crossedPath b.1 b.2 = 0
    refine ⟨(.inl 0, 1 / 2), (.inl 1, 1 / 2), by simp, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;> simp [crossedPath]

end CurveDiagram
