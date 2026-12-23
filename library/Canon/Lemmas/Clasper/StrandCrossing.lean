/-
Arcs that are graphs over the interval in a thickened normed space, and two strands that cross
once.
-/
import Canon.Clasper.CurveSystem
import Canon.Lemmas.Clasper.CurveSystem
import Canon.Lemmas.Clasper.Interval
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# A crossing change between two strands

In the thickened space `F × [0, 1]` over a normed space `F`, a system of arcs that are graphs
`t ↦ (q i t, t)` over the interval sits properly, and its velocities and the drifts of a family
of such systems are computed from ordinary derivatives.

The example is a family of two strands in the thickened plane `ℂ × [0, 1]`: the strand `0` is
the vertical segment over the origin, and the strand `1` runs over the path
`t ↦ t - 1/2 + s t (1 - t) i`, which passes the origin on the side given by the sign of `s`.
The two strands meet only for `s = 0`, in one point, and there the velocities of the strands and
the velocity of their separation are linearly independent.  So the family has the smoothness,
the velocities, the coincidences and, for one of the two orientations of the thickened plane,
the frames of an unfolding with one double point.  Its members off the wall `s = 0` are string
links of one pattern (`Clasper.exists_link_strandFamily`).

## Main definitions

* `Clasper.graphSystem`: the system of arcs `t ↦ (q i t, t)`.
* `Clasper.crossingStrand`, `Clasper.strandFamily`: the two moving points and the family of
  pairs of strands.
-/

open scoped Manifold ContDiff
open Set Module

namespace Clasper

/-! ### Arcs that are graphs over the interval, in a thickened normed space -/

section Graph

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n k : ℕ}

/-- The system of the `n` arcs `t ↦ (q i t, t)` in the thickened space `F × [0, 1]`, without
closed curves. -/
def graphSystem (q : Fin n → ℝ → F) : CurveParam n 0 → F × unitInterval :=
  Sum.elim (fun p => (q p.1 p.2, p.2)) (fun p => p.1.elim0)

/-- The derivative along the interval `[0, 1]` of the restriction of a curve in a normed space:
on the unit tangent vector of the interval it is the usual derivative. -/
theorem mfderiv_comp_subtypeVal_Icc_one_of_normedSpace {g : ℝ → F} (t : unitInterval)
    (hg : DifferentiableAt ℝ g t) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, F) (fun s : unitInterval => g s) t 1 = deriv g t := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) g (t : ℝ) := hg.mdifferentiableAt
  have h2 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) t :=
    contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) (by simp)
  have h3 := mfderiv_comp t h1 h2
  have h4 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) t 1 = (1 : ℝ) :=
    mfderiv_subtypeVal_Icc_one t
  have h5 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) g (t : ℝ) = fderiv ℝ g t := mfderiv_eq_fderiv
  have h6 : mfderiv (𝓡∂ 1) 𝓘(ℝ, F) (fun s : unitInterval => g s) t 1
      = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) g (t : ℝ)
          (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) t 1) :=
    congrArg (fun φ => φ 1) h3
  have h7 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) g (t : ℝ)
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) t 1) = fderiv ℝ g t (1 : ℝ) :=
    (congrArg (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) g (t : ℝ)) h4).trans
      (congrArg (fun φ : ℝ →L[ℝ] F => φ 1) h5)
  have h8 : fderiv ℝ g t (1 : ℝ) = deriv g t := fderiv_apply_one_eq_deriv
  exact h6.trans (h7.trans h8)

/-- The velocity of an arc that is a graph over the interval. -/
theorem velocity_graphSystem (q : Fin n → ℝ → F) (i : Fin n) (t : unitInterval)
    (hq : DifferentiableAt ℝ (q i) t) :
    velocity (𝓘(ℝ, F).prod (𝓡∂ 1)) (graphSystem q) (Sum.inl (i, t)) =
      ((deriv (q i) t, (1 : TangentSpace (𝓡∂ 1) t)) : F × EuclideanSpace ℝ (Fin 1)) := by
  have hf : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, F) (fun s : unitInterval => q i s) t :=
    hq.mdifferentiableAt.comp t
      (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) (by simp))
  have hg : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (fun s : unitInterval => s) t := mdifferentiableAt_id
  have h := mfderiv_prodMk hf hg
  show mfderiv (𝓡∂ 1) (𝓘(ℝ, F).prod (𝓡∂ 1)) (fun s : unitInterval => (q i s, s)) t 1 = _
  rw [h]
  refine Prod.ext ?_ ?_
  · exact mfderiv_comp_subtypeVal_Icc_one_of_normedSpace t hq
  · show mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun s : unitInterval => s) t 1 = 1
    rw [show (fun s : unitInterval => s) = id from rfl, mfderiv_id]
    rfl

/-- The drift of a point of a family of arcs that are graphs over the interval. -/
theorem drift_graphSystem (Q : (Fin k → ℝ) → Fin n → ℝ → F) (u : Fin k → ℝ) (l : Fin k)
    (i : Fin n) (t : unitInterval)
    (hQ : DifferentiableAt ℝ (fun s => Q (Function.update u l s) i t) (u l)) :
    drift (𝓘(ℝ, F).prod (𝓡∂ 1)) (fun u => graphSystem (Q u)) u l (Sum.inl (i, t)) =
      ((deriv (fun s => Q (Function.update u l s) i t) (u l), 0) :
        F × EuclideanSpace ℝ (Fin 1)) := by
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun s => Q (Function.update u l s) i t) (u l) :=
    hQ.mdifferentiableAt
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun _ : ℝ => t) (u l) := mdifferentiableAt_const
  have h := mfderiv_prodMk hf hg
  show mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, F).prod (𝓡∂ 1))
    (fun s => (Q (Function.update u l s) i t, t)) (u l) (1 : ℝ) = _
  rw [h]
  refine Prod.ext ?_ ?_
  · have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun s => Q (Function.update u l s) i t) (u l) =
        fderiv ℝ (fun s => Q (Function.update u l s) i t) (u l) := mfderiv_eq_fderiv
    exact (congrArg (fun φ : ℝ →L[ℝ] F => φ 1) h1).trans fderiv_apply_one_eq_deriv
  · show mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun _ : ℝ => t) (u l) (1 : ℝ) = 0
    rw [mfderiv_const]
    rfl

/-- A family of arcs that are graphs over the interval is smooth in the parameter of the family
and the point of the interval together. -/
theorem contMDiff_graphSystem (Q : (Fin k → ℝ) → Fin n → ℝ → F) (i : Fin n)
    (hQ : ContDiff ℝ ∞ fun z : (Fin k → ℝ) × ℝ => Q z.1 i z.2) :
    ContMDiff (𝓘(ℝ, Fin k → ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, F).prod (𝓡∂ 1)) ∞
      fun p : (Fin k → ℝ) × unitInterval => graphSystem (Q p.1) (Sum.inl (i, p.2)) := by
  have h1 : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, (Fin k → ℝ) × ℝ) ∞
      fun p : (Fin k → ℝ) × unitInterval => (p.1, (p.2 : ℝ)) :=
    contMDiff_fst.prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  exact (hQ.contMDiff.comp h1).prodMk contMDiff_snd

/-- A system of arcs that are graphs over the interval sits properly in the thickened space. -/
theorem isProper_graphSystem (q : Fin n → ℝ → F) :
    IsProper (𝓘(ℝ, F).prod (𝓡∂ 1)) (graphSystem q) := by
  refine ⟨fun i t => ?_, fun i t ht => ?_, fun j => j.elim0⟩
  · show (q i t, t) ∈ (𝓘(ℝ, F).prod (𝓡∂ 1)).boundary (F × unitInterval) ↔ _
    rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    constructor
    · rintro ⟨-, h | h⟩
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
    · rintro (h | h)
      · exact ⟨trivial, Or.inl (Subtype.ext h)⟩
      · exact ⟨trivial, Or.inr (Subtype.ext h)⟩
  · refine ⟨fun p => (p.2 : ℝ) * (1 - (p.2 : ℝ)), ?_, ?_, ?_⟩
    · have h1 : ContMDiff (𝓘(ℝ, F).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
          (fun p : F × unitInterval => (p.2 : ℝ)) :=
        contMDiff_subtypeVal_Icc.comp contMDiff_snd
      have h2 : ContDiff ℝ ∞ (fun r : ℝ => r * (1 - r)) :=
        contDiff_id.mul (contDiff_const.sub contDiff_id)
      exact h2.contMDiff.comp h1
    · intro p hp
      rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc] at hp
      rcases hp.2 with h | h
      · have h' : (p.2 : ℝ) = 0 := congrArg Subtype.val h
        show (p.2 : ℝ) * (1 - (p.2 : ℝ)) = 0
        rw [h']
        ring
      · have h' : (p.2 : ℝ) = 1 := congrArg Subtype.val h
        show (p.2 : ℝ) * (1 - (p.2 : ℝ)) = 0
        rw [h']
        ring
    · intro h0
      have h2 : HasDerivAt (fun r : ℝ => r * (1 - r)) (1 * (1 - (t : ℝ)) + (t : ℝ) * -1) (t : ℝ) :=
        (hasDerivAt_id' (t : ℝ)).mul ((hasDerivAt_id' (t : ℝ)).const_sub 1)
      have h1 := mfderiv_comp_subtypeVal_Icc_one (g := fun r : ℝ => r * (1 - r)) t
        h2.differentiableAt
      change mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : unitInterval => (s : ℝ) * (1 - (s : ℝ))) t = 0 at h0
      rw [h0, h2.deriv] at h1
      have h3 : (0 : ℝ) = 1 * (1 - (t : ℝ)) + (t : ℝ) * -1 := h1
      rcases ht with ht | ht
      · rw [ht] at h3
        norm_num at h3
      · rw [ht] at h3
        norm_num at h3

/-- The arcs of a system of graphs over the interval have nowhere vanishing velocity. -/
theorem velocity_graphSystem_ne_zero (q : Fin n → ℝ → F) (hq : ∀ i, Differentiable ℝ (q i))
    (x : CurveParam n 0) : velocity (𝓘(ℝ, F).prod (𝓡∂ 1)) (graphSystem q) x ≠ 0 := by
  rcases x with ⟨i, t⟩ | p
  · rw [velocity_graphSystem q i t (hq i t)]
    intro h
    exact one_tangentSpace_Icc_ne_zero t (congrArg Prod.snd h)
  · exact p.1.elim0

end Graph

/-! ### Two strands that cross once -/

/-- Two moving points of the plane: the point `0` rests at the origin, and the point `1` moves
from `-1/2` to `1/2`, at the time `t` through `t - 1/2 + s t (1 - t) i`: it passes the origin
on the side given by the sign of `s`, and runs through the origin at the time `1/2` when
`s = 0`. -/
noncomputable def crossingStrand (s : ℝ) (i : Fin 2) (t : ℝ) : ℂ :=
  if i = 0 then 0 else ((t - 1 / 2 : ℝ) : ℂ) + ((s * (t * (1 - t)) : ℝ) : ℂ) * Complex.I

/-- The point `0` rests at the origin. -/
theorem crossingStrand_zero (s t : ℝ) : crossingStrand s 0 t = 0 := rfl

/-- The point `1` is at `t - 1/2 + s t (1 - t) i` at the time `t`. -/
theorem crossingStrand_one (s t : ℝ) :
    crossingStrand s 1 t = ((t - 1 / 2 : ℝ) : ℂ) + ((s * (t * (1 - t)) : ℝ) : ℂ) * Complex.I :=
  rfl

/-- The two points meet exactly at the time `1/2` and for `s = 0`. -/
theorem crossingStrand_zero_eq_one_iff (s t : ℝ) :
    crossingStrand s 0 t = crossingStrand s 1 t ↔ t = 1 / 2 ∧ s = 0 := by
  rw [crossingStrand_zero, crossingStrand_one, Complex.ext_iff]
  simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_im,
    Complex.add_im, Complex.mul_im, zero_add]
  constructor
  · rintro ⟨h1, h2⟩
    have ht : t = 1 / 2 := by linarith
    refine ⟨ht, ?_⟩
    rw [ht] at h2
    linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- The moving points depend smoothly on the parameter and the time together. -/
theorem contDiff_crossingStrand (i : Fin 2) :
    ContDiff ℝ ∞ fun z : (Fin 1 → ℝ) × ℝ => crossingStrand (z.1 0) i z.2 := by
  fin_cases i
  · exact contDiff_const
  · have h1 : ContDiff ℝ ∞ fun z : (Fin 1 → ℝ) × ℝ => z.2 := contDiff_snd
    have h0 : ContDiff ℝ ∞ fun z : (Fin 1 → ℝ) × ℝ => z.1 0 :=
      (contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_fst
    have hre : ContDiff ℝ ∞ fun z : (Fin 1 → ℝ) × ℝ => ((z.2 - 1 / 2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (h1.sub contDiff_const)
    have him : ContDiff ℝ ∞ fun z : (Fin 1 → ℝ) × ℝ => ((z.1 0 * (z.2 * (1 - z.2)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (h0.mul (h1.mul (contDiff_const.sub h1)))
    exact hre.add (him.mul contDiff_const)

/-- The velocity of the moving point `1`. -/
theorem hasDerivAt_crossingStrand_one (s t : ℝ) :
    HasDerivAt (crossingStrand s 1) (1 + ((s * (1 - 2 * t) : ℝ) : ℂ) * Complex.I) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((t - 1 / 2 : ℝ) : ℂ)) 1 t := by
    have := ((hasDerivAt_id t).sub_const (1 / 2)).ofReal_comp
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => ((s * (t * (1 - t)) : ℝ) : ℂ))
      ((s * (1 - 2 * t) : ℝ) : ℂ) t := by
    have h3 : HasDerivAt (fun t : ℝ => s * (t * (1 - t))) (s * (1 * (1 - t) + t * -1)) t :=
      ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)).const_mul s
    have h4 : s * (1 * (1 - t) + t * -1) = s * (1 - 2 * t) := by ring
    rw [h4] at h3
    exact h3.ofReal_comp
  exact h1.add (h2.mul_const Complex.I)

/-- The velocity of the moving point `1` when the parameter varies. -/
theorem hasDerivAt_crossingStrand_param (s t : ℝ) :
    HasDerivAt (fun s => crossingStrand s 1 t) (((t * (1 - t) : ℝ) : ℂ) * Complex.I) s := by
  have h2 : HasDerivAt (fun s : ℝ => ((s * (t * (1 - t)) : ℝ) : ℂ)) ((t * (1 - t) : ℝ) : ℂ) s := by
    have h3 : HasDerivAt (fun s : ℝ => s * (t * (1 - t))) (1 * (t * (1 - t))) s :=
      (hasDerivAt_id' s).mul_const _
    rw [one_mul] at h3
    exact h3.ofReal_comp
  have h := (h2.mul_const Complex.I).const_add ((t - 1 / 2 : ℝ) : ℂ)
  exact h

/-- The time `1/2`. -/
noncomputable def halfTime : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The family of pairs of strands in the thickened plane traced by the two moving points: the
strand `0` is the vertical segment over the origin, and the strand `1` passes it on the side
given by the sign of `u 0`. -/
noncomputable def strandFamily (u : Fin 1 → ℝ) : CurveParam 2 0 → ℂ × unitInterval :=
  graphSystem (crossingStrand (u 0))

/-- The point of the strand `1` at the time `1/2`. -/
noncomputable def strandA : Fin 1 → CurveParam 2 0 := fun _ => Sum.inl (1, halfTime)

/-- The point of the strand `0` at the time `1/2`. -/
noncomputable def strandB : Fin 1 → CurveParam 2 0 := fun _ => Sum.inl (0, halfTime)

/-- The value of the family of two strands at a parameter of an arc. -/
theorem strandFamily_inl (u : Fin 1 → ℝ) (i : Fin 2) (t : unitInterval) :
    strandFamily u (Sum.inl (i, t)) = (crossingStrand (u 0) i t, t) := rfl

/-- The coincidences of the members of the family of strands: the two strands meet only for
`u 0 = 0`, and then only at the time `1/2`. -/
theorem strandFamily_eq_iff (u : Fin 1 → ℝ) (x y : CurveParam 2 0) :
    strandFamily u x = strandFamily u y ↔ SameParam x y ∨ ∃ l, u l = 0 ∧
      ((SameParam x (strandA l) ∧ SameParam y (strandB l)) ∨
        (SameParam x (strandB l) ∧ SameParam y (strandA l))) := by
  have hl : ∀ l : Fin 1, u l = u 0 := fun l => by rw [Subsingleton.elim l 0]
  have hhalf : ∀ t : unitInterval, t = halfTime ↔ (t : ℝ) = 1 / 2 := fun t =>
    ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
  rcases x with ⟨i, t⟩ | p
  swap
  · exact p.1.elim0
  rcases y with ⟨i', t'⟩ | p
  swap
  · exact p.1.elim0
  rw [strandFamily_inl, strandFamily_inl]
  simp only [strandA, strandB, sameParam_inl_inl, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, rfl⟩
    by_cases hii : i = i'
    · exact Or.inl ⟨hii, rfl⟩
    · refine Or.inr ⟨0, ?_⟩
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ i' = 1) ∨ (i = 1 ∧ i' = 0) := by
        fin_cases i <;> fin_cases i' <;> simp at hii ⊢
      · obtain ⟨ht, hs⟩ := (crossingStrand_zero_eq_one_iff _ _).1 h1
        exact ⟨hs, Or.inr ⟨⟨rfl, (hhalf t).2 ht⟩, ⟨rfl, (hhalf t).2 ht⟩⟩⟩
      · obtain ⟨ht, hs⟩ := (crossingStrand_zero_eq_one_iff _ _).1 h1.symm
        exact ⟨hs, Or.inl ⟨⟨rfl, (hhalf t).2 ht⟩, ⟨rfl, (hhalf t).2 ht⟩⟩⟩
  · rintro (⟨rfl, rfl⟩ | ⟨l, hu, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩)
    · exact ⟨rfl, rfl⟩
    · exact ⟨((crossingStrand_zero_eq_one_iff _ _).2 ⟨rfl, (hl l).symm.trans hu⟩).symm, rfl⟩
    · exact ⟨(crossingStrand_zero_eq_one_iff _ _).2 ⟨rfl, (hl l).symm.trans hu⟩, rfl⟩

/-- The end points of the strands do not depend on the parameter. -/
theorem strandFamily_ends (u : Fin 1 → ℝ) (i : Fin 2) :
    strandFamily u (Sum.inl (i, 0)) = strandFamily 0 (Sum.inl (i, 0)) ∧
      strandFamily u (Sum.inl (i, 1)) = strandFamily 0 (Sum.inl (i, 1)) := by
  rw [strandFamily_inl, strandFamily_inl, strandFamily_inl, strandFamily_inl]
  fin_cases i
  · exact ⟨rfl, rfl⟩
  · refine ⟨Prod.ext ?_ rfl, Prod.ext ?_ rfl⟩
    · show crossingStrand (u 0) 1 ((0 : unitInterval) : ℝ) =
        crossingStrand 0 1 ((0 : unitInterval) : ℝ)
      rw [crossingStrand_one, crossingStrand_one]
      simp
    · show crossingStrand (u 0) 1 ((1 : unitInterval) : ℝ) =
        crossingStrand 0 1 ((1 : unitInterval) : ℝ)
      rw [crossingStrand_one, crossingStrand_one]
      simp

/-- The members of the family of strands have nowhere vanishing velocity. -/
theorem velocity_strandFamily_ne_zero (u : Fin 1 → ℝ) (x : CurveParam 2 0) :
    velocity (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (strandFamily u) x ≠ 0 := by
  refine velocity_graphSystem_ne_zero _ (fun i => ?_) x
  fin_cases i
  · exact differentiable_const _
  · exact fun t => (hasDerivAt_crossingStrand_one (u 0) t).differentiableAt

/-- The family of strands is smooth in the parameter and the time together. -/
theorem contMDiff_strandFamily (i : Fin 2) :
    ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) ∞
      fun p : (Fin 1 → ℝ) × unitInterval => strandFamily p.1 (Sum.inl (i, p.2)) :=
  contMDiff_graphSystem (fun u => crossingStrand (u 0)) i (contDiff_crossingStrand i)

/-- The three vectors of the frame of the family of strands at its double point: the velocities
of the strands `1` and `0` and the velocity of their separation. -/
noncomputable def strandFrame : Fin 3 → ℂ × EuclideanSpace ℝ (Fin 1) :=
  ![((1 : ℂ), (1 : TangentSpace (𝓡∂ 1) halfTime)), ((0 : ℂ), (1 : TangentSpace (𝓡∂ 1) halfTime)),
    (((1 / 4 : ℝ) : ℂ) * Complex.I, 0)]

/-- The frame of the family of strands at the marked points is the same for all parameters. -/
theorem strandFamily_frame_eq (u : Fin 1 → ℝ) (l : Fin 1) :
    ![velocity (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (strandFamily u) (strandA l),
      velocity (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (strandFamily u) (strandB l),
      drift (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) strandFamily u l (strandA l) -
        drift (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) strandFamily u l (strandB l)] = strandFrame := by
  obtain rfl : l = 0 := Subsingleton.elim _ _
  have hA : velocity (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (strandFamily u) (strandA 0) =
      (((1 : ℂ), (1 : TangentSpace (𝓡∂ 1) halfTime)) : ℂ × EuclideanSpace ℝ (Fin 1)) := by
    have h := hasDerivAt_crossingStrand_one (u 0) (halfTime : ℝ)
    have h1 := velocity_graphSystem (crossingStrand (u 0)) 1 halfTime h.differentiableAt
    rw [h.deriv] at h1
    refine h1.trans (Prod.ext ?_ rfl)
    show (1 : ℂ) + ((u 0 * (1 - 2 * (1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I = 1
    norm_num
  have hB : velocity (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (strandFamily u) (strandB 0) =
      (((0 : ℂ), (1 : TangentSpace (𝓡∂ 1) halfTime)) : ℂ × EuclideanSpace ℝ (Fin 1)) := by
    have h : HasDerivAt (crossingStrand (u 0) 0) 0 (halfTime : ℝ) := hasDerivAt_const _ _
    have h1 := velocity_graphSystem (crossingStrand (u 0)) 0 halfTime h.differentiableAt
    rw [h.deriv] at h1
    exact h1
  have hdA : drift (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) strandFamily u 0 (strandA 0) =
      ((((1 / 4 : ℝ) : ℂ) * Complex.I, 0) : ℂ × EuclideanSpace ℝ (Fin 1)) := by
    have h := hasDerivAt_crossingStrand_param (u 0) (halfTime : ℝ)
    have he : (fun s => crossingStrand (Function.update u 0 s 0) 1 (halfTime : ℝ)) =
        fun s => crossingStrand s 1 (halfTime : ℝ) := by
      funext s
      rw [Function.update_self]
    have h1 := drift_graphSystem (fun u : Fin 1 → ℝ => crossingStrand (u 0)) u 0 1 halfTime
      (by rw [he]; exact h.differentiableAt)
    rw [he, h.deriv] at h1
    refine h1.trans (Prod.ext ?_ rfl)
    show (((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I = ((1 / 4 : ℝ) : ℂ) * Complex.I
    norm_num
  have hdB : drift (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) strandFamily u 0 (strandB 0) =
      (((0 : ℂ), 0) : ℂ × EuclideanSpace ℝ (Fin 1)) := by
    have he : (fun s => crossingStrand (Function.update u 0 s 0) 0 (halfTime : ℝ)) =
        fun _ => (0 : ℂ) := rfl
    have h1 := drift_graphSystem (fun u : Fin 1 → ℝ => crossingStrand (u 0)) u 0 0 halfTime
      (by rw [he]; exact differentiableAt_const _)
    rw [he, deriv_const] at h1
    exact h1
  rw [hA, hB, hdA, hdB, strandFrame]
  congr 3
  exact sub_zero _

/-- The frame of the family of strands is linearly independent. -/
theorem linearIndependent_strandFrame : LinearIndependent ℝ strandFrame := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have h1 := congrArg Prod.fst hg
  have h2 := congrArg Prod.snd hg
  simp only [strandFrame, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero] at h1 h2
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp at hre him
  have h01 : g 0 + g 1 = 0 := by
    have h3 : (g 0 + g 1) •
        (show EuclideanSpace ℝ (Fin 1) from (1 : TangentSpace (𝓡∂ 1) halfTime)) = 0 :=
      (add_smul (g 0) (g 1) _).trans h2
    exact (smul_eq_zero.1 h3).resolve_right (one_tangentSpace_Icc_ne_zero halfTime)
  intro i
  fin_cases i
  · exact hre
  · show g 1 = 0
    linarith
  · exact him

/-- The thickened plane has dimension three. -/
theorem finrank_complex_prod_euclidean : finrank ℝ (ℂ × EuclideanSpace ℝ (Fin 1)) = 3 := by
  rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin]

/-- For every orientation of the thickened plane, the frames of the family of strands at its
double point are positively oriented for it, or they are so for the opposite orientation. -/
theorem isPositiveFrame_strandFamily_or_neg
    (o : Manifold.Orientation (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval)) :
    (∀ (u : Fin 1 → ℝ) (l : Fin 1), u l = 0 →
      IsPositiveFrame o (strandFamily u (strandA l))
        ![velocity (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (strandFamily u) (strandA l),
          velocity (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (strandFamily u) (strandB l),
          drift (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) strandFamily u l (strandA l) -
            drift (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) strandFamily u l (strandB l)]) ∨
    ∀ (u : Fin 1 → ℝ) (l : Fin 1), u l = 0 →
      IsPositiveFrame (-o) (strandFamily u (strandA l))
        ![velocity (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (strandFamily u) (strandA l),
          velocity (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (strandFamily u) (strandB l),
          drift (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) strandFamily u l (strandA l) -
            drift (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) strandFamily u l (strandB l)] := by
  have hp : ∀ (u : Fin 1 → ℝ) (l : Fin 1), u l = 0 →
      strandFamily u (strandA l) = ((0 : ℂ), halfTime) := by
    intro u l hl
    obtain rfl : l = 0 := Subsingleton.elim _ _
    refine Prod.ext ?_ rfl
    exact ((crossingStrand_zero_eq_one_iff (u 0) (halfTime : ℝ)).2 ⟨rfl, hl⟩).symm
  rcases isPositiveFrame_or_neg o ((0 : ℂ), halfTime) finrank_complex_prod_euclidean
    linearIndependent_strandFrame with h | h
  · refine Or.inl fun u l hl => ?_
    rw [strandFamily_frame_eq, hp u l hl]
    exact h
  · refine Or.inr fun u l hl => ?_
    rw [strandFamily_frame_eq, hp u l hl]
    exact h

/-- The members of the family of two strands off the wall are string links of one pattern: the
end points of the strands lie over the origin and over `-1/2` and `1/2`. -/
theorem exists_link_strandFamily (b : Bool) :
    ∃ γ : Link (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval)
      (fun e : Fin 2 × Bool => ((if e.1 = 0 then (0 : ℂ) else if e.2 then 1 / 2 else -1 / 2),
        (if e.2 then (1 : unitInterval) else 0))) 0,
      γ.curves = strandFamily fun _ => if b then 1 else -1 := by
  have hs : (if b then (1 : ℝ) else -1) ≠ 0 := by cases b <;> norm_num
  refine Link.exists_curves_eq (fun i => ?_) (fun j => j.elim0)
    (velocity_strandFamily_ne_zero _) (isProper_graphSystem _) (fun x y => ?_) fun i => ?_
  · exact (contMDiff_strandFamily i).comp
      ((contMDiff_const (c := fun _ : Fin 1 => if b then (1 : ℝ) else -1)).prodMk contMDiff_id)
  · rw [strandFamily_eq_iff]
    refine or_iff_left ?_
    rintro ⟨l, hl, -⟩
    exact hs hl
  · rw [strandFamily_inl, strandFamily_inl]
    fin_cases i
    · exact ⟨rfl, rfl⟩
    · refine ⟨Prod.ext ?_ rfl, Prod.ext ?_ rfl⟩
      · show crossingStrand _ 1 ((0 : unitInterval) : ℝ) = _
        rw [crossingStrand_one]
        simp
        norm_num
      · show crossingStrand _ 1 ((1 : unitInterval) : ℝ) = _
        rw [crossingStrand_one]
        simp
        norm_num

end Clasper
