/-
The integral of a kernel times a form over the second point, at one second point.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Contraction
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Contracting a kernel with a form at the second point

A form `A` on pairs of vectors times a form `g` of the second vector, contracted with the standard
frame of the second vectors, is a form on the first vectors.  It is bilinear in `A` and `g` and
natural in the first vector.

## Main definitions

* `BVBFV.sliceContraction p A g`: this form, of degree `p`.

## Main results

* `BVBFV.contDiffOn_sliceContraction`: smooth dependence.
* `BVBFV.sliceContraction_comp_fst`: naturality.

This file contains lemmas and auxiliary definitions only.
-/

open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N n r : ℕ}

/-- The contraction of `A ∧ π₂*g` with the standard frame of the second vectors. -/
def sliceContraction (p : ℕ) (A : (E × EuclideanSpace ℝ (Fin N)) [⋀^Fin n]→L[ℝ] ℝ)
    (g : EuclideanSpace ℝ (Fin N) [⋀^Fin r]→L[ℝ] ℝ) : E [⋀^Fin p]→L[ℝ] ℝ :=
  fibreContraction p (fun i : Fin N => EuclideanSpace.single i (1 : ℝ))
    [⟨n, A⟩, ⟨r, g.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E _)⟩]

variable {p : ℕ}

theorem sliceContraction_apply (A : (E × EuclideanSpace ℝ (Fin N)) [⋀^Fin n]→L[ℝ] ℝ)
    (g : EuclideanSpace ℝ (Fin N) [⋀^Fin r]→L[ℝ] ℝ) (v : Fin p → E) :
    sliceContraction p A g v =
      wedgeValue [⟨n, A⟩, ⟨r, g.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E _)⟩]
        (Fin.append (fun i => (v i, 0)) fun i => (0, EuclideanSpace.single i 1)) :=
  fibreContraction_apply _ _ v

/-- The contraction depends smoothly on both forms. -/
theorem contDiffOn_sliceContraction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {A : X → (E × EuclideanSpace ℝ (Fin N)) [⋀^Fin n]→L[ℝ] ℝ}
    {g : X → EuclideanSpace ℝ (Fin N) [⋀^Fin r]→L[ℝ] ℝ} (hA : ContDiffOn ℝ ∞ A s)
    (hg : ContDiffOn ℝ ∞ g s) : ContDiffOn ℝ ∞ (fun x => sliceContraction p (A x) (g x)) s := by
  have hg' : ContDiffOn ℝ ∞ (fun x => (g x).compContinuousLinearMap
      (ContinuousLinearMap.snd ℝ E (EuclideanSpace ℝ (Fin N)))) s :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (F := ℝ) (ι := Fin r)
      (ContinuousLinearMap.snd ℝ E (EuclideanSpace ℝ (Fin N)))).contDiff.comp_contDiffOn hg
  have h := contDiffOn_wedgeForm (V := E × EuclideanSpace ℝ (Fin N)) (s := s) (m := ∞)
    (fun b : Bool => cond b n r)
    (fun b => match b with
      | true => A
      | false => fun x => (g x).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E _))
    (N := p + N) [true, false] (by rintro (_ | _) - <;> assumption)
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ContinuousLinearMap.inl ℝ E (EuclideanSpace ℝ (Fin N)))).contDiff.comp_contDiffOn
      ((frameContraction _).contDiff.comp_contDiffOn h)

/-- The contraction is homogeneous in the kernel. -/
theorem sliceContraction_smul (c : ℝ) (A : (E × EuclideanSpace ℝ (Fin N)) [⋀^Fin n]→L[ℝ] ℝ)
    (g : EuclideanSpace ℝ (Fin N) [⋀^Fin r]→L[ℝ] ℝ) :
    sliceContraction p (c • A) g = c • sliceContraction p A g := by
  ext v
  rw [sliceContraction_apply, ContinuousAlternatingMap.smul_apply, sliceContraction_apply]
  exact wedgeValue_smul [] _ c A _

/-- The contraction with the form zero. -/
theorem sliceContraction_zero (A : (E × EuclideanSpace ℝ (Fin N)) [⋀^Fin n]→L[ℝ] ℝ) :
    sliceContraction p A (0 : EuclideanSpace ℝ (Fin N) [⋀^Fin r]→L[ℝ] ℝ) = 0 := by
  ext v
  rw [sliceContraction_apply]
  have h := wedgeValue_smul [⟨n, A⟩] [] (0 : ℝ)
    ((0 : EuclideanSpace ℝ (Fin N) [⋀^Fin r]→L[ℝ] ℝ).compContinuousLinearMap
      (ContinuousLinearMap.snd ℝ E _))
    (Fin.append (fun i => (v i, 0)) fun i => (0, EuclideanSpace.single i 1))
  rw [zero_smul, zero_mul] at h
  exact h

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The contraction is natural in the first vectors. -/
theorem sliceContraction_comp_fst (A : (E × EuclideanSpace ℝ (Fin N)) [⋀^Fin n]→L[ℝ] ℝ)
    (g : EuclideanSpace ℝ (Fin N) [⋀^Fin r]→L[ℝ] ℝ) (L : E' →L[ℝ] E) :
    (sliceContraction p A g).compContinuousLinearMap L =
      sliceContraction p
        (A.compContinuousLinearMap (L.prodMap (ContinuousLinearMap.id ℝ _))) g := by
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, sliceContraction_apply,
    sliceContraction_apply]
  refine Eq.trans ?_ (wedgeValue_map_comp
    [⟨n, A⟩, ⟨r, g.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E _)⟩]
    (L.prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) _).symm
  refine congrArg _ (funext fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

end BVBFV
