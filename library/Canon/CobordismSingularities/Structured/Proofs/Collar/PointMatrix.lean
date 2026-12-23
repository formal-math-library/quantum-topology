import Canon.Bordism.Higher.FramedAction
import Canon.LinearAlgebra.StableOrthogonalGroup
import Canon.Other.Proofs.HigherCategory.Bordism.FrameSpace

/-!
# Orthogonal matrices of the first coordinates

A matrix `g` of `O(d)` acts on `ℝ^N`, `d ≤ N`, as `diag(g, 1)`: by `g` on the first `d`
coordinates, trivially on the others.  On a tuple of `N` vectors it gives the combinations of the
first `d` and keeps the others.  This is how `O(d)` changes the frames of the strata of a manifold
with free boundary of dimension `d`, the inward vector last.

## Main definitions

* `CobordismSingularities.Collar.blockMatrix h`: the continuous homomorphism `O(d) → O(N)`.

## Main results

* `CobordismSingularities.Collar.orthogonalLinearEquiv_blockMatrix`: the action on vectors.
* `CobordismSingularities.Collar.frameSMul_blockMatrix`: the action on tuples of vectors.
-/

open HigherBord

noncomputable section

namespace CobordismSingularities.Collar

variable {d N : ℕ}

/-- `g ↦ diag(g, 1)`, from `O(d)` to `O(N)`, continuous. -/
def blockMatrix (h : d ≤ N) :
    Matrix.orthogonalGroup (Fin d) ℝ →ₜ* Matrix.orthogonalGroup (Fin N) ℝ where
  toMonoidHom := Matrix.orthogonalGroup.stabilization h
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_matrix fun p q => ?_) _
    show Continuous fun A : Matrix.orthogonalGroup (Fin d) ℝ =>
      Matrix.blockOne h (A : Matrix (Fin d) (Fin d) ℝ) p q
    simp only [Matrix.blockOne_apply]
    split
    · exact (continuous_apply_apply _ _).comp continuous_subtype_val
    · exact continuous_const

/-- The entries of `diag(g, 1)`. -/
theorem blockMatrix_apply (h : d ≤ N) (g : Matrix.orthogonalGroup (Fin d) ℝ) (p q : Fin N) :
    (blockMatrix h g : Matrix (Fin N) (Fin N) ℝ) p q =
      if hpq : (p : ℕ) < d ∧ (q : ℕ) < d then
        (g : Matrix (Fin d) (Fin d) ℝ) ⟨p, hpq.1⟩ ⟨q, hpq.2⟩
      else if p = q then 1 else 0 :=
  Matrix.blockOne_apply h _ p q

/-- A combination with the entries of a row of `diag(g, 1)`. -/
theorem sum_blockMatrix_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (h : d ≤ N)
    (g : Matrix.orthogonalGroup (Fin d) ℝ) (p : Fin N) (f : Fin N → V) :
    ∑ q, (blockMatrix h g : Matrix (Fin N) (Fin N) ℝ) p q • f q =
      if hp : (p : ℕ) < d then
        ∑ i : Fin d, (g : Matrix (Fin d) (Fin d) ℝ) ⟨p, hp⟩ i • f (i.castLE h)
      else f p := by
  classical
  simp only [blockMatrix_apply]
  split_ifs with hp
  · refine ((Finset.sum_subset (Finset.subset_univ
      (Finset.univ.map (Fin.castLEEmb h))) fun q _ hq => ?_).symm.trans
        (Finset.sum_map _ _ _)).trans
      (Finset.sum_congr rfl fun i _ => ?_)
    · have hq' : ¬(q : ℕ) < d := fun hlt => hq (Finset.mem_map.2 ⟨⟨q, hlt⟩, by simp, Fin.ext rfl⟩)
      rw [dif_neg (fun hh => hq' hh.2), if_neg ?_, zero_smul]
      rintro rfl
      exact hq' hp
    · rw [dif_pos (show (p : ℕ) < d ∧ ((Fin.castLEEmb h i : Fin N) : ℕ) < d from ⟨hp, i.isLt⟩)]
      rfl
  · rw [Finset.sum_eq_single p (fun q _ hq => ?_) (by simp), dif_neg (fun hh => hp hh.1),
      if_pos rfl, one_smul]
    rw [dif_neg (fun hh => hp hh.1), if_neg (Ne.symm hq), zero_smul]

/-- `diag(g, 1)` applies `g` to the first `d` coordinates and keeps the others. -/
theorem orthogonalLinearEquiv_blockMatrix (h : d ≤ N) (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin N)) (p : Fin N) :
    orthogonalLinearEquiv (blockMatrix h g) w p =
      if hp : (p : ℕ) < d then
        orthogonalLinearEquiv g (WithLp.toLp 2 fun i : Fin d => w (i.castLE h)) ⟨p, hp⟩
      else w p := by
  have := sum_blockMatrix_smul h g p (fun q => w q)
  simp only [smul_eq_mul] at this
  simp only [orthogonalLinearEquiv_apply, Matrix.mulVec, dotProduct]
  exact this

/-- On a tuple of vectors `diag(g, 1)` gives the combinations of the first `d` and keeps the
others. -/
theorem frameSMul_blockMatrix {V : Type*} [AddCommGroup V] [Module ℝ V] (h : d ≤ N)
    (g : Matrix.orthogonalGroup (Fin d) ℝ) (f : Fin N → V) (p : Fin N) :
    Canon.frameSMul (blockMatrix h g) f p =
      if hp : (p : ℕ) < d then Canon.frameSMul g (fun i : Fin d => f (i.castLE h)) ⟨p, hp⟩
      else f p :=
  sum_blockMatrix_smul h g p f

end CobordismSingularities.Collar
