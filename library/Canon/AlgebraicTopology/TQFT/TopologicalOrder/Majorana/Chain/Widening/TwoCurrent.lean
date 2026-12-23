import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Majorana.Chain

open Complex Matrix

noncomputable section

namespace TwoCurrentWidening

/-- The cyclic permutation matrix on three sites: `P_{01} = P_{12} = P_{20} = 1`, all other
entries `0`. It is not an orthogonal projector.
See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (122), §C.3.1, p. 54.
Catalogue: qt-def-2-current-of-a-projector. -/
def cyclicPerm : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

/-- The cyclic permutation matrix is not Hermitian: `(Pᴴ)_{01} = conj P_{10} = 0`, while
`P_{01} = 1`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (122), §C.3.1, p. 54.
Catalogue: qt-def-2-current-of-a-projector. -/
theorem cyclicPerm_conjTranspose_ne : cyclicPermᴴ ≠ cyclicPerm := by
  intro h
  have h01 := congrFun₂ h 0 1
  simp [cyclicPerm, conjTranspose_apply] at h01

/-- The cyclic permutation matrix is not idempotent: `(P P)_{01} = 0`, while `P_{01} = 1`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (122), §C.3.1, p. 54.
Catalogue: qt-def-2-current-of-a-projector. -/
theorem cyclicPerm_mul_self_ne : cyclicPerm * cyclicPerm ≠ cyclicPerm := by
  intro h
  have h01 := congrFun₂ h 0 1
  simp [cyclicPerm, mul_apply, Fin.sum_univ_three] at h01

/-- The source's standing assumption fails at the cyclic permutation matrix: it is not an
orthogonal projector (neither `Pᴴ = P` nor `P P = P` holds, and so not both). This is the
negation of the source's assumption that `P` is an orthogonal projector, which the declaration
drops.
See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (122), §C.3.1, p. 54.
Catalogue: qt-def-2-current-of-a-projector. -/
theorem not_orthogonalProjector_cyclicPerm :
    ¬ (cyclicPermᴴ = cyclicPerm ∧ cyclicPerm * cyclicPerm = cyclicPerm) :=
  fun h => cyclicPerm_conjTranspose_ne h.1

/-- The declaration evaluated outside the source's regime: at the cyclic permutation matrix,
`h_{012} = 12πi (1 · 1 · 1 - 0) = 12πi`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (122), §C.3.1, p. 54.
Catalogue: qt-def-2-current-of-a-projector. -/
theorem twoCurrent_cyclicPerm : cyclicPerm.twoCurrent 0 1 2 = 12 * Real.pi * I := by
  simp [twoCurrent, cyclicPerm]

/-- Outside the regime our formalisation of the printed property ⸤`h` is real⸥ fails in Lean: the imaginary part of
`h_{012}` at the cyclic permutation matrix is `12π ≠ 0`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (122), §C.3.1, p. 54.
Catalogue: qt-def-2-current-of-a-projector. -/
theorem twoCurrent_cyclicPerm_im_ne_zero : (cyclicPerm.twoCurrent 0 1 2).im ≠ 0 := by
  rw [twoCurrent_cyclicPerm]
  have h : (12 * (Real.pi : ℂ) * I).im = 12 * Real.pi := by simp
  rw [h]
  exact mul_ne_zero (by norm_num) Real.pi_ne_zero

/-- The printed case given back in part: for a Hermitian `P` (as every orthogonal projector is),
the 2-current is real, `conj h_{jkl} = h_{jkl}`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (122), §C.3.1, p. 54.
Catalogue: qt-def-2-current-of-a-projector. -/
theorem twoCurrent_conj_of_hermitian {Λ : Type*} (P : Matrix Λ Λ ℂ) (hP : Pᴴ = P) (j k l : Λ) :
    starRingEnd ℂ (P.twoCurrent j k l) = P.twoCurrent j k l := by
  have e : ∀ a b, starRingEnd ℂ (P a b) = P b a := fun a b => by
    rw [← congrFun₂ hP b a, conjTranspose_apply, starRingEnd_apply]
  simp only [twoCurrent, map_mul, map_sub, e, map_ofNat, conj_ofReal, conj_I]
  ring

end TwoCurrentWidening

end
