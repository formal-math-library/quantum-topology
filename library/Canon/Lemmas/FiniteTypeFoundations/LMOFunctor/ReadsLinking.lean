/-
The chords in degree one of the diagrams of surgery presentations read the linking numbers.
-/
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueClasses
import Canon.Lemmas.FiniteTypeFoundations.QTangle.WritheLinking
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryLinkingMatrix

/-!
# Degree one reads the linking numbers

For a group-like associator the chords in degree one of a diagram of a surgery presentation carry
a matrix whose block of the link is its linking matrix and whose Schur complement is the linking
matrix of the presented tangle.

## Main results

* `FiniteTypeFoundations.readsLinking`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Matrix StrandChord

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- **The chords in degree one read the linking numbers.** -/
theorem readsLinking (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) : ReadsLinking Φ := by
  intro g f k T S Lk D hS hLk hD
  obtain ⟨U, C, hU, hW⟩ := hD.exists_linkingMatrix hS hLk
  refine ⟨U, C, hU, fun a b => ?_, fun L _ hdet hL => ?_⟩
  · rw [D.chordCount_integralNu hΦ hG, hW]
    split_ifs <;> push_cast <;> ring
  · have h := hS.det_smul_linkingMatrix hLk hD hW hL
    have h' : (Lk.det : ℚ) • L.map ((↑) : ℤ → ℚ) = (Lk.det : ℚ) • U.map (↑) -
        C.map ((↑) : ℤ → ℚ) * (Lk.map ((↑) : ℤ → ℚ)).adjugate * (C.map ((↑) : ℤ → ℚ))ᵀ := by
      have hadj : (Lk.map ((↑) : ℤ → ℚ)).adjugate = Lk.adjugate.map ((↑) : ℤ → ℚ) :=
        ((Int.castRingHom ℚ).map_adjugate Lk).symm
      ext a b
      have := congrArg (fun M : Matrix (ArcIndex g f) (ArcIndex g f) ℤ => (M a b : ℚ)) h
      simp only [hadj, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply,
        transpose_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_sum] at this ⊢
      exact this
    have hd : (Lk.det : ℚ) ≠ 0 := Int.cast_ne_zero.2 hdet
    refine smul_right_injective _ hd (h'.trans ?_)
    show _ = (Lk.det : ℚ) • (_ - _)
    rw [smul_sub, Matrix.inv_def, show (Lk.map ((↑) : ℤ → ℚ)).det = (Lk.det : ℚ) from
      ((Int.castRingHom ℚ).map_det Lk).symm, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Ring.mul_inverse_cancel _ hd.isUnit, one_smul]

end FiniteTypeFoundations

end
