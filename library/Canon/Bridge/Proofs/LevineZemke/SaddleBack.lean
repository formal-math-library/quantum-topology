/-
A saddle of circles followed by the reverse saddle.
-/
import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Square

/-!
# A saddle and back

A saddle followed by the saddle read backwards is the multiplication by the handle element of its
two points.

## Main results

* `Canon.LinkHomology.eq_of_mulX_comm`: two matrices that commute with the multiplications by
  `x` agree if they agree on the all-`1` labelling;
* `Canon.LinkHomology.saddleMatrix_mul_saddleMatrix_swap`: a saddle and back.
-/

noncomputable section

namespace Canon.LinkHomology

open Matrix KhovanovLabel

variable {E : Type*} [Fintype E] {R : Type*} [CommRing R] (h t : R) {r r' : Setoid E} {p q : E}

/-- A labelling is multiplied up from one with `1` on the circle through a point labelled
`x`. -/
theorem single_update_one_vecMul_mulX (l : Labelling r) {e : E} (he : l.1 e = x) :
    open scoped Classical in
    (Pi.single l 1 : Labelling r → R) = Pi.single (l.update e one) 1 ᵥ* mulX h t r e := by
  classical
  funext k
  rw [single_one_vecMul, Matrix.row, Pi.single_apply]
  simp only [mulX, Labelling.update_self, frobeniusMul]
  by_cases hk : k = l
  · subst hk
    rw [if_pos rfl, if_pos fun z hz => k.update_apply_of_not _ hz, he, if_pos rfl]
  · rw [if_neg hk]
    split_ifs with hall hke
    · refine absurd (Subtype.ext (funext fun z => ?_)) hk
      by_cases hz : r z e
      · rw [k.2 z e hz, hke, l.2 z e hz, he]
      · rw [← hall z hz, l.update_apply_of_not _ hz]
    all_goals rfl

open scoped Classical in
/-- Two matrices that commute with the multiplications by `x` agree if they agree on the all-`1`
labelling. -/
theorem eq_of_mulX_comm {A B : Matrix (Labelling r) (Labelling r') R}
    (hA : ∀ e, mulX h t r e * A = A * mulX h t r' e)
    (hB : ∀ e, mulX h t r e * B = B * mulX h t r' e)
    (hones : (Pi.single (Labelling.ones r) 1 : Labelling r → R) ᵥ* A =
      Pi.single (Labelling.ones r) 1 ᵥ* B) : A = B := by
  suffices key : ∀ (S : Finset E) (l : Labelling r), (∀ z, l.1 z = x → z ∈ S) →
      (Pi.single l 1 : Labelling r → R) ᵥ* A = Pi.single l 1 ᵥ* B by
    refine funext fun l => ?_
    have hl := key Finset.univ l fun z _ => Finset.mem_univ z
    rwa [single_one_vecMul, single_one_vecMul] at hl
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro l hl
    obtain rfl : l = Labelling.ones r := Subtype.ext (funext fun z => by
      cases hz : l.1 z with
      | one => rfl
      | x => exact absurd (hl z hz) (Finset.notMem_empty z))
    exact hones
  | insert e S _ ih =>
    intro l hl
    by_cases he : l.1 e = x
    swap
    · exact ih l fun z hz =>
        (Finset.mem_insert.1 (hl z hz)).resolve_left fun h' => he (h' ▸ hz)
    rw [single_update_one_vecMul_mulX h t l he, vecMul_vecMul, vecMul_vecMul, hA, hB,
      ← vecMul_vecMul, ← vecMul_vecMul, ih (l.update e one) fun z hz => ?_]
    refine (Finset.mem_insert.1 (hl z ?_)).resolve_left fun h' => ?_
    · by_cases hze : r z e
      · exact (l.2 z e hze).trans he
      · exact (l.update_apply_of_not _ hze).symm.trans hz
    · subst h'
      rw [l.update_self] at hz
      exact KhovanovLabel.noConfusion hz

open scoped Classical in
/-- A saddle followed by the same saddle read backwards is the multiplication by the handle
element of its two points. -/
theorem saddleMatrix_mul_saddleMatrix_swap (hs : IsSaddle r r' p q) :
    saddleMatrix h t r r' p q * saddleMatrix h t r' r p q =
      (handleMatrix h t r p q : Matrix _ _ R) := by
  have hs' : IsSaddle r' r p q := Or.symm hs
  refine eq_of_mulX_comm h t (fun e => ?_) (fun e => ?_) ?_
  · rw [← Matrix.mul_assoc, mulX_mul_saddleMatrix h t hs, Matrix.mul_assoc,
      mulX_mul_saddleMatrix h t hs', ← Matrix.mul_assoc]
  · simp only [handleMatrix, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      mulX_mul_mulX h t r e, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  · rcases hs with hm | hm
    · rw [← vecMul_vecMul, ones_saddleMatrix_of_isMerge h t hm,
        ones_saddleMatrix_of_isSplit h t hm]
    · rw [← vecMul_vecMul, ones_saddleMatrix_of_isSplit h t hm, vecMul_vecMul,
        handleMatrix_mul_saddleMatrix h t hs', ← vecMul_vecMul,
        ones_saddleMatrix_of_isMerge h t hm]

end Canon.LinkHomology

end
