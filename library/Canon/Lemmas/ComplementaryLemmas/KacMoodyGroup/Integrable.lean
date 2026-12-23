import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.HighestWeight
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.LieExponential

/-!
# Integrable modules

The operators `e_i` and `f_i` on the highest weight modules of dominant integral weight are locally
nilpotent.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.KacMoodyGroup

variable {I : Type*} {A : Matrix I I ℤ} (l : I → ℤ)

/-- An operator `x` is locally nilpotent if a power of it kills the highest weight vector and powers
of `ad x` kill the operators `f_i`. -/
theorem nilpotent_of_top {x : Module.End ℚ (highest A l)} (h : ∃ n, (x ^ n) (top A l) = 0)
    (hx : ∀ i, opF A l i ∈ LieSubalgebra.engel ℚ x) (v : highest A l) : ∃ n, (x ^ n) v = 0 := by
  refine highest_induction (p := fun v ↦ ∃ n, (x ^ n) v = 0) ⟨0, rfl⟩ ?_ ?_ h ?_ v
  · rintro v w ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, by rw [map_add, Module.End.pow_map_zero_of_le (le_max_left m n) hm,
      Module.End.pow_map_zero_of_le (le_max_right m n) hn, add_zero]⟩
  · rintro a v ⟨n, hn⟩
    exact ⟨n, by rw [map_smul, hn, smul_zero]⟩
  · exact fun i v hv ↦ exists_pow_apply_apply ((LieSubalgebra.mem_engel_iff ℚ _ _).1 (hx i)) hv

variable [DecidableEq I] (hA : A.IsGeneralizedCartan)

/-- The operators `e_i` on a highest weight module are locally nilpotent. -/
theorem opE_nilpotent (i : I) (v : highest A l) : ∃ n, ((opE l hA i) ^ n) v = 0 := by
  refine nilpotent_of_top l ⟨1, ?_⟩ (fun j ↦ ?_) v
  · rw [pow_one, opE_top]
  · exact ((opRelations l hA).swap.mem_engel ℚ (fun _ _ h ↦ serre_opE l hA h) i j).2.1

include hA in
/-- The operators `f_i` on a highest weight module of dominant weight are locally nilpotent. -/
theorem opF_nilpotent (hl : ∀ i, 0 ≤ l i) (i : I) (v : highest A l) :
    ∃ n, ((opF A l i) ^ n) v = 0 :=
  nilpotent_of_top l ⟨_, pow_opF_top hl i⟩
    (fun j ↦ ((opRelations l hA).mem_engel ℚ (fun _ _ h ↦ serre_opF h) i j).2.2) v

end ComplementaryLemmas.KacMoodyGroup
