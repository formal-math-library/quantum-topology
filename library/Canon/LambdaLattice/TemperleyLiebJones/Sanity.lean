import Canon.LambdaLattice.TemperleyLiebJones
import Canon.Lemmas.LambdaLattice.IndexTwo
import Canon.Lemmas.LambdaLattice.Tensor
import Canon.Lemmas.LambdaLattice.Trivial
import Canon.Lemmas.LambdaLattice.ToCommutingSquares
import Canon.Lemmas.LambdaLattice.CommutingSquaresMap

/-!
# Tests of Temperley–Lieb–Jones λ-lattices
-/

namespace CommutingSquareLattice.TemperleyLiebJonesSanity

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The λ-lattice of a subfactor of index two is Temperley–Lieb–Jones. -/
theorem indexTwo_isTemperleyLiebJones :
    indexTwo.toCommutingSquareLattice.IsTemperleyLiebJones :=
  IndexTwoAlg.block_eq_adjoin

/-- The trivial λ-lattice is Temperley–Lieb–Jones. -/
theorem trivial_isTemperleyLiebJones :
    trivial.toCommutingSquareLattice.IsTemperleyLiebJones := by
  intro i j
  refine le_antisymm (fun x _ => ?_) (fun x _ => ?_)
  · have : x = algebraMap ℂ ℂ x := rfl
    rw [this]
    exact algebraMap_mem _ _
  · exact StarSubalgebra.mem_bot.2 ⟨x, rfl⟩

/-- In a Temperley–Lieb–Jones λ-lattice `A i (i + 1)` is the scalars. -/
theorem alg_succ_eq_bot {L : CommutingSquareLattice 𝔄} (h : L.IsTemperleyLiebJones) (i : ℕ) :
    L.alg i (i + 1) = ⊥ := by
  rw [h i (i + 1)]
  refine eq_bot_iff.2 (StarAlgebra.adjoin_le ?_)
  rintro x ⟨k, h₁, h₂, -⟩
  omega

/-- In a Temperley–Lieb–Jones λ-lattice `A 0 2` is spanned by `1` and `e 1`, so it is
commutative. -/
theorem alg_zero_two_eq {L : CommutingSquareLattice 𝔄} (h : L.IsTemperleyLiebJones) :
    L.alg 0 2 = StarAlgebra.adjoin ℂ {L.e 1} := by
  rw [h 0 2]
  congr 1
  ext x
  constructor
  · rintro ⟨k, h₁, h₂, rfl⟩
    rw [show k = 1 by omega]
    rfl
  · rintro rfl
    exact ⟨1, by omega, by omega, rfl⟩

/-- The tensor λ-lattice of modulus two, with `A 0 1` the two by two matrices, is not. -/
theorem tensor_not_isTemperleyLiebJones :
    ¬ (tensorLattice 2).toCommutingSquareLattice.IsTemperleyLiebJones := by
  intro h
  have hrank : Module.finrank ℂ ((tensorLattice 2).toCommutingSquareLattice.alg 0 1) = 4 := by
    show Module.finrank ℂ (TensorTower.loc 2 (Finset.Ico 0 1)) = 4
    rw [TensorTower.finrank_loc, Nat.card_Ico]
    norm_num
  rw [alg_succ_eq_bot h 0,
    ← (tensorLattice 2).toCommutingSquareLattice.alg_eq_bot 0 0 le_rfl] at hrank
  have h0 : Module.finrank ℂ ((tensorLattice 2).toCommutingSquareLattice.alg 0 0) = 1 := by
    show Module.finrank ℂ (TensorTower.loc 2 (Finset.Ico 0 0)) = 1
    rw [TensorTower.finrank_loc, Nat.card_Ico]
    norm_num
  omega

/-- Being Temperley–Lieb–Jones does not depend on the representative of the class. -/
theorem of_isomorphic {𝔅 : Type*} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
    {L : CommutingSquareLattice 𝔄} {L' : CommutingSquareLattice 𝔅} (hiso : L.Isomorphic L')
    (h : L.IsTemperleyLiebJones) : L'.IsTemperleyLiebJones := by
  obtain ⟨φ, hφ, he, -, -⟩ := hiso
  intro i j
  have e₁ : (L.alg i j).map (φ : 𝔄 →⋆ₐ[ℂ] 𝔅) = L'.alg i j := by
    ext y
    refine ⟨?_, fun hy => ⟨φ.symm y, (hφ i j _).2 (by simpa using hy), by simp⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact (hφ i j x).1 hx
  rw [← e₁, h i j, StarAlgHom.map_adjoin]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨k, h₁, h₂, rfl⟩, rfl⟩
    exact ⟨k, h₁, h₂, he k⟩
  · rintro ⟨k, h₁, h₂, rfl⟩
    exact ⟨L.e k, ⟨k, h₁, h₂, rfl⟩, he k⟩

end CommutingSquareLattice.TemperleyLiebJonesSanity
