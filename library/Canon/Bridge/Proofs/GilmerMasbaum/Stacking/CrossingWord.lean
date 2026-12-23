/-
Words of crossings of neighbouring strands, and the blocks of the places of a row of petals.
-/
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Tensor
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalRows
import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.Algebra

/-!
# Words of crossings

A word of neighbouring places gives the composite of the resolved crossings of the strands there,
the first letter at the bottom, and the permutation that carries a strand from its place at the
bottom to its place at the top.

## Main definitions

* `Canon.TL.crossingAt`: the resolved crossing `A + A⁻¹ e`;
* `Canon.TL.crossingWord`, `Canon.TL.wordPerm`: the composite and the permutation of a word;
* `Canon.PlanarMatching.petalLabel`: the petal of a place of a row.
-/

noncomputable section

open CategoryTheory

namespace Canon

namespace PlanarMatching

/-- The petal that a place of a row of petals belongs to. -/
def petalLabel {g : ℕ} (a : Fin g → ℕ) (x : Fin (petalSize a)) : Fin g :=
  ((petalEquiv a).symm x).1

@[simp] theorem petalLabel_petalPlace {g : ℕ} (a : Fin g → ℕ) (j : Fin g) (s : Bool)
    (i : Fin (a j)) : petalLabel a (petalPlace a j s i) = j := by
  rw [petalLabel, ← petalEquiv_apply a ⟨j, s, i⟩, Equiv.symm_apply_apply]

end PlanarMatching

namespace TL

variable {R : Type*} [CommRing R] (A : Rˣ) (δ : R) {n : ℕ}

/-- The bracket resolution of a crossing of the strands `k` and `k + 1`. -/
def crossingAt (k : Fin (n - 1)) : TLCat.of δ n ⟶ TLCat.of δ n :=
  (A : R) • 𝟙 (TLCat.of δ n) + ((A⁻¹ : Rˣ) : R) • diagram δ (PlanarMatching.capCup k)

/-- The composite of the crossings of a word, the first at the bottom. -/
def crossingWord (w : List (Fin (n - 1))) : TLCat.of δ n ⟶ TLCat.of δ n :=
  w.foldl (fun f k => f ≫ crossingAt A δ k) (𝟙 _)

/-- Where the crossings of a word carry the strands. -/
def wordPerm (w : List (Fin (n - 1))) : Equiv.Perm (Fin n) :=
  w.foldl (fun p k => Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩ * p) 1

@[simp] theorem crossingWord_nil : crossingWord A δ ([] : List (Fin (n - 1))) = 𝟙 _ := rfl

/-- A word followed by one crossing. -/
theorem crossingWord_concat (w : List (Fin (n - 1))) (k : Fin (n - 1)) :
    crossingWord A δ (w ++ [k]) = crossingWord A δ w ≫ crossingAt A δ k := by
  simp [crossingWord]

@[simp] theorem wordPerm_nil : wordPerm ([] : List (Fin (n - 1))) = 1 := rfl

/-- The permutation of a word followed by one crossing. -/
theorem wordPerm_concat (w : List (Fin (n - 1))) (k : Fin (n - 1)) :
    wordPerm (w ++ [k]) = Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩ * wordPerm w := by
  simp [wordPerm]

end TL

end Canon

end
