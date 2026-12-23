import Canon.CategoryTheory.Linear.TwoVectorSpace.KVMatrix

open CategoryTheory

universe u

namespace KV2Vect

variable {k : Type u} [Field k]

/-- The zero object of `Vect₂`: the natural number `0`, i.e. the 2-vector space `Vect⁰` (every
module over `k⁰` is zero).
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
  Definition 1.1.1, p. 11; Construction 1.1.6, p. 13.
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 9, prose.
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
abbrev zeroObj : KV2Vect k := ⟨0⟩

/-- The direct sum `X ⊞ Y` of two objects of `Vect₂`, on objects: the sum `m + n` of the natural
numbers (`Vectᵐ ⊞ Vectⁿ = Vect^{m+n}`); the first `m` coordinates are those of `X`, the last `n`
those of `Y`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
  Definition 1.1.2, p. 12; Construction 1.1.6, p. 13.
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 9, prose.
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
abbrev directSum (X Y : KV2Vect k) : KV2Vect k := ⟨X.rank + Y.rank⟩

/-- An entry of a matrix of zeros and ones: the vector space `k` if `p` holds, the zero vector
space otherwise.
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
def deltaEntry (k : Type u) [Field k] (p : Prop) [Decidable p] : FGModuleCat.{u} k :=
  if p then FGModuleCat.of k k else FGModuleCat.of k PUnit

/-- The inclusion `ι₁ : X ⟶ X ⊞ Y` of the first summand: the 1-morphism given by the
`m × (m + n)` block matrix `(1 0)`, with entry `k` at `(i, i)` and `0` elsewhere.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
  Definition 1.1.2, p. 12.
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
noncomputable def sumInl (X Y : KV2Vect k) : X ⟶ directSum X Y :=
  ofMatrix fun i j => deltaEntry k (j = Fin.castAdd Y.rank i)

/-- The inclusion `ι₂ : Y ⟶ X ⊞ Y` of the second summand: the 1-morphism given by the
`n × (m + n)` block matrix `(0 1)`, with entry `k` at `(i, m + i)` and `0` elsewhere.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
  Definition 1.1.2, p. 12.
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
noncomputable def sumInr (X Y : KV2Vect k) : Y ⟶ directSum X Y :=
  ofMatrix fun i j => deltaEntry k (j = Fin.natAdd X.rank i)

/-- The projection `π₁ : X ⊞ Y ⟶ X` onto the first summand: the 1-morphism given by the
`(m + n) × m` block matrix with entry `k` at `(j, j)` and `0` elsewhere.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
  Definition 1.1.2, p. 12.
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
noncomputable def sumFst (X Y : KV2Vect k) : directSum X Y ⟶ X :=
  ofMatrix fun i j => deltaEntry k (i = Fin.castAdd Y.rank j)

/-- The projection `π₂ : X ⊞ Y ⟶ Y` onto the second summand: the 1-morphism given by the
`(m + n) × n` block matrix with entry `k` at `(m + j, j)` and `0` elsewhere.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
  Definition 1.1.2, p. 12.
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
noncomputable def sumSnd (X Y : KV2Vect k) : directSum X Y ⟶ Y :=
  ofMatrix fun i j => deltaEntry k (i = Fin.natAdd X.rank j)

end KV2Vect
