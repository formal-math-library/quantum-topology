import Canon.CategoryTheory.Linear.TwoVectorSpace.KVMatrix

open CategoryTheory

open scoped MonoidalCategory

universe u

namespace KV2Vect

variable {k : Type u} [Field k]

/-- The tensor product `X ⊗ Y` of two objects of `Vect₂`, on objects: the product `m · n` of the
natural numbers (`Vectᵐ ⊠ Vectⁿ = Vect^{mn}`, the Deligne tensor product).
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §2.1.3,
  p. 41 (the Deligne tensor product of 2-vector spaces).
DIFFERENCE FROM A PRINTED SOURCE: the printed text of Bartlett–Douglas–Schommer-Pries–Vicary,
  Definition A.2, differs at this point; here the rank of `X ⊗ Y` is the product, not the sum
  (see the module docstring).
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
abbrev tensorObj (X Y : KV2Vect k) : KV2Vect k := ⟨X.rank * Y.rank⟩

/-- The unit object of the tensor product of `Vect₂`: the natural number `1`, the 2-vector space
`Vect` itself.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §2.1.3,
  p. 41 (the unit of the tensor product of 2-vector spaces).
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 9.
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
abbrev tensorUnit (k : Type u) [Field k] : KV2Vect k := ⟨1⟩

/-- The tensor (Kronecker) product of an `m × n` and an `m' × n'` matrix of finite-dimensional
vector spaces: the `mm' × nn'` matrix with `(A ⊗ B)_{(i,i'),(j,j')} = A_{ij} ⊗ B_{i'j'}`, the
pairs indexed through `finProdFinEquiv : Fin m × Fin m' ≃ Fin (m * m')`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
  3-dimensional bordism 2-category, Definition A.2 (the tensor product of matrices).
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
def kronecker {m n m' n' : ℕ} (A : Fin m → Fin n → FGModuleCat.{u} k)
    (B : Fin m' → Fin n' → FGModuleCat.{u} k) : Fin (m * m') → Fin (n * n') → FGModuleCat.{u} k :=
  fun p q => A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 ⊗
    B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2

/-- The tensor (Kronecker) product of two matrices of linear maps, entrywise `φ ⊗ ψ`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
  3-dimensional bordism 2-category, Definition A.2 (the tensor product of matrices).
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
def kroneckerMap {m n m' n' : ℕ} {A A' : Fin m → Fin n → FGModuleCat.{u} k}
    {B B' : Fin m' → Fin n' → FGModuleCat.{u} k} (φ : ∀ i j, A i j ⟶ A' i j)
    (ψ : ∀ i j, B i j ⟶ B' i j) : ∀ p q, kronecker A B p q ⟶ kronecker A' B' p q :=
  fun p q => MonoidalCategory.tensorHom
    (φ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1)
    (ψ (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2)

/-- The tensor product `F ⊗ G : X ⊗ Y ⟶ X' ⊗ Y'` of two 1-morphisms of `Vect₂`: the 1-morphism
of the tensor (Kronecker) product of the matrices of `F` and `G`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
  3-dimensional bordism 2-category, Definition A.2 (the tensor product of 1-morphisms, given on
  matrices by the Kronecker product).
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §2.1.3,
  p. 41 (the Deligne tensor product).
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
noncomputable def tensorHom {X X' Y Y' : KV2Vect k} (F : X ⟶ X') (G : Y ⟶ Y') :
    tensorObj X Y ⟶ tensorObj X' Y' :=
  ofMatrix (kronecker (Hom.matrix F) (Hom.matrix G))

/-- The tensor product `η ⊗ θ : F ⊗ G ⟶ F' ⊗ G'` of two 2-morphisms of `Vect₂`: the 2-morphism
of the tensor (Kronecker) product of the matrices of linear maps of `η` and `θ`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
  3-dimensional bordism 2-category, Definition A.2 (the tensor product of 2-morphisms, given
  entrywise by the Kronecker product of the matrices of linear maps).
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
noncomputable def tensorHom₂ {X X' Y Y' : KV2Vect k} {F F' : X ⟶ X'} {G G' : Y ⟶ Y'}
    (η : F ⟶ F') (θ : G ⟶ G') : tensorHom F G ⟶ tensorHom F' G' :=
  ofMatrixMap (kroneckerMap (Hom.matrixMap (F := F) (G := F') η)
    (Hom.matrixMap (F := G) (G := G') θ))

end KV2Vect
