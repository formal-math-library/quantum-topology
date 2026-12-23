import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fin.Basic

universe u v w

open CategoryTheory

open scoped Kronecker

namespace KTheory

variable {C : Type u} [Category.{v} C]

/-- A *(complex) Adams operation* `ψ^q` on a ring-valued contravariant functor `K` with line
classes `line X ⊆ K(X)`: a natural ring endomorphism `ψ^q : K ⟶ K` with `ψ^q(L) = L^q` for
every line class `L`. For `K = KU⁰` on finite CW complexes and `line X` the classes of complex
line bundles this is the complex Adams operation.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, p. 433, prose.
Catalogue: ht-def-adams-operations. -/
structure AdamsOperation (K : Cᵒᵖ ⥤ CommRingCat.{w}) (line : ∀ X, Set (K.obj X)) (q : ℕ) where
  /-- The natural ring endomorphism `ψ^q : K ⟶ K`. -/
  hom : K ⟶ K
  /-- `ψ^q(L) = L^q` for a line class `L`. -/
  app_line : ∀ X, ∀ L ∈ line X, (hom.app X).hom L = L ^ q

/-- A *real Adams operation* `ψ^q` on `KO` (line classes `lineO`, real line bundles),
together with the complex Adams operation on `KU` it is compatible with: `ψ^q ∘ c = c ∘ ψ^q`
for the complexification `c : KO ⟶ KU`.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, p. 433, prose.
Catalogue: ht-def-adams-operations. -/
structure RealAdamsOperation (KO KU : Cᵒᵖ ⥤ CommRingCat.{w}) (lineO : ∀ X, Set (KO.obj X))
    (lineU : ∀ X, Set (KU.obj X)) (c : KO ⟶ KU) (q : ℕ) extends AdamsOperation KO lineO q where
  /-- The complex Adams operation `ψ^q` on `KU`. -/
  complex : AdamsOperation KU lineU q
  /-- Compatibility with complexification: `c ∘ ψ^q = ψ^q ∘ c`. -/
  hom_comp : hom ≫ c = c ≫ complex.hom

/-- The groupoid `GL(R)`: objects `n ∈ ℕ` (the module `Rⁿ`), automorphisms of `n` the group
`GL_n(R)`, no morphisms between distinct `m ≠ n`. For `R = F̄_q` this is `GL(F̄_q)`.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, p. 433, prose.
Catalogue: ht-con-bipermutative-categories-gl-f-bar-q-and-o-f-bar-q-and-the-fr. -/
abbrev GLGroupoid (R : Type u) [CommRing R] : Type :=
  Σ n : ℕ, SingleObj (Matrix.GeneralLinearGroup (Fin n) R)

attribute [local instance] starRingOfComm

/-- The groupoid `O(R) ⊆ GL(R)`: objects `n ∈ ℕ`, automorphisms of `n` the orthogonal matrices
`A Aᵀ = 1` for the standard form `∑ xᵢ yᵢ`. For `R = F̄_q` this is `O(F̄_q)`.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, p. 433, prose.
Catalogue: ht-con-bipermutative-categories-gl-f-bar-q-and-o-f-bar-q-and-the-fr. -/
abbrev OrthogonalGroupoid (R : Type u) [CommRing R] : Type :=
  Σ n : ℕ, SingleObj (Matrix.orthogonalGroup (Fin n) R)

namespace GLGroupoid

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- The automorphism of `n` in `GL(R)` given by `A ∈ GL_n(R)`.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, p. 433, prose.
Catalogue: ht-con-bipermutative-categories-gl-f-bar-q-and-o-f-bar-q-and-the-fr. -/
def homMk {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) R) :
    (⟨n, SingleObj.star _⟩ : GLGroupoid R) ⟶ ⟨n, SingleObj.star _⟩ :=
  (Sigma.incl (C := fun n => SingleObj (Matrix.GeneralLinearGroup (Fin n) R)) n).map
    (X := SingleObj.star _) (Y := SingleObj.star _) A

/-- The functor `GL(R) ⥤ GL(S)` of a ring map `f`, applying `f` to matrix entries.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, p. 433, prose.
Catalogue: ht-con-bipermutative-categories-gl-f-bar-q-and-o-f-bar-q-and-the-fr. -/
def map (f : R →+* S) : GLGroupoid R ⥤ GLGroupoid S :=
  Sigma.desc fun n =>
    SingleObj.mapHom _ _ (Matrix.GeneralLinearGroup.map (n := Fin n) f) ⋙
      Sigma.incl (C := fun n => SingleObj (Matrix.GeneralLinearGroup (Fin n) S)) n

/-- The Frobenius functor `φ_q : GL(K) ⥤ GL(K)`, `q = ℓ ^ k`, raising entries to the `q`-th
power; `K` has exponential characteristic `ℓ` (for `GL(F̄_q)`, `K = AlgebraicClosure (ZMod ℓ)`).
Here `ℓ` is the characteristic, not the source's completion prime `p ∤ q`.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, p. 433, prose.
Catalogue: ht-con-bipermutative-categories-gl-f-bar-q-and-o-f-bar-q-and-the-fr. -/
def frobenius (K : Type u) [CommRing K] (ℓ k : ℕ) [ExpChar K ℓ] : GLGroupoid K ⥤ GLGroupoid K :=
  map (iterateFrobenius K ℓ k)

/-- The sum `A ⊕ B ∈ GL_{m+n}(R)` (block sum), the additive structure of `GL(R)` on morphisms.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, p. 433, prose.
Catalogue: ht-con-bipermutative-categories-gl-f-bar-q-and-o-f-bar-q-and-the-fr. -/
def sumHom {m n : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) R)
    (B : Matrix.GeneralLinearGroup (Fin n) R) : Matrix.GeneralLinearGroup (Fin (m + n)) R :=
  Units.map (Matrix.reindexAlgEquiv (R := R) (A := R) finSumFinEquiv).toMonoidHom
    ⟨Matrix.fromBlocks A 0 0 B, Matrix.fromBlocks ↑A⁻¹ 0 0 ↑B⁻¹,
      by simp only [Matrix.coe_units_inv, Matrix.fromBlocks_multiply, Matrix.isUnits_det_units,
        Matrix.mul_nonsing_inv, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
        Matrix.fromBlocks_one],
      by simp only [Matrix.coe_units_inv, Matrix.fromBlocks_multiply, Matrix.isUnits_det_units,
        Matrix.nonsing_inv_mul, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
        Matrix.fromBlocks_one]⟩

/-- The product `A ⊗ B ∈ GL_{mn}(R)` (Kronecker product, Mathlib's
`Matrix.GeneralLinearGroup.kronecker`), the multiplicative structure of `GL(R)` on morphisms.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, p. 433, prose.
Catalogue: ht-con-bipermutative-categories-gl-f-bar-q-and-o-f-bar-q-and-the-fr. -/
def tensorHom {m n : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) R)
    (B : Matrix.GeneralLinearGroup (Fin n) R) : Matrix.GeneralLinearGroup (Fin (m * n)) R :=
  Units.map (Matrix.reindexAlgEquiv (R := R) (A := R) finProdFinEquiv).toMonoidHom
    (Matrix.GeneralLinearGroup.kronecker A B)

end GLGroupoid

namespace OrthogonalGroupoid

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- A ring map `f` applied to the entries of an orthogonal matrix, `O_n(R) →* O_n(S)`.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, p. 433, prose.
Catalogue: ht-con-bipermutative-categories-gl-f-bar-q-and-o-f-bar-q-and-the-fr. -/
def mapAut (f : R →+* S) (n : ℕ) :
    Matrix.orthogonalGroup (Fin n) R →* Matrix.orthogonalGroup (Fin n) S where
  toFun A := ⟨f.mapMatrix A, by
    have h := congrArg f.mapMatrix ((Matrix.mem_orthogonalGroup_iff ..).1 A.2)
    rw [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      Matrix.transpose_map] at h
    exact (Matrix.mem_orthogonalGroup_iff ..).2 h⟩
  map_one' := Subtype.ext (map_one (f.mapMatrix (m := Fin n)))
  map_mul' A B := Subtype.ext (map_mul (f.mapMatrix (m := Fin n)) (A : Matrix (Fin n) (Fin n) R) B)

/-- The functor `O(R) ⥤ O(S)` of a ring map `f`, applying `f` to matrix entries.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, p. 433, prose.
Catalogue: ht-con-bipermutative-categories-gl-f-bar-q-and-o-f-bar-q-and-the-fr. -/
def map (f : R →+* S) : OrthogonalGroupoid R ⥤ OrthogonalGroupoid S :=
  Sigma.desc fun n => SingleObj.mapHom _ _ (mapAut f n) ⋙
    Sigma.incl (C := fun n => SingleObj (Matrix.orthogonalGroup (Fin n) S)) n

/-- The inclusion `O(R) ⥤ GL(R)`.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, p. 433, prose.
Catalogue: ht-con-bipermutative-categories-gl-f-bar-q-and-o-f-bar-q-and-the-fr. -/
def toGL (R : Type u) [CommRing R] : OrthogonalGroupoid R ⥤ GLGroupoid R :=
  Sigma.desc fun n => SingleObj.mapHom _ _ (Unitary.toUnits (R := Matrix (Fin n) (Fin n) R)) ⋙
    Sigma.incl (C := fun n => SingleObj (Matrix.GeneralLinearGroup (Fin n) R)) n

/-- The sum `A ⊕ B ∈ O_{m+n}(R)` of orthogonal matrices (block sum, `GLGroupoid.sumHom`), the
additive structure of `O(R)` on morphisms.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, p. 433, prose.
Catalogue: ht-con-bipermutative-categories-gl-f-bar-q-and-o-f-bar-q-and-the-fr. -/
def sumHom {m n : ℕ} (A : Matrix.orthogonalGroup (Fin m) R)
    (B : Matrix.orthogonalGroup (Fin n) R) : Matrix.orthogonalGroup (Fin (m + n)) R :=
  ⟨GLGroupoid.sumHom (Unitary.toUnits A) (Unitary.toUnits B), by
    rw [Matrix.mem_orthogonalGroup_iff]
    show Matrix.reindexAlgEquiv R R finSumFinEquiv
        (Matrix.fromBlocks (A : Matrix (Fin m) (Fin m) R) 0 0 (B : Matrix (Fin n) (Fin n) R)) *
      Matrix.transpose (Matrix.reindexAlgEquiv R R finSumFinEquiv
        (Matrix.fromBlocks (A : Matrix (Fin m) (Fin m) R) 0 0 (B : Matrix (Fin n) (Fin n) R))) = 1
    rw [Matrix.coe_reindexAlgEquiv, Matrix.transpose_reindex, ← Matrix.coe_reindexAlgEquiv R R,
      ← map_mul, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      (Matrix.mem_orthogonalGroup_iff ..).1 A.2, (Matrix.mem_orthogonalGroup_iff ..).1 B.2]
    simp only [Matrix.transpose_zero, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
      Matrix.fromBlocks_one, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.submatrix_one_equiv]⟩

/-- The product `A ⊗ B ∈ O_{mn}(R)` of orthogonal matrices (Kronecker product,
`GLGroupoid.tensorHom`), the multiplicative structure of `O(R)` on morphisms.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, p. 433, prose.
Catalogue: ht-con-bipermutative-categories-gl-f-bar-q-and-o-f-bar-q-and-the-fr. -/
def tensorHom {m n : ℕ} (A : Matrix.orthogonalGroup (Fin m) R)
    (B : Matrix.orthogonalGroup (Fin n) R) : Matrix.orthogonalGroup (Fin (m * n)) R :=
  ⟨GLGroupoid.tensorHom (Unitary.toUnits A) (Unitary.toUnits B), by
    rw [Matrix.mem_orthogonalGroup_iff]
    show Matrix.reindexAlgEquiv R R finProdFinEquiv
        ((A : Matrix (Fin m) (Fin m) R) ⊗ₖ (B : Matrix (Fin n) (Fin n) R)) *
      Matrix.transpose (Matrix.reindexAlgEquiv R R finProdFinEquiv
        ((A : Matrix (Fin m) (Fin m) R) ⊗ₖ (B : Matrix (Fin n) (Fin n) R))) = 1
    rw [Matrix.coe_reindexAlgEquiv, Matrix.transpose_reindex, ← Matrix.coe_reindexAlgEquiv R R,
      ← map_mul, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
      (Matrix.mem_orthogonalGroup_iff ..).1 A.2, (Matrix.mem_orthogonalGroup_iff ..).1 B.2,
      Matrix.one_kronecker_one, map_one]⟩

/-- The Frobenius functor `φ_q : O(K) ⥤ O(K)`, `q = ℓ ^ k`, raising entries to the `q`-th power;
`K` has exponential characteristic `ℓ` (for `O(F̄_q)`, `K = AlgebraicClosure (ZMod ℓ)`).
Here `ℓ` is the characteristic, not the source's completion prime `p ∤ q`.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, p. 433, prose.
Catalogue: ht-con-bipermutative-categories-gl-f-bar-q-and-o-f-bar-q-and-the-fr. -/
def frobenius (K : Type u) [CommRing K] (ℓ k : ℕ) [ExpChar K ℓ] :
    OrthogonalGroupoid K ⥤ OrthogonalGroupoid K :=
  map (iterateFrobenius K ℓ k)

end OrthogonalGroupoid

end KTheory
