import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.RingTheory.GradedAlgebra.Basic

universe u v w

section Graded

variable {k : Type u} {A : Type v} {B : Type w} [Field k]

/-- The graded commutator `[a, b] = a b - (-1)^{|a| |b|} b a` of a graded algebra, extended
bilinearly from homogeneous elements; the bracket of the underlying Lie algebra for `n = 1`.
See more: Ayala–Francis, A factorization homology primer, Remark 5.14.
Catalogue: qt-con-underlying-lie-algebra-of-an-e-n-algebra. -/
noncomputable def gradedCommutator [Ring A] [Algebra k A] (𝒜 : ℤ → Submodule k A)
    [DirectSum.Decomposition 𝒜] : A →ₗ[k] A →ₗ[k] A :=
  (DirectSum.toModule k ℤ _ fun i ↦ (DirectSum.toModule k ℤ _ fun j ↦
    ((LinearMap.mul k A - ((i * j).negOnePow : ℤ) • (LinearMap.mul k A).flip).compl₁₂
      (𝒜 i).subtype (𝒜 j).subtype).flip).flip).compl₁₂
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

variable [CharZero k]

/-- A Lie algebra in `Mod_k`, `k` of characteristic zero, modelled by a dg Lie algebra with bracket
of degree `s`: `d² = 0`, and with shifted degrees `i + s`, `[a, b] = -(-1)^{|a|'|b|'} [b, a]`,
graded Jacobi and `d [a, b] = [d a, b] + (-1)^{|a|'} [a, d b]`.
See more: Ayala–Francis, A factorization homology primer, Remark 5.14.
Catalogue: qt-con-underlying-lie-algebra-of-an-e-n-algebra. -/
structure DGLieAlgebra [CharZero k] [AddCommGroup A] [Module k A] (𝒜 : ℤ → Submodule k A)
    [DirectSum.Decomposition 𝒜] (s : ℤ) where
  /-- The differential, of degree `-1`. -/
  d : A →ₗ[k] A
  d_mem {i : ℤ} {a : A} : a ∈ 𝒜 i → d a ∈ 𝒜 (i - 1)
  d_d (a : A) : d (d a) = 0
  /-- The bracket, of degree `s`. -/
  bracket : A →ₗ[k] A →ₗ[k] A
  bracket_mem {i j : ℤ} {a b : A} : a ∈ 𝒜 i → b ∈ 𝒜 j → bracket a b ∈ 𝒜 (i + j + s)
  bracket_symm {i j : ℤ} {a b : A} : a ∈ 𝒜 i → b ∈ 𝒜 j →
    bracket a b = -(((i + s) * (j + s)).negOnePow : ℤ) • bracket b a
  jacobi {i j l : ℤ} {a b c : A} : a ∈ 𝒜 i → b ∈ 𝒜 j → c ∈ 𝒜 l →
    (((i + s) * (l + s)).negOnePow : ℤ) • bracket a (bracket b c) +
      (((j + s) * (i + s)).negOnePow : ℤ) • bracket b (bracket c a) +
      (((l + s) * (j + s)).negOnePow : ℤ) • bracket c (bracket a b) = 0
  d_bracket {i : ℤ} {a : A} (b : A) : a ∈ 𝒜 i →
    d (bracket a b) = bracket (d a) b + ((i + s).negOnePow : ℤ) • bracket a (d b)

/-- An `E_n`-algebra in `Mod_k`, `n ≥ 1`, `k` of characteristic zero, in its strict model: a dg
algebra (graded Leibniz rule) with a bracket of degree `n - 1`, the commutator when `n = 1`; for
`n ≥ 2` a dg `P_n`-algebra (graded commutative, the bracket a derivation in each variable).
See more: Ayala–Francis, A factorization homology primer, Remark 5.14.
See more: Ayala–Francis, Factorization homology of topological manifolds, Remark 5.14.
Catalogue: qt-con-underlying-lie-algebra-of-an-e-n-algebra. -/
structure DGEnAlgebra [CharZero k] [Ring A] [Algebra k A] (𝒜 : ℤ → Submodule k A)
    [GradedAlgebra 𝒜] (n : ℕ) [NeZero n] extends DGLieAlgebra 𝒜 ((n : ℤ) - 1) where
  d_mul {i : ℤ} {a : A} (b : A) : a ∈ 𝒜 i → d (a * b) = d a * b + (i.negOnePow : ℤ) • (a * d b)
  bracket_eq_commutator : n = 1 → bracket = gradedCommutator 𝒜
  mul_comm {i j : ℤ} {a b : A} : 2 ≤ n → a ∈ 𝒜 i → b ∈ 𝒜 j →
    a * b = ((i * j).negOnePow : ℤ) • (b * a)
  bracket_mul {i j : ℤ} {a b : A} (c : A) : 2 ≤ n → a ∈ 𝒜 i → b ∈ 𝒜 j →
    bracket a (b * c) =
      bracket a b * c + (((i + ((n : ℤ) - 1)) * j).negOnePow : ℤ) • (b * bracket a c)

/-- A map of dg Lie algebras: a degree-preserving linear map commuting with `d` and the bracket.
See more: Ayala–Francis, Factorization homology of topological manifolds, Remark 5.14.
Catalogue: qt-def-forgetful-functor-from-en-algebras-to-lie-algebras. -/
structure DGLieAlgebra.Hom [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition 𝒜]
    [DirectSum.Decomposition ℬ] {s : ℤ} (L : DGLieAlgebra 𝒜 s) (L' : DGLieAlgebra ℬ s)
    extends A →ₗ[k] B where
  map_mem' {i : ℤ} {a : A} : a ∈ 𝒜 i → toFun a ∈ ℬ i
  map_d' (a : A) : toFun (L.d a) = L'.d (toFun a)
  map_bracket' (a b : A) : toFun (L.bracket a b) = L'.bracket (toFun a) (toFun b)

/-- The identity map of a dg Lie algebra.
See more: Ayala–Francis, Factorization homology of topological manifolds, Remark 5.14.
Catalogue: qt-def-forgetful-functor-from-en-algebras-to-lie-algebras. -/
def DGLieAlgebra.Hom.id [AddCommGroup A] [Module k A] {𝒜 : ℤ → Submodule k A}
    [DirectSum.Decomposition 𝒜] {s : ℤ} (L : DGLieAlgebra 𝒜 s) : L.Hom L where
  toLinearMap := LinearMap.id
  map_mem' ha := ha
  map_d' _ := rfl
  map_bracket' _ _ := rfl

/-- The composite `g ∘ f` of maps of dg Lie algebras.
See more: Ayala–Francis, Factorization homology of topological manifolds, Remark 5.14.
Catalogue: qt-def-forgetful-functor-from-en-algebras-to-lie-algebras. -/
def DGLieAlgebra.Hom.comp {D : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup D] [Module k D] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
    {𝒟 : ℤ → Submodule k D} [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]
    [DirectSum.Decomposition 𝒟] {s : ℤ} {L : DGLieAlgebra 𝒜 s} {L' : DGLieAlgebra ℬ s}
    {L'' : DGLieAlgebra 𝒟 s} (g : L'.Hom L'') (f : L.Hom L') : L.Hom L'' where
  toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
  map_mem' ha := g.map_mem' (f.map_mem' ha)
  map_d' a := (congrArg g.toFun (f.map_d' a)).trans (g.map_d' _)
  map_bracket' a b := (congrArg g.toFun (f.map_bracket' a b)).trans (g.map_bracket' _ _)

variable [Ring A] [Algebra k A] [Ring B] [Algebra k B] {𝒜 : ℤ → Submodule k A}
  {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {n : ℕ} [NeZero n]

/-- A map of `E_n`-algebras in the strict model: a degree-preserving algebra map commuting with `d`
and the bracket.
See more: Ayala–Francis, Factorization homology of topological manifolds, Remark 5.14.
Catalogue: qt-def-forgetful-functor-from-en-algebras-to-lie-algebras. -/
structure DGEnAlgebra.Hom (E : DGEnAlgebra 𝒜 n) (F : DGEnAlgebra ℬ n) extends A →ₐ[k] B where
  map_mem' {i : ℤ} {a : A} : a ∈ 𝒜 i → toFun a ∈ ℬ i
  map_d' (a : A) : toFun (E.d a) = F.d (toFun a)
  map_bracket' (a b : A) : toFun (E.bracket a b) = F.bracket (toFun a) (toFun b)

/-- The identity map of an `E_n`-algebra in the strict model.
See more: Ayala–Francis, Factorization homology of topological manifolds, Remark 5.14.
Catalogue: qt-def-forgetful-functor-from-en-algebras-to-lie-algebras. -/
def DGEnAlgebra.Hom.id (E : DGEnAlgebra 𝒜 n) : E.Hom E where
  toAlgHom := AlgHom.id k A
  map_mem' ha := ha
  map_d' _ := rfl
  map_bracket' _ _ := rfl

/-- The composite `g ∘ f` of maps of `E_n`-algebras in the strict model.
See more: Ayala–Francis, Factorization homology of topological manifolds, Remark 5.14.
Catalogue: qt-def-forgetful-functor-from-en-algebras-to-lie-algebras. -/
def DGEnAlgebra.Hom.comp {D : Type*} [Ring D] [Algebra k D] {𝒟 : ℤ → Submodule k D}
    [GradedAlgebra 𝒟] {E : DGEnAlgebra 𝒜 n} {F : DGEnAlgebra ℬ n} {G : DGEnAlgebra 𝒟 n}
    (g : F.Hom G) (f : E.Hom F) : E.Hom G where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  map_mem' ha := g.map_mem' (f.map_mem' ha)
  map_d' a := (congrArg g.toFun (f.map_d' a)).trans (g.map_d' _)
  map_bracket' a b := (congrArg g.toFun (f.map_bracket' a b)).trans (g.map_bracket' _ _)

/-- The underlying Lie algebra `fgt(A)` of an `E_n`-algebra: the (n-1)-shifted Lie bracket; for
`n = 1` the commutator, for `n ≥ 2` the bracket of the `P_n`-structure.
See more: Ayala–Francis, A factorization homology primer, Remark 5.14.
Catalogue: qt-con-underlying-lie-algebra-of-an-e-n-algebra. -/
def DGEnAlgebra.underlyingLie (E : DGEnAlgebra 𝒜 n) : DGLieAlgebra 𝒜 ((n : ℤ) - 1) :=
  E.toDGLieAlgebra

/-- The forgetful functor from `E_n`-algebras to Lie algebras on maps: a map of `E_n`-algebras is a
map of the underlying Lie algebras (on objects, `DGEnAlgebra.underlyingLie`).
See more: Ayala–Francis, Factorization homology of topological manifolds, Remark 5.14.
Catalogue: qt-def-forgetful-functor-from-en-algebras-to-lie-algebras. -/
def DGEnAlgebra.Hom.underlyingLie {E : DGEnAlgebra 𝒜 n} {F : DGEnAlgebra ℬ n} (f : E.Hom F) :
    E.underlyingLie.Hom F.underlyingLie where
  toLinearMap := f.toAlgHom.toLinearMap
  map_mem' := f.map_mem'
  map_d' := f.map_d'
  map_bracket' := f.map_bracket'

end Graded
