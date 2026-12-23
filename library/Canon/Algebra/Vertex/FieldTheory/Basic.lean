import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Extension
import Mathlib.Algebra.Lie.Loop
import Mathlib.Algebra.Vertex.VertexOperator
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Derivation.Basic


open VertexOperator TensorProduct

noncomputable section

/-- A vertex algebra in the field-theoretic form: a vacuum, a translation operator and pairwise
local fields with the creation and translation laws.  `R` may be any commutative ring, but the laws
are those of the theory over a ring containing `ℚ`: in positive characteristic they do not give
the divided powers of the translation operator, and more objects qualify than vertex algebras. -/
structure VertexAlgebra (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] where
  vacuum : V
  translation : Module.End R V
  Y : V →ₗ[R] VertexOperator R V
  Y_vacuum : ∀ n : ℤ, (Y vacuum)[[n]] = if n = -1 then 1 else 0
  ncoeff_vacuum : ∀ (a : V) (n : ℤ), 0 ≤ n → ((Y a)[[n]]) vacuum = 0
  ncoeff_neg_one_vacuum : ∀ a : V, ((Y a)[[-1]]) vacuum = a
  translation_vacuum : translation vacuum = 0
  lie_translation : ∀ (a : V) (n : ℤ), ⁅translation, (Y a)[[n]]⁆ = -n • (Y a)[[n - 1]]
  locality : ∀ a b : V, ∃ N : ℕ, ∀ m n : ℤ, ∑ i ∈ Finset.range (N + 1),
    ((-1 : ℤ) ^ i * N.choose i) • ⁅(Y a)[[m + N - i]], (Y b)[[n + i]]⁆ = 0

/-- A `ℤ`-grading of a vertex algebra `A` on `V`: `V` is the internal direct sum of the
submodules `piece n`, the vacuum has degree `0`, the translation operator has degree `1`, and
`a₍ₙ₎ b` has degree `k + l - n - 1` for `a` of degree `k` and `b` of degree `l`. -/
structure VertexAlgebra.Grading {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (A : VertexAlgebra R V) where
  /-- The submodule of elements of degree `n`. -/
  piece : ℤ → Submodule R V
  isInternal : DirectSum.IsInternal piece
  vacuum_mem : A.vacuum ∈ piece 0
  translation_mem : ∀ (k : ℤ) (a : V), a ∈ piece k → A.translation a ∈ piece (k + 1)
  ncoeff_mem : ∀ (k l n : ℤ) (a b : V), a ∈ piece k → b ∈ piece l →
    ((A.Y a)[[n]]) b ∈ piece (k + l - n - 1)

/-- A homomorphism of vertex algebras `A → B`: a linear map that sends the vacuum to the vacuum,
intertwines the translation operators, and carries the mode `a₍ₙ₎ b` to the same mode of the
images of `a` and `b`. When gradings of `A` and of `B` are given, it is moreover homogeneous of
degree `0`.

Convention: the ungraded notion is the default `gradings = none`, in which the degree clause is empty; the gradings of graded vertex algebras `A` and `B` are given together as `some (gA, gB)`.

See more: frenkel-langlands-loop-groups p.82 -/
structure VertexAlgebra.Hom {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (A : VertexAlgebra R V) (B : VertexAlgebra R W)
    (gradings : Option (A.Grading × B.Grading) := none) extends V →ₗ[R] W where
  map_vacuum : toLinearMap A.vacuum = B.vacuum
  comp_translation : toLinearMap ∘ₗ A.translation = B.translation ∘ₗ toLinearMap
  map_ncoeff : ∀ (a b : V) (n : ℤ),
    toLinearMap (((A.Y a)[[n]]) b) = ((B.Y (toLinearMap a))[[n]]) (toLinearMap b)
  map_mem : ∀ g ∈ gradings, ∀ (n : ℤ) (v : V), v ∈ g.1.piece n → toLinearMap v ∈ g.2.piece n

namespace LieAlgebra

variable (R : Type*) [CommRing R] [IsAddTorsionFree R] (g : Type*) [LieRing g] [LieAlgebra R g]
  (κ : LinearMap.BilinForm R g) (hκ : κ.lieInvariant g) (hs : κ.IsSymm)

abbrev AffineKacMoody : Type _ :=
  ofTwoCocycle (LoopAlgebra.twoCocycleOfBilinear R ℤ g (-κ)
    (show (-κ).lieInvariant g from fun x y z => by simp only [LinearMap.neg_apply, hκ x y z])
    (LinearMap.BilinForm.isSymm_neg.mpr hs))

def AffineKacMoody.mode (a : g) (n : ℤ) : AffineKacMoody R g κ hκ hs :=
  ofProd _ (AddMonoidAlgebra.single n 1 ⊗ₜ[R] a, 0)

def AffineKacMoody.center : AffineKacMoody R g κ hκ hs :=
  ofProd _ (0, (TrivialLieModule.equiv R (loopAlgebra R ℤ g) R).symm 1)

end LieAlgebra

namespace Renormalized

variable (A : Type*) [Ring A]

abbrev VacA (S : Set A) : Type _ := A ⧸ Submodule.span A S

abbrev Vac0 (S : Set A) (h : A) : Type _ :=
  VacA A S ⧸ Submodule.span A (Set.range fun v : VacA A S => h • v)

structure SharpAction (R : Type*) [CommRing R] [Algebra R A] (S : Set A) (h : A)
    (J : Submodule R A) (U : Type*) [Ring U] [Algebra R U] where
  ofA : A →ₐ[R] U
  ofSharp : ℕ → A → U
  act : U →ₐ[R] Module.End R (Vac0 A S h)
  act_ofA : ∀ (a : A) (x : Vac0 A S h), act (ofA a) x = a • x
  act_ofSharp : ∀ k : ℕ, ∀ j ∈ J ^ k, ∀ v w : VacA A S, h ^ k • w = j • v →
    act (ofSharp k j) (Submodule.Quotient.mk v) = Submodule.Quotient.mk w
  ofA_h : ofA h = 0
  ofSharp_zero : ∀ a : A, ofSharp 0 a = ofA a
  ofSharp_succ_h_mul : ∀ (k : ℕ) (j : A), (k = 0 ∨ j ∈ J ^ k) →
    ofSharp (k + 1) (h * j) = ofSharp k j
  ofSharp_add : ∀ k : ℕ, ∀ j ∈ J ^ k, ∀ j' ∈ J ^ k,
    ofSharp k (j + j') = ofSharp k j + ofSharp k j'
  ofSharp_mul : ∀ (k l : ℕ) (j j' : A), (k = 0 ∨ j ∈ J ^ k) → (l = 0 ∨ j' ∈ J ^ l) →
    ofSharp k j * ofSharp l j' = ofSharp (k + l) (j * j')

end Renormalized
