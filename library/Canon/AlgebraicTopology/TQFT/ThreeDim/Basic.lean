import Canon.CategoryTheory.Monoidal.Graded.StateSpace
import Canon.AlgebraicTopology.TQFT.Functorial
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.PowerSeries.Basic


open CategoryTheory MonoidalCategory Polynomial ClosedOrientedManifold
open scoped TensorProduct

noncomputable section

universe u v w

variable (K : Type v) [Field K] {C : OrientedBordismCategory.{u} 2} (S : DisjointUnionBraiding C)

def ClosedOrientedManifold.Cobordism.gluingDefect {n : ℕ}
    {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n} (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂)
    (W : Cobordism Y₀ Y₂) : ℕ :=
  Nat.card (ConnectedComponents Y₁) + Nat.card (ConnectedComponents W.W) -
    Nat.card (ConnectedComponents W₁.W) - Nat.card (ConnectedComponents W₂.W)

namespace TQFT

def vectorSpaceObj (V : Type v) [AddCommGroup V] [Module K V] {c : ℕ} (ε : Fin c → Bool) :
    ModuleCat.{v} K :=
  finTensor fun i => cond (ε i) (ModuleCat.of K V) (ModuleCat.of K (Module.Dual K V))

def coevaluationDual (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    K →ₗ[K] Module.Dual K V ⊗[K] V :=
  (TensorProduct.comm K V (Module.Dual K V)).toLinearMap ∘ₗ coevaluation K V

end TQFT

def cyclotomicReduction (p : ℕ) [Fact p.Prime] :
    AdjoinRoot (cyclotomic p ℤ) →+* AdjoinRoot (X ^ (p - 1) : (ZMod p)[X]) :=
  AdjoinRoot.lift ((algebraMap (ZMod p) _).comp (Int.castRingHom (ZMod p)))
    (1 + AdjoinRoot.root _) (by
      have h : cyclotomic p (ZMod p) = (X - 1) ^ (p - 1) := by
        simpa only [one_mul, cyclotomic_one] using
          cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod p) (n := 1) (p := p)
            (Nat.Prime.not_dvd_one Fact.out)
      rw [← eval₂_map, map_cyclotomic_int, h, eval₂_pow, eval₂_sub, eval₂_X, eval₂_one,
        add_sub_cancel_left, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self])

def Matrix.truncatedCoeff {R : Type*} [CommRing R] {m n : Type*} (k j : ℕ)
    (A : Matrix m n (AdjoinRoot (X ^ k : R[X]))) : Matrix m n R :=
  A.map fun z => (AdjoinRoot.modByMonicHom (monic_X_pow k) z).coeff j

def LinearMap.cyclotomicGradedPiece {p : ℕ} [Fact p.Prime] {M N : Type*} [AddCommGroup M]
    [Module (AdjoinRoot (cyclotomic p ℤ)) M] [AddCommGroup N]
    [Module (AdjoinRoot (cyclotomic p ℤ)) N] (f : M →ₗ[AdjoinRoot (cyclotomic p ℤ)] N)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (b : Module.Basis ι (AdjoinRoot (cyclotomic p ℤ)) M)
    (c : Module.Basis κ (AdjoinRoot (cyclotomic p ℤ)) N) (j : ℕ) : Matrix κ ι (ZMod p) :=
  Matrix.truncatedCoeff (p - 1) j ((LinearMap.toMatrix b c f).map (cyclotomicReduction p))

def RepresentationCat.genusSeries {K : Type v} [Field K] {S : DisjointUnionBraiding C}
    (Z : RepresentationCat K S) : PowerSeries ℤ := by
  classical exact PowerSeries.mk fun g =>
    if h : ∃ Y : ClosedOrientedManifold.{u} 2, Nonempty (Y ≃ₜ Canon.Skein.ClosedSurface g) then
      (Module.finrank K (Z.toFunctor.obj (show S.Cob from h.choose)) : ℤ) else 0
