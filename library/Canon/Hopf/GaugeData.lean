import Canon.Hopf.Quasitriangular
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Finsupp.Defs
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.PiTensorProduct

/-!
# Local data of a lattice gauge theory

At every vertex `x` of a graph lives a Hopf algebra `G_x` over `ℂ` with a universal R-matrix, a
finite-dimensional representation for every label and Clebsch–Gordan maps between their tensor
products. This file records these data and the tools to pass from them to the tensor product
`⨂_x G_x`.

## Main definitions

* `Hopf.LatticeAlgebra.GaugeData G n`: the local data.
* `Hopf.LatticeAlgebra.liftCommuting f`: the homomorphism out of `⨂_x G_x` of a family of
  homomorphisms with commuting images.
* `Hopf.LatticeAlgebra.tensorMatrix`, `Hopf.LatticeAlgebra.contragredient`: tensor products and
  contragredients of matrix representations.
-/

open TensorProduct Coalgebra
open scoped Kronecker

noncomputable section

namespace Hopf.LatticeAlgebra

section Helpers

variable {A A' B B' : Type*} [Semiring A] [Semiring A'] [Semiring B] [Semiring B'] [Algebra ℂ A]
  [Algebra ℂ A'] [Algebra ℂ B] [Algebra ℂ B'] {P Q : Type*} [Semiring P] [Semiring Q]
  [Algebra ℂ P] [Algebra ℂ Q]

/-- If the images of `f` and `f'` commute and so do those of `g` and `g'`, then so do the images
of `f ⊗ g` and `f' ⊗ g'`. -/
theorem commute_map_map {f : A →ₐ[ℂ] P} {g : B →ₐ[ℂ] Q} {f' : A' →ₐ[ℂ] P} {g' : B' →ₐ[ℂ] Q}
    (hf : ∀ a a', Commute (f a) (f' a')) (hg : ∀ b b', Commute (g b) (g' b')) (u : A ⊗[ℂ] B)
    (v : A' ⊗[ℂ] B') :
    Commute (Algebra.TensorProduct.map f g u) (Algebra.TensorProduct.map f' g' v) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => rw [map_add]; exact hc.add_right hd
    | tmul c d =>
      simp only [Algebra.TensorProduct.map_tmul, commute_iff_eq,
        Algebra.TensorProduct.tmul_mul_tmul, (hf a c).eq, (hg b d).eq]

end Helpers

section Commuting

variable {S : Type*} [Fintype S] {G : S → Type*} [∀ x, Ring (G x)] [∀ x, Algebra ℂ (G x)]
  {A : Type*} [Semiring A] [Algebra ℂ A]

/-- The homomorphism of algebras on `⨂_x G x` that is `f x` on the factor of `x`, for
homomorphisms `f x` whose images commute pairwise: it sends `⊗_x ξ_x` to the product of the
`f x ξ_x`. -/
def liftCommuting (f : ∀ x, G x →ₐ[ℂ] A)
    (hf : Pairwise fun x y => ∀ a b, Commute (f x a) (f y b)) : (⨂[ℂ] x, G x) →ₐ[ℂ] A :=
  let F := MonoidHom.noncommPiCoprod (fun x => (f x).toMonoidHom) hf
  have key : ∀ [DecidableEq S] (m : ∀ x, G x) (x : S) (a : G x),
      F (Function.update m x a) = f x a * F (Function.update m x 1) := by
    intro _ m x a
    have h : Function.update m x a = Pi.mulSingle x a * Function.update m x 1 := by
      funext y
      rcases eq_or_ne y x with rfl | hy
      · simp
      · simp [hy]
    rw [h, map_mul, MonoidHom.noncommPiCoprod_mulSingle]
    rfl
  PiTensorProduct.liftAlgHom
    { toFun := F
      map_update_add' := fun {_} m x a b => by rw [key m x a, key m x b, key m x, map_add, add_mul]
      map_update_smul' := fun {_} m x c a => by
        rw [key m x a, key m x, map_smul, smul_mul_assoc] }
    (map_one F) (map_mul F)

end Commuting

section Representations

variable {m p H K : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] [Ring H]
  [Ring K]

/-- The representation `σ ⊗ ρ` of `H ⊗ K` on the tensor product of two matrix
representations. -/
def tensorMatrix [Algebra ℂ H] [Algebra ℂ K] (σ : H →ₐ[ℂ] Matrix m m ℂ)
    (ρ : K →ₐ[ℂ] Matrix p p ℂ) : H ⊗[ℂ] K →ₐ[ℂ] Matrix (m × p) (m × p) ℂ :=
  (Matrix.kroneckerAlgEquiv m p ℂ).toAlgHom.comp (Algebra.TensorProduct.map σ ρ)

/-- The map `M ↦ M ⊗ 1` of matrices. -/
def kronLeft : Matrix m m ℂ →ₐ[ℂ] Matrix (m × p) (m × p) ℂ :=
  (Matrix.kroneckerAlgEquiv m p ℂ).toAlgHom.comp Algebra.TensorProduct.includeLeft

/-- The map `M ↦ 1 ⊗ M` of matrices. -/
def kronRight : Matrix p p ℂ →ₐ[ℂ] Matrix (m × p) (m × p) ℂ :=
  (Matrix.kroneckerAlgEquiv m p ℂ).toAlgHom.comp Algebra.TensorProduct.includeRight

/-- The contragredient representation `ξ ↦ ᵗσ(S ξ)`, where `S` is the antipode. -/
def contragredient [HopfAlgebra ℂ H] (σ : H →ₐ[ℂ] Matrix m m ℂ) : H →ₐ[ℂ] Matrix m m ℂ :=
  (Matrix.transposeAlgEquiv m ℂ ℂ).symm.toAlgHom.comp
    ((AlgHom.op σ).comp (HopfAlgebra.antipodeAlgHomOp ℂ H))

end Representations

/-- Matrices on the two tensor factors commute. -/
theorem commute_kronLeft_kronRight {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p]
    [DecidableEq p] (M : Matrix m m ℂ) (N : Matrix p p ℂ) :
    Commute (kronLeft (p := p) M) (kronRight (m := m) N) := by
  have h : Commute (M ⊗ₜ[ℂ] (1 : Matrix p p ℂ)) ((1 : Matrix m m ℂ) ⊗ₜ[ℂ] N) := by
    simp [commute_iff_eq]
  exact h.map (Matrix.kroneckerAlgEquiv m p ℂ)


/-- The twist equations between two bialgebras: `e : H ≃ H'` and an invertible `F ∈ H' ⊗ H'` carry
the coproduct of `H` to `F⁻¹ Δ' F` and the element `R` of `H ⊗ H` to `F₂₁⁻¹ R' F`, and `F` obeys
the cocycle law that keeps the twisted coproduct coassociative with the same associativity
constraint. -/
def IsTwist {H H' : Type*} [Ring H] [Ring H'] [Bialgebra ℂ H] [Bialgebra ℂ H'] (e : H ≃ₐ[ℂ] H')
    (F : (H' ⊗[ℂ] H')ˣ) (R : H ⊗[ℂ] H) (R' : H' ⊗[ℂ] H') : Prop :=
  (∀ ξ, Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (comul ξ) =
    (↑F⁻¹ : H' ⊗[ℂ] H') * comul (e ξ) * (F : H' ⊗[ℂ] H')) ∧
  Algebra.TensorProduct.map e.toAlgHom e.toAlgHom R =
    TensorProduct.comm ℂ H' H' (↑F⁻¹ : H' ⊗[ℂ] H') * R' * (F : H' ⊗[ℂ] H') ∧
  TensorProduct.assoc ℂ H' H' H'
      ((comul (R := ℂ) (A := H')).rTensor H' (F : H' ⊗[ℂ] H') * ((F : H' ⊗[ℂ] H') ⊗ₜ[ℂ] 1)) =
    (comul (R := ℂ) (A := H')).lTensor H' (F : H' ⊗[ℂ] H') * (1 ⊗ₜ[ℂ] (F : H' ⊗[ℂ] H'))

/-- The local data of a lattice gauge theory with vertices `S` and labels `ι`: at every vertex
`x` the Hopf algebra `G x` has a universal R-matrix `R_x`, a matrix representation
`τ_x^I = rep x I` of dimension `card (n I)` for every label `I`, and Clebsch–Gordan maps
`C_x^a(IJ|K) = cg x I J K a`, one for every multiplicity index `a` below `mult I J K`, from
`τ_x^I ⊠ τ_x^J = (τ_x^I ⊗ τ_x^J) ∘ Δ_x` to `τ_x^K`. They decompose `τ_x^I ⊠ τ_x^J`, and their
adjoints intertwine `τ_x^K` with `(τ_x^I ⊗ τ_x^J) ∘ Δ′_x`, where `Δ′_x` is the opposite
coproduct. They are normalised: `C^a(IJ|K) (τ^I ⊗ τ^J)(R′) C^b(IJ|L)*` is
`δ_{ab} δ_{KL}` times a number `phase I J K` of absolute value one, where `R′` is the R-matrix
with its factors exchanged; for `R = 1` the maps are orthonormal co-isometries. Any two vertices
are twist equivalent, and the twist carries the representations and the Clebsch–Gordan maps of
the one to those of the other.

See more: alekseev-grosse-schomerus-i p.19
See more: alekseev-grosse-schomerus-i p.18
See more: alekseev-grosse-schomerus-i p.17
Convention: the vertices are compared pairwise, not with a chosen algebra; conjugations, unitarity of the twists and irreducibility of the representations are not required; in the normalisation (3.13) the phase is any number of absolute value one for each `I`, `J`, `K`, not only `κ_I κ_J / κ_K`. -/
structure GaugeData {S ι : Type*} (G : S → Type*) [∀ x, Ring (G x)]
    [∀ x, HopfAlgebra ℂ (G x)] (n : ι → Type*) [∀ I, Fintype (n I)]
    [∀ I, DecidableEq (n I)] where
  /-- The R-matrix `R_x` of a vertex. -/
  rMatrix : ∀ x, G x ⊗[ℂ] G x
  isUniversal : ∀ x, IsUniversalRMatrix ℂ (rMatrix x)
  /-- The representation `τ_x^I`. -/
  rep : ∀ x I, G x →ₐ[ℂ] Matrix (n I) (n I) ℂ
  /-- The multiplicity of the label `K` in the product of `I` and `J`. -/
  mult : ι → ι → ι →₀ ℕ
  /-- The Clebsch–Gordan map `C_x^a(IJ|K)`. -/
  cg : ∀ (_ : S) I J K, Fin (mult I J K) → Matrix (n K) (n I × n J) ℂ
  cg_intertwine : ∀ x I J K a ξ,
    rep x K ξ * cg x I J K a = cg x I J K a * tensorMatrix (rep x I) (rep x J) (comul ξ)
  cg_adjoint : ∀ x I J K a ξ, (cg x I J K a).conjTranspose * rep x K ξ =
    tensorMatrix (rep x I) (rep x J) (TensorProduct.comm ℂ (G x) (G x) (comul ξ)) *
      (cg x I J K a).conjTranspose
  cg_decompose : ∀ x I J, Function.Bijective fun (v : n I × n J → ℂ)
    (q : Σ K, Fin (mult I J K) × n K) => (cg x I J q.1 q.2.1).mulVec v q.2.2
  /-- The phase of the normalised Clebsch–Gordan maps, the same at every vertex. -/
  phase : ι → ι → ι → Circle
  cg_normalised : ∀ x I J (q r : Σ K, Fin (mult I J K) × n K),
    (q = r → (cg x I J q.1 q.2.1 *
      tensorMatrix (rep x I) (rep x J) (TensorProduct.comm ℂ (G x) (G x) (rMatrix x)) *
        (cg x I J r.1 r.2.1).conjTranspose) q.2.2 r.2.2 = phase I J q.1) ∧
    (q ≠ r → (cg x I J q.1 q.2.1 *
      tensorMatrix (rep x I) (rep x J) (TensorProduct.comm ℂ (G x) (G x) (rMatrix x)) *
        (cg x I J r.1 r.2.1).conjTranspose) q.2.2 r.2.2 = 0)
  twist : ∀ x y, ∃ (e : G x ≃ₐ[ℂ] G y) (F : (G y ⊗[ℂ] G y)ˣ),
    IsTwist e F (rMatrix x) (rMatrix y) ∧ (∀ I, rep x I = (rep y I).comp e.toAlgHom) ∧
      ∀ I J K a, cg x I J K a = cg y I J K a * tensorMatrix (rep y I) (rep y J) F

end Hopf.LatticeAlgebra
