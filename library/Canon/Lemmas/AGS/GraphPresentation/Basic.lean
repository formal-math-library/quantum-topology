import Canon.Hopf.FDRep
import Canon.Hopf.GaugeData
import Canon.Hopf.Ribbon
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.CategoryTheory.Simple

/-!
# The graph algebra by generators and relations

Alekseev and Schomerus define the graph algebra `L_{g,m}` of a semisimple ribbon Hopf algebra by
generators and relations.  The generators are the entries of matrices `M_ν^I`, `A_i^I` and `B_i^I`,
one for every marked point or handle and every class `I` of irreducible representations.  The
relations are written with the R-matrix and the Clebsch–Gordan maps.

## Main definitions

* `AGS.GraphPresentation.IsSymmetry D v κ`: the choices of the source for the symmetry.
* `AGS.GraphPresentation.Relation D X`: the relations for a family of matrices `X`.
* `AGS.GraphPresentation.Presented D g m`: the algebra that they present.
-/

open TensorProduct Hopf Hopf.LatticeAlgebra CategoryTheory
open scoped Kronecker Matrix

noncomputable section

namespace AGS.GraphPresentation

variable {H : Type*} [Ring H] [HopfAlgebra ℂ H] {ι : Type*} {n : ι → Type} [∀ I, Fintype (n I)]
  [∀ I, DecidableEq (n I)] (D : GaugeData (fun _ : Unit => H) n)

/-- The representation `τ^I` on column vectors. -/
def object (I : ι) : FDRep ℂ H where
  V := n I → ℂ
  ρ := Matrix.toLinAlgEquiv'.toAlgHom.comp (D.rep () I)

/-- The standard basis of the space of column vectors. -/
def basis (I : ι) : Module.Basis (n I) ℂ (object D I).V := Pi.basisFun ℂ (n I)

/-- The choices of Alekseev and Schomerus for a ribbon Hopf algebra `H` with the R-matrix and the
Clebsch–Gordan maps of `D` and with the ribbon element `v`: the representations `τ^I` are
irreducible, one in each class, and `κ` is a central square root of `v` whose values `κ_I` on them
give the normalisation `C^a[IJ|K] R' C^b[IJ|L]^* = δ_{ab} δ_{KL} κ_I κ_J / κ_K`.  The cyclic groups
of odd order are examples (`exists_isSymmetry_cyclicData`). -/
structure IsSymmetry (v κ : H) : Prop where
  /-- `v` is a ribbon element. -/
  isRibbonElement : IsRibbonElement ℂ (D.rMatrix ()) v
  /-- `κ` is central. -/
  central : ∀ ξ, κ * ξ = ξ * κ
  /-- `κ` is a square root of `v`. -/
  sq : κ * κ = v
  /-- The phases of the Clebsch–Gordan maps are `κ_I κ_J / κ_K`. -/
  phase : ∃ c : ι → ℂ, (∀ I, D.rep () I κ = algebraMap ℂ _ (c I)) ∧
    ∀ I J, ∀ K ∈ (D.mult I J).support, (D.phase I J K : ℂ) = c I * c J / c K
  /-- The representations are irreducible. -/
  simple : ∀ I, Simple (object D I)
  /-- They are pairwise inequivalent. -/
  inequivalent : ∀ I J, Nonempty (object D I ≅ object D J) → I = J
  /-- Every irreducible representation is equivalent to one of them. -/
  exhaustive : ∀ M : FDRep ℂ H, Simple M → ∃ I, Nonempty (M ≅ object D I)

/-- The loops whose matrices generate the graph algebra: `M_ν` around the marked points, `A_i` and
`B_i` along the handles. -/
inductive Loop (g m : ℕ)
  | M (ν : Fin m)
  | A (i : Fin g)
  | B (i : Fin g)

/-- The pairs of unlinked loops, the first before the second: `M_ν` and `M_μ` for `ν < μ`, every
`M_ν` and the loops of every handle, and the loops of the handles `i < j`. -/
def Loop.Before {g m : ℕ} : Loop g m → Loop g m → Prop
  | M ν, M μ => ν < μ
  | M _, _ => True
  | _, M _ => False
  | A i, A j | A i, B j | B i, A j | B i, B j => i < j

/-- The place of a loop in the gluing pattern `AGS.graphPattern g m`, where the order is reversed:
the loops `B_i`, `A_i` of the last handle come first, the loop `M_1` last. -/
def Loop.position {g m : ℕ} : Loop g m → Fin (2 * g + m)
  | M ν => Fin.natAdd (2 * g) ν.rev
  | A i => Fin.castAdd m ⟨2 * i.rev + 1, by omega⟩
  | B i => Fin.castAdd m ⟨2 * i.rev, by omega⟩

variable {g m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

variable (A) in
/-- The matrix `(τ^I ⊗ τ^J)(u)` of a two-tensor `u`, with entries in the algebra `A`. -/
def pair (I J : ι) (u : H ⊗[ℂ] H) : Matrix (n I × n J) (n I × n J) A :=
  (tensorMatrix (D.rep () I) (D.rep () J) u).map (algebraMap ℂ A)

/-- The defining relations of the graph algebra for a family of matrices `X^I` with entries in an
algebra, one for every loop: `Relation D X I J S T` says that `S = T` is one of them. -/
inductive Relation (X : Loop g m → ∀ I, Matrix (n I) (n I) A) (I J : ι) :
    Matrix (n I × n J) (n I × n J) A → Matrix (n I × n J) (n I × n J) A → Prop
  /-- `X₁^I R^{IJ} X₂^J = ∑ C^a[IJ|K]^* X^K C^a[IJ|K]` for every loop. -/
  | fusion (p : Loop g m) : Relation X I J
      ((X p I ⊗ₖ 1) * pair D A I J (D.rMatrix ()) * (1 ⊗ₖ X p J))
      (∑ K ∈ (D.mult I J).support, ∑ a, (D.cg () I J K a)ᴴ.map (algebraMap ℂ A) * X p K *
        (D.cg () I J K a).map (algebraMap ℂ A))
  /-- `(R⁻¹)^{IJ} A₁^I R^{IJ} B₂^J = B₂^J (R')^{IJ} A₁^I R^{IJ}` for the two loops of a handle. -/
  | handle (i : Fin g) : Relation X I J
      (pair D A I J (Ring.inverse (D.rMatrix ())) * (X (.A i) I ⊗ₖ 1) *
        pair D A I J (D.rMatrix ()) * (1 ⊗ₖ X (.B i) J))
      ((1 ⊗ₖ X (.B i) J) * pair D A I J (TensorProduct.comm ℂ H H (D.rMatrix ())) *
        (X (.A i) I ⊗ₖ 1) * pair D A I J (D.rMatrix ()))
  /-- `(R⁻¹)^{IJ} X₁^I R^{IJ} Y₂^J = Y₂^J (R⁻¹)^{IJ} X₁^I R^{IJ}` for a loop `X` before a loop
  `Y`. -/
  | exchange {p q : Loop g m} (h : p.Before q) : Relation X I J
      (pair D A I J (Ring.inverse (D.rMatrix ())) * (X p I ⊗ₖ 1) *
        pair D A I J (D.rMatrix ()) * (1 ⊗ₖ X q J))
      ((1 ⊗ₖ X q J) * pair D A I J (Ring.inverse (D.rMatrix ())) * (X p I ⊗ₖ 1) *
        pair D A I J (D.rMatrix ()))

/-- The matrices of free generators. -/
def freeMatrix (p : Loop g m) (I : ι) :
    Matrix (n I) (n I) (FreeAlgebra ℂ (Loop g m × Σ I, n I × n I)) :=
  Matrix.of fun a b => FreeAlgebra.ι ℂ (p, ⟨I, a, b⟩)

/-- The relations between the entries: those of `Relation`, and the matrix of the trivial
representation is the unit.  The source does not write the latter, but uses that the matrices are
invertible, and by fusion this matrix is idempotent. -/
inductive Rel : FreeAlgebra ℂ (Loop g m × Σ I, n I × n I) →
    FreeAlgebra ℂ (Loop g m × Σ I, n I × n I) → Prop
  | entry {I J : ι} {S T : Matrix (n I × n J) (n I × n J) _} (h : Relation D freeMatrix I J S T)
      (x y : n I × n J) : Rel (S x y) (T x y)
  | unit (p : Loop g m) {I : ι}
      (hI : ∀ ξ, D.rep () I ξ = algebraMap ℂ _ (Coalgebra.counit (R := ℂ) ξ)) (a b : n I) :
      Rel (freeMatrix p I a b) ((1 : Matrix (n I) (n I) _) a b)

variable (g m) in
/-- The graph algebra `L_{g,m}` of Alekseev and Schomerus: the algebra generated by the entries of
the matrices `M_ν^I`, `A_i^I`, `B_i^I` with the relations `Rel`.  It is `AGS.graphAlgebra`, by
`AGS.GraphPresentation.exists_algEquiv_graphAlgebra`. -/
abbrev Presented : Type _ := RingQuot (Rel (g := g) (m := m) D)

/-- The matrix `X^I` of a loop in the graph algebra. -/
def generator (p : Loop g m) (I : ι) : Matrix (n I) (n I) (Presented D g m) :=
  (freeMatrix p I).map (RingQuot.mkAlgHom ℂ (Rel D))

end AGS.GraphPresentation

end
