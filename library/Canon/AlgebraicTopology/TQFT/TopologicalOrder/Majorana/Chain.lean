import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Majorana
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.EnergyCurrent
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Data.Real.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Complex

noncomputable section

def majoranaMode {ι A : Type*} [Fintype ι] [AddCommMonoid A] [Module ℝ A] (c : ι → A)
    (x : ι → ℝ) : A :=
  ∑ j, x j • c j

namespace Matrix

variable {R : Type*} [CommRing R]

def pfaffian : {n : ℕ} → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | 1, _ => 0
  | n + 2, A => ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * A 0 j.succ *
      pfaffian (A.submatrix (fun i => (j.succAbove i).succ) fun i => (j.succAbove i).succ)

def siteProjector {Λ : Type*} [DecidableEq Λ] (S : Set Λ) : Matrix Λ Λ R :=
  diagonal (S.indicator 1)

def IsQuasidiagonal {E : Type*} [SeminormedAddCommGroup E] (d : ℕ) (α : ℝ)
    (A : Matrix (Fin d → ℤ) (Fin d → ℤ) E) : Prop :=
  (d : ℝ) < α ∧ ∃ c c' : ℝ, (∀ j, ‖A j j‖ ≤ c) ∧ ∀ j k, j ≠ k → ‖A j k‖ ≤ c' * dist j k ^ (-α)

def IsQuasidiagonalOp (d : ℕ) (α : ℝ) {H : (Fin d → ℤ) → Type*} [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] [∀ j, CompleteSpace (H j)] (A : ∀ j k, H k →L[ℂ] H j) :
    Prop :=
  (d : ℝ) < α ∧ ∃ c c' : ℝ, (∀ j, ‖A j j‖ ≤ c) ∧ ∀ j k, j ≠ k →
    ∃ (w : Set (H k)) (b : HilbertBasis w ℂ (H k)), Summable (fun i => ‖A j k (b i)‖ ^ 2) ∧
      √(∑' i, ‖A j k (b i)‖ ^ 2) ≤ c' * dist j k ^ (-α)

variable {ι 𝕜 : Type*} [RCLike 𝕜]

def fredholmCoeff (K : Matrix ι ι 𝕜) (n : ℕ) : 𝕜 :=
  (n.factorial : 𝕜)⁻¹ * ∑' j : Fin n → ι, (K.submatrix j j).det

def fredholmDet (K : Matrix ι ι 𝕜) : 𝕜 := ∑' n, K.fredholmCoeff n

def fredholmSqrtCoeff (K : Matrix ι ι 𝕜) : ℕ → 𝕜
  | 0 => 1
  | n + 1 => (K.fredholmCoeff (n + 1) -
      ∑ i : Fin n, fredholmSqrtCoeff K (i + 1) * fredholmSqrtCoeff K (n - i)) / 2
decreasing_by all_goals (have := i.isLt; omega)

def fredholmPfaffian [DecidableEq ι] (A Binv : Matrix ι ι 𝕜) : 𝕜 :=
  ∑' n, fredholmSqrtCoeff (of fun j k => ∑' l, A j l * Binv l k - (1 : Matrix ι ι 𝕜) j k) n

variable [Fintype ι] [DecidableEq ι]

def pairingMatrix (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ((-I) • cfc Real.sign (I • A.map ((↑) : ℝ → ℂ))).map re

def spectralProjector (A : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (1 - I • (pairingMatrix A).map ((↑) : ℝ → ℂ))

variable {Λ : Type*} [DecidableEq Λ]

def HasUnpairedMajoranaMode (B : Matrix Λ Λ ℝ) : Prop :=
  ¬ ∃ B' : Matrix Λ Λ ℝ, B'ᵀ = -B' ∧ (∀ j k, ∑' l, B' j l * B' l k = -(1 : Matrix Λ Λ ℝ) j k) ∧
    Summable fun p : Λ × Λ => B' p.1 p.2 - B p.1 p.2

def majoranaNumber (S : Set Λ) (B : Matrix Λ Λ ℝ) : ℝ :=
  let V : Matrix Λ Λ ℝ := 1 - 2 • siteProjector S
  ∑' n, fredholmSqrtCoeff (of fun j k => ∑' l, (V j j * B j l * V l l - B j l) * -B l k) n

def relativeMajoranaNumber (S : Set Λ) (B B' : Matrix Λ Λ ℝ) : ℝ :=
  majoranaNumber S B * majoranaNumber S B'

def absoluteMajoranaNumber (S : Finset Λ) (B : Matrix Λ Λ ℝ) : ℝ :=
  (-1) ^ S.card * majoranaNumber (S : Set Λ) B

def twoCurrent {Λ : Type*} (P : Matrix Λ Λ ℂ) (j k l : Λ) : ℂ :=
  12 * Real.pi * I * (P j k * P k l * P l j - P j l * P l k * P k j)

def twoCurrentFlux {Λ : Type*} (P : Matrix Λ Λ ℂ) (A B C : Set Λ) : ℂ :=
  ∑' x : A × B × C, P.twoCurrent x.1 x.2.1 x.2.2

def realSpaceChernNumber (P : Matrix (Fin 2 → ℤ) (Fin 2 → ℤ) ℂ) : ℂ :=
  P.twoCurrentFlux {p | 0 ≤ p 0 ∧ 0 ≤ p 1} {p | p 0 < 0 ∧ 0 ≤ p 1} {p | p 1 < 0}

end Matrix

end
