import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Hamiltonian
import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

open Matrix Filter Asymptotics

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

def partitionFunction (H : Matrix n n ℂ) : ℂ := trace (NormedSpace.exp (-H))

def gibbsState (H : Matrix n n ℂ) : Matrix n n ℂ := (partitionFunction H)⁻¹ • NormedSpace.exp (-H)

def thermalAverage (H X : Matrix n n ℂ) : ℂ := trace (gibbsState H * X)

def thermalCurrent (H A B : Matrix n n ℂ) : ℂ :=
  thermalAverage H (-(Complex.I • (A * B - B * A)))

end Matrix

namespace ManyBodyQuantumSystem

variable {ι n : Type*} [Fintype n] [DecidableEq n]

def energyCurrentOp (h : ι → Matrix n n ℂ) (j k : ι) : Matrix n n ℂ :=
  -(Complex.I • (h j * h k - h k * h j))

def energyCurrent [Fintype ι] (h : ι → Matrix n n ℂ) (j k : ι) : ℂ :=
  (∑ i, h i).thermalCurrent (h j) (h k)

end ManyBodyQuantumSystem

structure TwoCurrent (Λ M : Type*) [PseudoMetricSpace Λ] [SeminormedAddCommGroup M] where
  toFun : Λ → Λ → Λ → M
  antisymm_left : ∀ j k l, toFun k j l = -toFun j k l
  antisymm_right : ∀ j k l, toFun j l k = -toFun j k l
  decay : ℝ → ℝ
  superpolynomialDecay_decay : SuperpolynomialDecay atTop id decay
  norm_le : ∀ j k l, ‖toFun j k l‖ ≤ decay (dist j k)

namespace TwoCurrent

variable {Λ M : Type*} [PseudoMetricSpace Λ] [SeminormedAddCommGroup M] [Fintype Λ]

def boundary (h : TwoCurrent Λ M) (k l : Λ) : M := ∑ j, h.toFun j k l

end TwoCurrent

end
