import Canon.Geometry.Hyperbolic.Model
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.QuadraticForm.Radical


noncomputable section

namespace Hyperboloid

variable {n : ℕ}

/-- The Lorentz length `‖X‖` of a vector of `ℝ^{n+1}` for the form `SpaceForm.metricForm (-1) n`:
the real number `√(X·X)` when `X·X ≥ 0`, and `i √(-X·X)` when `X·X < 0`. It is a positive real or a
positive imaginary number when `X·X ≠ 0`, and `0` on light-like vectors. -/
def lorentzNorm (X : Fin (n + 1) → ℝ) : ℂ :=
  if 0 ≤ SpaceForm.metricForm (-1) n X then ((√(SpaceForm.metricForm (-1) n X) : ℝ) : ℂ)
  else Complex.I * ((√(-SpaceForm.metricForm (-1) n X) : ℝ) : ℂ)

/-- The pseudo-cosine `c(X, Y) = X·Y / (‖X‖ ‖Y‖)` of two vectors of Minkowski space, a complex
number; `‖·‖` is `lorentzNorm`. The source defines it for two vectors of nonzero length; when
`X·X = 0` or `Y·Y = 0` the value here is `0`. The minus sign of the form sits on the coordinate
of index `0`, not on the last one.
Convention: the value is `0` when `X·X = 0` or `Y·Y = 0`; the minus sign is on coordinate `0`.
See more: thurston-gt3m-notes p.27 -/
def pseudoCosine (X Y : Fin (n + 1) → ℝ) : ℂ :=
  ((QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Y : ℝ) : ℂ) /
    (lorentzNorm X * lorentzNorm Y)

def perpHyperplane (Y : {Y : Fin (n + 1) → ℝ // 0 < SpaceForm.metricForm (-1) n Y}) :
    Set (Fin (n + 1) → ℝ) :=
  {X | X ∈ SpaceForm.quadricSheet (-1) n ∧
    QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Y = 0}

def positiveSide (Y : {Y : Fin (n + 1) → ℝ // 0 < SpaceForm.metricForm (-1) n Y}) :
    Set (Fin (n + 1) → ℝ) :=
  {X | X ∈ SpaceForm.quadricSheet (-1) n ∧
    0 < QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Y}

def orientedDist (X : SpaceForm.quadricSheet (-1) n)
    (Y : {Y : Fin (n + 1) → ℝ // 0 < SpaceForm.metricForm (-1) n Y}) : ℝ :=
  (SignType.sign (QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Y) : ℝ) *
    sInf ((fun Z => Real.arcosh (-QuadraticMap.associated (SpaceForm.metricForm (-1) n) X Z)) ''
      perpHyperplane Y)

def vertexGramMatrix {ι : Type*} (v : ι → Fin (n + 1) → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => QuadraticMap.associated (SpaceForm.metricForm (-1) n)
    ((√|SpaceForm.metricForm (-1) n (v i)|)⁻¹ • v i)
    ((√|SpaceForm.metricForm (-1) n (v j)|)⁻¹ • v j)

def lorentzDualBasis {ι : Type*} [DecidableEq ι] [Finite ι]
    (b : Module.Basis ι ℝ (Fin (n + 1) → ℝ)) : Module.Basis ι ℝ (Fin (n + 1) → ℝ) :=
  LinearMap.BilinForm.dualBasis (QuadraticMap.associated (SpaceForm.metricForm (-1) n))
    (QuadraticMap.nondegenerate_associated_iff.2 <|
      QuadraticMap.nondegenerate_iff_radical_eq_bot.2 <| by
        rw [SpaceForm.metricForm, QuadraticForm.radical_weightedSumSquares]
        refine (Submodule.eq_bot_iff _).2 fun v hv => funext fun i =>
          Pi.mem_spanSubset_iff.1 hv i ?_
        by_cases h : i = 0 <;>
          simp only [SignType.coe_neg, SignType.coe_one, Set.mem_ofPred_eq, h, ↓reduceIte,
            neg_eq_zero, one_ne_zero, not_false_eq_true]) b

end Hyperboloid
