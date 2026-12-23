/-
The star-like stratified discs and the cylinders over them: the standard neighbourhoods of
1-strata in 3-dimensional stratified bordisms.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.Connected.Clopen

/-!
# Star-like stratified discs and standard neighbourhoods of 1-strata

The open unit disc `D` of `ℂ` is cut by `p` radial segments, at the angles `2πα/p`, into the
centre, the segments and what is left.  A tuple `ε` of `p + 2` signs orients the pieces: this is
the star-like stratified disc `D_{p,ε}`.  The cylinder `D_{p,ε} × I` over it has the pieces
`s × I`, each oriented by the orientation of `s` followed by the upward direction of the second
factor.  For `I` one of `[0, 1]`, `[0, 1)`, `(0, 1]`, `(0, 1)` these cylinders are the standard
neighbourhoods of 1-strata in 3-dimensional stratified bordisms.

A stratum is recorded with its dimension `j`, the subspace `W` of directions along it, its set
of points, and an orientation of `W` in the sense of Mathlib (`Orientation ℝ W (Fin j)`).

## Main definitions

* `StarLikeDisc.ray p α`, `StarLikeDisc.twoDimensionalPart p`: the radial segment `Σ₁^α` and the
  part `Σ₂` of the disc.
* `StarLikeDisc.discFrames p ε`, `StarLikeDisc.cylinderFrames p ε I`: the strata of `D_{p,ε}`
  and of `D_{p,ε} × I`, each with its sign and a frame of directions.
* `StarLikeDisc.ofFrame`, `StarLikeDisc.orientedStrata`: the oriented strata that signs and
  frames stand for.
* `StarLikeDisc.IsStandardNeighbourhood p ε N 𝒮`: the set `N`, with the oriented strata `𝒮`, is
  one of the four cylinders `D_{p,ε} × I`.
-/

open Set

namespace StarLikeDisc

/-- The unit complex number `e^{2πiα/p}`: the direction of the `α`-th radial segment, counted
from `α = 0`. -/
noncomputable def direction (p : ℕ) (α : Fin p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((α : ℕ) : ℂ) / (p : ℂ))

/-- The open radial segment `Σ₁^α = {r e^{2πiα/p} : 0 < r < 1}` of the open unit disc. -/
def ray (p : ℕ) (α : Fin p) : Set ℂ :=
  {z | ∃ r : ℝ, 0 < r ∧ r < 1 ∧ z = r * direction p α}

/-- The part `Σ₂` of the open unit disc: what is left when the centre and the `p` radial
segments are removed. -/
def twoDimensionalPart (p : ℕ) : Set ℂ :=
  Metric.ball 0 1 \ ({0} ∪ ⋃ α, ray p α)

/-- The strata of the star-like stratified disc `D_{p,ε}`, each with its dimension, its sign and
a frame of directions along it: the centre with the sign `ε_{p+1}` and the empty frame; the
`α`-th radial segment with the sign `ε_α` and the direction pointing away from the centre; each
connected component of `Σ₂` with the sign `ε_{p+2}` and the frame `(1, i)`. -/
def discFrames (p : ℕ) (ε : Fin (p + 2) → ℤˣ) : Set (Σ j : ℕ, Set ℂ × ℤˣ × (Fin j → ℂ)) :=
  {x | x = ⟨0, {0}, ε (Fin.last p).castSucc, ![]⟩ ∨
    (∃ α : Fin p, x = ⟨1, ray p α, ε (Fin.castAdd 2 α), ![direction p α]⟩) ∨
    ∃ z ∈ twoDimensionalPart p,
      x = ⟨2, connectedComponentIn (twoDimensionalPart p) z, ε (Fin.last (p + 1)),
        ![1, Complex.I]⟩}

/-- The strata of the cylinder `D_{p,ε} × I`: for each stratum `s` of `D_{p,ε}` the product
`s × I`, of one dimension more, with the sign of `s` and the frame of `s` followed by the
upward direction `(0, 1)` of the second factor. -/
def cylinderFrames (p : ℕ) (ε : Fin (p + 2) → ℤˣ) (I : Set ℝ) :
    Set (Σ j : ℕ, Set (ℂ × ℝ) × ℤˣ × (Fin j → ℂ × ℝ)) :=
  {y | ∃ x ∈ discFrames p ε,
    y = ⟨x.1 + 1, x.2.1 ×ˢ I, x.2.2.1, Fin.snoc (fun i => (x.2.2.2 i, 0)) (0, 1)⟩}

/-- The oriented stratum that a sign and a frame stand for: for a set `S` of points, a sign `σ`
and a linearly independent frame `v` of `j` vectors, the stratum of dimension `j` with the
subspace `W` spanned by `v`, the set `S`, and the orientation of `W` for which `v` is a
positive basis when `σ = 1` and a negative one when `σ = -1`. -/
noncomputable def ofFrame {V : Type*} [AddCommGroup V] [Module ℝ V] {j : ℕ} (S : Set V) (σ : ℤˣ)
    (v : Fin j → V) (h : LinearIndependent ℝ v) :
    Σ (j : ℕ) (W : Submodule ℝ V), Set V × Orientation ℝ W (Fin j) :=
  ⟨j, Submodule.span ℝ (range v), S, σ • (Module.Basis.span h).orientation⟩

/-- The oriented strata that a set of strata with signs and frames stands for: one for each
member whose frame is linearly independent. -/
def orientedStrata {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : Set (Σ j : ℕ, Set V × ℤˣ × (Fin j → V))) :
    Set (Σ (j : ℕ) (W : Submodule ℝ V), Set V × Orientation ℝ W (Fin j)) :=
  {s | ∃ x ∈ F, ∃ h : LinearIndependent ℝ x.2.2.2, s = ofFrame x.2.1 x.2.2.1 x.2.2.2 h}

/-- A subset `N` of `ℂ × ℝ` with a set `𝒮` of oriented strata is a standard neighbourhood of a
1-stratum, with `p` sheets and the tuple `ε` of `p + 2` signs, when it is a cylinder
`D_{p,ε} × I` over the star-like stratified disc, for `I` one of the intervals `[0, 1]`,
`[0, 1)`, `(0, 1]`, `(0, 1)`: `N` is the product of the open unit disc with `I`, and `𝒮` consists
of the axis `{0} × I`, pointing upwards when `ε_{p+1} = +`, the `p` sheets `Σ₁^α × I`, and the
pieces `C × I` for `C` a connected component of `Σ₂`, with the orientation of `ℝ³` when
`ε_{p+2} = +`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.10
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.11
Convention: the sheet `Σ₁^α × I` is oriented, when `ε_α = +`, by the direction away from the axis followed by the upward direction (the product of the orientations of `Σ₁^α` and of `I`), and oppositely when `ε_α = -`; `ℝ³` is `ℂ × ℝ` with positive basis `(1, 0)`, `(i, 0)`, `(0, 1)`; the signs `ε_1, …, ε_p, ε_{p+1}, ε_{p+2}` are `ε 0, …, ε (p + 1)`, and `α` is counted from `0`. -/
def IsStandardNeighbourhood (p : ℕ) (ε : Fin (p + 2) → ℤˣ) (N : Set (ℂ × ℝ))
    (𝒮 : Set (Σ (j : ℕ) (W : Submodule ℝ (ℂ × ℝ)), Set (ℂ × ℝ) × Orientation ℝ W (Fin j))) :
    Prop :=
  ∃ I ∈ ({Icc 0 1, Ico 0 1, Ioc 0 1, Ioo 0 1} : Set (Set ℝ)),
    N = Metric.ball (0 : ℂ) 1 ×ˢ I ∧ 𝒮 = orientedStrata (cylinderFrames p ε I)

end StarLikeDisc
