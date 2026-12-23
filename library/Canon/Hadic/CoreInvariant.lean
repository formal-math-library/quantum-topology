/-
The invariant of integral homology spheres given by a core subalgebra of a topological ribbon
Hopf algebra.
-/
import Canon.Diagram.BottomClosure
import Canon.Hadic.BottomTangleInvariant
import Canon.Kirby.Surgery
import Canon.Manifold3.HomologySphere
import Canon.QuantumGroup.UhCore
import Canon.QuantumGroup.UhHopf
import Canon.QuantumGroup.UhRMatrix
import Canon.QuantumInvariant.WeightForm

/-!
# The invariant of integral homology spheres of Habiro and Lê

Let `B` be a core subalgebra of a topological ribbon Hopf algebra `A` over a power series ring
`k⟦X⟧`.  Its twist forms `T₊` and `T₋`, the pairings with the ribbon element and with its
inverse, turn the universal invariant of bottom tangles into an invariant of integral homology
spheres: if the sphere `M` is obtained from the 3-sphere by surgery along the closure of a bottom
tangle `T` with zero linking matrix, the `i`-th component being framed by a sign `εᵢ`, then
`J_M = (T_ε₁ ⊗̂ ⋯ ⊗̂ T_εₙ)(J_T)`.  Habiro and Lê apply this to the quantized enveloping algebra
`U_h` of a simple Lie algebra, with its scalars extended to `ℂ⟦√h⟧`, and to its core subalgebra
`X_h`; the values lie in `ℂ⟦√h⟧`.

## Main definitions

* `Hadic.IsCoreInvariant.IsTwistedValue k hB c' c'' d ε J`: the power series `J` is the value
  `(T_ε₁ ⊗̂ ⋯ ⊗̂ T_εₙ)(J_T)` of the twist forms on the universal invariant of the bottom tangle
  drawn by `d`.
* `Hadic.IsCoreInvariant.IsSurgeryTangle d ε M o`: the oriented manifold `(M, o)` is obtained
  from the 3-sphere by surgery along the closure of the bottom tangle drawn by `d`, which has
  zero linking matrix, with the signs `ε` as framings.
* `Hadic.IsCoreInvariant.OfCore k hB c' c'' M o J`: the power series `J` is a value of the
  invariant of `(M, o)` given by a core subalgebra `B` of any topological ribbon Hopf algebra.
* `Hadic.IsCoreInvariant C hC w M o J`: the power series `J` in `√h` is a value of the invariant
  `J_M` of Habiro and Lê of the oriented integral homology sphere `(M, o)`, for the quantized
  enveloping algebra of the simple Lie algebra with Cartan datum `C` and its core subalgebra
  `X_h`.
-/

open scoped Manifold ContDiff
open PowerSeries Metric

namespace Hadic

universe u v

variable (k : Type v) [CommRing k] {A : Type u} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A}
  {g : A} {B : Subalgebra k⟦X⟧ A}

/-- The power series `J` is the value `(T_ε₁ ⊗̂ ⋯ ⊗̂ T_εₙ)(J_T)` of the twist forms of the core
subalgebra `B` on the universal invariant `J_T` of the bottom tangle `T` with `n` components
drawn by the sliced word `d`, for the signs `ε₁, …, εₙ`.  In detail: the families `c'` and `c''`
present the clasp element; `T₊` and `T₋` are the twist forms of `B` for this presentation, the
pairings with the ribbon element and with its inverse; `J_T` is the image of an element of
the completed tensor power `B^{⊗̂ n}` under the map induced by the inclusion of `B` into `A`;
and at every such element the form whose `i`-th factor is `T₊` if `εᵢ = 1` and `T₋` if
`εᵢ = -1` takes the value `J`, so that `J` does not hang on the element chosen. -/
def IsCoreInvariant.IsTwistedValue (hB : IsCoreSubalgebra k Δ S R g B) {ι : Type*}
    (c' c'' : ι → B) (d : List (List Diagram.Elementary)) {n : ℕ} (ε : Fin n → ℤˣ)
    (J : k⟦X⟧) : Prop :=
  IsClaspPresentation k S R B c' c'' ∧
    ∃ T : ℤˣ → B →ₗ[k⟦X⟧] k⟦X⟧, (∀ s, IsTwistForm k hB c' c'' s (T s)) ∧
      (∃ z : completedPower k B n,
        completedPowerMap k n B.val.toLinearMap z = bottomTangleInvariant k S R g d n) ∧
      ∀ z : completedPower k B n,
        completedPowerMap k n B.val.toLinearMap z = bottomTangleInvariant k S R g d n →
          completedPowerForm k (fun i => T (ε i)) z = J

/-- The sliced word `d` draws a bottom tangle with `n` components whose linking matrix is zero,
and the oriented 3-manifold `(M, o)` is obtained from the 3-sphere by surgery along the closure
link of this tangle, the framing of the `i`-th component being changed to the sign `εᵢ`.  That
the linking matrix is zero says that the closure is algebraically split and that each component
has framing `0` before the change. -/
def IsCoreInvariant.IsSurgeryTangle (d : List (List Diagram.Elementary)) {n : ℕ}
    (ε : Fin n → ℤˣ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) : Prop :=
  Diagram.Sliced.IsBottomTangle d n ∧ Diagram.Sliced.bottomLinkingMatrix d n = 0 ∧
    ∃ K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      Diagram.Sliced.IsClosureLink d n K ∧
        Kirby.IsSurgery { toLink := K.toLink, framing := fun i => (ε i : ℤ) } M o

/-- The power series `J` is a value of the invariant of the oriented 3-manifold `(M, o)` given
by a core subalgebra `B` of a topological ribbon Hopf algebra `A` over `k⟦X⟧`, with antipode `S`,
universal R-matrix `R` and balanced element `g`, and by a presentation
`c = ∑ c'(i) ⊗ c''(i)` of its clasp element: there are a number `n`, a bottom tangle `T` with
`n` components and zero linking matrix, drawn by a sliced word `d`, and signs `ε₁, …, εₙ` such
that `(M, o)` is obtained from the 3-sphere by surgery along the closure link of `T`, with the
framing of the `i`-th component changed to `εᵢ`, and `J = (T_ε₁ ⊗̂ ⋯ ⊗̂ T_εₙ)(J_T)`. -/
def IsCoreInvariant.OfCore (hB : IsCoreSubalgebra k Δ S R g B) {ι : Type*} (c' c'' : ι → B)
    (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (J : k⟦X⟧) : Prop :=
  ∃ (n : ℕ) (d : List (List Diagram.Elementary)) (ε : Fin n → ℤˣ),
    IsCoreInvariant.IsSurgeryTangle d ε M o ∧ IsCoreInvariant.IsTwistedValue k hB c' c'' d ε J

/-- The power series `J` in `X = √h` is a value of the invariant `J_M` of Habiro and Lê of the
oriented integral homology sphere `(M, o)`, for the simple Lie algebra with Cartan datum `C`.
Here `U_√h` is the quantized enveloping algebra `U_h` with its scalars extended from `ℂ⟦h⟧` to
`ℂ⟦√h⟧ = ℂ⟦X⟧`, a topological ribbon Hopf algebra with its coproduct, its antipode, its
universal R-matrix along the word `w` and the balanced element `K_{-2ρ}`, and `X_h` is its core
subalgebra, formed along `w`.  The relation says: `w` is a longest reduced word, `M` is an
integral homology sphere, and there are a subalgebra `B` of `U_√h` with underlying module `X_h`
which is a core subalgebra, a presentation `c = ∑ c'(i) ⊗ c''(i)` of its clasp element, a
number `n`, a bottom tangle `T` with `n` components and zero linking matrix, drawn by a sliced
word `d`, and signs `ε₁, …, εₙ` such that `(M, o)` is obtained from the 3-sphere by surgery
along the closure link of `T`, with the framing of the `i`-th component changed to `εᵢ`, and
`J = (T_ε₁ ⊗̂ ⋯ ⊗̂ T_εₙ)(J_T)`.  Here `J_T` is the universal invariant of `T`, taken in the
completed tensor power of `X_h`, and `T₊`, `T₋ : X_h → ℂ⟦√h⟧` are the twist forms of `X_h`:
`T_±(x)` is the pairing `⟨r^{±1}, x⟩` of the ribbon element `r`, or of its inverse, with `x`.

See more: habiro-le-unified-simple-lie p.52
See more: habiro-le-unified-simple-lie p.52
Convention: a relation between the oriented sphere and a power series in `X = √h`, not a function: that `X_h` is a core subalgebra, that a value exists and that it depends neither on the tangle and the signs nor on the presentation and the word `w` are theorems of Habiro and Lê. -/
def IsCoreInvariant {I : Type} [Fintype I] [DecidableEq I] (C : QuantumGroup.CartanDatum I)
    (hC : C.IsSimple) (w : List I) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (J : ℂ⟦X⟧) : Prop :=
  C.IsLongestWord w ∧ Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
    ∃ (B : Subalgebra ℂ⟦X⟧ (QuantumGroup.UhSqrt ℂ C))
      (hB : IsCoreSubalgebra ℂ
        (QuantumGroup.UhB.comul ℂ C (QuantumGroup.UhSqrt.parameter ℂ))
        (QuantumGroup.UhB.antipode ℂ C (QuantumGroup.UhSqrt.parameter ℂ))
        (QuantumGroup.UhB.rMatrixOp ℂ C (QuantumGroup.UhSqrt.parameter ℂ) hC.1 w)
        (QuantumGroup.UhB.rootK ℂ C (QuantumGroup.UhSqrt.parameter ℂ) (-C.twoRho) :
          QuantumGroup.UhSqrt ℂ C) B)
      (ι : Type) (c' c'' : ι → B),
      Subalgebra.toSubmodule B = QuantumGroup.UhSqrt.coreSubmodule ℂ C w ∧
        IsCoreInvariant.OfCore ℂ hB c' c'' M o J

end Hadic
