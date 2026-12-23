/-
The SO(3) invariant of closed oriented 3-manifolds at a root of unity, in the normalisation that
is multiplicative under connected sum.
-/
import Canon.WRT.Pair
import Canon.WRT.SO3Components
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The SO(3) invariant of Kirby and Melvin

For odd `r ≥ 3` and a primitive `2r`-th or `4r`-th root of unity `a`, let `Ω = η ω`, where `ω` is
the Kirby colour with the even colours and `η ^ 2 = (a² - a⁻²)² / (-r)`.  A connected manifold
given by surgery on a framed link with signature `σ` has the invariant
`⟨Ω, …, Ω⟩ ⟨Ω⟩_{U₋} ^ σ`.  The 3-sphere has the value `1`, and the invariant is multiplicative
under connected sum; times `η` it is the invariant `⟨M⟩'_r` of the topological quantum field
theory of Blanchet, Habegger, Masbaum and Vogel.

## Main definitions

* `Export.IsSO3KirbyMelvinValue r a M oM z`: the number `z` is a value of this invariant of the
  oriented manifold `(M, oM)`, a product over the connected components.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- The number `⟨Ω, …, Ω⟩ ⟨Ω⟩_{U₋} ^ σ` of a framed link diagram `(D, f)` with `n` components
whose linking matrix has signature `σ`: here `η = (a² - a⁻²) / (i √r)` and `Ω = η ω`, where `ω` is
the sum of the `⟨e_i⟩ e_i` over the colours `WRT.levelColours r` (the even `i ≤ r - 3` for odd
`r`).  So `⟨Ω, …, Ω⟩` is `η ^ n` times the Kauffman bracket at `a` of the framed link with every
component coloured by `ω`, and `⟨Ω⟩_{U₋}` is that number for the unknot with framing `-1`. -/
def IsSO3KirbyMelvinValue.diagramValue (r : ℕ) (a : ℂˣ) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) : ℂ :=
  WRT.eta r a ^ Fintype.card D.Component * WRT.colouredSum a (WRT.levelColours r) D o f *
    (WRT.eta r a * WRT.colouredStabilizer a (WRT.levelColours r) (-1)) ^
      ((WRT.framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).signature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The number `z` is a value of the SO(3) invariant of Kirby and Melvin of the oriented manifold
`(M, oM)` at the root `a`, normalised to be multiplicative under connected sum: `r ≥ 3` is odd,
`a` is a primitive `2r`-th or `4r`-th root of unity, and `z` is the product over the connected
components of `M` of numbers `⟨Ω, …, Ω⟩ ⟨Ω⟩_{U₋} ^ σ`, each read on a diagram of a framed link in
the 3-sphere on which surgery gives that component with the restricted orientation.

See more: wong-quantum-invariants-can p.3 ; detcherry-kalfagianni-yang-tv-volume p.7
Convention: normalised as the first source and Kirby–Melvin's `τ'_r`: the second's `⟨M⟩'_r` of a connected `M` over its value `η'_r` on S³, so S³ has `1`; `μ = η'_r`, `√(-r) = i√r`; several components take the product, the empty manifold `1`; a relation, independence of diagrams being a theorem. -/
def IsSO3KirbyMelvinValue (r : ℕ) (a : ℂˣ) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (oM : Manifold.Orientation I M) (z : ℂ) : Prop :=
  (3 ≤ r ∧ Odd r ∧ (IsPrimitiveRoot (a : ℂ) (2 * r) ∨ IsPrimitiveRoot (a : ℂ) (4 * r))) ∧
    ∃ (k : ℕ) (U : Fin k → TopologicalSpace.Opens M) (w : Fin k → ℂ),
      (∀ i, IsConnected (U i : Set M)) ∧ (∀ x : M, ∃! i, x ∈ U i) ∧
        (∀ i, ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
          WRT.IsSurgeryDiagram D o f (U i) (oM.restrictOpens (U i)) ∧
            w i = IsSO3KirbyMelvinValue.diagramValue r a D o f) ∧
        z = ∏ i, w i

end Export

end
