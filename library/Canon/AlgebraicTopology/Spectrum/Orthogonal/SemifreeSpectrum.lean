import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeBridge

/-!
# The semifree orthogonal spectrum of a representation

For a compact Lie group `G` and an orthogonal representation `V = (ℝⁿ, ρ)` the semifree
orthogonal spectrum `F_{G,V} = F_{G,V}S⁰` has the value `O(V, W)/G` at an inner product space
`W`, where `O(V, W)` is the one-point compactification of the bundle of pairs `(φ, w)` of a
linear isometric embedding `φ : V → W` and a vector `w` orthogonal to its image.  It is the
left adjoint of the evaluation at `V`, applied to `S⁰`: the coordinate-free construction is
`OrthogonalEmbeddingSpace.semifreeLevelSpectrum`, read here at the spaces `ℝᵏ`.

## Main definitions

* `OrthogonalSpectrum.semifreeSpectrum`: the orthogonal spectrum `F_{G,V}`.
-/

noncomputable section

namespace OrthogonalSpectrum

open CategoryTheory CoordinateFreeOrthogonalSpectrum

/-- The semifree orthogonal spectrum `F_{G,V}` of a representation `V = (ℝⁿ, ρ)` of `G`.  Its
level `k` is the orbit space `O(ℝⁿ, ℝᵏ)/G` of the action `(φ, w) · g = (φ ∘ ρ(g), w)` on the
one-point compactification of the bundle of pairs `(φ, w)` with `φ : ℝⁿ → ℝᵏ` a linear isometric
embedding and `w ⊥ φ(ℝⁿ)`, based at the class of `∞`.  A matrix `A ∈ O(k)` sends `[φ, w]` to
`[A ∘ φ, A w]`, and the structure map sends `([φ, w], v)` to `[(φ, 0), (w, v)]` in `ℝᵏ⁺ᵐ`.

See more: schwede-global-homotopy-theory p.379
See more: schwede-global-homotopy-theory p.378
See more: schwede-global-homotopy-theory p.379
Convention: the representation is given in coordinates, `V = (ℝⁿ, ρ)` with `ρ` a continuous homomorphism into `O(n)`, and the spectrum by its values at the spaces `ℝᵏ`; it is formed for every group with a topology, no compatibility, compactness or smoothness being needed, the source's case being a compact Lie group. -/
def semifreeSpectrum {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    OrthogonalSpectrum.{0} :=
  toOrthogonalSpectrum.obj
    (OrthogonalEmbeddingSpace.semifreeLevelSpectrum (V := euclid n)
      (isometryForm ρ.toMonoidHom))

end OrthogonalSpectrum

end
