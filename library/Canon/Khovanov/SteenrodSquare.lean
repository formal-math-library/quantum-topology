/-
Steenrod squares on Khovanov homology.
-/
import Canon.Lemmas.Khovanov.CellularIdentification
import Canon.Topology.StableSteenrod

/-!
# Steenrod squares on Khovanov homology

The cells of a Khovanov spectrum identify its reduced cohomology modulo 2 with Khovanov homology
over the field with two elements, in exactly one way
(`KhovanovB.existsUnique_isCellularIdentification`), and the Steenrod squares of the spectrum
are carried over by this identification.

* `KhovanovB.cellularIdentification R he i`: the isomorphism
  `H̃ⁱ(X; 𝔽₂) ≃ Kh^{i,j}(D; 𝔽₂)` induced by the cells of the Khovanov spectrum `X`.
* `KhovanovB.steenrodSquare n R he i`: the Steenrod square
  `Sqⁿ : Kh^{i,j}(D; 𝔽₂) → Kh^{i+n,j}(D; 𝔽₂)`.
-/

open CategoryTheory Burnside

namespace KhovanovB

variable {D : Diagram.PD} {o : D.Orientation} {j : ℤ} {k : ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}
  {e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
    {l : D.Circle s → Bool //
      (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ ({j} : Set ℤ)}}

/-- **The identification** `H̃ⁱ(X; 𝔽₂) ≃ Kh^{i,j}(D; 𝔽₂)` of the Khovanov spectrum `X` built
from the refinement `R` of a Khovanov functor: the one family of isomorphisms that matching the
cells with the generators induces. -/
noncomputable def cellularIdentification (R : SpatialRefinement F k)
    (he : IsGeneratorMatching D o {j} F e) :
    ∀ i : ℤ, (cellSpectrum o R).reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
      homology (ZMod 2) D o i j :=
  (existsUnique_isCellularIdentification R he).choose

/-- The identification is induced by the cells. -/
theorem isCellularIdentification_cellularIdentification (R : SpatialRefinement F k)
    (he : IsGeneratorMatching D o {j} F e) :
    IsCellularIdentification o R e (cellularIdentification R he) :=
  (existsUnique_isCellularIdentification R he).choose_spec.1

/-- A family of isomorphisms that is induced by the cells is the identification. -/
theorem IsCellularIdentification.eq_cellularIdentification {R : SpatialRefinement F k}
    {Φ : ∀ i : ℤ, (cellSpectrum o R).reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
      homology (ZMod 2) D o i j}
    (h : IsCellularIdentification o R e Φ) : Φ = cellularIdentification R h.1 :=
  (existsUnique_isCellularIdentification R h.1).choose_spec.2 Φ h

/-- **The Steenrod square on Khovanov homology.**  Let `(D, o)` be an oriented link diagram and
`j` a quantum grading, let `F` be a Khovanov functor of `(D, o)` in the grading `j`, with its
bijections `e` of sets and Khovanov generators, and let `R` be a spatial refinement of `F`.  The
realisation of `R`, desuspended `n₋` times, is a Khovanov spectrum `X`, with one cell for every
Khovanov generator, and matching cells with generators identifies `H̃ⁱ(X; 𝔽₂)` with
`Kh^{i,j}(D; 𝔽₂)` by `KhovanovB.cellularIdentification`.  The Steenrod square
`Sqⁿ : Kh^{i,j}(D; 𝔽₂) → Kh^{i+n,j}(D; 𝔽₂)` is the Steenrod square
`Sqⁿ : H̃ⁱ(X; 𝔽₂) → H̃ⁱ⁺ⁿ(X; 𝔽₂)` of the spectrum, carried over by this identification.  It
raises the homological grading by `n` and keeps the quantum grading.

See more: lipshitz-sarkar-steenrod-square p.2
See more: lipshitz-sarkar-steenrod-square p.5
See more: lipshitz-sarkar-steenrod-square p.5
Convention: the Khovanov spectrum is given with the choices that make its cells, a Khovanov functor, a spatial refinement and the matching of the cells with the generators; the identification is the one these cells induce. -/
noncomputable def steenrodSquare (n : ℕ) (R : SpatialRefinement F k)
    (he : IsGeneratorMatching D o {j} F e) (i : ℤ) :
    homology (ZMod 2) D o i j →ₗ[ZMod 2] homology (ZMod 2) D o (i + n) j :=
  (cellularIdentification R he (i + n)).toLinearMap ∘ₗ
    Topology.FormalSuspension.sq n (cellSpectrum o R) i ∘ₗ
      (cellularIdentification R he i).symm.toLinearMap

end KhovanovB
