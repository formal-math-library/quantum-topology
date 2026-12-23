/-
Proof of the existence of the Khovanov functor to the Burnside category and of its spatial
refinements.
-/
import Canon.Khovanov.BurnsideFunctor.Statements
import Canon.Lemmas.Khovanov.BurnsideExists
import Canon.Lemmas.Burnside.ChainLength
import Canon.Lemmas.Burnside.CoherentExists

/-!
# Existence of the Khovanov functor and of its spatial refinements: proof

The Khovanov functor of a planar diagram code is the functor of the coherent swap quiver of
labellings (`KhovanovB.exists_cubeFunctor_of_isPlanar`); spatial refinements exist for every
category with bounded chains of morphisms other than identities
(`Burnside.nonempty_spatialRefinement`), and the cube is such a category
(`Burnside.chainLengthLE_cube`).
-/

universe u

open CategoryTheory

namespace KhovanovB

/-- Proof of `KhovanovB.exists_burnsideFunctor_and_spatialRefinement`.

Route: Lemma 4.4 of Lawson, Lipshitz and Sarkar (a functor on the cube from sets, correspondences
and composition bijections subject to (CF-1)) is `PosetLax.Data.toFunctor`. Departure from Example
4.21: the data are not obtained from the Khovanov flow category by Construction 4.17 but, in the way
of Lemma 4.5, from the edges and the two-dimensional faces, as chains of arrows modulo swaps
(`CubeChains.cubeFunctor`) of the quiver of labellings of circles whose swap is the ladybug matching
(`CubeChains.labelQuiver`). (CF-1) then follows from the hexagon condition on three-dimensional
faces, verified for a planar diagram in `CubeChains.labelQuiver_isCoherent` and
`KhovanovB.isLadybugCube`, and the whole is assembled in `KhovanovB.exists_cubeFunctor_of_isPlanar`.

Proposition 5.22 (1) is `Burnside.nonempty_spatialRefinement`, by the induction of the source on the
length of chains (`Burnside.exists_coherent`), with Observation 4.12
(`HomotopyCoherentDiagram.exists_of_noIdentity`) and Lemma 5.17 on composites of box maps
(`Burnside.induced_boxComp`). Departure: Lemma 5.18 is replaced by the extension property
`BoxMap.Config.exists_extension` of families of little boxes over a cube of parameters, proved by
general position (`LittleBoxes.exists_box_extension`) and not through connectivity. The bound on the
chains of the cube is `Burnside.chainLengthLE_cube`. -/
theorem exists_burnsideFunctor_and_spatialRefinement_proved (D : Diagram.PD)
    (o : D.Orientation) :
    (∀ j : ℤ, ∃ F, IsBurnsideFunctor D o {j} F) ∧
      (∃ F, IsBurnsideFunctor D o Set.univ F) ∧
      (∀ (C : Type u) [SmallCategory C] (m : ℕ), Burnside.ChainLengthLE C m →
        ∀ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C)
          Burnside.FiniteSet.{u}) (k : ℕ), m ≤ k →
          Nonempty (Burnside.SpatialRefinement F k)) ∧
      (∀ (j : ℤ) (F : StrictlyUnitaryLaxFunctor
          (LocallyDiscrete (Burnside.Cube D.numCrossings)) Burnside.FiniteSet.{0}),
        IsBurnsideFunctor D o {j} F → ∀ k : ℕ, D.numCrossings ≤ k →
          Nonempty (Burnside.SpatialRefinement F k)) ∧
      ∀ F : StrictlyUnitaryLaxFunctor
          (LocallyDiscrete (Burnside.Cube D.numCrossings)) Burnside.FiniteSet.{0},
        IsBurnsideFunctor D o Set.univ F → ∀ k : ℕ, D.numCrossings ≤ k →
          Nonempty (Burnside.SpatialRefinement F k) := by
  have hD : D.IsPlanar := D.isPlanar
  have key : ∀ J : Set ℤ, ∃ F, IsBurnsideFunctor D o J F := by
    intro J
    obtain ⟨F, e, he, hf⟩ := exists_cubeFunctor_of_isPlanar hD
      (fun s l => (EnhancedState.mk s l).qDegree +
        (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J)
      (fun s c l l' _ hl h0 => by
        have hq := (incidence_ne_zero hD h0).2
        rw [hq]
        exact hl)
    exact ⟨F, e, he, hf⟩
  exact ⟨fun j => key {j}, key Set.univ,
    fun C _ m hC F k hk => Burnside.nonempty_spatialRefinement hC F k hk,
    fun j F _ k hk =>
      Burnside.nonempty_spatialRefinement (Burnside.chainLengthLE_cube _) F k hk,
    fun F _ k hk =>
      Burnside.nonempty_spatialRefinement (Burnside.chainLengthLE_cube _) F k hk⟩

end KhovanovB
