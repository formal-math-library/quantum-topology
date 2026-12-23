/-
S-algebras: unital L-spectra with an associative unital product along the linear isometries operad.
-/
import Canon.AlgebraicTopology.Spectrum.SModule.LinearIsometries
import Canon.Lemmas.FoundationalLemmas.LinearIsometries.Existence

/-!
# `LTwo`, `Level` and `secondRestriction`
-/

universe u v

open CategoryTheory CoordinateFree

noncomputable section

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

namespace FoundationalLemmas

/-- The space `ℒ(2)` of linear isometries `U ⊕ U → U`. -/
abbrev LTwo (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] : Type u :=
  LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U

/-- The levels of spectra over `U`: the finite-dimensional subspaces of `U`. -/
abbrev Level (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] : Type u :=
  (IndexingSet.univ : IndexingSet U)

/-- The continuous map `ℒ(2) → ℒ(1)`, `g ↦ g ∘ i₂`, that restricts an isometry of `U ⊕ U` to its
second summand. -/
def secondRestriction : C(LTwo U, LinearIsometrySpace U U) :=
  ⟨LinearIsometrySpace.restrictSecond, continuous_induced_rng.2
    (((@ContinuousMap.continuous_precomp _ _ _
      (colimitTopology _) (colimitTopology _) (colimitTopology U)
      (LinearIsometrySpace.toContinuousMap ⟨secondSummandIsometry⟩)).comp
      (continuous_induced_dom (f := LinearIsometrySpace.toContinuousMap))).congr fun _ => rfl)⟩

variable {𝕃 : LinearIsometriesMonad.{u, v} U}

end FoundationalLemmas
