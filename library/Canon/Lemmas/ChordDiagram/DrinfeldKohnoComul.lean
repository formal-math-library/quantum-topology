/-
The comultiplication of the horizontal chord diagrams.
-/
import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Canon.Lemmas.ChordDiagram.DrinfeldKohnoChords

/-!
# The comultiplication of horizontal chord diagrams

Through the isomorphism of the universal enveloping algebra of the Drinfeld–Kohno Lie algebra with
the algebra of horizontal chord diagrams the comultiplication becomes the algebra map
`u_ij ↦ u_ij ⊗ 1 + 1 ⊗ u_ij`.

## Main results

* `ChordDiagram.DrinfeldKohnoLieAlgebra.chordsComul`, `chordsComul_lift`, `chordsComul_chord`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct

noncomputable section

namespace ChordDiagram.DrinfeldKohnoLieAlgebra

variable (K : Type*) [CommRing K] (n : ℕ)

/-- The comultiplication of the enveloping algebra of the Drinfeld–Kohno Lie algebra, moved to
the algebra of horizontal chord diagrams. -/
def chordsComul :
    HorizontalAlgebra K n →ₐ[K] HorizontalAlgebra K n ⊗[K] HorizontalAlgebra K n :=
  ((Algebra.TensorProduct.map (UniversalEnvelopingAlgebra.lift K (toChords K n))
      (UniversalEnvelopingAlgebra.lift K (toChords K n))).comp
    (UniversalEnvelopingAlgebra.hopfAlgebra.comul K _)).comp
      (AlgEquiv.ofBijective _ (bijective_lift_toChords K)).symm.toAlgHom

variable {K n}

/-- The isomorphism to chord diagrams carries the comultiplication of the enveloping algebra to
the comultiplication of chord diagrams. -/
theorem chordsComul_lift (u : UniversalEnvelopingAlgebra K (DrinfeldKohnoLieAlgebra K n)) :
    chordsComul K n (UniversalEnvelopingAlgebra.lift K (toChords K n) u) =
      Algebra.TensorProduct.map (UniversalEnvelopingAlgebra.lift K (toChords K n))
        (UniversalEnvelopingAlgebra.lift K (toChords K n))
        (UniversalEnvelopingAlgebra.hopfAlgebra.comul K _ u) :=
  congrArg (fun v => Algebra.TensorProduct.map (UniversalEnvelopingAlgebra.lift K (toChords K n))
      (UniversalEnvelopingAlgebra.lift K (toChords K n))
      (UniversalEnvelopingAlgebra.hopfAlgebra.comul K _ v))
    ((AlgEquiv.ofBijective _ (bijective_lift_toChords K)).symm_apply_apply u)

/-- The comultiplication takes a chord `u` to `u ⊗ 1 + 1 ⊗ u`. -/
theorem chordsComul_chord (i j : Fin n) (h : i ≠ j) :
    chordsComul K n (HorizontalAlgebra.chord K i j h) =
      HorizontalAlgebra.chord K i j h ⊗ₜ[K] 1 + 1 ⊗ₜ[K] HorizontalAlgebra.chord K i j h := by
  rw [← toChords_gen K i j h, ← UniversalEnvelopingAlgebra.lift_ι_apply K (toChords K n),
    chordsComul_lift, UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one]

/-- The comultiplication takes every member of the chord family to the sum of its two copies. -/
theorem chordsComul_chordFamily (i j : Fin n) :
    chordsComul K n (chordFamily K n i j) =
      chordFamily K n i j ⊗ₜ[K] 1 + 1 ⊗ₜ[K] chordFamily K n i j := by
  rcases eq_or_ne i j with rfl | h
  · simp [chordFamily]
  · rw [chordFamily_of_ne K n h, chordsComul_chord]

end ChordDiagram.DrinfeldKohnoLieAlgebra

end
