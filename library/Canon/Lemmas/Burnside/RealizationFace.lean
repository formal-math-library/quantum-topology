/-
The realisation of a spatial refinement restricted to a face of the cube through the terminal
vertex.
-/
import Canon.Lemmas.Burnside.CubeFace

/-!
# Realisation of a refinement on a face through the terminal vertex

Let `f` be an injection of the coordinates of the cube `2^n` into those of the cube `2^n'`, and
let the other coordinates be fixed to `0`.  A diagram `F'` in the Burnside category on `2^n'`
whose sets at the vertices outside this face are empty has the same realisations as its pullback
to `2^n`: for every spatial refinement `R'` of `F'`, the realisation of the pullback of `R'`
along the face functor is stably homotopy equivalent to the realisation of `R'`; the spaces are
homeomorphic.  For a bijection of the coordinates there is no vertex outside the face, and the
statement says that the realisation does not depend on the numbering of the coordinates.

## Main results

* `Burnside.SpatialRefinement.pullback_face_realization_stablyEquivalent`: the realisation of a
  refinement concentrated on a face with fixed coordinates `0`.
* `Burnside.SpatialRefinement.pullback_face_equiv_realization_stablyEquivalent`: the realisation
  of a refinement under a renumbering of the coordinates.
-/

universe u

open CategoryTheory HomotopyCoherentDiagram BoxMap

namespace Burnside

namespace SpatialRefinement

variable {n n' k : ℕ}
  {F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n')) FiniteSet.{u}}

/-- **The realisation of a refinement concentrated on a face.**  Let `f` be an injection of the
coordinates of the cube `2^n` into those of `2^n'`, the other coordinates being fixed to `0`,
and let the sets of `F'` at the vertices outside this face be empty.  For a spatial refinement
`R'` of `F'`, the realisation of the pullback of `R'` along the face functor is stably homotopy
equivalent to the realisation of `R'`. -/
theorem pullback_face_realization_stablyEquivalent (f : Fin n ↪ Fin n') (σ : Fin n' → Bool)
    (hσ : ∀ i, i ∉ Set.range f → σ i = false) (R' : SpatialRefinement F' k)
    (hF' : ∀ u : Cube n', (∃ i, i ∉ Set.range f ∧ u.vertex i ≠ σ i) →
      IsEmpty (F'.obj ⟨u⟩).carrier) :
    (R'.pullback (Cube.face f σ)).realization.StablyEquivalent R'.realization := by
  obtain ⟨h, hpt⟩ := CubePlus.exists_homeomorph_hocolim_extend_of_face f σ
    (R'.pullback (Cube.face f σ)).diagram R'.diagram hσ (fun v => Homeomorph.refl _)
    (fun v => rfl) (fun p t a => (R'.pullback_map (Cube.face f σ) p (fun j => t j) a).symm)
    (fun u hu => by
      have := hF' u hu
      exact Wedge.subsingleton_of_isEmpty (F'.obj ⟨u⟩).carrier k)
  exact Topology.FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv rfl
    (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph h hpt)

/-- **The realisation does not depend on the numbering of the coordinates.**  For a bijection
`e` of the coordinates of the cube `2^n` with those of `2^n'` and a spatial refinement `R'` of a
diagram on `2^n'`, the realisation of the pullback of `R'` along the functor that renumbers the
coordinates by `e` is stably homotopy equivalent to the realisation of `R'`. -/
theorem pullback_face_equiv_realization_stablyEquivalent (e : Fin n ≃ Fin n')
    (σ : Fin n' → Bool) (R' : SpatialRefinement F' k) :
    (R'.pullback (Cube.face e.toEmbedding σ)).realization.StablyEquivalent R'.realization :=
  pullback_face_realization_stablyEquivalent e.toEmbedding σ
    (fun i hi => absurd ⟨e.symm i, e.apply_symm_apply i⟩ hi) R'
    (fun _ ⟨i, hi, _⟩ => absurd ⟨e.symm i, e.apply_symm_apply i⟩ hi)

end SpatialRefinement

end Burnside
