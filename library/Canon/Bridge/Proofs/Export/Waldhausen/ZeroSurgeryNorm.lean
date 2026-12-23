import Canon.Bridge.Proofs.Surgery.CappedNorm
import Canon.Knot.SeifertGenus

/-!
# Complexity of surfaces in zero surgery

In the zero surgery on a knot of the 3-sphere, in any universe, a surface that carries a non-zero
class has complexity at least that of a capped-off Seifert surface of least genus.

## Main results

* `Export.genus_bound_of_hasChiMinus_zeroSurgery`
-/

open Set Topology Metric AlgebraicTopology
open scoped Manifold

noncomputable section

namespace Export

universe u

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- A surface carrying a non-zero class of a zero surgery has complexity at least `2 g - 2`, `g`
the genus of the knot. -/
theorem genus_bound_of_hasChiMinus_zeroSurgery (hT : T.IsZeroFramed) {W : Type u}
    [TopologicalSpace W] (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) {S : Set W}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) {α : singularHomology ℤ 2 W}
    (hSα : IsSurfaceClass S α) (hα : α ≠ 0) {c : ℕ} (hc : Surface.HasChiMinus S c) :
    max 0 (2 * (Knot.seifertGenus K : ℤ) - 2) ≤ (c : ℤ) := by
  obtain ⟨N, _, ⟨e⟩, -, hN⟩ := hW.exists_homeomorph_isZeroSurgery hT
  have hS' := hS.image_homeomorph e
  have hc' : Surface.HasChiMinus (e '' S) c := hc.of_homeomorph (e.image S)
  have hSα' := hSα.of_homeomorph e
  have hα' : singularHomologyCongr ℤ e 2 α ≠ 0 := fun h =>
    hα ((singularHomologyCongr ℤ e 2).map_eq_zero_iff.1 h)
  obtain ⟨k, hKk, hk⟩ := Knot.Link.exists_knot_areAmbientIsotopic_carrier K
  have hiso : Canon.AreAmbientIsotopic k.toPeriodOneKnot.1.sphereImage K.carrier := hk.symm
  have hL := k.toPeriodOneKnot.2
  have hgen := (Knot.Link.hasSeifertGenus_iff_genus_of_isotopicB hKk).2 rfl
  have hNL : Canon.IsZeroSurgery k.toPeriodOneKnot.1.sphereImage N :=
    Canon.IsRationalSurgery.of_areAmbientIsotopic hN hiso.symm
  obtain ⟨hM, ho, -⟩ := Canon.IsZeroSurgery.closedOrientable (K := ⟨_, hL⟩) hNL
  obtain ⟨hrep, hcx⟩ := hSα'.representedBySurface hM.isTopologicalManifoldWithBoundary hc'
    (hS'.isTwoSided_of_hasChiMinus hM ho hc')
  exact Canon.IsZeroSurgery.le_of_hasThurstonComplexity
    (K := ⟨_, hL⟩) hNL (fun g Q hQ h2 hns =>
      (Canon.exists_seifertGenus_le_of_nonseparating_surface_proved K.carrier
        ⟨_, T.isTube_solidTorus, T.tubeCore_solidTorus⟩ N hN g Q hQ h2 hns).2 _ hL hiso)
    hgen hrep (fun h => hα' ((otherHomologyEquiv 2 N).map_eq_zero_iff.1 h)) hcx

end Export
