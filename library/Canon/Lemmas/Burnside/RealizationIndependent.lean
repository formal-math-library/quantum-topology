/-
The realisation of a cube-shaped diagram in the Burnside category does not depend on the
spatial refinement.
-/
import Canon.Lemmas.Burnside.InterpolationFaces
import Canon.Lemmas.Burnside.RealizationContractible
import Canon.Lemmas.Burnside.RealizationMap
import Canon.Lemmas.Burnside.RefinementSuspend
import Canon.Lemmas.Burnside.RefinementTransport

/-!
# Independence of the realisation from the spatial refinement

Let `F` and `F'` be isomorphic strictly unitary lax 2-functors from the cube category `2^n` to
the Burnside category. The realisations of any two spatial refinements of `F` and of `F'`, of
any dimensions, are stably homotopy equivalent.

## Main results

* `Burnside.LaxIso.transport_realization_stablyEquivalent`: the transport of a spatial
  refinement along an isomorphism has the same realisation.
* `Burnside.SpatialRefinement.realization_stablyEquivalent`: two spatial refinements of the
  same functor and of the same dimension `k > n` have stably homotopy equivalent realisations.
* `Burnside.SpatialRefinement.realization_stablyEquivalent_of_laxIso`: spatial refinements of
  isomorphic functors have stably homotopy equivalent realisations.
-/

universe u

open CategoryTheory BoxMap HomotopyCoherentDiagram

namespace Burnside

variable {n : ℕ} {F F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}

/-- The transport of a spatial refinement of a cube-shaped diagram along an isomorphism has a
realisation that is stably homotopy equivalent to the realisation of the given refinement: the
homotopy colimits are homeomorphic. -/
theorem LaxIso.transport_realization_stablyEquivalent (Ψ : LaxIso F F') {k : ℕ}
    (R' : SpatialRefinement F' k) :
    (Ψ.transport R').realization.StablyEquivalent R'.realization :=
  SpatialRefinement.realization_stablyEquivalent_of_homeomorph (Ψ.transport R') R'
    (fun v => Wedge.homeomorphOfEquiv (Ψ.obj v)) (fun _ => Wedge.homeomorphOfEquiv_base _)
    fun p t a => (Ψ.transport_map R' p t a).symm

namespace SpatialRefinement

/-- **Independence of the little boxes.** Two spatial refinements of the same dimension
`k > n` of a diagram `F` on the cube `2^n` in the Burnside category have stably homotopy
equivalent realisations. -/
theorem realization_stablyEquivalent {k : ℕ} (R R' : SpatialRefinement F k) (hk : n + 1 ≤ k) :
    R.realization.StablyEquivalent R'.realization := by
  -- the refinements of the pulled back diagram have contractible realisations
  have hcontr : ∀ S : SpatialRefinement (Burnside.pullback (Cube.dropLast n) F) k,
      ∃ K : C(unitInterval × (Hocolim (CubePlus.extend S.diagram)).right,
        (Hocolim (CubePlus.extend S.diagram)).right), (∀ z, K (0, z) = z) ∧
        (∀ z, K (1, z) = (Hocolim (CubePlus.extend S.diagram)).pt) ∧
        ∀ u, K (u, (Hocolim (CubePlus.extend S.diagram)).pt) =
          (Hocolim (CubePlus.extend S.diagram)).pt := fun S =>
    exists_contraction_realization_of_bijective S (Fin.last n) fun s _ f =>
      Cube.bijective_source_target_pullback_dropLast F f.as
        (congrArg Cube.mk (funext fun j => Function.update_of_ne (Fin.castSucc_lt_last j).ne _ _))
  have hU : IsConvex {w : Cube (n + 1) | w.vertex (Fin.last n) = true} :=
    fun x y z hxy hyz _ hz => Cube.last_eq_true_of_hom hyz.some hz
  -- the maps of a pulled back refinement
  have hpull : ∀ (S : SpatialRefinement F k) ⦃x y : Cube (n + 1)⦄ (P : Quiver.Path x y)
      (t : Fin (P.length - 1) → unitInterval)
      (a : Wedge (F.obj ⟨(Cube.dropLast n).obj x⟩).carrier k),
      S.diagram.map (mapPath (Cube.dropLast n) P)
        (fun j => t (Fin.cast (congrArg (· - 1) (length_mapPath (Cube.dropLast n) P)) j), a) =
        (S.diagram.pullback (Cube.dropLast n)).map P (t, a) := by
    intro S x y P t a
    obtain ⟨t', rfl⟩ := exists_eq_restrict t
    exact congrArg (fun Q : Quiver.Path ((Cube.dropLast n).obj x) ((Cube.dropLast n).obj y) =>
      S.diagram.map Q (fun j => t' j, a)) (mapPath_eq_toPrefunctor_mapPath (Cube.dropLast n) P)
  obtain ⟨Rt, htop, hbot, -⟩ := Cube.exists_spatialRefinement_interpolation_map hk R R'
  obtain ⟨K, hK0, hK1, hKb⟩ := hcontr Rt
  obtain ⟨K', hK0', hK1', hKb'⟩ := hcontr (R.pullback (Cube.dropLast n))
  have h₁ := @Cube.stablyEquivalent_restrictHocolim_last_eq_true n
    (fun v : Cube n => Wedge (F.obj ⟨v⟩).carrier k) (fun v => Wedge.topologicalSpace _ k)
    (fun _ => Wedge.base) Rt.diagram R'.diagram Rt.hasCofibreSequences_diagram K hK0 hK1 hKb
    (fun x y P hx _ t a => (hbot P hx t a).trans (hpull R' P t a)) hU (-(k : ℤ) - 1)
  have h₂ := @Cube.stablyEquivalent_restrictHocolim_last_eq_true n
    (fun v : Cube n => Wedge (F.obj ⟨v⟩).carrier k) (fun v => Wedge.topologicalSpace _ k)
    (fun _ => Wedge.base) (R.pullback (Cube.dropLast n)).diagram R.diagram
    (hasCofibreSequences_diagram _) K' hK0' hK1' hKb'
    (fun x y P _ _ t a => (pullback_map (Cube.dropLast n) R P t a).trans (hpull R P t a)) hU
    (-(k : ℤ) - 1)
  obtain ⟨e, he⟩ := CubePlus.exists_homeomorph_restrictHocolim_of_map_eq
    (R.pullback (Cube.dropLast n)).diagram Rt.diagram _ hU fun x y P _ hy t a =>
      (pullback_map (Cube.dropLast n) R P t a).trans (htop P hy t a).symm
  have h₃ : Topology.FormalSuspension.StablyEquivalent
      ⟨CubePlus.restrictHocolim (R.pullback (Cube.dropLast n)).diagram _ hU, -(k : ℤ) - 1⟩
      ⟨CubePlus.restrictHocolim Rt.diagram _ hU, -(k : ℤ) - 1⟩ :=
    Topology.FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv rfl
      (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph e he)
  have h₄ := (h₂.symm.trans h₃).trans h₁
  rw [sub_add_cancel] at h₄
  exact h₄

/-- **Independence of the functor, the dimension and the little boxes.** Let `F` and `F'` be
isomorphic diagrams on the cube `2^n` in the Burnside category. The realisations of a spatial
refinement of `F` and of a spatial refinement of `F'`, of any dimensions, are stably homotopy
equivalent. -/
theorem realization_stablyEquivalent_of_laxIso (Ψ : LaxIso F F') {k k' : ℕ}
    (R : SpatialRefinement F k) (R' : SpatialRefinement F' k') :
    R.realization.StablyEquivalent R'.realization := by
  obtain ⟨S, hS⟩ := R.exists_realization_stablyEquivalent_of_le
    (le_max_left k (max k' (n + 1)))
  obtain ⟨S', hS'⟩ := R'.exists_realization_stablyEquivalent_of_le
    ((le_max_left k' (n + 1)).trans (le_max_right k (max k' (n + 1))))
  exact hS.symm.trans ((S.realization_stablyEquivalent (Ψ.transport S')
    ((le_max_right k' (n + 1)).trans (le_max_right k (max k' (n + 1))))).trans
      ((Ψ.transport_realization_stablyEquivalent S').trans hS'))

end SpatialRefinement

end Burnside
