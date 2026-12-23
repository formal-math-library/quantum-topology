/-
A bounded compressing disc of a triangulated piece of space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CompressingDisc.Main
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.FlatDisc
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.TorsionFree
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelTransport

/-!
# A bounded compressing disc in space

A compressible irreducible piece of space triangulated by a linear map has a flat essential disc
whose numbers are at most exponential in the tetrahedra and which misses marked lines of the
frontier that some compressing loop misses.

## Main results

* `LowDimensionalTopology.Tower.exists_flat_disc_off`: **the disc**.

This file contains auxiliary lemmas only.
-/

open Set Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open Manifold3 NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The disc.**  A loop of the frontier off the marked lines that dies in the piece and not in
the frontier gives a flat essential disc of bounded numbers off the lines. -/
theorem exists_flat_disc_off {X : Set Space3} {d : ℕ × List (List ℕ)}
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Space3} {z : List (ℕ × ℕ)} (hd : IsTetrahedronList d)
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hplace : tetrahedraSpace d = ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4))
    (hP : InjOn P (tetrahedraSpace d)) (himg : P '' tetrahedraSpace d = X)
    (hXc : IsCompact X) (hconn : IsConnected X) (hman : TopManifold.IsTopologicalManifold 3 X)
    (hirr : Manifold3.IsIrreducible X)
    (hz : P '' (avoidedLines (d.1 + 1) z ∩ tetrahedraSpace d) ⊆ frontier X)
    {γ : C(Circle, frontier X)}
    (hγz : ∀ t, (γ t : Space3) ∉ P '' (avoidedLines (d.1 + 1) z ∩ tetrahedraSpace d))
    (hγ : ¬ γ.Nullhomotopic) {γX : C(Circle, X)} (hγX : ∀ t, (γX t : Space3) = γ t)
    (hnull : γX.Nullhomotopic) :
    ∃ y : Fin (tetraList d).length × Fin 10 → ℕ, IsLabelledNumbers V y ∧
      (∀ i, y i ≤ 2 ^ (20 * ((tetraList d).length + 1))) ∧ IsEssentialDisc (flatSet V y) ∧
      Disjoint (P '' (avoidedLines (d.1 + 1) z ∩ tetrahedraSpace d))
        (P '' (Subtype.val '' flatSet V y)) := by
  classical
  obtain ⟨hsp, Φ, hΦ⟩ := exists_homeomorph_of_triangulation hplace hP himg
  have : CompactSpace (tetrahedraSpace d) := isCompact_iff_compactSpace.1 hsp
  have hmanS := hman.of_homeomorph Φ.symm
  have hbd : ∀ u, u ∈ Canon.manifoldBoundary 3 (tetrahedraSpace d) ↔
      (Φ u : Space3) ∈ frontier X := fun u => by
    rw [← hmanS.boundary_eq_other]
    have h1 := TopManifold.image_boundary Φ (n := 3)
    rw [boundary_eq_preimage_frontier hman] at h1
    exact (Φ.injective.mem_set_image).symm.trans (Set.ext_iff.1 h1 (Φ u))
  have hor : Canon.IsOrientableManifold 3 (tetrahedraSpace d) :=
    (isOrientableManifold_of_isClosed hXc.isClosed hman).of_homeomorph Φ.symm
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 hconn
  have : ConnectedSpace (tetrahedraSpace d) :=
    Φ.symm.surjective.connectedSpace Φ.symm.continuous
  have hno : ∀ (x : tetrahedraSpace d) (g : FundamentalGroup (tetrahedraSpace d) x),
      g * g = 1 → g = 1 := fun x g hg => by
    obtain ⟨a, ha⟩ : (frontier X).Nonempty :=
      nonempty_frontier_iff.2 ⟨hconn.nonempty, hXc.ne_univ⟩
    refine NormalSurfaces.Haken.Hierarchy.eq_one_of_mul_self_component hor
      (hirr.transfer_homeomorph Φ.symm) ⟨Φ.symm ⟨a, hXc.isClosed.frontier_subset ha⟩, ?_, ?_⟩ hg
    · rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ _
    · rw [hbd, Φ.apply_symm_apply]
      exact ha
  let Ψ : C(frontier X, Canon.manifoldBoundary 3 (tetrahedraSpace d)) :=
    ⟨fun a => ⟨Φ.symm ⟨a, hXc.isClosed.frontier_subset a.2⟩,
      (hbd _).2 (by rw [Φ.apply_symm_apply]; exact a.2)⟩,
      ((Φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)⟩
  let Ψi : C(Canon.manifoldBoundary 3 (tetrahedraSpace d), frontier X) :=
    ⟨fun u => ⟨Φ u.1, (hbd u.1).1 u.2⟩,
      (continuous_subtype_val.comp (Φ.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hPΨ : ∀ t, P ((Ψ (γ t)).1 : Fin (d.1 + 1) → ℝ) = γ t := fun t =>
    (hΦ _).symm.trans (congrArg Subtype.val (Φ.apply_symm_apply ⟨(γ t : Space3), _⟩))
  obtain ⟨V', y, hV', hy, hle, hess, hoff⟩ := exists_bounded_compressing_disc hd hor hno
    (z := z) (γ := Ψ.comp γ) (fun u hu => (hbd u).2 (hz ⟨u, ⟨hu, u.2⟩, (hΦ u).symm⟩))
    (fun t ht => hγz t ⟨_, ⟨ht, Subtype.coe_prop _⟩, hPΨ t⟩)
    (fun hn => hγ (by
      have h' := hn.comp_right Ψi
      convert h'
      exact ContinuousMap.ext fun t => Subtype.ext (congrArg Subtype.val
        (Φ.apply_symm_apply ⟨(γ t : Space3), hXc.isClosed.frontier_subset (γ t).2⟩)).symm))
    (by
      convert hnull.comp_right (Φ.symm : C(X, tetrahedraSpace d)) using 1
      exact ContinuousMap.ext fun t => congrArg Φ.symm (Subtype.ext (hγX t).symm))
  obtain rfl : V' = V := funext fun t => funext fun b => Fin.ext ((hV' t b).symm.trans (hV t b))
  refine ⟨y, hy, hle, hess, disjoint_left.2 ?_⟩
  rintro _ ⟨u, ⟨hu, hu'⟩, rfl⟩ ⟨_, ⟨p, hp, rfl⟩, hpu⟩
  exact hoff p hp (hP p.2 hu' hpu ▸ hu)

end LowDimensionalTopology.Tower
