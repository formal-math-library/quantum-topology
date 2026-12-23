/-
The classes of maps to the circle on a connected surface with one boundary circle.
-/
import Canon.Lemmas.Bordism.Genus

/-!
# Maps to the circle on a connected bordism with one boundary circle

A connected two-dimensional bordism from the empty manifold to the circle is a compact connected
oriented surface with one boundary circle.  On it every class of maps to the circle has degree
zero along the boundary circle: the signed sum of the degrees along the boundary circles of a
component vanishes (`BordismB.HasGenus.isSurface`), and here the sum has a single term.  So the
group of all classes is the group whose rank defines the genus, and its rank is twice the genus.

## Main results

* `BordismB.kernel_endCircles_eq_top`: every class has degree zero along the boundary circle.
* `BordismB.finrank_H1_carrier`: the classes of maps to the circle form a finitely generated
  group of rank twice the genus.
-/

open Set Module

namespace BordismB

open Bruschlinsky ClosedOrientedManifold

/-- On a two-dimensional bordism from the empty manifold to the circle every class of maps to
the circle has degree zero along the boundary circle. -/
theorem kernel_endCircles_eq_top (W : BordismB (ClosedOrientedManifold.empty 1) circle) :
    kernel (endCircles W) = ⊤ := by
  have hcirc := connectedSpace_circle
  have hidx : ∀ i : ConnectedComponents (ClosedOrientedManifold.empty 1).carrier ⊕
      ConnectedComponents circle.carrier, i = Sum.inr (ConnectedComponents.mk (1 : Circle)) := by
    rintro (i | j)
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
      exact isEmptyElim x
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  refine eq_top_iff.2 fun α _ => mem_kernel.2 fun i => ?_
  have h2 := ((hasGenus W).isSurface.exists_degree_iff fun j => degree (endCircles W j) α).1
    ⟨α, fun _ => rfl⟩ (ConnectedComponents.mk (endCircles W i 1))
  have h4 : ∑ j with ConnectedComponents.mk (endCircles W j 1) =
      ConnectedComponents.mk (endCircles W i 1),
      endSign (ClosedOrientedManifold.empty 1) circle j * degree (endCircles W j) α =
      endSign (ClosedOrientedManifold.empty 1) circle i * degree (endCircles W i) α :=
    Finset.sum_eq_single i (fun b _ hb => absurd ((hidx b).trans (hidx i).symm) hb)
      fun hi => (hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)).elim
  have h3 : endSign (ClosedOrientedManifold.empty 1) circle i = -1 := by
    rw [hidx i]
    rfl
  rw [h4, h3] at h2
  linarith

/-- On a connected two-dimensional bordism from the empty manifold to the circle the classes of
maps to the circle form a finitely generated abelian group of rank twice the genus. -/
theorem finrank_H1_carrier (W : BordismB (ClosedOrientedManifold.empty 1) circle)
    [ConnectedSpace W.carrier] (x : W.carrier) :
    Module.Finite ℤ (H1 W.carrier) ∧
      finrank ℤ (H1 W.carrier) = 2 * genus W (ConnectedComponents.mk x) := by
  have hk := kernel_endCircles_eq_top W
  have hg : genusModule W (ConnectedComponents.mk x) = ⊤ := by
    have hu : (ConnectedComponents.mk : W.carrier → ConnectedComponents W.carrier) ⁻¹'
        {ConnectedComponents.mk x} = univ :=
      eq_univ_of_forall fun y => Subsingleton.elim _ _
    rw [genusModule, kernelAt, hk, hu, supported_univ, top_inf_eq]
  have hfin : Module.Finite ℤ (kernel (endCircles W)) := (hasGenus W).isSurface.finite_kernel
  rw [hk] at hfin
  refine ⟨Module.Finite.equiv (Submodule.topEquiv (R := ℤ) (M := H1 W.carrier)), ?_⟩
  have he := (hasGenus W).even (ConnectedComponents.mk x)
  have hr : finrank ℤ (genusModule W (ConnectedComponents.mk x)) =
      finrank ℤ (H1 W.carrier) := by
    rw [hg]
    exact finrank_top ℤ (H1 W.carrier)
  rw [hr] at he
  rw [genus, hr]
  obtain ⟨k, hk'⟩ := he
  omega

end BordismB
