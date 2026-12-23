/-
Two homology cylinders over the disc, joined by a surgery along a clasper.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Cylinder
import Canon.FiniteTypeFoundations.Cobordism.Identity
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DiscCube
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Identity
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TwistedExample
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TwistedTwoExample

/-!
# Homology cylinders over the disc

Surgery of the cube `F_0 × [-1, 1]` along a Y-graph with twisted leaves gives a
second homology cylinder, of another class, and so does surgery along the H-tree with twisted
leaves, a clasper with two nodes.

## Main results

* `FiniteTypeFoundations.exists_discCylinder_surgery`.
* `FiniteTypeFoundations.exists_discCylinder_surgery_two`.
-/

open Set

noncomputable section

namespace FiniteTypeFoundations

/-- A `Y_k`-surgery on the cube which gives a Lagrangian cobordism of another class joins two
homology cylinders over the disc of different classes. -/
theorem exists_discCylinders_of_cube_surgery {k : ℕ} {N : Cobordism 0 0}
    (hN : cubeCobordism.IsYkSurgery k N) (hL : N.IsLagrangian)
    (hne : ¬ cubeCobordism.Equivalent N) :
    ∃ M N : Cobordism 0 0, M.IsHomologyCylinder ∧ N.IsHomologyCylinder ∧
      (Quot.mk _ M : CobordismClass 0 0) = Quot.mk _ (Cobordism.identity 0) ∧
      M.IsYkSurgery k N ∧ (Quot.mk _ N : CobordismClass 0 0) ≠ Quot.mk _ M := by
  have hI := Cobordism.firstHomologyMap_identity_ends 0
  obtain ⟨F, -⟩ := id identity_zero_equivalent_cube
  have h0 : Subsingleton (firstHomology (standardSurface 0)) := by
    have e := AlgebraicTopology.singularHomologyIsoOfHomeomorph
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 F
    have : Subsingleton (firstHomology (Cobordism.identity 0).carrier) :=
      e.toLinearEquiv.toEquiv.subsingleton_congr.2 subsingleton_firstHomology_cube
    exact hI.1.1.subsingleton
  have hcyl : ∀ M : Cobordism 0 0, M.IsLagrangian → M.IsHomologyCylinder := fun M hM => by
    have hs : Subsingleton (firstHomology M.carrier) := by
      refine ⟨fun a b => ?_⟩
      have key : ∀ a : firstHomology M.carrier, a = 0 := fun a => by
        have ha : a ∈ (⊤ : Submodule ℤ (firstHomology M.carrier)) := trivial
        rw [← hM.1, Submodule.mem_sup] at ha
        obtain ⟨y, ⟨u, -, rfl⟩, z, ⟨w, rfl⟩, rfl⟩ := ha
        rw [Subsingleton.elim u 0, Subsingleton.elim w 0, map_zero, map_zero, add_zero]
      rw [key a, key b]
    exact ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩,
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩,
      LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  exact ⟨cubeCobordism, N, hcyl _ isLagrangian_cubeCobordism, hcyl _ hL,
    (Quot.sound identity_zero_equivalent_cube).symm, hN,
    fun e => hne (Cobordism.equivalent_of_mk_eq e.symm)⟩

/-- **A surgery between two homology cylinders over the disc of different classes**: a cylinder
`N` with another class than `F_0 × [-1, 1]` is the result of surgery along a connected allowable
graph clasper with one node on a cylinder `M` of the class of the product. -/
theorem exists_discCylinder_surgery :
    ∃ M N : Cobordism 0 0, M.IsHomologyCylinder ∧ N.IsHomologyCylinder ∧
      (Quot.mk _ M : CobordismClass 0 0) = Quot.mk _ (Cobordism.identity 0) ∧
      M.IsYkSurgery 1 N ∧ (Quot.mk _ N : CobordismClass 0 0) ≠ Quot.mk _ M := by
  obtain ⟨N, ⟨P, G, ⟨hn, hl, hd, hc⟩, U, κ, hκ, hM⟩, hL, hne⟩ :=
    exists_isYGraphSurgery_not_equivalent_cube
  exact exists_discCylinders_of_cube_surgery ⟨P, G, hc,
    (Clasper.GraphClasper.isAllowable_iff_of_isConnected hc).2 ⟨hd, by omega⟩, hn, U, κ, hκ, hM⟩
    hL hne

/-- **Two homology cylinders over the disc of different classes joined by a `Y_2`-surgery**: a
cylinder of another class than `F_0 × [-1, 1]` is the result of surgery along a connected
clasper with two nodes and four twisted leaves on a cylinder of the class of the product. -/
theorem exists_discCylinder_surgery_two :
    ∃ M N : Cobordism 0 0, M.IsHomologyCylinder ∧ N.IsHomologyCylinder ∧
      (Quot.mk _ M : CobordismClass 0 0) = Quot.mk _ (Cobordism.identity 0) ∧
      M.IsYkSurgery 2 N ∧ (Quot.mk _ N : CobordismClass 0 0) ≠ Quot.mk _ M := by
  obtain ⟨N, hN, hL, hne⟩ := exists_isYkSurgery_two_not_equivalent_cube
  exact exists_discCylinders_of_cube_surgery hN hL hne

end FiniteTypeFoundations

end
