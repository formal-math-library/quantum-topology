/-
The topology on the representations of a group: compact-open, by generators, and by relations.
-/
import Canon.Goldman.RepresentationSpace
import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.CompactOpen

/-!
# The topology on `Hom(π, G)`

`Goldman.homTopology π G` is the topology of pointwise convergence.  It is compared here with the
three descriptions of Goldman's paper (pages 200 and 203): the compact-open topology for the
discrete group `π`, convergence on a set of generators, and the tuples of elements of `G` that
satisfy the relations of a presentation.

## Main results

* `Checks.homTopology_eq_induced_continuousMap`: it is the compact-open topology.
* `Checks.homTopology_eq_induced_generators`: convergence can be checked on generators.
* `Checks.exists_homeomorph_relations`: the representations of a presented group are the solutions
  of the relations.
* `Checks.exists_homeomorph_surfaceRelation`: for the group of a closed surface of genus `p` these
  are the `2p`-tuples with `[A₁, B₁] ⋯ [A_p, B_p] = 1`.
-/

open Topology
open scoped commutatorElement

noncomputable section

namespace Checks

open Goldman

variable {π G : Type*} [Group π] [Group G] [TopologicalSpace G]

/-- For a discrete group `π` the topology on the representations is the compact-open topology. -/
theorem homTopology_eq_induced_continuousMap [TopologicalSpace π] [DiscreteTopology π] :
    homTopology π G = TopologicalSpace.induced
      (fun φ : π →* G => (⟨φ, continuous_of_discreteTopology⟩ : C(π, G))) inferInstance := by
  have h : (inferInstance : TopologicalSpace C(π, G)) =
      TopologicalSpace.induced (fun f : C(π, G) => (f : π → G)) inferInstance :=
    ContinuousMap.homeoFnOfDiscrete.isInducing.eq_induced
  rw [h, induced_compose]
  rfl

/-- Convergence of representations can be checked on generators: the topology is induced by the
values on any family that generates the group. -/
theorem homTopology_eq_induced_generators [IsTopologicalGroup G] {ι : Type*} {a : ι → π}
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    homTopology π G =
      TopologicalSpace.induced (fun (φ : π →* G) i => φ (a i)) inferInstance := by
  refine le_antisymm ?_ ?_
  · let _ := homTopology π G
    have h : Continuous fun φ : π →* G => (φ : π → G) := continuous_induced_dom
    exact continuous_iff_le_induced.1 (continuous_pi fun i => (continuous_apply (a i)).comp h)
  · let _ := TopologicalSpace.induced (fun (φ : π →* G) i => φ (a i)) inferInstance
    have h : Continuous fun (φ : π →* G) i => φ (a i) := continuous_induced_dom
    refine continuous_iff_le_induced.1 (continuous_pi fun γ => ?_)
    refine Subgroup.closure_induction (p := fun γ _ => Continuous fun φ : π →* G => φ γ)
      ?_ ?_ ?_ ?_ (ha ▸ Subgroup.mem_top γ)
    · rintro _ ⟨i, rfl⟩
      exact (continuous_apply i).comp h
    · simp only [map_one]
      exact continuous_const
    · intro x y _ _ hx hy
      simp only [map_mul]
      exact hx.mul hy
    · intro x _ hx
      simp only [map_inv]
      exact hx.inv

/-- The representations of a presented group are the families of elements of `G` that satisfy the
relations, as topological spaces. -/
theorem exists_homeomorph_relations [IsTopologicalGroup G] {ι : Type*}
    (rels : Set (FreeGroup ι)) :
    let _ := homTopology (PresentedGroup rels) G
    ∃ e : (PresentedGroup rels →* G) ≃ₜ {x : ι → G // ∀ r ∈ rels, FreeGroup.lift x r = 1},
      ∀ φ i, (e φ).1 i = φ (PresentedGroup.of i) := by
  intro _
  have hlift : ∀ φ : PresentedGroup rels →* G,
      FreeGroup.lift (fun i => φ (PresentedGroup.of i)) = φ.comp (PresentedGroup.mk rels) :=
    fun φ => FreeGroup.ext_hom _ _ fun i => by simp [PresentedGroup.of]
  let e : (PresentedGroup rels →* G) ≃ {x : ι → G // ∀ r ∈ rels, FreeGroup.lift x r = 1} :=
    { toFun := fun φ => ⟨fun i => φ (PresentedGroup.of i), fun r hr => by
        rw [hlift, MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, map_one]⟩
      invFun := fun x => PresentedGroup.toGroup x.2
      left_inv := fun φ => PresentedGroup.ext fun i => by simp
      right_inv := fun x => Subtype.ext (funext fun i => by simp) }
  have hind : IsInducing e := by
    refine (IsInducing.subtypeVal.of_comp_iff).1 ⟨?_⟩
    exact homTopology_eq_induced_generators (PresentedGroup.closure_range_of rels)
  exact ⟨e.toHomeomorphOfIsInducing hind, fun _ _ => rfl⟩

/-- For the group of a closed surface of genus `p`, with generators `A₁, B₁, …, A_p, B_p` and the
one relation `[A₁, B₁] ⋯ [A_p, B_p] = 1`, the space of representations is the space of the
`2p`-tuples of elements of `G` that satisfy this equation. -/
theorem exists_homeomorph_surfaceRelation [IsTopologicalGroup G] (p : ℕ) :
    let R : FreeGroup (Fin p × Fin 2) :=
      (List.ofFn fun i : Fin p => ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, 1)⁆).prod
    let _ := homTopology (PresentedGroup {R}) G
    ∃ e : (PresentedGroup {R} →* G) ≃ₜ
        {x : Fin p × Fin 2 → G // (List.ofFn fun i : Fin p => ⁅x (i, 0), x (i, 1)⁆).prod = 1},
      ∀ φ i, (e φ).1 i = φ (PresentedGroup.of i) := by
  intro R _
  obtain ⟨e, he⟩ := exists_homeomorph_relations (G := G) {R}
  have hR : ∀ x : Fin p × Fin 2 → G, (∀ r ∈ ({R} : Set (FreeGroup (Fin p × Fin 2))),
      FreeGroup.lift x r = 1) ↔
        (List.ofFn fun i : Fin p => ⁅x (i, 0), x (i, 1)⁆).prod = 1 := by
    intro x
    simp only [Set.mem_singleton_iff, forall_eq, R, map_list_prod, List.map_ofFn,
      Function.comp_def, map_commutatorElement, FreeGroup.lift_apply_of]
  exact ⟨e.trans ((Homeomorph.refl _).subtype hR), fun φ i => he φ i⟩

end Checks

end
