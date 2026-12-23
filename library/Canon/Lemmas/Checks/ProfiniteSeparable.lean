import Canon.GroupTheory.SubgroupSeparable
import Mathlib.Topology.Constructions

/-!
# Separable subgroups are the closed subgroups of the profinite topology

Give all finite groups the discrete topology. Among the topologies of a group `G` that make the
homomorphisms from `G` to finite groups continuous there is a coarsest one, the profinite topology;
in Mathlib's order of topologies it is the greatest, the infimum of the topologies that these
homomorphisms induce. The survey of Aschenbrenner, Friedl and Wilton defines separable subgroups as
its closed subgroups, and the library by subgroups of finite index.

* `Checks.ProfiniteSeparable.isGreatest_iInf_induced`: the infimum is the coarsest such topology.
* `Checks.ProfiniteSeparable.isSeparable_iff_isClosed`: separable means closed.
* `Checks.ProfiniteSeparable.isLERF_iff_isClosed`: the LERF groups.
-/

open scoped Topology

namespace Checks.ProfiniteSeparable

universe u

variable {G : Type u} [Group G]

/-- The sets that contain, with each element, its coset by some normal subgroup of finite index are
the open sets of a topology for which all homomorphisms to finite groups are continuous. -/
theorem exists_topology (G : Type u) [Group G] : ∃ t : TopologicalSpace G,
    (∀ U : Set G, IsOpen[t] U ↔
      ∀ g ∈ U, ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ n ∈ N, g * n ∈ U) ∧
    ∀ (Q : Type u) [Group Q] [Finite Q] (φ : G →* Q), @Continuous G Q t ⊥ φ := by
  let t : TopologicalSpace G :=
    { IsOpen := fun U => ∀ g ∈ U, ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧
        ∀ n ∈ N, g * n ∈ U
      isOpen_univ := fun g _ => ⟨⊤, inferInstance, inferInstance, fun _ _ => trivial⟩
      isOpen_inter := fun U V hU hV g hg => by
        obtain ⟨N, hN, hN', h⟩ := hU g hg.1
        obtain ⟨N', hM, hM', h'⟩ := hV g hg.2
        exact ⟨N ⊓ N', inferInstance, inferInstance, fun n hn => ⟨h n hn.1, h' n hn.2⟩⟩
      isOpen_sUnion := fun S hS g ⟨U, hU, hg⟩ => by
        obtain ⟨N, hN, hN', h⟩ := hS U hU g hg
        exact ⟨N, hN, hN', fun n hn => ⟨U, hU, h n hn⟩⟩ }
  refine ⟨t, fun U => Iff.rfl, fun Q _ _ φ => ?_⟩
  refine @continuous_def G Q t ⊥ φ |>.2 fun V _ g hg => ?_
  refine ⟨φ.ker, inferInstance, Subgroup.finiteIndex_ker φ, fun n hn => ?_⟩
  rw [Set.mem_preimage, map_mul, MonoidHom.mem_ker.1 hn, mul_one]
  exact hg

/-- The infimum of the topologies induced by the homomorphisms to finite discrete groups is the
coarsest topology for which all of them are continuous. -/
theorem isGreatest_iInf_induced (G : Type u) [Group G] :
    IsGreatest {s : TopologicalSpace G | ∀ (Q : Type u) [Group Q] [Finite Q] (φ : G →* Q),
      @Continuous G Q s ⊥ φ}
      (⨅ (Q : Type u) (_ : Group Q) (_ : Finite Q) (φ : G →* Q), .induced φ ⊥) :=
  ⟨fun Q hQ hf φ => continuous_iff_le_induced.2 ((iInf₂_le Q hQ).trans
      (iInf_le_of_le hf (iInf_le (fun φ : G →* Q => TopologicalSpace.induced φ ⊥) φ))),
    fun _ hs => le_iInf₂ fun Q _ => le_iInf fun _ => le_iInf fun φ =>
      continuous_iff_le_induced.1 (hs Q φ)⟩

/-- A subgroup is separable exactly when it is closed in the profinite topology, the coarsest
topology for which every homomorphism to a finite discrete group is continuous. -/
theorem isSeparable_iff_isClosed (H : Subgroup G) : H.IsSeparable ↔
    IsClosed[⨅ (Q : Type u) (_ : Group Q) (_ : Finite Q) (φ : G →* Q), .induced φ ⊥]
      (H : Set G) := by
  have ht := isGreatest_iInf_induced G
  generalize (⨅ (Q : Type u) (_ : Group Q) (_ : Finite Q) (φ : G →* Q),
    TopologicalSpace.induced φ ⊥) = t at ht ⊢
  constructor
  · intro h
    have hH : (H : Set G) = ⋂ K ∈ {K : Subgroup G | K.FiniteIndex ∧ H ≤ K}, (K : Set G) := by
      refine Set.Subset.antisymm (Set.subset_iInter₂ fun K hK => hK.2) fun g hg => ?_
      by_contra hgH
      obtain ⟨K, hK, hHK, hgK⟩ := h g hgH
      exact hgK (Set.mem_iInter₂.1 hg K ⟨hK, hHK⟩)
    rw [hH]
    refine @isClosed_biInter G _ t _ _ fun K hK => ?_
    have := hK.1
    have hK' : (K : Set G) = QuotientGroup.mk' K.normalCore ⁻¹'
        (K.map (QuotientGroup.mk' K.normalCore) : Set (G ⧸ K.normalCore)) := by
      rw [← Subgroup.coe_comap, Subgroup.comap_map_eq_self]
      rw [QuotientGroup.ker_mk']
      exact K.normalCore_le
    let _ : TopologicalSpace (G ⧸ K.normalCore) := ⊥
    have : DiscreteTopology (G ⧸ K.normalCore) := ⟨rfl⟩
    rw [hK']
    exact (isClosed_discrete _).preimage (ht.1 (G ⧸ K.normalCore) (QuotientGroup.mk' _))
  · intro h g hg
    obtain ⟨s, hs, hs'⟩ := exists_topology G
    have hopen : IsOpen[s] (H : Set G)ᶜ :=
      ht.2 hs' _ (@IsClosed.isOpen_compl G t _ h)
    obtain ⟨N, hN, hN', hgN⟩ := (hs _).1 hopen g hg
    refine ⟨H ⊔ N, Subgroup.finiteIndex_of_le le_sup_right, le_sup_left, fun hgs => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := (Subgroup.mem_sup_of_normal_right (s := H) (t := N)).1 hgs
    refine hgN b⁻¹ (N.inv_mem hb) ?_
    rwa [mul_inv_cancel_right]

/-- The LERF groups are those in which the profinite topology has all finitely generated subgroups
among its closed sets. -/
theorem isLERF_iff_isClosed : Group.IsLERF G ↔ ∀ H : Subgroup G, H.FG →
    IsClosed[⨅ (Q : Type u) (_ : Group Q) (_ : Finite Q) (φ : G →* Q), .induced φ ⊥]
      (H : Set G) :=
  forall₂_congr fun H _ => isSeparable_iff_isClosed H

end Checks.ProfiniteSeparable
