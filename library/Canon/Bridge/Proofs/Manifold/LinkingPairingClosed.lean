/-
The linking pairing of a closed oriented 3-manifold, connected or not.
-/
import Canon.Bridge.Proofs.Manifold3.ClosedLinkingPairing
import Canon.Lemmas.Manifold.LinkingFormPieces
import Canon.Lemmas.SingularHomology.Rank

/-!
# The linking pairing of a closed oriented 3-manifold

A closed manifold has finitely many connected components, each open and closed.  The first
homology is their sum, and a closed connected oriented 3-manifold has a symmetric nondegenerate
linking pairing, so the sum of the pairings of the components is one of the manifold.

* `Manifold3.exists_isLinkingPairing_of_compactSpace`: every closed oriented 3-manifold has a
  symmetric nondegenerate linking pairing.
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology TopologicalSpace

noncomputable section

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Every closed oriented 3-manifold, connected or not, has a symmetric linking pairing with
trivial radical. -/
theorem exists_isLinkingPairing_of_compactSpace (o : Manifold.Orientation (𝓡 3) M) :
    ∃ l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCommGroup.torsion
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCircle (1 : ℚ),
      IsLinkingPairing o l ∧ (∀ a b, l a b = l b a) ∧ ∀ a, (∀ b, l a b = 0) → a = 0 := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : LocallyConnectedSpace M := inferInstance
  have : DiscreteTopology (ConnectedComponents M) := inferInstance
  have : Finite (ConnectedComponents M) := finite_of_compact_of_discrete
  cases nonempty_fintype (ConnectedComponents M)
  let U : ConnectedComponents M → Opens M := componentOpens
  have hd : Pairwise fun i j => Disjoint (U i : Set M) (U j) := fun i j hij =>
    Set.disjoint_left.2 fun x (hi : ConnectedComponents.mk x = i)
      (hj : ConnectedComponents.mk x = j) => hij (hi.symm.trans hj)
  have hc : ∀ x, ∃ i, x ∈ U i := fun x => ⟨ConnectedComponents.mk x, rfl⟩
  have hclopen : ∀ a, IsClopen (U a : Set M) := fun a => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    change IsClopen (ConnectedComponents.mk ⁻¹' {(x : ConnectedComponents M)})
    rw [connectedComponents_preimage_singleton]
    exact isClopen_connectedComponent
  have : ∀ a, CompactSpace (U a) := fun a =>
    isCompact_iff_compactSpace.1 (hclopen a).1.isCompact
  have : ∀ a, ConnectedSpace (U a) := fun a => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    refine isConnected_iff_connectedSpace.1 ?_
    change IsConnected (ConnectedComponents.mk ⁻¹' {(x : ConnectedComponents M)})
    rw [connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  choose l hl hsymm hnd hlv using fun a => exists_isLinkingPairing_of_closed (o.restrictOpens (U a))
  let ι : ∀ a, C(U a, M) := fun a => ⟨Subtype.val, continuous_subtype_val⟩
  -- a retraction onto each component, constant on the others
  have hret : ∀ a, ∃ r : C(M, U a), (∀ x : U a, r x = x) ∧
      ∀ b, b ≠ a → ∃ y₀, ∀ x : U b, r x = y₀ := by
    intro a
    obtain ⟨x₀⟩ : Nonempty (U a) := inferInstance
    have hmem : ∀ x, (U a : Set M).piecewise id (fun _ => (x₀ : M)) x ∈ U a := fun x => by
      by_cases hx : x ∈ (U a : Set M)
      · rw [Set.piecewise_eq_of_mem _ _ _ hx]
        exact hx
      · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
        exact x₀.2
    have hcont : Continuous ((U a : Set M).piecewise id fun _ => (x₀ : M)) :=
      continuous_id.piecewise (fun x hx => by
        rw [(hclopen a).frontier_eq] at hx
        exact hx.elim) continuous_const
    refine ⟨⟨fun x => ⟨(U a : Set M).piecewise id (fun _ => (x₀ : M)) x, hmem x⟩,
      hcont.subtype_mk _⟩, fun x => Subtype.ext ?_, fun b hb => ⟨x₀, fun x => Subtype.ext ?_⟩⟩
    · exact Set.piecewise_eq_of_mem (U a : Set M) id (fun _ => (x₀ : M)) x.2
    · exact Set.piecewise_eq_of_notMem (U a : Set M) id (fun _ => (x₀ : M))
        fun hx => Set.disjoint_left.1 (hd hb) x.2 hx
  choose r hr hr₀ using hret
  let p : ∀ a, AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (U a))) := fun a =>
    ((((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (r a))).hom.toAddMonoidHom).comp
        (AddCommGroup.torsion _).subtype).codRestrict _
      fun y => AddMonoidHom.isOfFinAddOrder (LinearMap.toAddMonoidHom _) y.2)
  let j : ∀ a, AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (U a))) →+
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) := fun a =>
    ((((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (ι a))).hom.toAddMonoidHom).comp
        (AddCommGroup.torsion _).subtype).codRestrict _
      fun y => AddMonoidHom.isOfFinAddOrder (LinearMap.toAddMonoidHom _) y.2)
  have hself : ∀ a (w : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (U a)))),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (r a))).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (ι a))).hom w) = w := fun a w => by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, ← TopCat.ofHom_comp,
      show (r a).comp (ι a) = ContinuousMap.id (U a) from ContinuousMap.ext (hr a)]
    simp
  have hother : ∀ a b, b ≠ a → ∀ w : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (U b))),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (r a))).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (ι b))).hom w) = 0 :=
    fun a b hb w => by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, ← TopCat.ofHom_comp]
    exact singularHomologyFunctor_map_eq_zero_of_const _ one_ne_zero _ (hr₀ a b hb) w
  -- a class is the sum of the classes of its retractions
  have hdecomp : ∀ y : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
      ∑ a, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (ι a))).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (r a))).hom y) = y := fun y => by
    obtain ⟨w, hw⟩ := exists_eq_sum_map_connectedComponents y
    refine (Finset.sum_congr rfl fun a _ => congrArg _ ?_).trans hw
    rw [← hw, map_sum, Finset.sum_eq_single a (fun b _ hb => hother a b hb (w b))
      (fun h => absurd (Finset.mem_univ a) h)]
    exact hself a (w a)
  let L := ∑ a, ((l a).comp (p a)).compl₂ (p a)
  have hL : ∀ y z, L y z = ∑ a, l a (p a y) (p a z) := fun y z => by
    simp only [L, AddMonoidHom.finsetSum_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply]
  have hpj : ∀ a b (w : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (U a)))),
      a ≠ b → p b (j a w) = 0 := fun a b w hab => Subtype.ext (hother b a hab w.1)
  refine ⟨L, isLinkingPairing_of_isLinkingValue fun y z => ?_, fun y z => ?_, fun y hy => ?_⟩
  · have h := Manifold.isLinkingValue_sum_opens (k := 1) U hd hc (by simp)
      fun a => hlv a (p a y) (p a z)
    rw [hL]
    have hy := hdecomp y.1
    have hz := hdecomp z.1
    convert h using 1
    · exact hy.symm
    · exact hz.symm
  · rw [hL, hL]
    exact Finset.sum_congr rfl fun a _ => hsymm a _ _
  · have hp0 : ∀ a, p a y = 0 := fun a => hnd a _ fun w => by
      have h := hy (j a w)
      rw [hL, Finset.sum_eq_single a (fun b _ hb => by rw [hpj a b w hb.symm, map_zero])
        (fun h' => absurd (Finset.mem_univ a) h'),
        show p a (j a w) = w from Subtype.ext (hself a w.1)] at h
      exact h
    refine Subtype.ext ((hdecomp y.1).symm.trans (Finset.sum_eq_zero fun a _ => ?_))
    rw [show (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (r a))).hom y.1 = 0 from
      congrArg Subtype.val (hp0 a), map_zero]

end Manifold3

end
