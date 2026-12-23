/-
The class of a passage across a connected surface is dual to the class of the surface.
-/
import Canon.Bridge.Proofs.Manifold3.SurfaceClass
import Canon.Lemmas.Bordism.PoincareDual
import Canon.Lemmas.Checks.Manifold3.Proofs.CollapseClass
import Canon.Lemmas.Checks.Manifold3.Passage
import Canon.Lemmas.SingularCohomology.IntegralExtension

/-!
# The dual of a connected surface

Let a closed connected orientable surface in a closed oriented 3-manifold have a two-sided collar.
The class in first cohomology of its passage is Poincaré dual to the class of the surface, up to
sign.

## Main results

* `Checks.SurfaceDuality.exists_cycle_of_isSurfaceClass`: the class of a connected surface comes
  from a cycle that generates the 2-cycles of the surface.
* `Checks.SurfaceDuality.IsPassage.isPoincareDual_or`: the dual class.
-/

open AlgebraicTopology Set Topology Checks.DualSurface
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SurfaceDuality

/-- A class carried by a closed connected surface comes from a cycle of the surface to whose
multiples all 2-cycles of the surface are homologous. -/
theorem exists_cycle_of_isSurfaceClass {X : Type} [TopologicalSpace X] {T : Set X} {g : ℕ}
    (hT : Surface.IsOfType T g 0 0) {α : singularHomology ℤ 2 X} (h : IsSurfaceClass T α) :
    ∃ z : singularChain T 2, singularChainBoundary T 2 z = 0 ∧
      (∀ w : singularChain T 2, singularChainBoundary T 2 w = 0 →
        ∃ (m : ℤ) (d : singularChain T 3), singularChainBoundary T 3 d = w - m • z) ∧
      α = cycleClass ℤ (singularChainComplexB ℤ X) 2 ((singularChainLinearEquivFinsupp ℤ X 2).symm
        (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ z)) := by
  obtain ⟨β, hβ, hα⟩ : ∃ β : (singularChainComplexB ℤ T).homology 2,
      IsSurfaceClass (univ : Set T) β ∧ α = (HomologicalComplex.homologyMap (singularChainMap ℤ
        (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X))) 2).hom β := by
    obtain ⟨γ, hγ, hsum⟩ := h.exists_sum_of_partition (κ := Unit) (fun _ => univ)
      (fun _ => isOpen_univ) (fun i j hij => absurd (Subsingleton.elim i j) hij) (iUnion_const _)
    let f : C((univ : Set T), T) := ⟨Subtype.val, continuous_subtype_val⟩
    have hf := (hγ ()).map f IsEmbedding.subtypeVal
    rw [image_univ, show range f = univ from Subtype.range_val] at hf
    refine ⟨_, hf, ?_⟩
    rw [hsum, Fintype.sum_unique]
    exact congrArg (fun φ => φ.hom (γ ())) (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map_comp (TopCat.ofHom f)
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X))))
  have := hT.connectedSpace
  have hF := hβ.isFundamentalClass_other hT
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ 2 β
  obtain ⟨z, rfl⟩ := (singularChainLinearEquivFinsupp ℤ T 2).symm.surjective x
  have hz : singularChainBoundary T 2 z = 0 := by
    simpa using singularChainBoundary_eq_zero_of_isCycle _ hx
  refine ⟨z, hz, fun w hw => ?_, hα.trans (homologyMap_cycleClass_symm _ z hz)⟩
  obtain ⟨m, hm⟩ := hF.bijective.2 (otherHomologyEquiv 2 T (cycleClass ℤ
    (singularChainComplexB ℤ T) 2 ((singularChainLinearEquivFinsupp ℤ T 2).symm w)))
  refine ⟨m, (cycleClass_symm_eq_iff w (m • z) hw (by rw [map_zsmul, hz, smul_zero])).1 ?_⟩
  refine (otherHomologyEquiv 2 T).injective (hm.symm.trans ?_)
  have h1 : cycleClass ℤ (singularChainComplexB ℤ T) 2
      ((singularChainLinearEquivFinsupp ℤ T 2).symm (m • z)) = m • cycleClass ℤ
        (singularChainComplexB ℤ T) 2 ((singularChainLinearEquivFinsupp ℤ T 2).symm z) :=
    (congrArg _ ((singularChainLinearEquivFinsupp ℤ T 2).symm.map_smul m z)).trans
      ((cycleClass_smul ℤ 2 m _ hx).trans (int_smul_eq_zsmul _ m _))
  rw [h1]
  exact (map_zsmul _ m _).symm

/-- **The dual of a connected surface.**  The class of the passage of a closed connected part of a
two-sided surface is Poincaré dual to the class that this part carries, up to sign. -/
theorem IsPassage.isPoincareDual_or {M : BordismB.ClosedOrientedManifold (2 + 1)}
    {S : Set M.carrier} {c : ↥S × ℝ → M.carrier} {C : Set ↥S} {f : C(M.carrier, Circle)}
    (h : IsPassage c C f) (hc : IsTwoSidedCollar c) (hS : IsCompact S) (hC : IsClopen C) {g : ℕ}
    (hT : Surface.IsOfType (Subtype.val '' C : Set M.carrier) g 0 0)
    {α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)}
    (hα : IsSurfaceClass (Subtype.val '' C) α) :
    M.IsPoincareDual (q := 2) (p := 1) (turnClass f) α ∨
      M.IsPoincareDual (q := 2) (p := 1) (turnClass f) (-α) := by
  have : CompactSpace ↥S := isCompact_iff_compactSpace.1 hS
  have : IsManifold (𝓡 3) 1 M.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨d, hd, hdc⟩ := exists_isTwoSidedCollar_image hc hC.isOpen
  obtain ⟨z, hz, hgen, rfl⟩ := exists_cycle_of_isSurfaceClass hT hα
  obtain ⟨μ, hμ⟩ := M.exists_isFundamentalCycle
  obtain ⟨m, a, hm, ha⟩ := exists_boundary_eq_capChain_sub hμ hd
    (hC.isClosed.isCompact.image continuous_subtype_val).isClosed
    (nonempty_coe_sort.1 hT.connectedSpace.toNonempty) hz hgen f (fun x hx => h.apply_ne hc hx)
    (by rintro ⟨_, s, hs, rfl⟩ r; rw [hdc s hs r, h.apply s hs r])
  have hcap := M.singularChainBoundary_capChain_cocycle (q := 2) (p := 1)
    ⟨_, mem_singularCocycles.2 (singularCoboundary_factorCochain f)⟩ hμ
  have hpush : singularChainBoundary M.carrier 2 (singularChainPush 2
      (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M.carrier)) z) = 0 := by
    rw [singularChainBoundary_singularChainPush, hz, map_zero]
  rcases hm with rfl | rfl
  · exact .inl ((M.isPoincareDual_mk_iff (q := 2) (p := 1) _ hμ).2
      ((cycleClass_symm_eq_iff _ _ hcap hpush).2 ⟨a, by rw [ha, one_smul]⟩).symm)
  · refine .inr ((M.isPoincareDual_mk_iff (q := 2) (p := 1) _ hμ).2 ((cycleClass_neg ℤ 2 _
      (isCycle_singularChainLinearEquivFinsupp_symm _ hpush)).symm.trans ?_))
    rw [← map_neg]
    exact ((cycleClass_symm_eq_iff _ _ hcap (by rw [map_neg, hpush, neg_zero])).2
      ⟨a, by rw [ha, neg_one_smul]⟩).symm

end Checks.SurfaceDuality
