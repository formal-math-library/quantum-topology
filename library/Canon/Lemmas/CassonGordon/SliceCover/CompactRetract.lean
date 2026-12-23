/-
Homology of a manifold that deforms into a compact subset.
-/
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.SingularHomology.Basic

/-!
# Manifolds that deform into a compact set

A manifold with a homotopy from the identity to a map into a compact set has finitely generated
integral homology.

## Main results

* `CassonGordon.isImageFinite_of_isCompact`: compact subsets of manifolds are image finite.
* `CassonGordon.finite_homology_of_deformation`.
-/

open Set Topology CategoryTheory AlgebraicTopology SingularHomology unitInterval

namespace CassonGordon

variable {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ}

/-- A compact subset of a manifold is image finite. -/
theorem isImageFinite_of_isCompact [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {K : Set M}
    (hK : IsCompact K) : IsImageFinite K := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  choose L hL hxL hLx using fun x : M =>
    exists_compact_subset (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source
      (mem_chart_source _ x)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => interior (L x))
    (fun x => isOpen_interior) fun x _ => mem_iUnion.2 ⟨x, hxL x⟩
  have hcov : (⋃ x ∈ t, L x ∩ K) = K := by
    refine subset_antisymm (iUnion₂_subset fun x _ => inter_subset_right) fun y hy => ?_
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion₂.2 ⟨x, hx, interior_subset hyx, hy⟩
  rw [← hcov]
  exact isImageFinite_biUnion (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
    (fun x => L x ∩ K) (fun x => (hL x).inter_right hK.isClosed)
    (fun x => inter_subset_left.trans (hLx x)) t

/-- **A manifold that deforms into a compact set has finitely generated homology.** -/
theorem finite_homology_of_deformation [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (K : Set M)
    (hK : IsCompact K) (H : C(I × M, M)) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) ∈ K)
    (k : ℕ) :
    Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) := by
  obtain ⟨V, -, hKV, hVU, m, hf⟩ :=
    isImageFinite_of_isCompact (n := n) hK univ isOpen_univ (subset_univ _)
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  let u : C(M, ↥(univ : Set M)) := ⟨fun x => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩
  let r : C(M, ↥V) := ⟨fun x => ⟨H (1, x), hKV (h1 x)⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let v : C(↥(univ : Set M), M) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : C(↥V, M) := v.comp (restrictPair (ContinuousMap.id M) (A := V) (A' := univ)
    fun _ hx => hVU hx)
  have hid : F.map (TopCat.ofHom (j.comp r)) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_id]
    refine singularHomologyFunctor_map_eq_of_homotopic _ k (ContinuousMap.Homotopic.symm ?_)
    exact ⟨{ toContinuousMap := H
             map_zero_left := h0
             map_one_left := fun x => rfl }⟩
  have hfg : (⊤ : Submodule ℤ (F.obj (TopCat.of M))).FG := by
    refine Eq.subst (motive := fun S : Submodule ℤ (F.obj (TopCat.of M)) => S.FG)
      (eq_top_iff.2 fun x _ => ?_) ((hf k).1.map (F.map (TopCat.ofHom v)).hom)
    refine ⟨_, ⟨(F.map (TopCat.ofHom r)).hom x, rfl⟩, ?_⟩
    have := congrArg (fun φ => φ.hom x) hid
    simp only [j, TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp,
      LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at this
    exact this
  exact Module.finite_def.2 hfg

end CassonGordon
