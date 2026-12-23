/-
A minimal geometric subfamily of a bounded geometric family of tori has bounded pieces.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Polyhedron
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold3.GeometricDecomposition.Proofs.Reduction

/-!
# Minimal subfamilies of bounded families of tori

When tori are left out of a family, the closure of a component of the complement is the union of
the closures of the finer components in it, as the tori that are left out have no interior.  So a
bound for the closed pieces of a family gives one for those of each subfamily, in particular of a
minimal geometric one.

## Main results

* `LowDimensionalTopology.Tower.exists_minimal_subfamily`.
-/

open Set Topology TopManifold

noncomputable section

namespace LowDimensionalTopology.Tower

open Manifold3.GeometricDecompositionReduction (IsGeometricFamily)

/-- A two-sided set has no interior. -/
theorem interior_eq_empty_of_isTwoSided {X : Type*} [TopologicalSpace X] {S : Set X}
    (h : Manifold3.IsTwoSided S) : interior S = ∅ := by
  obtain ⟨c, hc, hc0, -, -⟩ := Manifold3.isTwoSidedRel_iff.1 h
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  let a : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let f : Icc (-1 : ℝ) 1 → X := fun t => c (⟨x, interior_subset hx⟩, t)
  have hf : Continuous f := hc.continuous.comp (by fun_prop)
  have h0 : f a = x := hc0 _ a rfl
  have hnhds : f ⁻¹' interior S ∈ 𝓝 a :=
    hf.continuousAt.preimage_mem_nhds (by rw [h0]; exact isOpen_interior.mem_nhds hx)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hε' : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  let t : Icc (-1 : ℝ) 1 := ⟨min (ε / 2) 1, by linarith, min_le_right _ _⟩
  have ht : f t ∈ S := interior_subset (hball (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    simp only [t, a, sub_zero, abs_of_pos hε']
    linarith [min_le_left (ε / 2) 1]))
  have := congrArg Prod.snd (hc.injective ((hc0 ⟨f t, ht⟩ a rfl).trans rfl : c (⟨f t, ht⟩, a) =
    c (⟨x, interior_subset hx⟩, t)))
  exact hε'.ne' (congrArg Subtype.val this).symm

/-- A finite union of closed sets without interior has none. -/
theorem interior_sUnion_eq_empty {X : Type*} [TopologicalSpace X] {𝒮 : Set (Set X)}
    (hfin : 𝒮.Finite) (h : ∀ S ∈ 𝒮, IsClosed S ∧ interior S = ∅) : interior (⋃₀ 𝒮) = ∅ := by
  induction 𝒮, hfin using Set.Finite.induction_on with
  | empty => simp
  | @insert S 𝒮 _ _ ih =>
    rw [sUnion_insert, interior_union_isClosed_of_interior_empty (h S (mem_insert S 𝒮)).1
      (ih fun T hT => h T (mem_insert_of_mem S hT))]
    exact (h S (mem_insert S 𝒮)).2

/-- **Coarser pieces.**  If the closures of the components off a nowhere dense closed set `A` are
among `P i`, then the closure of a component off a closed subset `A'` of it is a union of some of
them. -/
theorem exists_closure_eq_biUnion {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {A A' : Set X} (hA' : IsClosed A') (hsub : A' ⊆ A) (hint : interior A = ∅) {l : ℕ}
    (P : Fin l → Set X) (hP : ∀ x ∉ A, ∃ i, P i = closure (connectedComponentIn Aᶜ x)) (x : X) :
    ∃ s : Finset (Fin l), closure (connectedComponentIn A'ᶜ x) = ⋃ i ∈ s, P i ∧
      ∀ i ∈ s, ∃ y ∉ A, P i = closure (connectedComponentIn Aᶜ y) := by
  classical
  set C := connectedComponentIn A'ᶜ x with hC
  refine ⟨Finset.univ.filter fun i => ∃ y ∈ C \ A, P i = closure (connectedComponentIn Aᶜ y),
    ?_, fun i hi => ?_⟩
  · have hdense : closure (C \ A) = closure C := by
      refine (closure_mono sdiff_subset).antisymm
        (closure_minimal (fun z hz => ?_) isClosed_closure)
      have hd : Dense Aᶜ := interior_eq_empty_iff_dense_compl.1 hint
      exact hd.open_subset_closure_inter hA'.isOpen_compl.connectedComponentIn hz
    refine Subset.antisymm ?_ (iUnion₂_subset fun i hi => ?_)
    · rw [← hdense]
      refine closure_minimal (fun y hy => ?_) (Set.Finite.isClosed_biUnion
        (Finset.finite_toSet _) fun i hi => ?_)
      · obtain ⟨i, hi⟩ := hP y hy.2
        exact mem_iUnion₂.2 ⟨i, by simpa using ⟨y, hy, hi⟩,
          hi ▸ subset_closure (mem_connectedComponentIn hy.2)⟩
      · obtain ⟨y, -, hy⟩ := (Finset.mem_filter.1 hi).2
        exact hy ▸ isClosed_closure
    · obtain ⟨y, hy, hyi⟩ := (Finset.mem_filter.1 hi).2
      rw [hyi, hC, connectedComponentIn_eq hy.1]
      exact closure_mono (connectedComponentIn_mono _ (compl_subset_compl.2 hsub))
  · obtain ⟨y, hy, hyi⟩ := (Finset.mem_filter.1 hi).2
    exact ⟨y, hy.2, hyi⟩

/-- **Minimal subfamilies.**  A geometric family of tori of a manifold in space whose closed
pieces are at most `l` polyhedra of size `B` contains a minimal geometric family, whose closed
pieces have size at most `l * B`. -/
theorem exists_minimal_subfamily {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hman : IsTopologicalManifold 3 M) {B l : ℕ} {𝒮 : Set (Set M)} (h𝒮 : IsGeometricFamily 𝒮)
    (P : Fin l → Set M) (hB : ∀ i, IsPolyhedronWith B (Subtype.val '' P i))
    (hP : ∀ x ∉ ⋃₀ 𝒮, ∃ i, P i = closure (connectedComponentIn (⋃₀ 𝒮)ᶜ x)) :
    ∃ 𝒯 ⊆ 𝒮, Minimal IsGeometricFamily 𝒯 ∧ ∀ x,
      IsPolyhedronWith (l * B) (Subtype.val '' closure (connectedComponentIn (⋃₀ 𝒯)ᶜ x)) := by
  obtain ⟨𝒯, ⟨hsub, h𝒯⟩, hmin⟩ := Set.Finite.exists_minimal
    (h𝒮.1.finite_subsets.subset fun 𝒯 (h : 𝒯 ⊆ 𝒮 ∧ IsGeometricFamily 𝒯) => h.1)
    (⟨𝒮, subset_rfl, h𝒮⟩ : {𝒯 | 𝒯 ⊆ 𝒮 ∧ IsGeometricFamily 𝒯}.Nonempty)
  refine ⟨𝒯, hsub, ⟨h𝒯, fun 𝒯' h' hle => hmin ⟨hle.trans hsub, h'⟩ hle⟩, fun x => ?_⟩
  obtain ⟨hch⟩ := (isTopologicalManifold_iff_nonempty_chartedSpace.1 hman).2.2
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  have hcl : ∀ T ∈ 𝒮, IsClosed T := fun T hT => by
    obtain ⟨e⟩ := (h𝒮.2.2.1 T hT).1
    have : CompactSpace T := e.symm.compactSpace
    exact (isCompact_iff_compactSpace.2 this).isClosed
  obtain ⟨s, hs, -⟩ := exists_closure_eq_biUnion
    (by rw [sUnion_eq_biUnion]
        exact h𝒯.1.isClosed_biUnion fun T hT => hcl T (hsub hT))
    (sUnion_mono hsub) (interior_sUnion_eq_empty h𝒮.1 fun T hT =>
      ⟨hcl T hT, interior_eq_empty_of_isTwoSided (h𝒮.2.2.1 T hT).2.1⟩) P hP x
  rw [hs, image_iUnion₂]
  exact (IsPolyhedronWith.biUnion_finset s fun i _ => hB i).mono
    (Nat.mul_le_mul_right B ((Finset.card_le_univ s).trans (Fintype.card_fin l).le))

end LowDimensionalTopology.Tower
