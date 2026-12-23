/-
A bounded class that is not zero on the boundary of each component.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Diagram.MoveBound.Proofs.Tower.GeometricClosure
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BoundaryClass
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.StageDrop
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport

/-!
# The class of a level with several components

The bounded maps to the circle without lift on the boundary of a component, put together over the
components, are one map, affine on every simplex with the same bound on its turns, without lift on
the boundary of each component that has a boundary component other than a sphere.

## Main results

* `LowDimensionalTopology.Tower.exists_bounded_circleMap_no_lift_components`: the class.
* `LowDimensionalTopology.Tower.exists_bounded_listClass`: the same for a listed complex.

This file contains auxiliary lemmas only.
-/

open Set Metric Topology TopManifold AbstractSimplicialComplex
open scoped Real

noncomputable section

namespace LowDimensionalTopology.Tower

variable {ι : Type} [Fintype ι] [DecidableEq ι] (K A : Finset (Finset ι))

omit [DecidableEq ι] in
/-- A closed simplex that meets a component of a union lies in it. -/
theorem closedFace_subset_component {s : Finset ι} (hs : s ∈ K) {x y : ι → ℝ}
    (hys : y ∈ closedFace s)
    (hy : y ∈ connectedComponentIn (⋃ t ∈ K, closedFace t) x) :
    closedFace s ⊆ connectedComponentIn (⋃ t ∈ K, closedFace t) x := by
  rw [connectedComponentIn_eq hy]
  exact (convex_closedFace s).isPreconnected.subset_connectedComponentIn hys
    fun z hz => mem_iUnion₂.2 ⟨s, hs, hz⟩

/-- **The class of one component.** -/
theorem exists_class_component (hAK : ∀ s ∈ A, ∃ t ∈ K, s ⊆ t)
    (hM : IsTopologicalManifold 3 ↥(⋃ s ∈ K, closedFace s))
    (hirr : Manifold3.IsIrreducible ↥(⋃ s ∈ K, closedFace s))
    (hemb : ∃ e : ↥(⋃ s ∈ K, closedFace s) → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (hbd : Subtype.val '' boundary 3 ↥(⋃ s ∈ K, closedFace s) = ⋃ s ∈ A, closedFace s)
    {x : ι → ℝ} (hx : x ∈ ⋃ s ∈ A, closedFace s)
    (hne : IsEmpty (connectedComponentIn (⋃ s ∈ A, closedFace s) x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ (z : ι → ι → ℤ) (G : (ι → ℝ) → Circle),
      (∀ u v, |z u v| ≤ cramerBound (Fintype.card (ι × ι)) 3) ∧
      (∀ s ∈ K, closedFace s ⊆ connectedComponentIn (⋃ t ∈ K, closedFace t) x →
        (∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, z u v + z v w = z u w) ∧
        ∀ o ∈ s, ∀ y ∈ closedFace s, G y = Circle.exp (2 * π * ∑ v, y v * z o v)) ∧
      ContinuousOn G (connectedComponentIn (⋃ t ∈ K, closedFace t) x) ∧
      ¬ ∃ θ : (ι → ℝ) → ℝ,
        ContinuousOn θ (connectedComponentIn (⋃ t ∈ K, closedFace t) x ∩ ⋃ s ∈ A, closedFace s) ∧
        ∀ y ∈ connectedComponentIn (⋃ t ∈ K, closedFace t) x ∩ ⋃ s ∈ A, closedFace s,
          Circle.exp (θ y) = G y := by
  classical
  set S := ⋃ t ∈ K, closedFace t
  set C := connectedComponentIn S x
  obtain ⟨x', hx'b, rfl⟩ := hbd.symm.subset hx
  set KC := K.filter fun s => closedFace s ⊆ C
  set AC := A.filter fun s => closedFace s ⊆ C
  have hKC : C = ⋃ s ∈ KC, closedFace s := by
    refine Subset.antisymm (fun y hy => ?_) (iUnion₂_subset fun s hs => (Finset.mem_filter.1 hs).2)
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 (connectedComponentIn_subset _ _ hy)
    exact mem_iUnion₂.2
      ⟨s, Finset.mem_filter.2 ⟨hs, closedFace_subset_component K hs hys hy⟩, hys⟩
  have hKC' : Subtype.val '' connectedComponent x' = ⋃ s ∈ KC, closedFace s := by
    rw [← hKC]
    exact (connectedComponentIn_eq_image x'.2).symm
  have : CompactSpace S := isCompact_iff_compactSpace.1
    (K.finite_toSet.isCompact_biUnion fun s _ => isCompact_closedFace s)
  have hres : IsEmbedding ((connectedComponent x').domRestrict (Subtype.val : S → ι → ℝ)) :=
    IsEmbedding.subtypeVal.comp .subtypeVal
  let Φ : connectedComponent x' ≃ₜ ↥(⋃ s ∈ KC, closedFace s) :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr hKC')
  have hC := isClopen_component hM x'
  have hAC : Subtype.val '' boundary 3 ↥(⋃ s ∈ KC, closedFace s) = ⋃ s ∈ AC, closedFace s := by
    show edgeSet (⋃ s ∈ KC, closedFace s) = _
    rw [← hKC', edgeSet_image hres, edgeSet_of_isOpen hC.2,
      image_inter Subtype.val_injective, hbd, hKC', ← hKC]
    refine Subset.antisymm (fun y ⟨hy, hyA⟩ => ?_) (iUnion₂_subset fun s hs y hy =>
      ⟨(Finset.mem_filter.1 hs).2 hy, mem_iUnion₂.2 ⟨s, (Finset.mem_filter.1 hs).1, hy⟩⟩)
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hyA
    obtain ⟨t, ht, hst⟩ := hAK s hs
    exact mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, (closedFace_mono hst).trans
      (closedFace_subset_component K ht (closedFace_mono hst hys) hy)⟩, hys⟩
  have hor : Nonempty (Orientation 3 ↥(⋃ s ∈ KC, closedFace s)) := by
    obtain ⟨e, he⟩ := hemb
    have hρ : IsEmbedding fun q : ↥(⋃ s ∈ KC, closedFace s) => e (Φ.symm q).1 :=
      he.comp (IsEmbedding.subtypeVal.comp Φ.symm.isEmbedding)
    have hcl : IsClosed (range fun q : ↥(⋃ s ∈ KC, closedFace s) => e (Φ.symm q).1) := by
      have : CompactSpace ↥(⋃ s ∈ KC, closedFace s) := isCompact_iff_compactSpace.1
        (KC.finite_toSet.isCompact_biUnion fun s _ => isCompact_closedFace s)
      exact (isCompact_range hρ.continuous).isClosed
    exact Export.nonempty_orientation_of_isOrientableManifold ((isOrientableManifold_of_isClosed
      hcl (((hM.of_isOpen hC.2).of_homeomorph Φ).of_homeomorph hρ.toHomeomorph)).of_homeomorph
      hρ.toHomeomorph.symm)
  have hnsY := isEmpty_sphere_component hM hirr hx'b ⟨fun φ => by
    obtain ⟨ψ⟩ : Nonempty (connectedComponentIn (⋃ s ∈ A, closedFace s) (x' : ι → ℝ) ≃ₜ
        connectedComponentIn (boundary 3 S) x') := by
      rw [← hbd, ← IsEmbedding.subtypeVal.image_connectedComponentIn hx'b]
      exact ⟨(IsEmbedding.subtypeVal.homeomorphImage _).symm⟩
    exact hne.false (ψ.trans φ)⟩
  obtain ⟨z, G, hz, hcoc, hG, hGc, hno⟩ := exists_bounded_circleMap_no_lift_boundary KC AC
    (fun s hs => by
      obtain ⟨hsA, hsC⟩ := Finset.mem_filter.1 hs
      obtain ⟨t, ht, hst⟩ := hAK s hsA
      rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · obtain ⟨t', ht', -⟩ := mem_iUnion₂.1 (hKC.subset (mem_connectedComponentIn x'.2))
        exact ⟨t', ht', Finset.empty_subset _⟩
      · exact ⟨t, Finset.mem_filter.2 ⟨ht, closedFace_subset_component K ht
          (closedFace_mono hst (single_mem_closedFace hi)) (hsC (single_mem_closedFace hi))⟩, hst⟩)
    ((hM.of_isOpen hC.2).of_homeomorph Φ)
    (hKC ▸ isConnected_connectedComponentIn_iff.2 x'.2) hor
    (((isIrreducible_component hM hirr x').toOther (hM.of_isOpen hC.2)).of_homeomorph
      Φ).toManifold3 hAC
    (by
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
      obtain ⟨t, ht, hst⟩ := hAK s hs
      exact ⟨x', mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, (closedFace_mono hst).trans
        (closedFace_subset_component K ht (closedFace_mono hst hxs)
          (mem_connectedComponentIn x'.2))⟩, hxs⟩⟩)
    (fun y hy => ⟨fun φ => by
      have hEq : (⋃ s ∈ AC, closedFace s) =
          Subtype.val '' (connectedComponent x' ∩ boundary 3 S) := by
        rw [← hAC]
        show edgeSet (⋃ s ∈ KC, closedFace s) = _
        rw [← hKC', edgeSet_image hres, edgeSet_of_isOpen hC.2]
      obtain ⟨y', hy', rfl⟩ := hEq.subset hy
      obtain ⟨ψ⟩ : Nonempty (connectedComponentIn (boundary 3 S) y' ≃ₜ
          connectedComponentIn (⋃ s ∈ AC, closedFace s) (y' : ι → ℝ)) := by
        rw [hEq, ← IsEmbedding.subtypeVal.image_connectedComponentIn hy',
          connectedComponentIn_component_inter hy']
        exact ⟨IsEmbedding.subtypeVal.homeomorphImage _⟩
      exact (hnsY y' hy').false (ψ.trans φ)⟩)
  refine ⟨z, G, hz, fun s hs hsC => ⟨hcoc s (Finset.mem_filter.2 ⟨hs, hsC⟩),
    hG s (Finset.mem_filter.2 ⟨hs, hsC⟩)⟩, hKC ▸ hGc, fun ⟨θ, hθ, hθG⟩ => hno ?_⟩
  have hsub : (⋃ s ∈ AC, closedFace s) ⊆ C ∩ ⋃ s ∈ A, closedFace s :=
    iUnion₂_subset fun s hs y hy =>
      ⟨(Finset.mem_filter.1 hs).2 hy, mem_iUnion₂.2 ⟨s, (Finset.mem_filter.1 hs).1, hy⟩⟩
  exact ⟨θ, hθ.mono hsub, fun y hy => hθG y (hsub hy)⟩

/-- **A bounded class for all components.**  On an irreducible complex in space one map to the
circle, affine on every simplex with turns at most Cramer's bound, has no lift on the boundary of
any component with a boundary component that is no sphere. -/
theorem exists_bounded_circleMap_no_lift_components (hAK : ∀ s ∈ A, ∃ t ∈ K, s ⊆ t)
    (hM : IsTopologicalManifold 3 ↥(⋃ s ∈ K, closedFace s))
    (hirr : Manifold3.IsIrreducible ↥(⋃ s ∈ K, closedFace s))
    (hemb : ∃ e : ↥(⋃ s ∈ K, closedFace s) → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (hbd : Subtype.val '' boundary 3 ↥(⋃ s ∈ K, closedFace s) = ⋃ s ∈ A, closedFace s) :
    ∃ (z : ι → ι → ℤ) (G : (ι → ℝ) → Circle),
      (∀ u v, |z u v| ≤ cramerBound (Fintype.card (ι × ι)) 3) ∧
      (∀ s ∈ K, ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, z u v + z v w = z u w) ∧
      (∀ s ∈ K, ∀ o ∈ s, ∀ x ∈ closedFace s,
        G x = Circle.exp (2 * π * ∑ v, x v * z o v)) ∧
      ContinuousOn G (⋃ s ∈ K, closedFace s) ∧
      ∀ x ∈ ⋃ s ∈ A, closedFace s,
        IsEmpty (connectedComponentIn (⋃ s ∈ A, closedFace s) x ≃ₜ
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        ¬ ∃ θ : (ι → ℝ) → ℝ,
          ContinuousOn θ (connectedComponentIn (⋃ t ∈ K, closedFace t) x ∩
            ⋃ s ∈ A, closedFace s) ∧
          ∀ y ∈ connectedComponentIn (⋃ t ∈ K, closedFace t) x ∩ ⋃ s ∈ A, closedFace s,
            Circle.exp (θ y) = G y := by
  classical
  set S := ⋃ t ∈ K, closedFace t
  set B := ⋃ s ∈ A, closedFace s
  -- one pair for each component
  have hchoice : ∀ C : Set (ι → ℝ), ∃ zG : (ι → ι → ℤ) × ((ι → ℝ) → Circle),
      (∀ u v, |zG.1 u v| ≤ cramerBound (Fintype.card (ι × ι)) 3) ∧
      (∀ s ∈ K, closedFace s ⊆ C →
        (∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, zG.1 u v + zG.1 v w = zG.1 u w) ∧
        ∀ o ∈ s, ∀ y ∈ closedFace s, zG.2 y = Circle.exp (2 * π * ∑ v, y v * zG.1 o v)) ∧
      ContinuousOn zG.2 C ∧
      ((∃ x ∈ B, C = connectedComponentIn S x ∧
          IsEmpty (connectedComponentIn B x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
        ¬ ∃ θ : (ι → ℝ) → ℝ, ContinuousOn θ (C ∩ B) ∧
          ∀ y ∈ C ∩ B, Circle.exp (θ y) = zG.2 y) := by
    intro C
    by_cases hC : ∃ x ∈ B, C = connectedComponentIn S x ∧
        IsEmpty (connectedComponentIn B x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    · obtain ⟨x, hx, rfl, hne⟩ := hC
      obtain ⟨z, G, h1, h2, h3, h4⟩ := exists_class_component K A hAK hM hirr hemb hbd hx hne
      exact ⟨(z, G), h1, h2, h3, fun _ => h4⟩
    · refine ⟨(fun _ _ => 0, fun _ => 1), fun u v => ?_, fun s _ _ => ⟨by simp, by simp⟩,
        continuousOn_const, fun h => absurd h hC⟩
      simp
  choose f hf using hchoice
  let comp : (ι → ℝ) → Set (ι → ℝ) := connectedComponentIn S
  have hcomp : ∀ s ∈ K, ∀ y ∈ closedFace s, closedFace s ⊆ comp y := fun s hs y hy =>
    closedFace_subset_component K hs hy
      (mem_connectedComponentIn (mem_iUnion₂.2 ⟨s, hs, hy⟩))
  have heq : ∀ s ∈ K, ∀ y ∈ closedFace s, ∀ o ∈ s, comp y = comp (Pi.single o 1) :=
    fun s hs y hy o ho => connectedComponentIn_eq (hcomp s hs y hy (single_mem_closedFace ho))
  refine ⟨fun u v => (f (comp (Pi.single u 1))).1 u v, fun y => (f (comp y)).2 y,
    fun u v => (hf _).1 u v, fun s hs u hu v hv w hw => ?_, fun s hs o ho y hy => ?_, ?_,
    fun x hx hne => ?_⟩
  · have e : comp (Pi.single v 1) = comp (Pi.single u 1) :=
      heq s hs _ (single_mem_closedFace hv) u hu
    simp only [e]
    exact ((hf _).2.1 s hs (hcomp s hs _ (single_mem_closedFace hu))).1 u hu v hv w hw
  · simp only [← heq s hs y hy o ho]
    exact ((hf _).2.1 s hs (hcomp s hs y hy)).2 o ho y hy
  · refine LocallyFinite.continuousOn_iUnion
      (f := fun s : K => closedFace (s : Finset ι)) (locallyFinite_of_finite _)
      (fun s => isClosed_closedFace _) (fun s => ?_) |>.mono ?_
    · rcases (s : Finset ι).eq_empty_or_nonempty with h | ⟨o, ho⟩
      · rw [h]
        exact fun y hy => absurd (hy.1.2) (by simp [Finset.sum_eq_zero fun i _ =>
          hy.2 i (Finset.notMem_empty i)])
      · exact ((hf _).2.2.1.mono (hcomp s s.2 _ (single_mem_closedFace ho))).congr
          fun y hy => by simp only [heq s s.2 y hy o ho]
    · exact iUnion₂_subset fun s hs => subset_iUnion
        (fun s : K => closedFace (s : Finset ι)) ⟨s, hs⟩
  · rintro ⟨θ, hθ, hθG⟩
    refine (hf (comp x)).2.2.2 ⟨x, hx, rfl, hne⟩ ⟨θ, hθ, fun y hy => ?_⟩
    rw [hθG y hy]
    have e : comp y = comp x := (connectedComponentIn_eq hy.1).symm
    simp only [e]

open Manifold3 (IsTetrahedronList tetrahedraSpace)
open ListedGroup (sideList exists_superset_of_mem_sideList tetrahedraSpace_sideList)

/-- **A bounded class of a listed complex.**  On an irreducible listed manifold in space a cocycle
of the labels with turns at most Cramer's bound gives a map to the circle that has no lift on the
boundary of any component with a boundary component that is no sphere. -/
theorem exists_bounded_listClass {dY : ℕ × List (List ℕ)}
    (hman : IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hirr : Manifold3.IsIrreducible (tetrahedraSpace dY))
    (hemb : ∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), IsEmbedding e) :
    ∃ (z : Fin (dY.1 + 1) → Fin (dY.1 + 1) → ℤ) (G : tetrahedraSpace dY → Circle),
      (∀ u v, |z u v| ≤ cramerBound ((dY.1 + 1) * (dY.1 + 1)) 3) ∧
      (∀ l ∈ dY.2, ∀ u v w : Fin (dY.1 + 1), (u : ℕ) ∈ l → (v : ℕ) ∈ l → (w : ℕ) ∈ l →
        z u v + z v w = z u w) ∧
      (∀ l ∈ dY.2, ∀ o : Fin (dY.1 + 1), (o : ℕ) ∈ l → ∀ x : tetrahedraSpace dY,
        (∀ i : Fin (dY.1 + 1), (i : ℕ) ∉ l → x.1 i = 0) →
          G x = Circle.exp (2 * π * ∑ v, x.1 v * z o v)) ∧
      Continuous G ∧
      ∀ y ∈ edgeSet (univ : Set (tetrahedraSpace dY)),
        IsEmpty (connectedComponentIn (edgeSet (univ : Set (tetrahedraSpace dY))) y ≃ₜ
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        ¬ ∃ θ : tetrahedraSpace dY → ℝ,
          ContinuousOn θ (connectedComponent y ∩ edgeSet (univ : Set (tetrahedraSpace dY))) ∧
          ∀ x ∈ connectedComponent y ∩ edgeSet (univ : Set (tetrahedraSpace dY)),
            Circle.exp (θ x) = G x := by
  classical
  let mem (l : List ℕ) : Finset (Fin (dY.1 + 1)) :=
    Finset.univ.filter fun v : Fin (dY.1 + 1) => (v : ℕ) ∈ l
  set K : Finset (Finset (Fin (dY.1 + 1))) := (dY.2.map mem).toFinset with hK
  set A : Finset (Finset (Fin (dY.1 + 1))) := ((sideList dY).map mem).toFinset with hA
  have hKS : ⋃ s ∈ K, closedFace s = tetrahedraSpace dY := by
    ext x
    simp [hK, mem, tetrahedraSpace]
  have hAB : ⋃ s ∈ A, closedFace s = Subtype.val '' boundary 3 (tetrahedraSpace dY) := by
    rw [← tetrahedraSpace_sideList hman]
    ext x
    simp [hA, mem, tetrahedraSpace]
  have hAK : ∀ s ∈ A, ∃ t ∈ K, s ⊆ t := fun s hs => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hs)
    obtain ⟨M, hM, huM⟩ := exists_superset_of_mem_sideList hu
    exact ⟨mem M, List.mem_toFinset.2 (List.mem_map.2 ⟨M, hM, rfl⟩),
      fun v hv => by simpa [mem] using huM (Finset.mem_filter.1 hv).2⟩
  obtain ⟨z, G, hz, hcoc, hG, hGc, hno⟩ := exists_bounded_circleMap_no_lift_components K A hAK
    (by rw [hKS]; exact hman) (by rw [hKS]; exact hirr) (by rw [hKS]; exact hemb)
    (by rw [hKS, hAB])
  rw [hKS, hAB] at hno
  refine ⟨z, fun x => G x.1, fun u v => by simpa using hz u v, fun l hl u v w hu hv hw => ?_,
    fun l hl o ho x hx => ?_, hGc.comp_continuous continuous_subtype_val fun x => hKS.symm ▸ x.2,
    fun y hy hne => ?_⟩
  · exact hcoc (mem l) (List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, rfl⟩)) u (by simpa [mem]) v
      (by simpa [mem]) w (by simpa [mem])
  · obtain ⟨m, -, hxm⟩ := mem_iUnion₂.1 x.2
    exact hG (mem l) (List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, rfl⟩)) o (by simpa [mem]) x.1
      ⟨hxm.1, fun i hi => hx i (by simpa [mem] using hi)⟩
  rw [edgeSet_univ] at hy hne ⊢
  have hC : connectedComponentIn (tetrahedraSpace dY) y.1 ∩
      Subtype.val '' boundary 3 (tetrahedraSpace dY) =
      Subtype.val '' (connectedComponent y ∩ boundary 3 (tetrahedraSpace dY)) := by
    rw [connectedComponentIn_eq_image y.2, image_inter Subtype.val_injective]
  rintro ⟨θ, hθ, hθG⟩
  refine hno y.1 ⟨y, hy, rfl⟩ ⟨fun φ => ?_⟩
    ⟨fun x => if h : x ∈ tetrahedraSpace dY then θ ⟨x, h⟩ else 0, ?_, ?_⟩
  · obtain ⟨ψ⟩ : Nonempty (connectedComponentIn (boundary 3 (tetrahedraSpace dY)) y ≃ₜ
        connectedComponentIn (Subtype.val '' boundary 3 (tetrahedraSpace dY))
          (y : Fin (dY.1 + 1) → ℝ)) := by
      rw [← IsEmbedding.subtypeVal.image_connectedComponentIn hy]
      exact ⟨IsEmbedding.subtypeVal.homeomorphImage _⟩
    exact hne.false (ψ.trans φ)
  · rw [hC, IsInducing.subtypeVal.continuousOn_image_iff]
    exact hθ.congr fun x _ => by simp [x.2]
  · rw [hC]
    rintro _ ⟨x, hx, rfl⟩
    simpa [x.2] using hθG x hx

end LowDimensionalTopology.Tower
