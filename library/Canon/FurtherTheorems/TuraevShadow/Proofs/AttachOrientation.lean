/-
Orientations of manifolds with other manifolds attached along parts of the boundary.
-/
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.LocallyCube
import Canon.FurtherTheorems.TuraevShadow.Proofs.BoundaryOrientation
import Canon.FurtherTheorems.TuraevShadow.Proofs.Orientable
import Canon.FurtherTheorems.TuraevShadow.Proofs.UnionOrientation
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.InducedOrientation

/-!
# Orientations of manifolds with attached pieces

A polyhedral 4-manifold with disjoint 4-manifolds attached along connected parts of the boundary is
orientable when all of them are.

Route: both orientations orient the common part of the boundaries, where they agree up to one sign.

## Main results

* `FurtherTheorems.ShadowExistence.hasOrientation_attach`
-/

open Set Geometry Geometry.SimplicialComplex Canon HandleCalculus PLBlob PLTopology

noncomputable section

namespace FurtherTheorems.ShadowExistence

section Subcomplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {M P P' : SimplicialComplex ℝ E}

/-- A simplex whose centre lies in the polyhedron of a subcomplex belongs to it. -/
theorem mem_faces_of_centre_mem (hP : P.faces ⊆ M.faces) {s : Finset E} (hs : s ∈ M.faces)
    (h : ∑ v ∈ s, (s.card : ℝ)⁻¹ • v ∈ P.space) : s ∈ P.faces := by
  obtain ⟨t, ht, hst⟩ := mem_space_iff.1 h
  have hne := M.nonempty_of_mem_faces hs
  have h1 := M.inter_subset_convexHull hs (hP ht) ⟨centre_mem_convexHull hne, hst⟩
  rw [← Finset.coe_inter] at h1
  have h2 := eq_of_centre_mem (M.indep hs) hne Finset.inter_subset_left h1
  exact P.down_closed ht (Finset.inter_eq_left.1 h2) hne

/-- The common faces of two subcomplexes. -/
def commonFaces (P P' : SimplicialComplex ℝ E) : SimplicialComplex ℝ E where
  faces := P.faces ∩ P'.faces
  isRelLowerSet_faces := fun _ hs => ⟨P.nonempty_of_mem_faces hs.1,
    fun _ ht hne => ⟨P.down_closed hs.1 ht hne, P'.down_closed hs.2 ht hne⟩⟩
  indep := fun hs => P.indep hs.1
  inter_subset_convexHull := fun hs ht => P.inter_subset_convexHull hs.1 ht.1

/-- The common faces of two subcomplexes cover the intersection of the polyhedra. -/
theorem space_commonFaces (hP : P.faces ⊆ M.faces) (hP' : P'.faces ⊆ M.faces) :
    (commonFaces P P').space = P.space ∩ P'.space := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact ⟨P.convexHull_subset_space hs.1 hxs, P'.convexHull_subset_space hs.2 hxs⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx'
    have h := M.inter_subset_convexHull (hP hs) (hP' ht) ⟨hxs, hxt⟩
    rw [← Finset.coe_inter] at h
    have hne : (s ∩ t).Nonempty := by
      rw [← Finset.coe_nonempty]
      exact convexHull_nonempty_iff.1 ⟨x, h⟩
    exact mem_space_iff.2 ⟨s ∩ t, ⟨P.down_closed hs Finset.inter_subset_left hne,
      P'.down_closed ht Finset.inter_subset_right hne⟩, h⟩

end Subcomplex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-- **Orientations along connected parts of the boundary.**  Two oriented manifolds that meet in
a connected part of both boundaries fit together when one of them is reversed if necessary. -/
theorem exists_opposite {P P' M : SimplicialComplex ℝ E} (hPM : P.faces ⊆ M.faces)
    (hPM' : P'.faces ⊆ M.faces) (hP : P.IsCombinatorialManifoldWithBoundary 4)
    (hP' : P'.IsCombinatorialManifoldWithBoundary 4)
    (hY : ∀ x ∈ P.space ∩ P'.space, IsLocallyCube 3 (P.space ∩ P'.space) x)
    (hYc : IsPreconnected (P.space ∩ P'.space))
    (hYb : P.space ∩ P'.space ⊆ boundarySet 4 P.space ∩ boundarySet 4 P'.space)
    (ω : P.Orientation 4) (ω' : P'.Orientation 4) :
    ∃ ω'' : P'.Orientation 4, ∀ (a b : E) (g : Fin 4 → E),
      P.IsOrderedFace (Fin.cons a g : Fin 5 → E) → P'.IsOrderedFace (Fin.cons b g : Fin 5 → E) →
        a ≠ b ∧ ω.toFun (Fin.cons a g) = -ω''.toFun (Fin.cons b g) := by
  set Y := commonFaces P P'
  have hYs : Y.space = P.space ∩ P'.space := space_commonFaces hPM hPM'
  have hYm : Y.IsCombinatorialManifoldWithBoundary 3 :=
    (isCombinatorialManifoldWithBoundary_iff_isLocallyCube (hP.1.subset inter_subset_left)).2
      (hYs ▸ hY)
  have hcentre : ∀ s ∈ Y.faces, ∑ v ∈ s, (s.card : ℝ)⁻¹ • v ∈ P.space ∩ P'.space := fun s hs =>
    hYs ▸ Y.convexHull_subset_space hs (centre_mem_convexHull (Y.nonempty_of_mem_faces hs))
  have h1 : Y.faces ⊆ (P.boundary 4).faces := fun s hs =>
    mem_faces_of_centre_mem (M := P) (P := P.boundary 4) (fun t ht => ht.1) hs.1
      ((space_boundary_eq_boundarySet hP).superset (hYb (hcentre s hs)).1)
  have h2 : Y.faces ⊆ (P'.boundary 4).faces := fun s hs =>
    mem_faces_of_centre_mem (M := P') (P := P'.boundary 4) (fun t ht => ht.1) hs.2
      ((space_boundary_eq_boundarySet hP').superset (hYb (hcentre s hs)).2)
  obtain ⟨ε, hε, h⟩ := exists_sign_of_isPreconnected hYm (hYs ▸ hYc) h1 h2
    (boundaryOrientation ω hP) (boundaryOrientation ω' hP')
  have key : ∀ (a b : E) (g : Fin 4 → E), P.IsOrderedFace (Fin.cons a g : Fin 5 → E) →
      P'.IsOrderedFace (Fin.cons b g : Fin 5 → E) →
        a ≠ b ∧ ω.toFun (Fin.cons a g) = ε * ω'.toFun (Fin.cons b g) := by
    intro a b g ha hb
    have hne : (Finset.univ.image g).Nonempty :=
      ⟨g 0, Finset.mem_image_of_mem g (Finset.mem_univ 0)⟩
    have hg : Y.IsOrderedFace g := by
      refine ⟨(Fin.cons_injective_iff.1 ha.1).2, P.down_closed ha.2 ?_ hne,
        P'.down_closed hb.2 ?_ hne⟩ <;> rw [image_cons] <;> exact Finset.subset_insert _ _
    refine ⟨?_, ?_⟩
    · rintro rfl
      have h5 := card_le_of_isCombinatorialManifoldWithBoundary hYm
        (show Finset.univ.image (Fin.cons a g : Fin 5 → E) ∈ Y.faces from ⟨ha.2, hb.2⟩)
      rw [Finset.card_image_of_injective _ ha.1, Finset.card_fin] at h5
      omega
    · have := h g hg
      rwa [show (boundaryOrientation ω hP).toFun g = _ from boundarySign_eq ω ⟨hg.1, h1 hg.2⟩ ha,
        show (boundaryOrientation ω' hP').toFun g = _ from
          boundarySign_eq ω' ⟨hg.1, h2 hg.2⟩ hb] at this
  rcases hε with rfl | rfl
  · refine ⟨ω'.reverse, fun a b g ha hb => (key a b g ha hb).imp_right fun e => ?_⟩
    rw [e, one_mul]
    exact (neg_neg _).symm
  · exact ⟨ω', fun a b g ha hb => (key a b g ha hb).imp_right fun e => by rw [e, neg_one_mul]⟩

/-- **Oriented manifolds attached along connected parts of the boundary.**  A manifold together
with disjoint manifolds, each of which meets it in a connected part of both boundaries, is
orientable when all of them are. -/
theorem hasOrientation_attach {ι : Type*} [Finite ι] {A : Set E} {B : ι → Set E}
    (hA : HasOrientation A) (hB : ∀ i, HasOrientation (B i)) (hAl : ∀ x ∈ A, IsLocallyCube 4 A x)
    (hBl : ∀ i, ∀ x ∈ B i, IsLocallyCube 4 (B i) x) (hdisj : Pairwise (Function.onFun Disjoint B))
    (hY : ∀ i, ∀ x ∈ A ∩ B i, IsLocallyCube 3 (A ∩ B i) x) (hYc : ∀ i, IsPreconnected (A ∩ B i))
    (hYb : ∀ i, A ∩ B i ⊆ boundarySet 4 A ∩ boundarySet 4 (B i)) :
    HasOrientation (A ∪ ⋃ i, B i) := by
  have := Fintype.ofFinite ι
  obtain ⟨K, hK, hKA, ⟨ω⟩⟩ := hA
  choose L hL hLB o using hB
  -- a common triangulation
  obtain ⟨M, P, hM, hMs, hP⟩ := exists_common_triangulation (fun i : Option ι => i.elim K L)
    (fun i => by cases i; exacts [hK, hL _])
  have hPs : (P none).space = A := (hP none).2.1.trans hKA
  have hPs' : ∀ i, (P (some i)).space = B i := fun i => (hP (some i)).2.1.trans (hLB i)
  have hMs' : M.space = A ∪ ⋃ i, B i := by
    rw [hMs]
    ext x
    simp [Option.exists, hKA, hLB]
  have hPm : (P none).IsCombinatorialManifoldWithBoundary 4 :=
    (isCombinatorialManifoldWithBoundary_iff_isLocallyCube (hM.subset (hP none).1)).2 (hPs ▸ hAl)
  have hPm' : ∀ i, (P (some i)).IsCombinatorialManifoldWithBoundary 4 := fun i =>
    (isCombinatorialManifoldWithBoundary_iff_isLocallyCube (hM.subset (hP _).1)).2 (hPs' i ▸ hBl i)
  have hsub : ∀ i, ∀ s ∈ (P i).faces, ∃ t ∈ (i.elim K L : SimplicialComplex ℝ E).faces,
      (s : Set E) ⊆ convexHull ℝ (t : Set E) := fun i s hs => by
    obtain ⟨t, ht, hst⟩ := (hP i).2.2.1 s hs
    exact ⟨t, ht, (subset_convexHull ℝ _).trans hst⟩
  have hKm := (isCombinatorialManifoldWithBoundary_iff_isLocallyCube hK).2 (hKA ▸ hAl)
  have hLm := fun i =>
    (isCombinatorialManifoldWithBoundary_iff_isLocallyCube (hL i)).2 (hLB i ▸ hBl i)
  let ωA : (P none).Orientation 4 := inducedOrientation ω
    (fun s hs => card_le_of_isCombinatorialManifoldWithBoundary hKm hs) (hsub none)
  -- fitting orientations of the attached manifolds
  have hex := fun i => exists_opposite (hP none).1 (hP (some i)).1 hPm (hPm' i)
    (by rw [hPs, hPs']; exact hY i) (by rw [hPs, hPs']; exact hYc i)
    (by rw [hPs, hPs']; exact hYb i) ωA (inducedOrientation (o i).some
      (fun s hs => card_le_of_isCombinatorialManifoldWithBoundary (hLm i) hs) (hsub (some i)))
  choose ωB hωB using hex
  refine ⟨M, hM, hMs', ⟨orientationOfCover (P := P) (fun i => (hP i).1)
    (fun i => match i with | none => ωA | some i => ωB i) (fun v hv => ?_)
    fun i j hij a b g ha hb => ?_⟩⟩
  · have hc := M.convexHull_subset_space hv.2
      (centre_mem_convexHull (M.nonempty_of_mem_faces hv.2))
    rw [hMs] at hc
    obtain ⟨i, hi⟩ := mem_iUnion.1 hc
    exact ⟨i, hv.1, mem_faces_of_centre_mem (hP i).1 hv.2 ((hP i).2.1 ▸ hi)⟩
  · match i, j with
    | none, none => exact absurd rfl hij
    | none, some j => exact hωB j a b g ha hb
    | some i, none =>
      obtain ⟨h1, h2⟩ := hωB i b a g hb ha
      exact ⟨h1.symm, by rw [h2, neg_neg]⟩
    | some i, some j =>
      have hg : ∀ (k : ι) (c : E), (P (some k)).IsOrderedFace (Fin.cons c g : Fin 5 → E) →
          g 0 ∈ B k := fun k c hc => by
        rw [← hPs' k]
        exact (P (some k)).convexHull_subset_space hc.2 (subset_convexHull ℝ _
          (Finset.mem_coe.2 (Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩)))
      exact absurd (hg j b hb)
        ((hdisj fun e => hij (congrArg some e)).notMem_of_mem_left (hg i a ha))

end FurtherTheorems.ShadowExistence
