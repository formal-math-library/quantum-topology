/-
The lifts of the faces and edges of an ideal triangulation to a simply connected covering.
-/
import Canon.Lemmas.Hyperbolic.LiftedFaceVertices
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.IdealRealization.GroupCover
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# The lifted ideal triangulation

Let `p : X → S` be a covering with `X` simply connected and let `S` have an ideal triangulation.
The lifts `J` of the faces through `p` are closed embeddings of the ideal triangle, also when two
sides of the face are glued to each other in `S`.  The images of their sides are the connected
components of the preimages of the edges, and the images of their interiors are the connected
components of the complement of these preimages.

## Main results

* `Checks.PleatedSurface.exists_map_groupCover`: a map from `X` to a covering of `S` glued from
  copies of the faces.
* `Checks.PleatedSurface.isClosedEmbedding_of_isFaceLift`: lifted faces are embedded.
* `Checks.PleatedSurface.connectedComponentIn_edge`: the lifted edges.
* `Checks.PleatedSurface.closure_connectedComponentIn_face`: the lifted faces.
-/

open Set Topology Surface Teichmuller

namespace Checks.PleatedSurface

variable {S X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- A space with an ideal triangulation is locally path connected. -/
theorem locallyPathConnectedSpace (T : IdealTriangulation S F E) : LocallyPathConnectedSpace S := by
  have : LocallyPathConnectedSpace idealTriangle := convex_idealTriangle.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (IdealRealization T.side) :=
    inferInstanceAs (LocallyPathConnectedSpace (Quot (SideGlued T.side)))
  exact T.toHomeomorph.isQuotientMap.locallyPathConnectedSpace

/-- The copies of the faces of an ideal triangulation, one for every element of a group and glued
as prescribed by a labelling `c` of the sides with elements of the group, form a covering of the
surface. -/
theorem isCoveringMap_groupCover (T : IdealTriangulation S F E) {G : Type*} [Group G]
    (c : F → Fin 3 → G) : IsCoveringMap (T.toHomeomorph ∘ IdealRealization.groupProj T.side c) :=
  (IdealRealization.isCoveringMap_groupProj c T.sideLeTwo).homeomorph_comp T.toHomeomorph

/-- A simply connected covering of a triangulated surface maps to the covering glued from copies
of the faces, with one prescribed value. -/
theorem exists_map_groupCover [SimplyConnectedSpace X] (T : IdealTriangulation S F E) {p : X → S}
    (hp : IsCoveringMap p) {G : Type*} [Group G] (c : F → Fin 3 → G) (x : X)
    (a : IdealRealization (IdealRealization.groupSide T.side c))
    (ha : T.toHomeomorph (IdealRealization.groupProj T.side c a) = p x) :
    ∃ Ψ : C(X, IdealRealization (IdealRealization.groupSide T.side c)), Ψ x = a ∧
      ∀ y, T.toHomeomorph (IdealRealization.groupProj T.side c (Ψ y)) = p y := by
  have := locallyPathConnectedSpace T
  have := hp.isLocalHomeomorph.locallyPathConnectedSpace
  obtain ⟨Ψ, ⟨h0, h⟩, -⟩ :=
    (isCoveringMap_groupCover T c).existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ x a ha
  exact ⟨Ψ, h0, congrFun h⟩

/-- A map over `S` from a simply connected covering to the covering glued from copies of the faces
sends a lifted face onto one copy of the face. -/
theorem exists_forall_map_isFaceLift (T : IdealTriangulation S F E) {p : X → S} {G : Type*}
    [Group G] {c : F → Fin 3 → G} {Ψ : X → IdealRealization (IdealRealization.groupSide T.side c)}
    (hΨ : Continuous Ψ) (h : ∀ y, T.toHomeomorph (IdealRealization.groupProj T.side c (Ψ y)) = p y)
    {φ : F} {J : idealTriangle → X} (hJ : IsFaceLift T p φ J) :
    ∃ g : G, ∀ y, Ψ (J y) = IdealRealization.mk (IdealRealization.groupSide T.side c) (g, φ) y := by
  have hface (y : idealTriangle) :
      IdealRealization.groupProj T.side c (Ψ (J y)) = IdealRealization.mk T.side φ y :=
    T.toHomeomorph.injective ((h (J y)).trans (hJ.2 y))
  obtain ⟨y₀⟩ : Nonempty idealTriangle := isConnected_idealTriangle.nonempty.to_subtype
  obtain ⟨g, hg⟩ := (IdealRealization.groupProj_eq_iff c T.sideLeTwo
    (b := IdealRealization.mk (IdealRealization.groupSide T.side c) (1, φ) y₀)).1 (hface y₀)
  rw [IdealRealization.smul_mk, mul_one] at hg
  refine ⟨g, congrFun ((IdealRealization.isCoveringMap_groupProj c T.sideLeTwo).eq_of_comp_eq
    (hΨ.comp hJ.1) (IdealRealization.continuous_mk _ (g, φ)) (funext hface) y₀ hg.symm)⟩

/-- **Lifted faces are embedded.**  A lift of a face to a simply connected covering is injective:
otherwise it would identify two of its sides, and the two would be identified in every covering
glued from copies of the faces. -/
theorem injective_of_isFaceLift [SimplyConnectedSpace X] (T : IdealTriangulation S F E) {p : X → S}
    (hp : IsCoveringMap p) {φ : F} {J : idealTriangle → X} (hJ : IsFaceLift T p φ J) :
    Function.Injective J := by
  intro y y' hy
  let c : F → Fin 3 → Multiplicative ℤ := fun _ k => Multiplicative.ofAdd (k : ℤ)
  obtain ⟨Ψ, -, hΨ⟩ := exists_map_groupCover T hp c (J y)
    (IdealRealization.mk (IdealRealization.groupSide T.side c) (1, φ) y) (hJ.2 y).symm
  obtain ⟨g, hg⟩ := exists_forall_map_isFaceLift T Ψ.continuous hΨ hJ
  have h := (hg y).symm.trans ((congrArg Ψ hy).trans (hg y'))
  rcases (IdealRealization.mk_eq_mk_iff (IdealRealization.sideLeTwo_groupSide c T.sideLeTwo)).1 h
    with h | ⟨k, l, hne, hkl, -⟩
  · exact h.2
  · have e : (k : ℤ) = (l : ℤ) :=
      Multiplicative.ofAdd.injective (mul_left_cancel (congrArg Prod.fst hkl))
    exact absurd (by rw [show k = l from Fin.ext (by exact_mod_cast e)]) hne

/-- A lift of a face to a simply connected covering is a closed embedding. -/
theorem isClosedEmbedding_of_isFaceLift [SimplyConnectedSpace X] (T : IdealTriangulation S F E)
    {p : X → S} (hp : IsCoveringMap p) {φ : F} {J : idealTriangle → X} (hJ : IsFaceLift T p φ J) :
    IsClosedEmbedding J := by
  have := T.t2Space
  have := hp.t2Space
  have hpJ : p ∘ J = T.faceMap φ := funext hJ.2
  have h : IsProperMap (p ∘ J) := by
    rw [hpJ]
    exact isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨T.continuous_faceMap φ,
      T.isClosedMap_faceMap φ, fun s => (T.finite_preimage_faceMap φ s).isCompact⟩
  exact .of_continuous_injective_isClosedMap hJ.1 (injective_of_isFaceLift T hp hJ)
    (isProperMap_of_comp_of_t2 hJ.1 hp.continuous h).isClosedMap

/-- A section of a local homeomorphism over an open and closed connected subset is a connected
component. -/
theorem range_eq_connectedComponent {A Y B : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    [TopologicalSpace B] [T2Space Y] [ConnectedSpace A] {q : Y → B} (hq : IsLocalHomeomorph q)
    {s : A → Y} (hs : Continuous s) (ho : IsOpenEmbedding (q ∘ s)) (hc : IsClosed (range (q ∘ s)))
    (a : A) : connectedComponent (s a) = range s := by
  have h1 : IsOpen (range s) := (hq.isOpenEmbedding_of_comp ho hs).isOpen_range
  have h2 : IsClosed (range s) := (isProperMap_of_comp_of_t2 hs hq.continuous
    (IsClosedEmbedding.mk ho.isEmbedding hc).isProperMap).isClosedMap.isClosed_range
  exact subset_antisymm (IsClopen.connectedComponent_subset ⟨h2, h1⟩ (mem_range_self a))
    ((isPreconnected_range hs).subset_connectedComponent (mem_range_self a))

/-- **Lifted edges.**  The connected components of the preimage of an edge are the images of the
sides under the lifts of the faces. -/
theorem connectedComponentIn_edge (T : IdealTriangulation S F E) {p : X → S}
    (hp : IsCoveringMap p) {φ : F} {J : idealTriangle → X} (hJ : IsFaceLift T p φ J) {k : Fin 3}
    {y : idealTriangle} (hy : (y : Fin 3 → ℝ) (k + 2) = 0) :
    connectedComponentIn (p ⁻¹' T.edgeSet (T.side φ k)) (J y) =
      J '' {y | (y : Fin 3 → ℝ) (k + 2) = 0} := by
  have := T.t2Space
  have := hp.t2Space
  let A : Set idealTriangle := {y | (y : Fin 3 → ℝ) (k + 2) = 0}
  have : ConnectedSpace A := Subtype.connectedSpace (isConnected_side k)
  have hA : IsClosed A :=
    isClosed_eq ((continuous_apply (k + 2)).comp continuous_subtype_val) continuous_const
  have hmem (a : A) : T.faceMap φ a ∈ T.edgeSet (T.side φ k) := T.faceMap_mem_edgeSet a.2
  have hmemX (a : A) : J a ∈ p ⁻¹' T.edgeSet (T.side φ k) := by
    rw [mem_preimage, hJ.2]
    exact hmem a
  have hemb : IsClosedEmbedding fun a : A => T.faceMap φ a := by
    refine .of_continuous_injective_isClosedMap
      ((T.continuous_faceMap φ).comp continuous_subtype_val) (fun a b hab => ?_)
      ((T.isClosedMap_faceMap φ).comp hA.isClosedMap_subtype_val)
    have h : (a.1 : Fin 3 → ℝ) (k + 1) = (b.1 : Fin 3 → ℝ) (k + 1) :=
      IdealTriangulation.IsSidePoint.param_eq (T := T) ⟨a, a.2, rfl, rfl⟩ ⟨b, b.2, rfl, hab.symm⟩
    exact Subtype.ext (Subtype.ext ((eq_sideAt a.1.2 a.2).trans
      ((congrArg (sideAt k) h).trans (eq_sideAt b.1.2 b.2).symm)))
  let s (a : A) : p ⁻¹' T.edgeSet (T.side φ k) := ⟨J a, hmemX a⟩
  let t (a : A) : T.edgeSet (T.side φ k) := ⟨T.faceMap φ a, hmem a⟩
  have ht : (T.edgeSet (T.side φ k)).restrictPreimage p ∘ s = t :=
    funext fun a => Subtype.ext (hJ.2 a)
  have hsurj : Function.Surjective t := by
    rintro ⟨z, hz⟩
    rw [T.edgeSet_side] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact ⟨⟨a, ha⟩, rfl⟩
  have h := range_eq_connectedComponent (hp.restrictPreimage _).isLocalHomeomorph
    (s := s) ((hJ.1.comp continuous_subtype_val).subtype_mk _)
    (ht ▸ (hemb.isEmbedding.codRestrict _ hmem).isOpenEmbedding_of_surjective hsurj)
    (ht ▸ hsurj.range_eq ▸ isClosed_univ) ⟨y, hy⟩
  rw [connectedComponentIn_eq_image (hmemX ⟨y, hy⟩)]
  refine (congrArg (Subtype.val '' ·) h).trans ((range_comp _ _).symm.trans ?_)
  exact (range_comp J Subtype.val).trans (congrArg (J '' ·) Subtype.range_val)

/-- **Lifted faces.**  The closures of the connected components of the complement of the preimages
of the edges are the images of the triangle under the lifts of the faces. -/
theorem closure_connectedComponentIn_face [SimplyConnectedSpace X] (T : IdealTriangulation S F E)
    {p : X → S} (hp : IsCoveringMap p) {φ : F} {J : idealTriangle → X} (hJ : IsFaceLift T p φ J)
    {y : idealTriangle} (hy : ∀ i, 0 < (y : Fin 3 → ℝ) i) :
    closure (connectedComponentIn (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ (J y)) = range J := by
  have := T.t2Space
  have := hp.t2Space
  let A : Set idealTriangle := {y | ∀ i, 0 < (y : Fin 3 → ℝ) i}
  have hA : IsPreconnected A := by
    convert Hyperbolic.Pleated.isPreconnected_coord_ne_zero using 4 with x i
    exact (idealTriangle_nonneg x.2 i).lt_iff_ne'
  have : ConnectedSpace A := Subtype.connectedSpace ⟨⟨y, hy⟩, hA⟩
  have hmem (a : A) : T.faceMap φ a ∈ (⋃ e, T.edgeSet e)ᶜ := fun h => by
    obtain ⟨e, he⟩ := mem_iUnion.1 h
    exact T.faceMap_notMem_edgeSet_of_pos a.2 e he
  have hmemX (a : A) : J a ∈ p ⁻¹' (⋃ e, T.edgeSet e)ᶜ := by
    rw [mem_preimage, hJ.2]
    exact hmem a
  let s (a : A) : p ⁻¹' (⋃ e, T.edgeSet e)ᶜ := ⟨J a, hmemX a⟩
  let t (a : A) : ↥(⋃ e, T.edgeSet e)ᶜ := ⟨T.faceMap φ a, hmem a⟩
  have ht : ((⋃ e, T.edgeSet e)ᶜ).restrictPreimage p ∘ s = t :=
    funext fun a => Subtype.ext (hJ.2 a)
  have hclosed : range t = Subtype.val ⁻¹' range (T.faceMap φ) := by
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, congrArg Subtype.val ha⟩
    · rintro ⟨a, ha⟩
      refine ⟨⟨a, fun i => (idealTriangle_nonneg a.2 i).lt_of_ne fun h => hz ?_⟩, Subtype.ext ha⟩
      obtain ⟨k, hk⟩ := exists_side_of_eq_zero h.symm
      exact mem_iUnion.2 ⟨_, ha ▸ T.faceMap_mem_edgeSet hk⟩
  have hopen : range t = Subtype.val ⁻¹' (T.toHomeomorph '' IdealRealization.faceNhd T.side φ) := by
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨_, ⟨a, rfl, a.2⟩, congrArg Subtype.val ha⟩
    · rintro ⟨_, ⟨a, rfl, ha⟩, h⟩
      exact ⟨⟨a, ha⟩, Subtype.ext h⟩
  have h := range_eq_connectedComponent (hp.restrictPreimage _).isLocalHomeomorph
    (s := s) ((hJ.1.comp continuous_subtype_val).subtype_mk _)
    (ht ▸ ⟨(T.isEmbedding_faceMap_interior φ).codRestrict _ hmem, hopen ▸
      (T.toHomeomorph.isOpenMap _ (IdealRealization.isOpen_faceNhd T.sideLeTwo φ)).preimage
        continuous_subtype_val⟩)
    (ht ▸ hclosed ▸ (T.isClosedMap_faceMap φ).isClosed_range.preimage continuous_subtype_val)
    ⟨y, hy⟩
  have hcomp : connectedComponentIn (p ⁻¹' (⋃ e, T.edgeSet e)ᶜ) (J y) = J '' A := by
    rw [connectedComponentIn_eq_image (hmemX ⟨y, hy⟩)]
    refine (congrArg (Subtype.val '' ·) h).trans ((range_comp _ _).symm.trans ?_)
    exact (range_comp J Subtype.val).trans (congrArg (J '' ·) Subtype.range_val)
  rw [← preimage_compl, hcomp, (isClosedEmbedding_of_isFaceLift T hp hJ).closure_image_eq,
    IdealTriangulation.dense_setOf_forall_pos.closure_eq, image_univ]

end Checks.PleatedSurface
