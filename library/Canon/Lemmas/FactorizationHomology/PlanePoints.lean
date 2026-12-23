/-
The points of a surface that lie in an embedded plane, and their connected components.
-/
import Mathlib.Topology.Connected.TotallyDisconnected
import Canon.Lemmas.FactorizationHomology.PlaneShrink
import Canon.Lemmas.FactorizationHomology.PlaneCoordinates
import Canon.Lemmas.FactorizationHomology.SurfaceFactor
import Canon.Lemmas.FactorizationHomology.SurfaceUnion

/-!
# The points of a surface that lie in an embedded plane

The points of a surface `M` that lie in the image of a morphism from the plane form an open
subset, which every morphism of surfaces respects.  Its set of connected components is a
functor of `M` that takes disjoint unions to disjoint unions, and for a surface without
boundary covered by planes it is the set of connected components of the surface.

## Main definitions and results

* `FactorizationHomology.Surface.planePoints M`: the open subset.
* `FactorizationHomology.Surface.planeComponents s`: the functor of its connected components.
* `FactorizationHomology.Surface.planePoints_eq_top`: a disjoint union of copies of the plane
  consists of such points.
* `FactorizationHomology.Surface.bijective_planeComponents_of_isDisjointUnion`: the components
  of a disjoint union are the components of the members.
* `FactorizationHomology.Surface.exists_isDiskUnion_range_subset`: finitely many of the points
  lie in a disjoint union of planes embedded in a given open subset, each in a plane of its
  own.
-/

universe u

open CategoryTheory Topology

noncomputable section

namespace FactorizationHomology.Surface

variable {s : Bool}

/-- The plane is preconnected. -/
instance preconnectedSpace_plane (s : Bool) : PreconnectedSpace (plane.{u} s) :=
  (planeHomeo s).symm.surjective.denseRange.preconnectedSpace (planeHomeo s).symm.continuous

/-- The open subset of the points of a surface that lie in the image of a morphism from the
plane. -/
def planePoints (M : Surface.{u} s) : TopologicalSpace.Opens M :=
  ⟨⋃ φ : plane.{u} s ⟶ M, Set.range (Hom.toContinuousMap φ),
    isOpen_iUnion fun φ => (Hom.isOpenEmbedding φ).isOpen_range⟩

/-- The membership in the points covered by planes. -/
theorem mem_planePoints_iff {M : Surface.{u} s} {x : M} :
    x ∈ M.planePoints ↔ ∃ φ : plane.{u} s ⟶ M, x ∈ Set.range (Hom.toContinuousMap φ) :=
  Set.mem_iUnion

/-- A morphism of surfaces respects the points covered by planes. -/
theorem mem_planePoints_map {M N : Surface.{u} s} (f : M ⟶ N) {x : M}
    (hx : x ∈ M.planePoints) : Hom.toContinuousMap f x ∈ N.planePoints := by
  obtain ⟨φ, y, rfl⟩ := mem_planePoints_iff.1 hx
  refine mem_planePoints_iff.2 ⟨φ ≫ f, y, ?_⟩
  rw [Hom.toContinuousMap_comp]
  rfl

/-- The map on the points covered by planes that a morphism of surfaces induces. -/
def planePointsMap {M N : Surface.{u} s} (f : M ⟶ N) : C(M.planePoints, N.planePoints) :=
  ⟨fun x => ⟨Hom.toContinuousMap f x.1, mem_planePoints_map f x.2⟩,
    ((Hom.toContinuousMap f).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The map on the points covered by planes of a composite. -/
theorem planePointsMap_comp {M N P : Surface.{u} s} (f : M ⟶ N) (g : N ⟶ P)
    (x : M.planePoints) : planePointsMap (f ≫ g) x = planePointsMap g (planePointsMap f x) := by
  apply Subtype.ext
  change Hom.toContinuousMap (f ≫ g) x.1 = _
  rw [Hom.toContinuousMap_comp]
  rfl

/-- The map on the points covered by planes is an open embedding. -/
theorem isOpenEmbedding_planePointsMap {M N : Surface.{u} s} (f : M ⟶ N) :
    IsOpenEmbedding (planePointsMap f) :=
  IsOpenEmbedding.of_comp _ N.planePoints.isOpenEmbedding'
    ((Hom.isOpenEmbedding f).comp M.planePoints.isOpenEmbedding')

/-- The functor from surfaces to sets of the connected components of the points covered by
planes. -/
def planeComponents (s : Bool) : Surface.{u} s ⥤ Type u where
  obj M := ConnectedComponents M.planePoints
  map f := TypeCat.ofHom (planePointsMap f).continuous.connectedComponentsMap
  map_id M := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    refine congrArg ConnectedComponents.mk (Subtype.ext ?_)
    change Hom.toContinuousMap (𝟙 M) x.1 = _
    rw [Hom.toContinuousMap_id]
    rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (planePointsMap_comp f g x)

/-- The functor of components sends the component of a point to that of its image. -/
theorem planeComponents_map_mk {M N : Surface.{u} s} (f : M ⟶ N) (x : M.planePoints) :
    (planeComponents s).map f (ConnectedComponents.mk x) =
      ConnectedComponents.mk (planePointsMap f x) :=
  rfl

/-- A disjoint union of copies of the plane is covered by planes. -/
theorem planePoints_eq_top {M : Surface.{u} s} (h : M.IsDiskUnion false) :
    M.planePoints = ⊤ := by
  obtain ⟨k, σ, φ, hσ, -, -, hcover⟩ := h
  refine top_le_iff.1 fun x _ => ?_
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ x)
  have key : ∀ τ, τ = σ a → τ = ∅ → ∀ ψ : disk.{u} s τ ⟶ M,
      x ∈ Set.range (Hom.toContinuousMap ψ) → x ∈ M.planePoints := by
    rintro _ - rfl ψ hψ
    exact mem_planePoints_iff.2 ⟨ψ, hψ⟩
  exact key _ rfl (Finset.mem_singleton.1 (hσ a)) (φ a) ha

/-- The points covered by planes of the plane have one component. -/
instance subsingleton_planeComponents_plane (s : Bool) :
    Subsingleton (ConnectedComponents (plane.{u} s).planePoints) := by
  have : PreconnectedSpace (plane.{u} s).planePoints := by
    refine Subtype.preconnectedSpace ?_
    rw [planePoints_eq_top (M := plane.{u} s)
      (IsDiskUnion.of_mem_models (Finset.mem_singleton_self ∅))]
    exact isPreconnected_univ
  infer_instance

/-- The image of a morphism from the plane lies in one component of the points covered by
planes. -/
theorem planeComponents_mk_eq_of_mem_range {M : Surface.{u} s} (φ : plane.{u} s ⟶ M)
    {x y : M.planePoints} (hx : x ∈ Set.range (planePointsMap φ))
    (hy : y ∈ Set.range (planePointsMap φ)) :
    (ConnectedComponents.mk x : ConnectedComponents M.planePoints) = ConnectedComponents.mk y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact congrArg ((planeComponents s).map φ)
    (Subsingleton.elim (ConnectedComponents.mk a) (ConnectedComponents.mk b))

/-- The components of a disjoint union of surfaces are the components of its members. -/
theorem bijective_planeComponents_of_isDisjointUnion {ι : Type} {M : ι → Surface.{u} s}
    {S : Surface.{u} s} {inc : ∀ i, M i ⟶ S}
    (hS : InfinityCat.IsDisjointUnion (forget s) M S inc) :
    Function.Bijective fun c : Σ i, ConnectedComponents (M i).planePoints =>
      (planeComponents s).map (inc c.1) c.2 := by
  obtain ⟨-, hdisj, hcover, -, -⟩ := hS
  let h : (Σ i, (M i).planePoints) → S.planePoints := fun p => planePointsMap (inc p.1) p.2
  have hopen : IsOpenMap h :=
    isOpenMap_sigma.2 fun i => (isOpenEmbedding_planePointsMap (inc i)).isOpenMap
  have hcont : Continuous h := continuous_sigma fun i => (planePointsMap (inc i)).continuous
  have hinj : Function.Injective h := by
    rintro ⟨i, a⟩ ⟨i', a'⟩ haa'
    obtain rfl : i = i' := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) ⟨a.1, congrArg Subtype.val haa'⟩ ⟨a'.1, rfl⟩
    exact congrArg _ ((isOpenEmbedding_planePointsMap (inc i)).injective haa')
  have hsurj : Function.Surjective h := by
    rintro ⟨z, hz⟩
    obtain ⟨φ, y, rfl⟩ := mem_planePoints_iff.1 hz
    obtain ⟨i, a, ha⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ (Hom.toContinuousMap φ y))
    have hpre : IsPreconnected (Set.range (Hom.toContinuousMap φ)) :=
      isPreconnected_range (Hom.toContinuousMap φ).continuous
    have hsub : Set.range (Hom.toContinuousMap φ) ⊆ Set.range (Hom.toContinuousMap (inc i)) := by
      refine hpre.subset_left_of_subset_union (Hom.isOpenEmbedding (inc i)).isOpen_range
        (isOpen_iUnion fun p : {p // p ≠ i} => (Hom.isOpenEmbedding (inc p.1)).isOpen_range)
        (Set.disjoint_iUnion_right.2 fun p => hdisj (Ne.symm p.2)) (fun w _ => ?_)
        ⟨_, ⟨y, rfl⟩, ⟨a, ha⟩⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ w)
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (Set.mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
    obtain ⟨ψ, hψ⟩ := exists_comp_eq_of_range_subset (inc i) φ hsub
    refine ⟨⟨i, ⟨Hom.toContinuousMap ψ y, mem_planePoints_iff.2 ⟨ψ, y, rfl⟩⟩⟩, Subtype.ext ?_⟩
    change Hom.toContinuousMap (inc i) (Hom.toContinuousMap ψ y) = Hom.toContinuousMap φ y
    rw [← hψ, Hom.toContinuousMap_comp]
    rfl
  let e : (Σ i, (M i).planePoints) ≃ₜ S.planePoints :=
    (Equiv.ofBijective h ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen
  let k : (Σ i, (M i).planePoints) → Σ i, ConnectedComponents (M i).planePoints :=
    Sigma.map id fun _ => ConnectedComponents.mk
  have hk₀ : Continuous k := Continuous.sigma_map fun _ => ConnectedComponents.continuous_coe
  have hk : Continuous (k ∘ e.symm) := hk₀.comp e.symm.continuous
  refine Function.bijective_iff_has_inverse.2 ⟨hk.connectedComponentsLift, ?_, ?_⟩
  · rintro ⟨i, c⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg k (e.symm_apply_apply ⟨i, x⟩)
  · intro c
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (e.apply_symm_apply z)

/-- A point of an open subset of the points covered by planes is the image of a point of the
plane under a morphism with image in the open subset. -/
theorem exists_hom_plane_mem_range_subset {M : Surface.{u} s} {x : M.planePoints}
    {O : Set M.planePoints} (hO : IsOpen O) (hx : x ∈ O) :
    ∃ φ : plane.{u} s ⟶ M, x ∈ Set.range (planePointsMap φ) ∧
      Set.range (planePointsMap φ) ⊆ O := by
  obtain ⟨φ, y, hy⟩ := mem_planePoints_iff.1 x.2
  have hy' : y ∈ (plane.{u} s).planePoints :=
    mem_planePoints_iff.2 ⟨𝟙 _, y, by rw [Hom.toContinuousMap_id]; rfl⟩
  have hval : ∀ z : plane.{u} s, z ∈ (plane.{u} s).planePoints := fun z =>
    mem_planePoints_iff.2 ⟨𝟙 _, z, by rw [Hom.toContinuousMap_id]; rfl⟩
  let incl : C(plane.{u} s, (plane.{u} s).planePoints) :=
    ⟨fun z => ⟨z, hval z⟩, continuous_id.subtype_mk _⟩
  have hO' : IsOpen (ModelDisk.ofPlane.{u} ⁻¹' (incl ⁻¹' (planePointsMap φ ⁻¹' O))) :=
    ((hO.preimage (planePointsMap φ).continuous).preimage incl.continuous).preimage
      ModelDisk.continuous_ofPlane
  have hyO : ModelDisk.toPlane y ∈ ModelDisk.ofPlane.{u} ⁻¹'
      (incl ⁻¹' (planePointsMap φ ⁻¹' O)) := by
    change planePointsMap φ (incl y) ∈ O
    have h : planePointsMap φ (incl y) = x := Subtype.ext hy
    rw [h]
    exact hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO' _ hyO
  have hr : 0 < ε / 4 := by positivity
  let j : plane.{u} s ⟶ plane.{u} s := planeProdHom s
    (IncreasingMap.arctanBox (ModelDisk.toPlane y 0) hr)
    (IncreasingMap.arctanBox (ModelDisk.toPlane y 1) hr)
  refine ⟨j ≫ φ, ⟨incl (ModelDisk.ofPlane 0), Subtype.ext ?_⟩, ?_⟩
  · change Hom.toContinuousMap (j ≫ φ) (ModelDisk.ofPlane 0) = x.1
    rw [Hom.toContinuousMap_comp]
    change Hom.toContinuousMap φ (Hom.toContinuousMap j (ModelDisk.ofPlane 0)) = x.1
    have h0 : Hom.toContinuousMap j (ModelDisk.ofPlane 0) = y := by
      refine (toContinuousMap_planeProdHom s _ _ _).trans ?_
      refine (congrArg ModelDisk.ofPlane ?_).trans (ModelDisk.ofPlane_toPlane y)
      ext i
      fin_cases i <;> simp [PlaneMap.prod, IncreasingMap.arctanBox, ModelDisk.toPlane_ofPlane] <;>
        rfl
    rw [h0]
    exact hy
  · rintro _ ⟨⟨z, hz⟩, rfl⟩
    rw [planePointsMap_comp]
    have h1 : planePointsMap j ⟨z, hz⟩ = incl (ModelDisk.ofPlane (PlaneMap.prod
        (IncreasingMap.arctanBox (ModelDisk.toPlane y 0) hr)
        (IncreasingMap.arctanBox (ModelDisk.toPlane y 1) hr) (ModelDisk.toPlane z))) :=
      Subtype.ext (toContinuousMap_planeProdHom _ _ _ _)
    rw [h1]
    refine hball ?_
    rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
      Real.sqrt_lt' hε]
    have b0 := IncreasingMap.abs_arctanBox_sub_lt (ModelDisk.toPlane y 0) hr
      (ModelDisk.toPlane z 0)
    have b1 := IncreasingMap.abs_arctanBox_sub_lt (ModelDisk.toPlane y 1) hr
      (ModelDisk.toPlane z 1)
    have b0' := abs_nonneg (IncreasingMap.arctanBox (ModelDisk.toPlane y 0) hr
      (ModelDisk.toPlane z 0) - ModelDisk.toPlane y 0)
    have b1' := abs_nonneg (IncreasingMap.arctanBox (ModelDisk.toPlane y 1) hr
      (ModelDisk.toPlane z 1) - ModelDisk.toPlane y 1)
    change |IncreasingMap.arctanBox (ModelDisk.toPlane y 0) hr (ModelDisk.toPlane z 0) -
        ModelDisk.toPlane y 0| ^ 2 +
      |IncreasingMap.arctanBox (ModelDisk.toPlane y 1) hr (ModelDisk.toPlane z 1) -
        ModelDisk.toPlane y 1| ^ 2 < ε ^ 2
    nlinarith

/-- Finitely many points covered by planes that lie in an open subset of these points lie in
the image of a morphism, with image in this open subset, from a disjoint union of planes, each
of them in the image of a plane of this disjoint union. -/
theorem exists_isDiskUnion_range_subset (b : Bool) {M : Surface.{u} s}
    {O : Set M.planePoints} (hO : IsOpen O) (P : Finset M.planePoints) (hP : ↑P ⊆ O) :
    ∃ (D : Surface.{u} s) (κ : D ⟶ M), D.IsDiskUnion b ∧ (∀ z : D, z ∈ D.planePoints) ∧
      Set.range (planePointsMap κ) ⊆ O ∧
      ∀ x ∈ P, ∃ φ : plane.{u} s ⟶ D, x ∈ Set.range (planePointsMap (φ ≫ κ)) := by
  obtain ⟨U, hU, hUd⟩ := P.finite_toSet.t2_separation
  choose φ hxφ hφ using fun a : Fin P.card =>
    exists_hom_plane_mem_range_subset ((hU (P.equivFin.symm a).1).2.inter hO)
      ⟨(hU (P.equivFin.symm a).1).1, hP (P.equivFin.symm a).2⟩
  obtain ⟨D, inc, hD, hS⟩ := InfinityCat.exists_isDisjointUnion (U := forget.{u} s)
    (continuous_comp.{u} s) (IsDiskUnion b) (exists_empty s b) exists_sum_of_isDiskUnion
    (Fin P.card) (fun _ => plane s)
    (fun _ => IsDiskUnion.of_mem_models (by cases b <;> decide))
  have hval : ∀ z : plane.{u} s, z ∈ (plane.{u} s).planePoints := fun z =>
    mem_planePoints_iff.2 ⟨𝟙 _, z, by rw [Hom.toContinuousMap_id]; rfl⟩
  obtain ⟨κ, hκ⟩ := hS.2.2.2.2 M φ (fun a => Hom.injective (φ a)) (by
    intro a a' hne
    refine Set.disjoint_left.2 ?_
    rintro w ⟨z, rfl⟩ ⟨z', hz'⟩
    have h1 : planePointsMap (φ a) ⟨z, hval z⟩ = planePointsMap (φ a') ⟨z', hval z'⟩ :=
      Subtype.ext hz'.symm
    exact Set.disjoint_left.1 (hUd (P.equivFin.symm a).2 (P.equivFin.symm a').2
        fun h => hne (P.equivFin.symm.injective (Subtype.ext h)))
      ((hφ a ⟨_, rfl⟩).1) (h1 ▸ (hφ a' ⟨_, rfl⟩).1))
  refine ⟨D, κ, hD, fun z => ?_, ?_, fun x hx => ⟨inc (P.equivFin ⟨x, hx⟩), ?_⟩⟩
  · obtain ⟨a, w, hw⟩ := Set.mem_iUnion.1 (hS.2.2.1.symm ▸ Set.mem_univ z)
    exact mem_planePoints_iff.2 ⟨inc a, w, hw⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨a, w, hw⟩ := Set.mem_iUnion.1 (hS.2.2.1.symm ▸ Set.mem_univ z.1)
    have hz : z = planePointsMap (inc a) ⟨w, hval w⟩ := Subtype.ext hw.symm
    rw [hz, ← planePointsMap_comp, hκ a]
    exact (hφ a ⟨_, rfl⟩).2
  · rw [hκ]
    have h := hxφ (P.equivFin ⟨x, hx⟩)
    simpa only [Equiv.symm_apply_apply] using h

end FactorizationHomology.Surface
