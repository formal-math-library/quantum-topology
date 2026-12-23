/-
Topological pairs of pants in a surface.
-/
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Manifold3.HandlebodyInterior
import Canon.Lemmas.Skein.TwicePuncturedPlane
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.Puncture

/-!
# Topological pairs of pants in a surface

An embedded disc with two holes in a Riemann surface has the images of its three circles as
frontier.  Its interior is a component of the complement of these circles, is dense in it and is
a sphere with three punctures.

## Main results

* `FloerAnalysis.MOV.frontier_range_pants`, `FloerAnalysis.MOV.connectedComponentIn_pants`.
* `FloerAnalysis.MOV.isOfType_interior_pants`.
-/

open Set Topology Metric

noncomputable section

namespace FloerAnalysis.MOV

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  {P : C(Manifold3.discWithHoles 2, X)}

omit [T2Space X] in
/-- The points of an embedded disc with holes that are interior in the surface are the images of
those interior in the plane. -/
theorem image_interior_pants (hP : IsEmbedding P) :
    P '' {z | (z : ℂ) ∈ interior (Manifold3.discWithHoles 2)} = interior (range P) := by
  have hX : ∀ x : X, Surface.IsPlanarAt x := fun x =>
    ⟨(chartAt ℂ x).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph,
      mem_chart_source ℂ x⟩
  rw [← Surface.image_isPlanarAt_eq_interior fun x _ => hX x]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hP.toHomeomorph z, (Surface.isPlanarAt_homeomorph_iff hP.toHomeomorph).2
      (Surface.IsPlanarAt.of_mem_interior hz (Surface.isPlanarAt_complex _)), rfl⟩
  · rintro ⟨⟨_, z, rfl⟩, hp, rfl⟩
    refine ⟨z, ?_, rfl⟩
    have hz : Surface.IsPlanarAt z := (Surface.isPlanarAt_homeomorph_iff hP.toHomeomorph).1 hp
    rw [mem_ofPred_eq, ← Surface.image_isPlanarAt_eq_interior fun x _ =>
      Surface.isPlanarAt_complex x]
    exact ⟨z, hz, rfl⟩

omit [ChartedSpace ℂ X] in
theorem isClosed_range_pants : IsClosed (range P) := by
  have : CompactSpace (Manifold3.discWithHoles 2) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_discWithHoles 2)
  exact (isCompact_range P.continuous).isClosed

variable {c : Fin 3 → Circle → X}

/-- The frontier of the pants consists of the three circles. -/
theorem frontier_range_pants (hP : IsEmbedding P)
    (h3 : P '' {z | ‖(z : ℂ)‖ = 3} = range (c 0))
    (h0 : P '' {z | ‖(z : ℂ)‖ = 1 / 4} = range (c 1))
    (h1 : P '' {z | ‖(z : ℂ) - 1‖ = 1 / 4} = range (c 2)) :
    frontier (range P) = ⋃ l, range (c l) := by
  rw [isClosed_range_pants.frontier_eq, ← image_interior_pants hP, ← image_univ,
    ← image_sdiff hP.injective]
  have hz : univ \ {z : Manifold3.discWithHoles 2 | (z : ℂ) ∈ interior (Manifold3.discWithHoles 2)}
      = {z : Manifold3.discWithHoles 2 | ‖(z : ℂ)‖ = 3} ∪
        {z : Manifold3.discWithHoles 2 | ‖(z : ℂ)‖ = 1 / 4} ∪
        {z : Manifold3.discWithHoles 2 | ‖(z : ℂ) - 1‖ = 1 / 4} := by
    ext z
    have h : (z : ℂ) ∉ interior (Manifold3.discWithHoles 2) ↔
        (z : ℂ) ∈ frontier (Manifold3.discWithHoles 2) := by
      rw [(Manifold3.isClosed_discWithHoles 2).frontier_eq]
      exact ⟨fun h => ⟨z.2, h⟩, fun h => h.2⟩
    simp only [mem_sdiff, mem_univ, true_and, mem_ofPred_eq, mem_union, h,
      Manifold3.frontier_discWithHoles]
    constructor
    · rintro ⟨-, h | ⟨k, hk, h⟩⟩
      · exact Or.inl (Or.inl (by norm_num at h ⊢; exact h))
      · interval_cases k
        · exact Or.inl (Or.inr (by simpa using h))
        · exact Or.inr (by simpa using h)
    · rintro ((h | h) | h)
      · exact ⟨z.2, Or.inl (by norm_num; exact h)⟩
      · exact ⟨z.2, Or.inr ⟨0, two_pos, by simpa using h⟩⟩
      · exact ⟨z.2, Or.inr ⟨1, one_lt_two, by simpa using h⟩⟩
  rw [hz, image_union, image_union, h3, h0, h1]
  ext x
  simp [Fin.exists_fin_succ, or_assoc]

omit [T2Space X] in
/-- The interior of the pants is dense in them. -/
theorem range_pants_subset_closure_interior (hP : IsEmbedding P) :
    range P ⊆ closure (interior (range P)) := by
  rw [← image_interior_pants hP]
  rintro _ ⟨z, rfl⟩
  refine image_closure_subset_closure_image P.continuous (mem_image_of_mem P ?_)
  rw [closure_subtype]
  convert (Manifold3.closure_interior_discWithHoles 2).symm.subset z.2 using 2
  ext w
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hw => ⟨⟨w, interior_subset hw⟩, hw, rfl⟩⟩

omit [T2Space X] in
/-- The interior of the pants is a sphere with three punctures. -/
theorem isOfType_interior_pants (hP : IsEmbedding P) :
    Surface.IsOfType ↥(interior (range P)) 0 0 3 := by
  obtain ⟨e⟩ := Skein.TwicePuncturedPlane.nonempty_homeomorph_punctured
  have hsub : interior (Manifold3.discWithHoles 2) ⊆ Manifold3.discWithHoles 2 := interior_subset
  let e₂ : interior (Manifold3.discWithHoles 2) ≃ₜ
      {z : Manifold3.discWithHoles 2 | (z : ℂ) ∈ interior (Manifold3.discWithHoles 2)} :=
    { toFun := fun z => ⟨⟨z, hsub z.2⟩, z.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₃ : {z : Manifold3.discWithHoles 2 | (z : ℂ) ∈ interior (Manifold3.discWithHoles 2)} ≃ₜ
      P '' {z | (z : ℂ) ∈ interior (Manifold3.discWithHoles 2)} := hP.homeomorphImage _
  have hset : {z : ℂ | z ∉ ({0, 1} : Finset ℂ)} = {0}ᶜ ∩ {1}ᶜ := by
    ext z
    simp [not_or]
  have hcard : 1 + ({0, 1} : Finset ℂ).card = 3 := by simp
  exact hcard ▸ (Surface.isOfType_complex.compl_finset ({0, 1} : Finset ℂ)).of_homeomorph
    ((Homeomorph.setCongr hset).trans
      ((e.trans e₂).trans (e₃.trans (Homeomorph.setCongr (image_interior_pants hP)))))

omit [T2Space X] in
/-- The interior of the pants is connected. -/
theorem isPreconnected_interior_pants (hP : IsEmbedding P) :
    IsPreconnected (interior (range P)) := by
  have := (isOfType_interior_pants hP).connectedSpace
  exact isPreconnected_iff_preconnectedSpace.2 inferInstance

/-- The interior of the pants is a component of the complement of the three circles. -/
theorem connectedComponentIn_pants (hP : IsEmbedding P)
    (h3 : P '' {z | ‖(z : ℂ)‖ = 3} = range (c 0))
    (h0 : P '' {z | ‖(z : ℂ)‖ = 1 / 4} = range (c 1))
    (h1 : P '' {z | ‖(z : ℂ) - 1‖ = 1 / 4} = range (c 2)) {x : X}
    (hx : x ∈ interior (range P)) :
    connectedComponentIn (⋃ l, range (c l))ᶜ x = interior (range P) := by
  have hf := frontier_range_pants hP h3 h0 h1
  have hsub : interior (range P) ⊆ (⋃ l, range (c l))ᶜ := fun y hy hy' => by
    rw [← hf] at hy'
    exact hy'.2 hy
  refine Subset.antisymm ?_
    ((isPreconnected_interior_pants hP).subset_connectedComponentIn hx hsub)
  refine (isPreconnected_connectedComponentIn).subset_left_of_subset_union isOpen_interior
    isClosed_range_pants.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
    (fun y hy => ?_) ⟨x, mem_connectedComponentIn (hsub hx), hx⟩
  by_cases hyr : y ∈ range P
  · refine Or.inl (by_contra fun hyi => connectedComponentIn_subset _ _ hy ?_)
    rw [← hf, isClosed_range_pants.frontier_eq]
    exact ⟨hyr, hyi⟩
  · exact Or.inr hyr

end FloerAnalysis.MOV
