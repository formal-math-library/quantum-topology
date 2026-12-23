import Canon.Bridge.Proofs.PiecewiseLinear.Ends.FlipSetup

/-!
# Functions on the vertices of a connected union of faces

A function on the vertices which is constant on each face of a preconnected union of faces is
constant; the space of a cone is such a union.

* `Canon.Ends.exists_face_ne`: a function that is not constant changes on some face.
* `Canon.Ends.IsConeOnSurface.isPreconnected_space`: the cone.
-/

open Set Geometry

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K₀ K : SimplicialComplex ℝ E} {v : E}

/-- A function with two values on the vertices in a preconnected union of faces takes two values
on one of these faces. -/
theorem exists_face_ne {β : Type*} {A : Set E} (hK : K.faces.Finite) (hA : IsPreconnected A)
    (hcell : IsCellUnion K A) {f : E → β} {a b : E} (ha : {a} ∈ K.faces) (haA : a ∈ A)
    (hb : {b} ∈ K.faces) (hbA : b ∈ A) (hne : f a ≠ f b) :
    ∃ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ A ∧ ∃ x ∈ s, ∃ y ∈ s, f x = f a ∧ f y ≠ f a := by
  classical
  by_contra hno
  push Not at hno
  let F : Prop → Set E := fun p ↦ ⋃ s ∈ {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ A ∧
    ∀ x ∈ s, (f x = f a ↔ p)}, convexHull ℝ (s : Set E)
  have hcl : ∀ p, IsClosed (F p) := fun p ↦
    (hK.sep _).isClosed_biUnion fun s _ ↦ s.finite_toSet.isClosed_convexHull ℝ
  have hcov : A ⊆ F True ∪ F False := fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K (hcell.subset hx)
    have hsA := hcell.convexHull_subset s hs ⟨x, hxs, hx⟩
    have hxs' := openFace_subset_convexHull s hxs
    by_cases h : ∃ y ∈ s, f y = f a
    · obtain ⟨y, hy, hya⟩ := h
      exact .inl (mem_biUnion (show s ∈ {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ A ∧
        ∀ x ∈ s, (f x = f a ↔ True)} from
          ⟨hs, hsA, fun z hz ↦ iff_true_intro (hno s hs hsA y hy z hz hya)⟩) hxs')
    · push Not at h
      exact .inr (mem_biUnion (show s ∈ {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ A ∧
        ∀ x ∈ s, (f x = f a ↔ False)} from
          ⟨hs, hsA, fun z hz ↦ iff_false_intro (h z hz)⟩) hxs')
  have hvert : ∀ {w p}, {w} ∈ K.faces → w ∈ F p → (f w = f a ↔ p) := fun {w p} hw h ↦ by
    obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 h
    exact hs.2.2 w (Finset.singleton_subset_iff.1
      (face_subset_of_mem hw hs.1 (by rw [openFace_singleton]; rfl) hws))
  have haT : a ∈ F True := (hcov haA).resolve_right fun h ↦ (hvert ha h).1 rfl
  have hbF : b ∈ F False := (hcov hbA).resolve_left fun h ↦ hne ((hvert hb h).2 trivial).symm
  obtain ⟨x, -, hxT, hxF⟩ := isPreconnected_closed_iff.1 hA _ _ (hcl _) (hcl _) hcov
    ⟨a, haA, haT⟩ ⟨b, hbA, hbF⟩
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hxT
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hxF
  obtain ⟨r, hr, hxr⟩ := exists_face_mem_openFace K (K.convexHull_subset_space hs.1 hxs)
  obtain ⟨y, hy⟩ := K.nonempty_of_mem_faces hr
  exact (ht.2.2 y (face_subset_of_mem hr ht.1 hxr hxt hy)).1
    ((hs.2.2 y (face_subset_of_mem hr hs.1 hxr hxs hy)).2 trivial)

/-- The whole space is a union of faces. -/
theorem isCellUnion_space (K : SimplicialComplex ℝ E) : IsCellUnion K K.space :=
  ⟨subset_rfl, fun _ hs _ ↦ K.convexHull_subset_space hs⟩

variable [DecidableEq E]

/-- A cone is connected. -/
theorem IsConeOnSurface.isPreconnected_space (hK₀ : IsConeOnSurface K₀ v) :
    IsPreconnected K₀.space := by
  have : K₀.space = ⋃₀ ((fun s : Finset E ↦ convexHull ℝ (s : Set E)) ''
      {s ∈ K₀.faces | v ∈ s}) := by
    refine Subset.antisymm (fun x hx ↦ ?_) (sUnion_subset ?_)
    · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
      exact ⟨_, ⟨insert v s, ⟨hK₀.insert_mem s hs, Finset.mem_insert_self v s⟩, rfl⟩,
        convexHull_mono (Finset.coe_subset.2 (Finset.subset_insert v s)) hxs⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact K₀.convexHull_subset_space hs.1
  rw [this]
  refine isPreconnected_sUnion v _ ?_ ?_ <;> rintro _ ⟨s, hs, rfl⟩
  · exact subset_convexHull ℝ _ hs.2
  · exact (convex_convexHull ℝ _).isPreconnected

end Canon.Ends
