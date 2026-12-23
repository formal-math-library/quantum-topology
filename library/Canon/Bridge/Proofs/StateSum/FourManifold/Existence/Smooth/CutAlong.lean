import Canon.Bridge.Proofs.PL.FaceHull

/-!
# Complexes cut along a set

A complex with a map into a space is cut along a set when the preimage of the set is made of
faces. This passes to the complexes whose faces lie in the faces of the given one, and holds for
the cells of affine functions where the set is a half-space of one of them.

## Main definitions

* `Canon.IsCutAlong`
-/

open Set Geometry

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
  {K K' : SimplicialComplex ℝ E} {h h' : E → M} {S : Set M}

/-- Each point of the complex which the map sends into the set lies in a face sent into it. -/
def IsCutAlong (K : SimplicialComplex ℝ E) (h : E → M) (S : Set M) : Prop :=
  ∀ x ∈ K.space, h x ∈ S → ∃ t ∈ K.faces, x ∈ convexHull ℝ (t : Set E) ∧
    MapsTo h (convexHull ℝ (t : Set E)) S

namespace IsCutAlong

/-- Being cut depends only on the values on the space. -/
theorem congr (hK : IsCutAlong K h S) (heq : EqOn h' h K.space) : IsCutAlong K h' S := by
  intro x hx hxS
  obtain ⟨t, ht, hxt, htS⟩ := hK x hx (heq hx ▸ hxS)
  exact ⟨t, ht, hxt, htS.congr fun y hy ↦ (heq (K.convexHull_subset_space ht hy)).symm⟩

/-- A complex each face of which lies in a face of a cut one is cut. -/
theorem of_exists_face (hK : IsCutAlong K h S)
    (hface : ∀ s ∈ K'.faces, ∃ t ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E)) :
    IsCutAlong K' h S := by
  intro x hx hxS
  obtain ⟨u, hu, hxu⟩ := exists_face_mem_openFace K' hx
  obtain ⟨r, hr, hur⟩ := hface u hu
  obtain ⟨t, ht, hxt, htS⟩ := hK x (K.convexHull_subset_space hr
    (convexHull_min hur (convex_convexHull ℝ _) (openFace_subset_convexHull u hxu))) hxS
  exact ⟨u, hu, openFace_subset_convexHull u hxu,
    htS.mono_left (convexHull_subset_of_openFace_mem hr ht hur hxu hxt)⟩

/-- After a map which keeps the set, and whose inverse does, the complex is still cut. -/
theorem comp {Ψ : M → M} (hK : IsCutAlong K h S) (hΨ : MapsTo Ψ S S)
    (hΨ' : ∀ p, Ψ p ∈ S → p ∈ S) : IsCutAlong K (Ψ ∘ h) S := fun x hx hxS ↦ by
  obtain ⟨t, ht, hxt, htS⟩ := hK x hx (hΨ' _ hxS)
  exact ⟨t, ht, hxt, hΨ.comp htS⟩

end IsCutAlong

end Canon
