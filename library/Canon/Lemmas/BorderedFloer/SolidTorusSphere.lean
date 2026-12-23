/-
The solid torus with a three-sphere beside it, an orientable three-manifold with one torus as
boundary.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusManifold
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.TopManifold.OpenEmbedding
import Canon.Lemmas.TopManifold.OrientationCriterion

/-!
# The solid torus and a sphere

The disjoint union of the solid torus and the three-sphere is a compact orientable three-manifold
whose boundary is the torus of radius two in the solid torus; it is not connected.
-/

open Set Topology Metric AlgebraicTopology
open scoped Manifold

namespace BorderedFloer.SolidTorus

noncomputable section

/-- The three-sphere. -/
abbrev Sphere3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The union is a three-manifold. -/
theorem isTopologicalManifold_sum_sphere :
    TopManifold.IsTopologicalManifold 3 (Space ⊕ Sphere3) := by
  have : SecondCountableTopology Space := isTopologicalManifold_space.1
  have hS : TopManifold.IsTopologicalManifold 3 Sphere3 :=
    TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace
  refine TopManifold.isTopologicalManifold_of_forall_exists_chart fun x => ?_
  rcases x with x | x
  · exact isTopologicalManifold_space.exists_halfSpace_chart_apply IsOpenEmbedding.inl x
  · exact hS.exists_halfSpace_chart_apply IsOpenEmbedding.inr x

/-- Its boundary is the torus of radius two. -/
theorem boundary_sum_sphere :
    TopManifold.boundary 3 (Space ⊕ Sphere3) = Sum.inl '' edge := by
  ext (x | x)
  · rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding IsOpenEmbedding.inl x, boundary_space,
      Sum.inl_injective.mem_set_image]
  · rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding IsOpenEmbedding.inr x,
      TopManifold.boundary_eq_empty_of_chartedSpace]
    simp

/-- Two oriented spaces side by side are oriented. -/
theorem nonempty_rOrientation_sum {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space A] [T2Space B] {n : ℕ} (α : TopManifold.ROrientation ℤ n A)
    (β : TopManifold.ROrientation ℤ n B) : Nonempty (TopManifold.ROrientation ℤ n (A ⊕ B)) := by
  have hl : IsOpenEmbedding (Sum.inl : A → A ⊕ B) := IsOpenEmbedding.inl
  have hr : IsOpenEmbedding (Sum.inr : B → A ⊕ B) := IsOpenEmbedding.inr
  let fam : ∀ p : A ⊕ B, homologyAlong ℤ ({p} : Set (A ⊕ B)) n := fun p =>
    Sum.rec (motive := fun p => homologyAlong ℤ ({p} : Set (A ⊕ B)) n)
      (fun x => (homologyAlong.map ℤ _ hl.continuous hl.injective x n).hom (α.toFun x).val)
      (fun x => (homologyAlong.map ℤ _ hr.continuous hr.injective x n).hom (β.toFun x).val) p
  have hgen : ∀ p, Submodule.span ℤ {fam p} = ⊤ := by
    rintro (x | x)
    · exact (TopManifold.span_singleton_apply_eq_top_iff _
        (homologyAlong.bijective_map ℤ _ hl x n) _).2 (α.toFun x).span_eq_top
    · exact (TopManifold.span_singleton_apply_eq_top_iff _
        (homologyAlong.bijective_map ℤ _ hr x n) _).2 (β.toFun x).span_eq_top
  have hcons : IsLocallyConsistent ℤ n fam := by
    rintro (x | x)
    · exact α.isLocallyConsistent.exists_of_map_eq _ hl (fun _ => rfl) x
    · exact β.isLocallyConsistent.exists_of_map_eq _ hr (fun _ => rfl) x
  obtain ⟨ν, -⟩ := TopManifold.ROrientation.exists_of_isLocallyConsistent fam hgen hcons
  exact ⟨ν⟩

/-- The three-sphere is orientable. -/
theorem nonempty_rOrientation_sphere : Nonempty (TopManifold.ROrientation ℤ 3 Sphere3) := by
  have h : Manifold.IsOrientableB (𝓡 3) Sphere3 := ⟨Manifold.sphereOrientation 3⟩
  simpa [finrank_euclideanSpace_fin] using Manifold.isOrientableB_iff_nonempty_rOrientation.1 h

/-- The union is orientable. -/
theorem nonempty_orientation_sum_sphere :
    Nonempty (TopManifold.Orientation 3 (Space ⊕ Sphere3)) := by
  obtain ⟨α⟩ := nonempty_rOrientation_interior (IsOpenEmbedding.id (X := Space))
  obtain ⟨β⟩ := nonempty_rOrientation_sphere
  obtain ⟨ν⟩ := nonempty_rOrientation_sum α β
  have hl : ∀ x : ↥(TopManifold.manifoldInterior 3 Space),
      Sum.inl x.1 ∈ TopManifold.manifoldInterior 3 (Space ⊕ Sphere3) := fun x {_} h =>
    x.2 ((TopManifold.mem_boundary_iff_of_isOpenEmbedding IsOpenEmbedding.inl x.1).1 h)
  have hr : ∀ x : Sphere3, Sum.inr x ∈ TopManifold.manifoldInterior 3 (Space ⊕ Sphere3) :=
    fun x {_} h => by
      have h' := (TopManifold.mem_boundary_iff_of_isOpenEmbedding IsOpenEmbedding.inr x).1 h
      simp [TopManifold.boundary_eq_empty_of_chartedSpace] at h'
  let k : ↥(TopManifold.manifoldInterior 3 Space) ⊕ Sphere3 →
      ↥(TopManifold.manifoldInterior 3 (Space ⊕ Sphere3)) :=
    Sum.elim (fun x => ⟨Sum.inl x.1, hl x⟩) fun x => ⟨Sum.inr x, hr x⟩
  have hM := isTopologicalManifold_sum_sphere
  have hk : IsOpenEmbedding k := by
    refine IsOpenEmbedding.of_comp _ hM.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal ?_
    have e : Subtype.val ∘ k = Sum.map Subtype.val id := by
      funext x
      rcases x with x | x <;> rfl
    rw [e]
    exact IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_subtype_val.sumMap continuous_id)
      (Subtype.val_injective.sumMap Function.injective_id)
      (isTopologicalManifold_space.isOpen_manifoldInterior.isOpenMap_subtype_val.sumMap
        IsOpenMap.id)
  have hs : Function.Surjective k := by
    rintro ⟨x | x, hx⟩
    · exact ⟨Sum.inl ⟨x, fun {_} h =>
        hx ((TopManifold.mem_boundary_iff_of_isOpenEmbedding IsOpenEmbedding.inl x).2 h)⟩, rfl⟩
    · exact ⟨Sum.inr x, rfl⟩
  let e := hk.isEmbedding.toHomeomorphOfSurjective hs
  have : T3Space (↥(TopManifold.manifoldInterior 3 Space) ⊕ Sphere3) := e.isEmbedding.t3Space
  obtain ⟨ρ, -⟩ := TopManifold.ROrientation.exists_map_eq e.symm e.symm.isOpenEmbedding ν
  exact nonempty_orientation_of_rOrientation hM.exists_chart_manifoldInterior ρ

end

end BorderedFloer.SolidTorus
