/-
Polyhedra with an oriented triangulation.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SubdivisionExtension
import Canon.Lemmas.HandleCalculus.Collapse.Image
import Canon.Lemmas.Topology.PiecewiseLinear.EuclideanOrientation
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeCut

/-!
# Orientable polyhedra

## Main definitions

* `FurtherTheorems.ShadowExistence.HasOrientation`: orientable polyhedra.

## Main results

* `FurtherTheorems.ShadowExistence.hasOrientation_of_bijOn`: polyhedral balls are orientable.
* `FurtherTheorems.ShadowExistence.hasOrientation_image`: images under affine embeddings.
-/

open Set Geometry Geometry.SimplicialComplex Canon HandleCalculus

noncomputable section

namespace FurtherTheorems.ShadowExistence

/-- The orientation of a complex that is carried to an oriented one. -/
theorem nonempty_orientation_of_image {E F : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    [AddCommGroup F] [Module ℝ F] [DecidableEq F] {n : ℕ} {T : SimplicialComplex ℝ E}
    {T' : SimplicialComplex ℝ F} {f : E → F} (hf : InjOn f T.space)
    (hT : T'.faces = Finset.image f '' T.faces) (o : T'.Orientation n) :
    Nonempty (T.Orientation n) := by
  classical
  have hmem : ∀ {k : ℕ} {v : Fin k → E}, Finset.univ.image v ∈ T.faces → ∀ i, v i ∈ T.space :=
    fun hv i => T.convexHull_subset_space hv
      (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have himg : ∀ {k : ℕ} {v : Fin k → E}, Finset.univ.image v ∈ T.faces →
      Finset.univ.image (f ∘ v) ∈ T'.faces := fun hv => by
    rw [hT, ← Finset.image_image]
    exact mem_image_of_mem _ hv
  have hord : ∀ {v : Fin (n + 1) → E}, T.IsOrderedFace v → T'.IsOrderedFace (f ∘ v) := fun hv =>
    ⟨fun i j h => hv.1 (hf (hmem hv.2 i) (hmem hv.2 j) h), himg hv.2⟩
  exact ⟨
    { toFun := fun v => if T.IsOrderedFace v then o.toFun (f ∘ v) else 0
      toFun_eq_zero := fun v hv => if_neg hv
      toFun_eq_one_or := fun v hv => by
        rw [if_pos hv]
        exact o.toFun_eq_one_or _ (hord hv)
      toFun_comp_perm := fun v π => by
        have hiff : T.IsOrderedFace (v ∘ π) ↔ T.IsOrderedFace v := by
          unfold IsOrderedFace
          rw [π.injective_comp, ← Finset.image_image, Finset.image_univ_equiv]
        by_cases hv : T.IsOrderedFace v
        · rw [if_pos hv, if_pos (hiff.2 hv)]
          exact o.toFun_comp_perm (f ∘ v) π
        · rw [if_neg hv, if_neg (hiff.not.2 hv), mul_zero]
      opposite := fun a b g hab hg ha hb => by
        rw [if_pos ha, if_pos hb]
        have ha' := hord ha
        have hb' := hord hb
        rw [Fin.comp_cons] at ha' hb' ⊢
        rw [Fin.comp_cons]
        exact o.opposite _ _ _ (fun h => hab (hf (hmem ha.2 0) (hmem hb.2 0) h)) (himg hg) ha'
          hb' }⟩

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]

/-- A polyhedron has a finite triangulation with an orientation of the 4-simplices. -/
def HasOrientation (A : Set E) : Prop :=
  ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = A ∧ Nonempty (K.Orientation 4)

/-- A polyhedral 4-ball is orientable. -/
theorem hasOrientation_of_bijOn [FiniteDimensional ℝ E] {A : Set E} (hA : IsCompactPolyhedron A)
    {f : E → Fin 4 → ℝ} (hf : IsPiecewiseAffineBijOn f A (Icc (-1) 1)) : HasOrientation A := by
  obtain ⟨K, hK, rfl⟩ := hA
  obtain ⟨K', hK', h'⟩ := isCompactPolyhedron_Icc (-1 : Fin 4 → ℝ) 1
  rw [← h'] at hf
  obtain ⟨T, T', hT, -, hsub, -, hfaces, -⟩ := GluingSpines.exists_common_subdivisions hK hK' hf
  exact ⟨T, hT, hsub.space_eq, nonempty_orientation_of_image (hsub.space_eq ▸ hf.bijOn.injOn) hfaces
    (euclideanOrientation T')⟩

/-- An affine embedding with an affine left inverse keeps orientability. -/
theorem hasOrientation_image {P : Set E} {f : E →ᴬ[ℝ] F} {g : F →ᴬ[ℝ] E} (h : ∀ v, g (f v) = v)
    (hP : HasOrientation P) : HasOrientation (f '' P) := by
  obtain ⟨K, hK, rfl, ⟨ω⟩⟩ := hP
  have hf : Function.Injective f := Function.LeftInverse.injective h
  obtain ⟨img, himg, -⟩ := exists_imageComplex K f hf.injOn fun _ _ => ⟨f, fun _ _ => rfl⟩
  obtain ⟨hfaces, hs⟩ := himg K subset_rfl
  refine ⟨img K, hfaces ▸ hK.image _, hs, nonempty_orientation_of_image (f := g) ?_ ?_ ω⟩
  · rw [hs]
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ e
    rw [h, h] at e
    rw [e]
  · rw [hfaces, image_image]
    simp [Finset.image_image, Function.comp_def, h]

end FurtherTheorems.ShadowExistence
