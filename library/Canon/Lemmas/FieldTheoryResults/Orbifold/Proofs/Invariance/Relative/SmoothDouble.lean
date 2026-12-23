/-
The smooth structure of a mixed double.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.TopManifold.DoubleOrientationExists
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.MixedDouble
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.SeamFunction
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.SidedCoordinates

/-!
# A mixed double as a smooth manifold

Two triangulations of a 3-manifold that agree on its boundary glue to a closed 3-manifold.  It
has a smooth structure in which the glued complex is piecewise of class `C¹`, the seam being the
regular zero level of a smooth function with the signs of the height, and it is orientable when
the interior of the manifold is.

## Main results

* `FieldTheoryResults.Orbifold.MixedDouble.exists_smoothStructure`: the smooth structure.
-/

open Set Function Topology AbstractSimplicialComplex TriangulationB
open Geometry (SimplicialComplex)
open Manifold3
open Canon (manifoldBoundary IsTopologicalManifoldWithBoundary IsC1Triangulation)
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold.MixedDouble

variable {X : Type} [TopologicalSpace X] {T S : TriangulationB X} {B : Set X}
  {D : BoundaryMatch T S B} (A : MixedDouble D)

/-- The two copies of the space glued along the subset. -/
theorem isGlued :
    IsClosedEmbedding (A.fstPoint ∘ T.toHomeomorph.symm) ∧
      IsClosedEmbedding (A.sndPoint ∘ S.toHomeomorph.symm) ∧
      range (A.fstPoint ∘ T.toHomeomorph.symm) ∪ range (A.sndPoint ∘ S.toHomeomorph.symm) =
        univ := by
  refine ⟨A.isClosedEmbedding_fstPoint.comp T.toHomeomorph.symm.isClosedEmbedding,
    A.isClosedEmbedding_sndPoint.comp S.toHomeomorph.symm.isClosedEmbedding, ?_⟩
  simp only [EquivLike.range_comp]
  exact eq_univ_of_forall A.mem_range_or

/-- The part of height at most zero is the space, with the boundary at height zero. -/
theorem negPart (hX : IsTopologicalManifoldWithBoundary 3 X) (hB : B = manifoldBoundary 3 X) :
    IsTopologicalManifoldWithBoundary 3
        (A.geometricComplex.space ∩ {x | A.heightFun x ≤ 0} : Set (Fin A.card → ℝ)) ∧
      ∀ x : (A.geometricComplex.space ∩ {x | A.heightFun x ≤ 0} : Set (Fin A.card → ℝ)),
        x ∈ manifoldBoundary 3
            (A.geometricComplex.space ∩ {x | A.heightFun x ≤ 0} : Set (Fin A.card → ℝ)) ↔
          A.heightFun x = 0 := by
  have hemb : IsEmbedding (fun x => (A.fstPoint (T.toHomeomorph.symm x) : Fin A.card → ℝ)) :=
    IsEmbedding.subtypeVal.comp A.isGlued.1.isEmbedding
  have hrange : range (fun x => (A.fstPoint (T.toHomeomorph.symm x) : Fin A.card → ℝ)) =
      A.geometricComplex.space ∩ {x | A.heightFun x ≤ 0} := by
    rw [A.space_geometricComplex]
    refine subset_antisymm (range_subset_iff.2 fun x =>
      ⟨(A.fstPoint _).2, (A.heightFun_fstPoint _).1⟩) fun x hx => ?_
    obtain ⟨y, hy⟩ : (⟨x, hx.1⟩ : A.Space) ∈ range A.fstPoint := A.range_fstPoint ▸ hx.2
    exact ⟨T.toHomeomorph y, by simpa using congrArg Subtype.val hy⟩
  set h := hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)
  refine ⟨hX.of_homeomorph h, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := h.surjective x
  rw [← Canon.image_manifoldBoundary h, h.injective.mem_set_image, ← hB]
  show z ∈ B ↔ A.heightFun (A.fstPoint (T.toHomeomorph.symm z)).1 = 0
  rw [(A.heightFun_fstPoint _).2, T.toHomeomorph.apply_symm_apply]

/-- The part of height at least zero is the space, with the boundary at height zero. -/
theorem posPart (hX : IsTopologicalManifoldWithBoundary 3 X) (hB : B = manifoldBoundary 3 X) :
    IsTopologicalManifoldWithBoundary 3
        (A.geometricComplex.space ∩ {x | 0 ≤ A.heightFun x} : Set (Fin A.card → ℝ)) ∧
      ∀ x : (A.geometricComplex.space ∩ {x | 0 ≤ A.heightFun x} : Set (Fin A.card → ℝ)),
        x ∈ manifoldBoundary 3
            (A.geometricComplex.space ∩ {x | 0 ≤ A.heightFun x} : Set (Fin A.card → ℝ)) ↔
          A.heightFun x = 0 := by
  have hemb : IsEmbedding (fun x => (A.sndPoint (S.toHomeomorph.symm x) : Fin A.card → ℝ)) :=
    IsEmbedding.subtypeVal.comp A.isGlued.2.1.isEmbedding
  have hrange : range (fun x => (A.sndPoint (S.toHomeomorph.symm x) : Fin A.card → ℝ)) =
      A.geometricComplex.space ∩ {x | 0 ≤ A.heightFun x} := by
    rw [A.space_geometricComplex]
    refine subset_antisymm (range_subset_iff.2 fun x =>
      ⟨(A.sndPoint _).2, (A.heightFun_sndPoint _).1⟩) fun x hx => ?_
    obtain ⟨y, hy⟩ : (⟨x, hx.1⟩ : A.Space) ∈ range A.sndPoint := A.range_sndPoint ▸ hx.2
    exact ⟨S.toHomeomorph y, by simpa using congrArg Subtype.val hy⟩
  set h := hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)
  refine ⟨hX.of_homeomorph h, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := h.surjective x
  rw [← Canon.image_manifoldBoundary h, h.injective.mem_set_image, ← hB]
  show z ∈ B ↔ A.heightFun (A.sndPoint (S.toHomeomorph.symm z)).1 = 0
  rw [(A.heightFun_sndPoint _).2, S.toHomeomorph.apply_symm_apply]

/-- **The smooth structure of a mixed double.**  The glued space of two triangulations of a
3-manifold with oriented interior, equal on the boundary, is an orientable smooth manifold in
which the glued complex is of class `C¹` on a subdivision and the seam is the regular zero level
of a smooth function with the signs of the height. -/
theorem exists_smoothStructure [Nonempty X] (hX : IsTopologicalManifoldWithBoundary 3 X)
    (hB : B = manifoldBoundary 3 X)
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 X)ᶜ)
    {f : (Fin A.card → ℝ) → A.Space} (hf : ∀ x : A.Space, f x = x) :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) A.Space,
      letI := cs
      ∃ _ : IsManifold (𝓡 3) ∞ A.Space,
        Nonempty (Canon.ManifoldOrientation (𝓡 3) A.Space) ∧
          IsC1Triangulation (IsManifold.maximalAtlas (𝓡 3) ∞ A.Space) A.geometricComplex f ∧
          ∃ g : A.Space → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
            (∀ p, SignType.sign (g p) = SignType.sign (A.heightFun p.1)) ∧
            ∀ p, g p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g p ≠ 0 := by
  classical
  have := hX.t2Space
  have : CompactSpace T.complex.stdRealization := T.complex.compactSpace_realization
  have : CompactSpace X := T.toHomeomorph.compactSpace
  obtain ⟨h₁, h₂, hc⟩ := A.isGlued
  have hbd : TopManifold.boundary 3 X = B :=
    (TopManifold.boundary_eq_other_of_other hX).trans hB.symm
  have hj : ∀ x y, (A.fstPoint ∘ T.toHomeomorph.symm) x = (A.sndPoint ∘ S.toHomeomorph.symm) y ↔
      x = y ∧ x ∈ TopManifold.boundary 3 X := fun x y => hbd ▸ A.fst_eq_snd_iff
  choose χ hχ using TopManifold.exists_chart_of_glued hX.exists_chart h₁ h₂ hc hj
  let c₀ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) A.Space :=
    { atlas := range χ
      chartAt := χ
      mem_chart_source := hχ
      chart_mem_atlas := mem_range_self }
  obtain ⟨ν, -⟩ := TopManifold.ROrientation.exists_of_glued hX.exists_chart h₁ h₂ hc hj
    (h₁.continuous.comp continuous_subtype_val) (h₁.injective.comp Subtype.val_injective)
    (h₂.continuous.comp continuous_subtype_val) (h₂.injective.comp Subtype.val_injective) μ
  set K := A.geometricComplex
  set η := A.heightFun
  have hK : K.space = A.complex.stdRealization := A.space_geometricComplex
  have hbij : BijOn f K.space univ := by
    rw [hK]
    exact ⟨mapsTo_univ _ _, fun a ha b hb h => congrArg Subtype.val
      (((hf ⟨a, ha⟩).symm.trans h).trans (hf ⟨b, hb⟩)), fun p _ => ⟨p.1, p.2, hf p⟩⟩
  have hcont : ∀ s ∈ K.faces, ContinuousOn f (convexHull ℝ (s : Set (Fin A.card → ℝ))) := by
    intro s hs
    refine ContinuousOn.mono ?_ ((K.convexHull_subset_space hs).trans hK.subset)
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_id.congr fun x => (hf x).symm
  obtain ⟨R, W, P, hR, hWf, hWw, hP, hsign⟩ := Manifold3.exists_vertexMaps_wall
    A.finite_faces_geometricComplex hbij hcont η A.heightFun_oneSided
    (A.posPart hX hB).1 (A.negPart hX hB).1 (A.posPart hX hB).2 (A.negPart hX hB).2
  obtain ⟨cs, hcs, -, hchart⟩ := P.exists_smoothStructure fun u => SignType.sign (η u)
  clear c₀
  let := cs
  have : IsManifold (𝓡 3) 1 A.Space := IsManifold.of_le (n := ∞) (by simp)
  have hheight : ∀ p : A.Space,
      SignType.sign (W.height (fun u => SignType.sign (η u)) p) = SignType.sign (η p.1) :=
    fun p => by
      have h := hsign p.1 (hK.symm ▸ p.2)
      rwa [hf] at h
  refine ⟨cs, hcs, ?_, ⟨hbij, hcont, fun C _ => A.finite_faces_geometricComplex.subset
    fun s hs => hs.1, fun s hs => ?_⟩, ?_⟩
  · have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    obtain ⟨o⟩ := (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡 3) (M := A.Space)).2
      (show Nonempty (TopManifold.ROrientation ℤ
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) A.Space) by rw [h3]; exact ⟨ν⟩)
    exact ⟨o.toOther⟩
  · refine ⟨{σ ∈ R.faces | convexHull ℝ (σ : Set (Fin A.card → ℝ)) ⊆
      convexHull ℝ (s : Set (Fin A.card → ℝ))}, hR.2.2 s hs, fun x hx => ?_,
      fun σ hσ => ⟨(subset_convexHull ℝ _).trans hσ.2, ?_⟩⟩
    · obtain ⟨σ, hσ, hxσ⟩ :=
        Canon.exists_face_mem_openFace R (hR.1.symm ▸ K.convexHull_subset_space hs hx)
      obtain ⟨r, hr, hσr⟩ := hR.2.1 σ hσ
      exact mem_iUnion₂.2 ⟨σ, ⟨hσ, Canon.convexHull_subset_of_openFace_mem hr hs
        ((subset_convexHull ℝ _).trans hσr) hxσ hx⟩, Canon.openFace_subset_convexHull σ hxσ⟩
    obtain ⟨hσ, hσs⟩ := hσ
    exact Manifold3.isRegularOn_of_regularCharts P hWf hWw
      (fun p => (hchart p).imp fun φ h => ⟨h.1, h.2.1, h.2.2.1⟩) hσ ((hcont s hs).mono hσs)
  · refine Manifold3.exists_contMDiff_sign_eq
      (η.continuous.comp continuous_subtype_val) fun p hp => ?_
    obtain ⟨φ, hφ, hpφ, -, hφsign⟩ := hchart p
    refine ⟨φ, IsManifold.subset_maximalAtlas hφ, hpφ, fun q hq => ?_⟩
    refine (hφsign hP ?_ q hq).trans (hheight q)
    exact sign_eq_zero_iff.1 ((hheight p).trans (by rw [show η p.1 = 0 from hp, sign_zero]))

end FieldTheoryResults.Orbifold.MixedDouble
