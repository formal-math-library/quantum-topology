/-
Triangulations of a closed 3-manifold have a common subdivision up to a homotopy.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Closed.Smoothing
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Carried
import Canon.Lemmas.Triangulation.Proofs.LinearSubdivision

/-!
# Common subdivisions in a closed 3-manifold

Of two triangulations of a closed topological 3-manifold the first has a linear subdivision which a
homeomorphism homotopic to the identity carries onto a linear subdivision of the second.  A
triangulation gives a smooth structure in which it is of class `C¹`, so the theorems of Moise and
Whitehead apply; the piecewise linear homeomorphism they give is linear on the simplices of
subdivisions.
This is the closed case of the invariance of torsions.

## Main result

* `SpineCalculus.exists_common_subdivision_homotopic`: the common subdivision.
-/

open Set
open scoped Manifold ContDiff

universe u

noncomputable section

namespace SpineCalculus

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **A common subdivision of two triangulations of a closed 3-manifold.**  A triangulation `A`
subdivides `T` linearly, and a homeomorphism homotopic to the identity carries it to a
triangulation that subdivides `T'` linearly. -/
theorem exists_common_subdivision_homotopic (T T' : TriangulationB M) :
    ∃ (A : TriangulationB M) (h : M ≃ₜ M),
      (h : C(M, M)).Homotopic (ContinuousMap.id M) ∧ IsLinearSubdivision T A ∧
      IsLinearSubdivision T' (TriangulationB.ofHomeomorph A.complex (A.toHomeomorph.trans h)) := by
  classical
  let T₁ : Canon.Triangulation M := ⟨T.numVertices, T.complex, T.toHomeomorph⟩
  have hsp₁ : T₁.geometricComplex.space = T.complex.stdRealization := T₁.space_geometricComplex
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨T, Homeomorph.refl M, .refl _, fun y => hM.elim (T.toHomeomorph y),
      fun y => hM.elim (T.toHomeomorph y)⟩
  -- a smooth structure in which the first triangulation is of class `C¹`
  obtain ⟨cs, hcs⟩ : ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M,
      letI := cs
      IsManifold (𝓡 3) ∞ M := by
    let f : (Fin T.numVertices → ℝ) → M := fun y =>
      if hy : y ∈ T.complex.stdRealization then T.toHomeomorph ⟨y, hy⟩
      else Classical.arbitrary M
    have hf : ∀ y : T.complex.stdRealization, f y = T.toHomeomorph y := fun y => dif_pos y.2
    have hbij : BijOn f T₁.geometricComplex.space univ := by
      rw [hsp₁]
      exact ⟨mapsTo_univ _ _, fun a ha b hb h => by
        rw [hf ⟨a, ha⟩, hf ⟨b, hb⟩] at h
        exact congrArg Subtype.val (T.toHomeomorph.injective h),
        fun q _ => ⟨_, (T.toHomeomorph.symm q).2,
          (hf _).trans (T.toHomeomorph.apply_symm_apply q)⟩⟩
    have hcont : ∀ s ∈ T₁.geometricComplex.faces,
        ContinuousOn f (convexHull ℝ (s : Set (Fin T.numVertices → ℝ))) := fun s hs => by
      refine ContinuousOn.mono ?_
        ((T₁.geometricComplex.convexHull_subset_space hs).trans hsp₁.subset)
      rw [continuousOn_iff_continuous_domRestrict]
      exact T.toHomeomorph.continuous.congr fun y => (hf y).symm
    obtain ⟨cs, hcs, -⟩ := Manifold3.exists_smoothStructure_isC1Triangulation hbij hcont
      fun _ _ => T₁.finite_faces_geometricComplex.subset fun s hs => hs.1
    exact ⟨cs, hcs⟩
  obtain ⟨g, c, hcg, hH⟩ :=
    @TriangulationB.exists_plHomeomorph_homotopic M _ _ _ cs hcs T T'
  obtain ⟨A, p, hA⟩ := T.exists_subdivision_linear g.isPiecewiseAffineOn
  -- the homeomorphism of the realisations
  let d : T'.complex.stdRealization → T.complex.stdRealization := fun y =>
    ⟨g.invFun y, g.mapsTo_inv y.2⟩
  have hd : Continuous d :=
    (g.isPiecewiseAffineOn_inv.1.comp_continuous continuous_subtype_val fun y => y.2).subtype_mk _
  let G : T.complex.stdRealization ≃ₜ T'.complex.stdRealization :=
    { toFun := c
      invFun := d
      left_inv := fun y => Subtype.ext (by
        show g.invFun _ = _
        rw [hcg]
        exact g.leftInvOn y.2)
      right_inv := fun y => Subtype.ext (by rw [hcg]; exact g.rightInvOn y.2)
      continuous_toFun := c.continuous
      continuous_invFun := hd }
  let h : M ≃ₜ M := (T.toHomeomorph.symm.trans G).trans T'.toHomeomorph
  have hcA : ∀ y : A.complex.stdRealization, Singular.coords T (A.toHomeomorph y) =
      ∑ i, (y : Fin A.numVertices → ℝ) i • p i := fun y => (hA y).1
  have hvert : ∀ i, Singular.coords T (A.vertex i) = p i := fun i => by
    rw [TriangulationB.vertex, hcA, AbstractSimplicialComplex.coe_vertex]
    simp [Pi.single_apply]
  have hcG : ∀ x, Singular.coords T' (h x) = g.toFun (Singular.coords T x) := fun x => by
    show ((T'.toHomeomorph.symm (T'.toHomeomorph (G (T.toHomeomorph.symm x))) :
      T'.complex.stdRealization) : Fin T'.numVertices → ℝ) = _
    rw [Homeomorph.symm_apply_apply]
    exact hcg _
  refine ⟨A, h, ?_, fun y => ?_, fun y => ?_⟩
  · have := hH.symm.comp (ContinuousMap.Homotopic.refl (T.toHomeomorph.symm : C(M, _)))
    convert this using 1 <;> ext x <;> simp [h, G]
  · simp only [hvert, hcA]
  · show Singular.coords T' (h (A.toHomeomorph y)) =
      ∑ i, (y : Fin A.numVertices → ℝ) i • Singular.coords T' (h (A.vertex i))
    simp only [hcG, hvert, hcA]
    exact (hA y).2

end SpineCalculus

end
