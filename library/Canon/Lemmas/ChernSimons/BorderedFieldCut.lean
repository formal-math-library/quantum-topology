/-
The boundary of a cut bordered field.
-/
import Canon.ChernSimons.Classical.BorderedField
import Canon.Lemmas.ChernSimons.BorderedCut

/-!
# The boundary of a cut bordered field

The boundary curve of a cut bordered field is, with orientations, the boundary curve of the field
and two copies of the curve of the cut with opposite orientations, and on these parts the gluing
map of bundles carries its section to the section of the field and to the section over the curve.

## Main results

* `ChernSimons.BorderedField.Cut.exists_boundary_decomposition`
-/

open Set Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.BorderedField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {W : BorderedField I G} (C : W.Cut)

/-- The maps into the boundary curve of a cut are smooth as soon as they are smooth into the cut
surface. -/
theorem contMDiff_circles_of_comp {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    {f : N → W.circles.carrier} (hf : ContMDiff (𝓡 1) W.IY ∞ (W.incl ∘ f)) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ f := fun y => by
  obtain ⟨n, ι, hι, -, hιinj⟩ := exists_embedding_euclidean_of_compact (I := W.IY) (M := W.carrier)
  refine contMDiffAt_of_comp_eq_of_injective_mfderiv (hι.comp W.contMDiff_incl) (hι.comp hf)
    (W.isBoundary.2.1.continuous_iff.2 hf.continuous) (fun m => rfl) ?_
  rw [mfderiv_comp _ ((hι _).mdifferentiableAt (by simp))
    ((W.contMDiff_incl _).mdifferentiableAt (by simp))]
  exact (hιinj _).comp (W.isBoundary.2.2.2.1 _)

/-- **The boundary of a cut bordered field**: the old boundary and two copies of the curve with
opposite orientations, with the sections over them. -/
theorem Cut.exists_boundary_decomposition :
    ∃ (old : W.circles.carrier → C.cut.circles.carrier)
      (Φ : (W.circles.carrier ⊕ (C.curve.carrier ⊕ C.curve.carrier)) ≃ₘ⟮𝓡 1, 𝓡 1⟯
        C.cut.circles.carrier),
      ContMDiff (𝓡 1) (𝓡 1) ∞ old ∧ C.glue ∘ C.cut.incl ∘ old = W.incl ∧
        ⇑Φ = Sum.elim old (Sum.elim C.plus C.minus) ∧
        (W.circles.orientation.sum (C.curve.orientation.sum (-C.curve.orientation))).Preserves
          C.cut.circles.orientation Φ ∧
        (∀ x, C.glueMap (C.cut.boundarySection (old x)) = W.boundarySection x) ∧
        (∀ x, C.glueMap (C.cut.boundarySection (C.plus x)) = C.curveSection x) ∧
        ∀ x, C.glueMap (C.cut.boundarySection (C.minus x)) = C.curveSection x := by
  obtain ⟨-, ⟨-, he, -, hein⟩, ⟨hjp, -, -⟩, ⟨hjm, -, -⟩, -, ⟨hπ, -, -, -⟩, ⟨hp, hm, -, -⟩, -⟩ :=
    C.isCutAlong
  obtain ⟨old, hold, holdo, hglue⟩ := C.isCutAlong.exists_old_boundary_curve hπ C.preserves
    W.contMDiff_incl W.isBoundary C.cut.contMDiff_incl C.cut.isBoundary
  obtain ⟨Φ, hΦ, hΦo⟩ := C.isCutAlong.exists_diffeomorph_boundary_curve W.isBoundary
    C.cut.isBoundary hold holdo hglue (contMDiff_circles_of_comp hjp) C.preserves_plus
    (contMDiff_circles_of_comp hjm) C.reverses_minus
  have hproj : ∀ b, W.bundle.proj (C.glueMap (C.cut.boundarySection b)) =
      C.glue (C.cut.incl b) := fun b => by
    rw [C.proj_glueMap, C.cut.proj_boundarySection]
  have hdisj : ∀ x y, W.incl x ≠ C.embedding y := fun x y h =>
    Set.disjoint_left.1 (W.IY.disjoint_interior_boundary (M := W.carrier)) (hein ⟨y, rfl⟩)
      (h ▸ W.isBoundary.2.2.1 ▸ mem_range_self x)
  have hcurve : ∀ b y, C.glue (C.cut.incl b) = C.embedding y →
      C.glueMap (C.cut.boundarySection b) = C.curveSection y := fun b y hb => by
    rcases C.glueMap_boundarySection ⟨b, rfl⟩ with ⟨x, hx⟩ | ⟨z, hz⟩
    · refine absurd ?_ (hdisj x y)
      rw [← W.proj_boundarySection, hx, hproj, hb]
    · have hzy : C.embedding z = C.embedding y := by
        rw [← C.proj_curveSection, hz, hproj, hb]
      rw [← hz, he.injective hzy]
  refine ⟨old, Φ, hold, hglue, hΦ, hΦo, fun x => ?_,
    fun y => hcurve _ y (congrFun hp y), fun y => hcurve _ y (congrFun hm y)⟩
  have hx : C.glue (C.cut.incl (old x)) = W.incl x := congrFun hglue x
  rcases C.glueMap_boundarySection ⟨old x, rfl⟩ with ⟨x', hx'⟩ | ⟨z, hz⟩
  · have hxx : W.incl x' = W.incl x := by rw [← W.proj_boundarySection, hx', hproj, hx]
    rw [← hx', W.isBoundary.2.1.injective hxx]
  · refine absurd ?_ (hdisj x z)
    rw [← hx, ← hproj, ← hz, C.proj_curveSection]

end ChernSimons.BorderedField

end
