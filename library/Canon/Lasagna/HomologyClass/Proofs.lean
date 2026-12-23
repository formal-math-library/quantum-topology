/-
The splitting of skein lasagna modules of 2-handlebodies by second homology, for any lasagna
algebra.
-/
import Canon.Kirby.TwoHandlebody.Proofs.Existence
import Canon.Lemmas.Lasagna.Decomposition.Handlebody
import Canon.Lemmas.Lasagna.Decomposition.ClassDegree

/-!
# Decomposition by second homology for a lasagna algebra

Every filling with empty boundary link represents exactly one class, and every relator of the
skein lasagna module is homogeneous for the bidegree and for the class, up to fillings with a zero
label, which vanish in the module.  So the parts of given bidegree and the parts of given class
are independent and span.  The second homology of a 2-handlebody is computed from the handles.
This is the part of `Lasagna.skeinModule_decomposition` after the existence of the algebra.
-/

open scoped Manifold ContDiff
open Metric AlgebraicTopology

noncomputable section

namespace Lasagna

/-- **Decomposition of skein lasagna modules by second homology**, for one lasagna
algebra over `ℚ`.

Route: existence and uniqueness of the class of a filling, by fundamental cycles of the surface and
contractibility of the balls; homogeneity of the three kinds of relators for bidegree (additivity of
the Euler characteristic along collared circles, `Lasagna.filter_mem_relators_of_degree`) and for
class (`Lasagna.filter_mem_relators_of_class`); Mayer–Vietoris for the second homology of the
handlebody (`Kirby.nonempty_homologyTwo_twoHandlebody`); a handlebody exists as the trace of a tube
with the framings, corners rounded (`Kirby.exists_compact_isTwoHandlebody`). The source states the
decomposition and takes these facts as known; only the axioms of a lasagna algebra are used of
`A`. -/
theorem skeinModule_decomposition_of_algebra {N : ℕ} (A : Theory.{0} ℚ N) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    (∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (o : Manifold.Orientation (𝓡∂ 4) W), Kirby.IsTwoHandlebody L W o) ∧
    ∀ (W : Type) [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W),
      Kirby.IsTwoHandlebody L W o →
    Nonempty ((singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ)) ∧
    (∀ F : LabelledFilling A o (OrientedFramedLink.empty (𝓡∂ 4) W),
      ∃! α, F.filling.HasClass α) ∧
    (iSupIndep (SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W)) ∧
      ⨆ p, SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p = ⊤) ∧
    (∀ α, SkeinModule.classPiece o A α =
      ⨆ p, SkeinModule.classPiece o A α ⊓
        SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p) ∧
    iSupIndep (SkeinModule.classPiece o A) ∧ ⨆ α, SkeinModule.classPiece o A α = ⊤ := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨W, _, _, _, _, _, o, hW⟩ := Kirby.exists_compact_isTwoHandlebody L
    exact ⟨W, _, inferInstance, _, inferInstance, o, hW⟩
  intro W _ _ _ _ o hW
  choose cls hcls using fun F : LabelledFilling A o (OrientedFramedLink.empty (𝓡∂ 4) W) =>
    F.filling.exists_hasClass
  have htop : ∀ S : Submodule ℚ (SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W)),
      (∀ F, SkeinModule.mk F ∈ S) → S = ⊤ := fun S hS => eq_top_iff.2 <|
    SkeinModule.span_range_mk.symm.trans_le (Submodule.span_le.2 (Set.range_subset_iff.2 hS))
  refine ⟨Kirby.nonempty_homologyTwo_twoHandlebody hW,
    fun F => ⟨cls F, hcls F, fun _ h => h.unique (hcls F)⟩,
    ⟨SkeinModule.iSupIndep_gradedPiece, htop _ fun F => ?_⟩, fun α => ?_,
    SkeinModule.iSupIndep_classPiece, htop _ fun F => ?_⟩
  · exact Submodule.mem_iSup_of_mem F.degree (Submodule.subset_span ⟨F, rfl, rfl⟩)
  · refine le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun p => inf_le_left)
    rintro _ ⟨F, hF, rfl⟩
    exact Submodule.mem_iSup_of_mem F.degree
      ⟨Submodule.subset_span ⟨F, hF, rfl⟩, Submodule.subset_span ⟨F, rfl, rfl⟩⟩
  · exact Submodule.mem_iSup_of_mem (cls F) (Submodule.subset_span ⟨F, hcls F, rfl⟩)

end Lasagna

end
