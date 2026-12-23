import Canon.Manifold3.Incompressible
import Canon.Other.Proofs.Lemmas.Manifold.Compressing.Criterion
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening

/-!
# The loop condition and compressing discs in the two parts of the library

`Manifold3.IsLoopIncompressible` speaks of discs of `ℂ` and of curves in the surface,
`Canon.IsCompressingDisc` of discs of the Euclidean plane and of curves in the manifold.  With
that translated, the loop theorem of the other part of the library makes the loop condition and injectivity on
fundamental groups equivalent for a two-sided surface, whatever its components are.

## Main results

* `Manifold3.isLoopIncompressible_iff_forall_not_isCompressingDisc`: the loop condition says that
  there is no compressing disc.
* `Manifold3.isLoopIncompressible_iff_isPi1Injective_of_isTwoSided`: for a two-sided properly
  embedded surface it is injectivity on fundamental groups.
-/

open Set Metric Topology

namespace Manifold3

/-- The disc of the Euclidean plane and the disc of `ℂ`, matched by a linear isometry. -/
noncomputable def discToComplex :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.subtype fun v => by
    show v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
      Complex.orthonormalBasisOneI.repr.symm v ∈ closedBall (0 : ℂ) 1
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]

/-- `discToComplex` preserves norms. -/
theorem norm_discToComplex (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖(discToComplex v : ℂ)‖ = ‖(v : EuclideanSpace ℝ (Fin 2))‖ :=
  Complex.orthonormalBasisOneI.repr.symm.norm_map _

/-- A map of the Euclidean disc and the same map of the complex disc have the same rim. -/
theorem image_rim_comp_discToComplex {X : Type*} (g : closedBall (0 : ℂ) 1 → X) :
    (g ∘ discToComplex) '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} =
      g '' {z | ‖(z : ℂ)‖ = 1} := by
  rw [image_comp]
  congr 1
  ext z
  refine ⟨?_, fun hz => ⟨discToComplex.symm z, ?_, by simp⟩⟩
  · rintro ⟨v, hv, rfl⟩
    exact (norm_discToComplex v).trans hv
  · have := norm_discToComplex (discToComplex.symm z)
    simp only [discToComplex.apply_symm_apply] at this
    exact this.symm.trans hz

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A curve of `S` bounds a disc of `S` exactly when its image bounds a disc inside `S` in the
manifold. -/
theorem boundsDisk_preimage_iff {γ : Set M} (hγ : γ ⊆ S) :
    Surface.BoundsDisk (X := ↥S) (Subtype.val ⁻¹' γ) ↔ Canon.BoundsDiscIn S γ := by
  constructor
  · rintro ⟨g, hg, hgim⟩
    refine ⟨(Subtype.val ∘ g) ∘ discToComplex,
      (IsEmbedding.subtypeVal.comp hg).comp discToComplex.isEmbedding, ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩
      exact (g _).2
    · rw [image_rim_comp_discToComplex, image_comp, hgim, Subtype.image_preimage_val,
        inter_eq_right.2 hγ]
  · rintro ⟨f, hf, hfS, hfim⟩
    let g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → S :=
      fun v => ⟨f v, hfS (mem_range_self v)⟩
    have hg : IsEmbedding g :=
      IsEmbedding.of_comp (hf.continuous.subtype_mk _) continuous_subtype_val hf
    refine ⟨g ∘ discToComplex.symm, hg.comp discToComplex.symm.isEmbedding, ?_⟩
    rw [← image_rim_comp_discToComplex, Function.comp_assoc, discToComplex.symm_comp_self,
      Function.comp_id]
    refine Subtype.val_injective.image_injective ?_
    rw [← image_comp, Subtype.image_preimage_val, inter_eq_right.2 hγ]
    exact hfim

/-- The loop condition holds exactly when there is no compressing disc in the sense of the other
part of the library. -/
theorem isLoopIncompressible_iff_forall_not_isCompressingDisc :
    IsLoopIncompressible S ↔ ∀ f, ¬ Canon.IsCompressingDisc S f := by
  constructor
  · rintro h f ⟨hf, hpre, hno⟩
    refine hno ?_
    have hpre' : (f ∘ discToComplex.symm) ⁻¹' S =
        {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
      ext z
      have := norm_discToComplex (discToComplex.symm z)
      rw [discToComplex.apply_symm_apply] at this
      rw [preimage_comp, hpre]
      simp [this]
    have hd := h _ (hf.comp discToComplex.symm.isEmbedding) hpre'
    have hsub : (f ∘ discToComplex.symm) ''
        {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} ⊆ S :=
      image_subset_iff.2 hpre'.ge
    rw [boundsDisk_preimage_iff hsub, ← image_rim_comp_discToComplex, Function.comp_assoc,
      discToComplex.symm_comp_self, Function.comp_id] at hd
    exact hd
  · intro h d hd hpre
    rw [boundsDisk_preimage_iff (image_subset_iff.2 hpre.ge)]
    by_contra hno
    refine h (d ∘ discToComplex) ⟨hd.comp discToComplex.isEmbedding, ?_, ?_⟩
    · rw [preimage_comp, hpre]
      ext v
      simp [norm_discToComplex]
    · rwa [image_rim_comp_discToComplex]

/-- For a two-sided properly embedded surface in a 3-manifold the loop condition is injectivity on
fundamental groups: one direction is the loop theorem, the other spans a null-homotopic simple
closed curve of a surface by a disc. -/
theorem isLoopIncompressible_iff_isPi1Injective_of_isTwoSided
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) (hS : Canon.IsProperlyEmbeddedSurface S)
    (hS₂ : Canon.IsTwoSided S) : IsLoopIncompressible S ↔ Canon.IsPi1Injective S := by
  rw [isLoopIncompressible_iff_forall_not_isCompressingDisc]
  refine ⟨fun h => by_contra fun hn => ?_, fun h f => h.not_isCompressingDisc hS.isSurface f⟩
  obtain ⟨f, hf⟩ := hS.exists_isCompressingDisc_of_not_isPi1Injective
    Canon.Smoothing.handleStraightens hM hS₂ hn
  exact h f hf

end Manifold3
