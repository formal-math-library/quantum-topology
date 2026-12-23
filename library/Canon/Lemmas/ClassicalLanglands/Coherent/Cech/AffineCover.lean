import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Comparison
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# Finite affine covers of separated schemes

The conditions that the Čech resolution and the derived direct image ask of a cover hold for a
finite affine cover of a quasi-compact separated scheme, for every morphism to a separated scheme.

## Main results

* `Scheme.exists_finite_affine_cover`
* `Scheme.Modules.isAffineOpen_finsetInf_inf_preimage`, `Scheme.Modules.quasiCompact_finsetInf_ι`
-/

universe u

open CategoryTheory TopologicalSpace Limits

namespace AlgebraicGeometry.Scheme

/-- A quasi-compact scheme has a finite affine cover indexed by some `Fin n`. -/
theorem exists_finite_affine_cover (X : Scheme.{u}) [CompactSpace X] :
    ∃ (n : ℕ) (U : Fin n → X.Opens), (∀ i, IsAffineOpen (U i)) ∧ ⨆ i, U i = ⊤ := by
  obtain ⟨s, hs, e⟩ := isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.mp
    ⟨isCompact_univ (X := X), isOpen_univ⟩
  obtain ⟨n, ⟨g⟩⟩ := @Finite.exists_equiv_fin s hs.to_subtype
  refine ⟨n, fun i ↦ (g.symm i).1.1, fun i ↦ (g.symm i).1.2, top_le_iff.1 fun x _ ↦ ?_⟩
  obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp (e.le (Set.mem_univ x))
  exact Opens.mem_iSup.mpr ⟨g ⟨V, hV⟩, by simpa using hxV⟩

namespace Modules

variable {X Y : Scheme.{u}} {ι : Type} (U : ι → X.Opens)

/-- On a separated scheme with an affine family, intersections of its members meet preimages of
affine opens of a separated scheme in affine opens. -/
theorem isAffineOpen_finsetInf_inf_preimage [X.IsSeparated] [Y.IsSeparated] (f : X ⟶ Y)
    (hU : ∀ i, IsAffineOpen (U i)) (s : Finset ι) (hs : s.Nonempty) (W : Y.Opens)
    (hW : IsAffineOpen W) : IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W) := by
  have : IsAffine (s.inf U : X.Opens) := isAffineOpen_finsetInf hU hs
  have : IsAffineHom (((s.inf U).ι ≫ f) ≫ terminal.from Y) := by
    rw [terminal.hom_ext (((s.inf U).ι ≫ f) ≫ terminal.from Y)
      (terminal.from (s.inf U : X.Opens).toScheme)]
    infer_instance
  have : IsAffineHom ((s.inf U).ι ≫ f) := MorphismProperty.of_postcomp (W := @IsAffineHom)
    (W' := @IsSeparated) ((s.inf U).ι ≫ f) (terminal.from Y) inferInstance inferInstance
  rw [← image_preimage_ι, Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion]
  exact hW.preimage ((s.inf U).ι ≫ f)

/-- On a separated scheme with an affine family, intersections of its members have quasi-compact
inclusions. -/
theorem quasiCompact_finsetInf_ι [X.IsSeparated] (hU : ∀ i, IsAffineOpen (U i)) (s : Finset ι) :
    QuasiCompact (s.inf U).ι := by
  refine quasiCompact_iff_forall_isAffineOpen.2 fun W hW ↦ ?_
  have h : IsCompact ((s.inf U ⊓ W : X.Opens) : Set X) := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hW.isCompact
    · exact ((isAffineOpen_finsetInf hU hs).inf hW).isCompact
  rw [← image_preimage_ι] at h
  exact (Scheme.Opens.ι _).isOpenEmbedding.isEmbedding.isCompact_iff.2 h

end Modules

end AlgebraicGeometry.Scheme
