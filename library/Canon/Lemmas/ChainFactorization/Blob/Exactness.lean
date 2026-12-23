/-
The end of the blob complex over the skein module.
-/
import Canon.Lemmas.BlobComplex.SignedComplexZero
import Canon.Lemmas.BlobComplex.SkeinRelations
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The blob complex in degrees one and zero over the skein module

The fields of the diagrams with one blob span the skein relations, so degree `1`, degree `0` and
the skein module form an exact sequence whose last map is onto.

* `BlobComplex.SystemOfFields.LocalRelations.skeinShortComplex_exact`,
  `BlobComplex.SystemOfFields.LocalRelations.epi_toSkeinModule`: the exact sequence.
* `BlobComplex.SystemOfFields.LocalRelations.toSkeinModule_eq_zero_iff`: the same on elements.
-/

open CategoryTheory

universe w

noncomputable section

namespace BlobComplex.SystemOfFields.LocalRelations

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [_root_.Field K]
  (U : S.LocalRelations K) (M : Manifold (n + 1)) (c : S.Field M.boundary)

/-- The differential into degree `0` is the boundary of signed diagrams. -/
theorem d_one_zero : (U.blobComplex M c).d 1 0 =
    ModuleCat.ofHom (SignedComplex.boundary (fun _ B => U.blobLabels M c B)
      (fun B σ => U.blobLabels_comp_perm M c B σ) (fun B i => U.blobLabels_le M c B i) 0) :=
  (ChainComplex.of_d (fun m => ModuleCat.of K (SignedComplex.Chains (fun _ B => U.blobLabels M c B)
    (fun B σ => U.blobLabels_comp_perm M c B σ) m))
    (fun m => ModuleCat.ofHom (SignedComplex.boundary
      (fun _ B => U.blobLabels M c B) (fun B σ => U.blobLabels_comp_perm M c B σ)
        (fun B i => U.blobLabels_le M c B i) m)) 0 :)

/-- The quotient map kills the boundaries of degree `1`. -/
theorem d_toSkeinModule : (U.blobComplex M c).d 1 0 ≫ U.toSkeinModule M c = 0 := by
  rw [d_one_zero]
  refine ModuleCat.hom_ext ?_
  refine SignedComplex.chainsZeroLift_comp_boundary (fun _ B => U.blobLabels M c B)
    (fun B σ => U.blobLabels_comp_perm M c B σ) (fun B i => U.blobLabels_le M c B i)
    (fun B => U.skeinMk M c ∘ₗ Submodule.inclusion (U.blobLabels_le_withBoundary M c B))
    fun B B₀ x h₀ hx => ?_
  exact (Submodule.Quotient.mk_eq_zero _).2 (U.blobLabels_one_le M c B hx)

/-- The degree-one boundary and the quotient map onto the skein module. -/
abbrev skeinShortComplex : ShortComplex (ModuleCat.{w} K) :=
  ShortComplex.mk _ _ (U.d_toSkeinModule M c)

/-- Degree `1`, degree `0` and the skein module are exact in the middle. -/
theorem skeinShortComplex_exact : (U.skeinShortComplex M c).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro z hz
  obtain ⟨x, hx, rfl⟩ := SignedComplex.exists_eq_gen_zero (fun _ B => U.blobLabels M c B)
    (fun B σ => U.blobLabels_comp_perm M c B σ) z
  have h := SignedComplex.chainsZeroLift_gen (fun _ B => U.blobLabels M c B)
    (fun B σ => U.blobLabels_comp_perm M c B σ)
    (fun B => U.skeinMk M c ∘ₗ Submodule.inclusion (U.blobLabels_le_withBoundary M c B)) hx
  have hrel : x ∈ U.skeinRelations M c :=
    (Submodule.Quotient.mk_eq_zero ((U.skeinRelations M c).comap
      (S.withBoundary K M c).subtype)).1 (h.symm.trans hz)
  obtain ⟨-, w, hw⟩ := SignedComplex.mem_range_boundary_zero (fun _ B => U.blobLabels M c B)
    (fun B σ => U.blobLabels_comp_perm M c B σ) (fun B i => U.blobLabels_le M c B i)
    (U.skeinRelations_le_iSup M c hrel)
  exact ⟨w, (congrArg (fun f => f.hom w) (U.d_one_zero M c)).trans hw⟩

/-- The quotient map onto the skein module is onto. -/
theorem epi_toSkeinModule : Epi (U.toSkeinModule M c) := by
  rw [ModuleCat.epi_iff_surjective]
  intro a
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ a
  refine ⟨SignedComplex.gen (fun _ B => U.blobLabels M c B)
    (fun B σ => U.blobLabels_comp_perm M c B σ) Fin.elim0 x, ?_⟩
  exact SignedComplex.chainsZeroLift_gen _ _ _ (by rw [U.blobLabels_zero]; exact hx)

/-- **The kernel of the quotient map onto the skein module is the image of the differential.** -/
theorem toSkeinModule_eq_zero_iff (z : (U.blobComplex M c).X 0) :
    U.toSkeinModule M c z = 0 ↔ z ∈ LinearMap.range ((U.blobComplex M c).d 1 0).hom := by
  refine ⟨fun hz => ?_, ?_⟩
  · exact (ShortComplex.moduleCat_exact_iff _).1 (U.skeinShortComplex_exact M c) z hz
  · rintro ⟨w, rfl⟩
    exact congrArg (fun f => f.hom w) (U.d_toSkeinModule M c)

end BlobComplex.SystemOfFields.LocalRelations

end
