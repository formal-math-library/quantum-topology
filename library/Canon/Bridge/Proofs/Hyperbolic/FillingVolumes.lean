import Canon.Bridge.Proofs.Hyperbolic.FiniteVolumeInvariance
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Canon.Other.Proofs.Manifold.Hyperbolic.Cusped.Proofs

/-!
# Fillings of a truncation and complete structures

The results on fillings of a horoball truncation of the group of a complete structure, said for
complete structures on spaces homeomorphic to the interiors of the fillings.

## Main results

* `Hyperbolic.CompleteStructure.exists_finset_filling`: fillings with coefficients outside finite
  sets have complete structures, and each of them has finite volume near the cusped one.
* `Hyperbolic.CompleteStructure.volume_lt_filling`: a structure on a filling of all cusps has
  smaller volume.
-/

noncomputable section

open MeasureTheory Set Topology
open scoped MatrixGroups

namespace Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {ι M : Type} [Finite ι] [TopologicalSpace M] {g : ι → SL(2, ℂ)} {h : ι → ℝ} {a b : ι → ℂ}
  {j : M → MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}
  {e : ι → Canon.Torus → M}

section

variable (H : Canon.IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
  (hlift : ∀ γ : otherGroup S.Γ, ∃ A : SL(2, ℂ),
    Canon.UpperHalfSpace3.toIsometryEquiv A = γ.1)

include H hlift

/-- The interior of a truncation of a structure has the volume of the structure, which is
finite. -/
theorem hasHyperbolicVolume_interior :
    S.volume < ⊤ ∧ Canon.HasHyperbolicVolume (Canon.manifoldInterior 3 M) S.volume.toReal := by
  obtain ⟨-, s, -, hs, hsf, hw, -⟩ := H.exists_interior_volume hlift
  rw [S.volume_eq_hyperbolicMeasure hs]
  exact ⟨hsf.lt_top, hw⟩

/-- Fillings of a truncation with coefficients outside finite sets have complete structures, and
each of them has finite volume near that of the cusped structure. -/
theorem exists_finset_filling {ε : ℝ} (hε : 0 < ε) :
    ∃ E : ι → Finset (ℤ × ℤ), ∀ d : ι → Canon.PrimitiveSurgeryCoefficient,
      (∀ i pq, d i = some pq → pq.1 ∉ E i) →
      ∀ (N : Type) [TopologicalSpace N], Canon.IsDehnFillingWithPrimitiveCoefficients e d N →
        ∀ {Y : Type*} [TopologicalSpace Y], (Y ≃ₜ Canon.manifoldInterior 3 N) →
          Nonempty (CompleteStructure Y) ∧ ∀ S' : CompleteStructure Y, S'.volume < ⊤ ∧
            |S'.volume.toReal - S.volume.toReal| < ε := by
  obtain ⟨E, hE⟩ :=
    H.exists_finset_volume_sub_lt hlift (hasHyperbolicVolume_interior H hlift).2 hε
  obtain ⟨H₀, U, F, k, T, -, hfill⟩ := H.exists_deformationFamily_fillings hlift
  obtain ⟨E', hE'⟩ := hfill univ Filter.univ_mem
  refine ⟨fun i => E i ∪ E' i, fun d hd N _ hN Y _ φ => ?_⟩
  simp only [Finset.notMem_union] at hd
  obtain ⟨-, -, -, -, ho⟩ := hE' d (fun i pq hi => (hd i pq hi).2) N hN
  obtain ⟨hh, ⟨w, hw⟩, hall⟩ := hE d (fun i pq hi => (hd i pq hi).1) N hN
  obtain ⟨S₁, hS₁⟩ := exists_volume_eq_of_hasHyperbolicVolume (hw.congr φ.symm)
  refine ⟨⟨S₁⟩, fun S' => ?_⟩
  have hS' : S'.volume < ⊤ := S₁.volume_lt_top_of_isOrientableManifold S'
    (ho.of_homeomorph φ.symm) (hS₁ ▸ ENNReal.ofReal_lt_top)
  exact ⟨hS', hall _ ((S'.hasHyperbolicVolume hS').congr φ)⟩

end

/-- A structure on a filling of all cusps of a truncation has smaller volume. -/
theorem volume_lt_filling [Nonempty ι]
    (H : Canon.IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
    (hS : S.volume < ⊤) {d : ι → Canon.PrimitiveSurgeryCoefficient} (hd : ∀ i, (d i).isSome)
    {N : Type} [TopologicalSpace N] (hN : Canon.IsDehnFillingWithPrimitiveCoefficients e d N)
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (φ : Y ≃ₜ Canon.manifoldInterior 3 N)
    (S' : CompleteStructure Y) : S'.volume < S.volume := by
  have : Nonempty M := ⟨e (Classical.arbitrary ι) (1, 1)⟩
  have := H.isUniformizingGroup.properlyDiscontinuous
  have : T2Space M := H.isEmbedding.t2Space
  have hNI : Canon.manifoldInterior 3 N = univ := by
    obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
    obtain ⟨_, _, _, _, _, _, hm, -⟩ := hE.exists_isFilledModel H.isEmbedding H.linearIndependent
      (fun i => H.isEmbedding_torus.continuous.comp (continuous_sigmaMk (i := i))) hN
    rw [hm.manifoldInterior_eq H, eq_univ_iff_forall]
    rintro n ⟨m, hm', rfl⟩
    obtain ⟨l, hl, -⟩ := mem_iUnion₂.1 hm'
    exact hl (hd l)
  have hfin : S'.volume < ⊤ := by
    obtain ⟨D, -, hD⟩ := S'.isUniformizingGroup.exists_isFundamentalDomain
    obtain ⟨L, hL, hcov⟩ := S'.isUniformizingGroup.exists_isCompact_cover
    rw [S'.volume_eq_hyperbolicMeasure hD]
    exact (ne_top_of_le_ne_top (Canon.UpperHalfSpace3.hyperbolicMeasure_ne_top_of_isCompact hL)
      (S'.isUniformizingGroup.measure_le hD hcov)).lt_top
  obtain ⟨τ, hτ, hΦ⟩ := H.exists_tubeFamily_filling hd hN hNI
  obtain ⟨s, -, hs, hsf⟩ := S.exists_isFundamentalDomain_ne_top hS
  have hlt := Canon.volume_lt_of_homeomorph_compl_tubeCores_proved τ hτ hΦ S.volume.toReal
    S'.volume.toReal
    ⟨ENNReal.toReal_nonneg, otherGroup S.Γ, H.isUniformizingGroup, s, hs, by
      rw [← S.volume_eq_hyperbolicMeasure hs, ENNReal.ofReal_toReal hS.ne]⟩
    ((S'.hasHyperbolicVolume hfin).congr
      (φ.trans ((Homeomorph.setCongr hNI).trans (Homeomorph.Set.univ N))))
  exact (ENNReal.toReal_lt_toReal hfin.ne hS.ne).1 hlt

end Hyperbolic.CompleteStructure

end
