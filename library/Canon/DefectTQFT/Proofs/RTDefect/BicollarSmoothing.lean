import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular

/-!
# Smoothing a bicollar of a closed surface

A bicollar of a closed smooth surface in a smooth three-manifold becomes smooth on the closed band
of half width one half after an isotopy of the three-manifold that keeps in place what lies
outside the open band of width one and the fibres over a closed set of the surface on which the
bicollar is smooth already.

Route: the bicollar is read as a homeomorphism of the product onto its image and made regular
there by `Canon.Smoothing.exists_isIsotopicToIdRel_regular`; the motion is moved into the
three-manifold and extended by the identity.

## Main results

* `DefectTQFT.RTDefect.exists_smoothing_bicollar`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace DefectTQFT.RTDefect

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {F : Type*} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

/-- A bicollar of a closed surface in a three-manifold that is smooth over a closed set of the
surface becomes smooth on a band by an isotopy supported in the band and fixed over that set. -/
theorem exists_smoothing_bicollar (c : F × ℝ → M) (hc : IsOpenEmbedding c) {K : Set F}
    (hK : IsClosed K) (hKreg : ∀ x ∈ K, ∀ r ∈ Icc (-1 : ℝ) 1,
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c (x, r)) :
    ∃ e : M ≃ₜ M,
      Canon.IsIsotopicToIdRel ((c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ ∪ c '' (K ×ˢ univ)) e ∧
      ∀ x, ∀ r ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
        IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (e ∘ c) (x, r) := by
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨X, _, _, _, _, ι, hι, hιe, hιr⟩ :=
    Canon.exists_interiorManifold_of_equiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ) L
  have hsurj : Surjective ι := fun p => by
    have h : p ∈ range ι := by
      rw [hιr, ModelWithCorners.interior_eq_univ]
      exact mem_univ p
    exact h
  let V : TopologicalSpace.Opens M := ⟨range (c ∘ ι), (hc.comp hιe).isOpen_range⟩
  let f : X ≃ₜ V := (hc.comp hιe).isEmbedding.toHomeomorph
  have hval : ∀ y, (f y : M) = c (ι y) := fun y => rfl
  have hreg : ι ⁻¹' (K ×ˢ Icc (-1 : ℝ) 1) ⊆ Canon.Smoothing.regularSet f := fun y hy =>
    (V.isLocalDiffeomorph_val (f y)).of_comp f.continuous.continuousAt
      (((hι y).comp (K := 𝓡 3) (P := M) (hKreg _ hy.1 _ hy.2)).congr_of_eventuallyEq
        (Eventually.of_forall hval))
  have hcpt : ∀ a b : ℝ, IsCompact (ι ⁻¹' (univ ×ˢ Icc a b)) := fun a b =>
    hιe.isInducing.isCompact_preimage' (isCompact_univ.prod isCompact_Icc)
      fun p _ => hsurj p
  obtain ⟨φ, hφ, -, hφreg⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular f
    (hcpt (-(1 / 2)) (1 / 2)) ((hK.prod isClosed_Icc).preimage hιe.continuous) hreg
    (U := ι ⁻¹' (univ ×ˢ Ioo (-1) 1)) ((isOpen_univ.prod isOpen_Ioo).preimage hιe.continuous)
    fun y hy => ⟨hy.1, by linarith [hy.2.1], by linarith [hy.2.2]⟩
  obtain ⟨e, he, hej, -⟩ := hφ.exists_extend (hc.comp hιe) (hcpt (-1) 1)
    fun y hy => .inl fun h => hy ⟨h.1, Ioo_subset_Icc_self h.2⟩
  refine ⟨e, he.mono ?_, fun x r hr => ?_⟩
  · rintro m (hm | ⟨⟨x, r⟩, ⟨hx, -⟩, rfl⟩)
    · by_cases h : m ∈ (c ∘ ι) '' (ι ⁻¹' (univ ×ˢ Icc (-1) 1))
      · obtain ⟨y, -, rfl⟩ := h
        exact .inr ⟨y, .inl fun hy => hm ⟨ι y, hy, rfl⟩, rfl⟩
      · exact .inl h
    · obtain ⟨y, hy⟩ := hsurj (x, r)
      refine .inr ⟨y, ?_, congrArg c hy⟩
      by_cases hr : r ∈ Icc (-1 : ℝ) 1
      · exact .inr (by rw [mem_preimage, hy]; exact ⟨hx, hr⟩)
      · exact .inl fun h => hr (by rw [mem_preimage, hy] at h; exact Ioo_subset_Icc_self h.2)
  · obtain ⟨y, hy⟩ := hsurj (x, r)
    have hyreg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ.trans f) y :=
      hφreg (.inl (by rw [mem_preimage, hy]; exact ⟨mem_univ x, hr⟩))
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ((e ∘ c) ∘ ι) y :=
      (hyreg.comp (K := 𝓡 3) (P := M) (V.isLocalDiffeomorph_val _)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (hej z).trans (hval (φ z)).symm)
    exact hy ▸ (hι y).of_comp_right h1

end DefectTQFT.RTDefect

end
