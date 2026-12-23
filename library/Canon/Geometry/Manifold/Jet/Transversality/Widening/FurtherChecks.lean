/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/HasGroupoid.lean
  Copyright (c) 2019 Sébastien Gouëzel. Authors: Sébastien Gouëzel
-/
import Canon.Geometry.Manifold.Jet.Transversality

open Set
open scoped Manifold ContDiff

noncomputable section

namespace JetTransversalityFurtherChecks

open Manifold OpenPartialHomeomorph

/-- If some map `f : M → N` is a `C^n` immersion, then the charts of `M` are `C^n` compatible:
`M` is a `C^n` manifold.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2, unnumbered (p. 10).
Catalogue: qt-def-generic-map-relative-to-a-stratification. -/
theorem isManifold_of_isImmersion {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {n : ℕ∞ω} {f : M → N} (hf : IsImmersion I J n f) :
    IsManifold I n M where
  compatible {e e'} he he' := by
    refine (contDiffGroupoid n I).locality fun x hx => ?_
    set ψ := (hf.isImmersionAt (e.symm x)).domChart
    have hψ : ψ ∈ (contDiffGroupoid n I).maximalAtlas M :=
      (hf.isImmersionAt (e.symm x)).domChart_mem_maximalAtlas
    let s := e.target ∩ e.symm ⁻¹' ψ.source
    have hs : IsOpen s := by
      apply e.symm.continuousOn_toFun.isOpen_inter_preimage <;> apply open_source
    have xs : x ∈ s :=
      ⟨((mem_inter_iff _ _ _).1 hx).1, (hf.isImmersionAt (e.symm x)).mem_domChart_source⟩
    refine ⟨s, hs, xs, ?_⟩
    have A : e.symm ≫ₕ ψ ∈ contDiffGroupoid n I := (hψ e he).2
    have B : ψ.symm ≫ₕ e' ∈ contDiffGroupoid n I := (hψ e' he').1
    have C : (e.symm ≫ₕ ψ) ≫ₕ ψ.symm ≫ₕ e' ∈ contDiffGroupoid n I :=
      (contDiffGroupoid n I).trans A B
    have D : (e.symm ≫ₕ ψ) ≫ₕ ψ.symm ≫ₕ e' ≈ (e.symm ≫ₕ e').restr s := calc
      (e.symm ≫ₕ ψ) ≫ₕ ψ.symm ≫ₕ e' = e.symm ≫ₕ (ψ ≫ₕ ψ.symm) ≫ₕ e' := by
        simp only [trans_assoc]
      _ ≈ e.symm ≫ₕ ofSet ψ.source ψ.open_source ≫ₕ e' :=
        EqOnSource.trans' (refl _) (EqOnSource.trans' (self_trans_symm _) (refl _))
      _ ≈ (e.symm ≫ₕ ofSet ψ.source ψ.open_source) ≫ₕ e' := by rw [trans_assoc]
      _ ≈ e.symm.restr s ≫ₕ e' := by rw [trans_of_set']; apply refl
      _ ≈ (e.symm ≫ₕ e').restr s := by rw [restr_trans]
    exact (contDiffGroupoid n I).mem_of_eqOnSource C (Setoid.symm D)

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*}
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P]
  [ChartedSpace HP P]

/-- Each stratum `S_i` of a stratification is a smooth manifold modelled on `ℝ^{d_i}`: its
inclusion `S_i → P` is a smooth embedding, and this forces the charts of `S_i` to be smoothly
compatible.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2, unnumbered (p. 10).
Catalogue: qt-def-generic-map-relative-to-a-stratification. -/
theorem isManifold_stratum (𝒮 : Stratification IP P) (i : 𝒮.Index) :
    IsManifold (𝓡 (𝒮.dim i)) ∞ (𝒮.stratum i) :=
  isManifold_of_isImmersion (𝒮.isSmoothEmbedding i).isImmersion

/-- In a second-countable space, a locally finite family of nonempty sets has countably many
members.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2, unnumbered (p. 10).
Catalogue: qt-def-generic-map-relative-to-a-stratification. -/
theorem countable_of_locallyFinite {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {ι : Type*} {f : ι → Set X} (hf : LocallyFinite f) (hne : ∀ i, (f i).Nonempty) :
    Countable ι := by
  have key : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ {i | (f i ∩ U).Nonempty}.Finite := by
    intro x
    obtain ⟨t, ht, hfin⟩ := hf x
    obtain ⟨U, hUt, hUo, hxU⟩ := mem_nhds_iff.1 ht
    exact ⟨U, hUo, hxU, hfin.subset fun i hi => hi.mono (inter_subset_inter_right _ hUt)⟩
  choose U hUo hxU hfin using key
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
  refine Set.countable_univ_iff.1 ((hTc.biUnion fun x _ => (hfin x).countable).mono ?_)
  intro i _
  obtain ⟨y, hy⟩ := hne i
  have hyT : y ∈ ⋃ x ∈ T, U x := hT ▸ mem_iUnion.2 ⟨y, hxU y⟩
  obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.1 hyT
  exact mem_iUnion₂.2 ⟨x, hxT, y, hy, hyx⟩

/-- A locally finite partition of a second-countable manifold `P` into nonempty embedded
submanifolds `S_i` (manifolds modelled on `ℝ^{d_i}` whose inclusions are smooth embeddings) is a
stratification of `P`, with the same strata and the same dimensions.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2, unnumbered (p. 10).
Catalogue: qt-def-generic-map-relative-to-a-stratification. -/
theorem exists_stratification_of_locallyFinite [SecondCountableTopology P] {ι : Type}
    (S : ι → Set P) (d : ι → ℕ) [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (d i))) (S i)]
    (hemb : ∀ i, IsSmoothEmbedding (𝓡 (d i)) IP ∞ (Subtype.val : S i → P))
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) (hcover : ⋃ i, S i = univ)
    (hlf : LocallyFinite S) (hne : ∀ i, (S i).Nonempty) :
    ∃ 𝒮 : Stratification IP P, ∃ e : 𝒮.Index ≃ ι,
      ∀ i, 𝒮.stratum (e.symm i) = S i ∧ 𝒮.dim (e.symm i) = d i :=
  haveI : Countable ι := countable_of_locallyFinite hlf hne
  ⟨{ Index := ι
     stratum := S
     dim := d
     isSmoothEmbedding := hemb
     pairwise_disjoint := hdisj
     iUnion_eq_univ := hcover }, Equiv.refl ι, fun _ => ⟨rfl, rfl⟩⟩

end JetTransversalityFurtherChecks

end
