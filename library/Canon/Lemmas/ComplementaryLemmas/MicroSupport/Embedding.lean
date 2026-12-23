import Canon.Lemmas.MicrolocalSheaf.Estimates.ModelSpace
import Canon.Lemmas.MicrolocalSheaf.Manifold.OpenEmbedding

/-!
# Micro-support and closed embeddings of a space in normed spaces

Let `i` and `i'` be closed embeddings of a space in normed spaces, and `G` an object of the derived
category of sheaves on the space. The covectors in the micro-support of `i_* G` are carried to those
in the micro-support of `i'_* G` by every map between the normed spaces that takes `i'` to `i`, and
the differentials of functions that vanish on the space may be added to them.

## Main results

* `ComplementaryLemmas.mem_microSupport_pushforward_of_comp_eq`.
* `ComplementaryLemmas.proj_mem_range_of_mem_microSupport_pushforward`.
-/

universe w w₁ w₂ u

open CategoryTheory TopologicalSpace Topology Set Filter MicrolocalSheaf
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Ring k] {X : TopCat.{u}}
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w₁} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of E))]
  [HasDerivedCategory.{w₂} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of E'))]
  {G : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)}

omit [HasDerivedCategory.{w₂} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of E'))] in
/-- The micro-support of the direct image along a closed embedding lies over the image. -/
theorem proj_mem_range_of_mem_microSupport_pushforward {i : X ⟶ TopCat.of E}
    (hi : IsClosedEmbedding i) {q : Manifold.CotangentBundle 𝓘(ℝ, E) E}
    (hq : q ∈ microSupport 𝓘(ℝ, E) ((derivedClosedPushforward k hi).obj G)) :
    q.proj ∈ range i := by
  by_contra hc
  have hproj : Continuous (Bundle.TotalSpace.proj : Manifold.CotangentBundle 𝓘(ℝ, E) E → E) :=
    FiberBundle.continuous_proj _ _
  obtain ⟨y, φ, O, hφ, -, -, hyU, hnot⟩ := hq _
    ((hi.isClosed_range.isOpen_compl.preimage hproj).mem_nhds hc)
  exact hnot (supportStalkVanishes_derivedClosedPushforward_of_notMem hi _ hyU G)

/-- Change of the embedding: let `Ψ` take the closed embedding `i'` to the closed embedding `i`, and
let `g` vanish on the image of `i'`. If `ξ` lies in the micro-support of `i_* G` at `i x`, then
`ξ ∘ dΨ + dg` lies in that of `i'_* G` at `i' x`. -/
theorem mem_microSupport_pushforward_of_comp_eq {i : X ⟶ TopCat.of E} (hi : IsClosedEmbedding i)
    {i' : X ⟶ TopCat.of E'} (hi' : IsClosedEmbedding i') {Ψ : E' → E} (hΨ : ContDiff ℝ 1 Ψ)
    (hΨi : ∀ x, Ψ (i' x) = i x) {g : E' → ℝ} (hg : ContDiff ℝ 1 g) (hgi : ∀ x, g (i' x) = 0)
    {x : X} {ξ : E →L[ℝ] ℝ}
    (h : (⟨i x, ξ⟩ : Manifold.CotangentBundle 𝓘(ℝ, E) E) ∈
      microSupport 𝓘(ℝ, E) ((derivedClosedPushforward k hi).obj G)) :
    (⟨i' x, ξ.comp (fderiv ℝ Ψ (i' x)) + fderiv ℝ g (i' x)⟩ :
        Manifold.CotangentBundle 𝓘(ℝ, E') E') ∈
      microSupport 𝓘(ℝ, E') ((derivedClosedPushforward k hi').obj G) := by
  intro U' hU'
  -- the pairs of a point of `X` and a covector that are carried into `U'`
  let T : X × (E →L[ℝ] ℝ) → Manifold.CotangentBundle 𝓘(ℝ, E') E' := fun p =>
    (modelCovectorHomeomorph E').symm
      (i' p.1, p.2.comp (fderiv ℝ Ψ (i' p.1)) + fderiv ℝ g (i' p.1))
  have hT : Continuous T := by
    have h1 : Continuous fun p : X × (E →L[ℝ] ℝ) => (i' p.1 : E') :=
      hi'.continuous.comp continuous_fst
    refine (modelCovectorHomeomorph E').symm.continuous.comp (h1.prodMk ?_)
    exact (continuous_snd.clm_comp ((hΨ.continuous_fderiv one_ne_zero).comp h1)).add
      ((hg.continuous_fderiv one_ne_zero).comp h1)
  have hTx : T ⁻¹' U' ∈ 𝓝 (x, ξ) := hT.continuousAt.preimage_mem_nhds hU'
  -- it contains those in a neighbourhood of the covector `ξ` at `i x`
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hTx
  obtain ⟨A', hA', hAA'⟩ := (hi.isInducing.nhds_eq_comap x ▸ hA : A ∈ comap i (𝓝 (i x)))
  obtain ⟨y, φ, O, hφ, hyO, hφy, hyU, hnot⟩ := h _
    ((modelCovectorHomeomorph E).continuous.continuousAt.preimage_mem_nhds
      (prod_mem_nhds hA' hB))
  by_cases hy : y ∈ range i
  swap
  · exact absurd (supportStalkVanishes_derivedClosedPushforward_of_notMem hi _ hy G) hnot
  obtain ⟨z, rfl⟩ := hy
  have hφ1 : ContDiffOn ℝ 1 φ O := contMDiffOn_iff_contDiffOn.1 hφ
  let O' : Opens (TopCat.of E') := ⟨Ψ ⁻¹' (O : Set E), O.2.preimage hΨ.continuous⟩
  have hzO' : i' z ∈ O' := show Ψ (i' z) ∈ O from (hΨi z).symm ▸ hyO
  have hφ' : ContDiffOn ℝ 1 (fun v => φ (Ψ v) + g v) O' :=
    (hφ1.comp hΨ.contDiffOn fun v hv => hv).add hg.contDiffOn
  refine ⟨i' z, fun v => φ (Ψ v) + g v, O', contMDiffOn_iff_contDiffOn.2 hφ', hzO', ?_, ?_, ?_⟩
  · change φ (Ψ (i' z)) + g (i' z) = 0
    rw [hΨi, hφy, hgi, add_zero]
  · have hd : HasFDerivAt φ (fderiv ℝ φ (i z)) (Ψ (i' z)) := by
      rw [hΨi]
      exact ((hφ1.contDiffAt (O.2.mem_nhds hyO)).differentiableAt one_ne_zero).hasFDerivAt
    have hd' : fderiv ℝ (fun v => φ (Ψ v) + g v) (i' z) =
        (fderiv ℝ φ (i z)).comp (fderiv ℝ Ψ (i' z)) + fderiv ℝ g (i' z) :=
      ((hd.comp (i' z) (hΨ.differentiable one_ne_zero _).hasFDerivAt).add
        (hg.differentiable one_ne_zero _).hasFDerivAt).fderiv
    have hm : T (z, fderiv ℝ φ (i z)) ∈ U' := by
      refine hAB ⟨hAA' hyU.1, ?_⟩
      have := hyU.2
      rwa [show (modelCovectorHomeomorph E ⟨i z, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ (i z)⟩).2 =
        fderiv ℝ φ (i z) from mfderiv_eq_fderiv] at this
    have he : (⟨i' z, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, ℝ) (fun v => φ (Ψ v) + g v) (i' z)⟩ :
        Manifold.CotangentBundle 𝓘(ℝ, E') E') = T (z, fderiv ℝ φ (i z)) :=
      cotangent_ext rfl (mfderiv_eq_fderiv.trans hd')
    exact he ▸ hm
  · refine fun hv => hnot ((supportStalkVanishes_derivedClosedPushforward_iff hi _ z G).2 ?_)
    convert (supportStalkVanishes_derivedClosedPushforward_iff hi' _ z G).1 hv using 1
    refine Opens.ext (Set.ext fun v => ?_)
    change (i v ∈ O ∧ φ (i v) < 0) ↔ (Ψ (i' v) ∈ O ∧ φ (Ψ (i' v)) + g (i' v) < 0)
    rw [hΨi, hgi, add_zero]

end ComplementaryLemmas
