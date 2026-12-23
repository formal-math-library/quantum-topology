/-
Smooth maps and smooth embeddings into the cotangent bundle of a normed space.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.MicrolocalSheaf.CotangentModelSpace

/-!
# Maps into the cotangent bundle of a normed space

The cotangent bundle of a normed space `E` is the product `E × E*`. A map into it is
differentiable, smooth or a smooth embedding when the map into the product is.

## Main results

* `ComplementaryLemmas.hasMFDerivAt_ofPair`: the derivative of a map into `T*E`.
* `ComplementaryLemmas.contMDiff_ofPair`: smooth maps into `T*E`.
* `ComplementaryLemmas.isSmoothEmbedding_ofPair`: smooth embeddings into `T*E`.
* `ComplementaryLemmas.isSmoothEmbedding_ofPair_prodMk`: smooth embeddings into `T*E × G`.
-/

open Function Manifold MicrolocalSheaf
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {g : F → E × (E →L[ℝ] ℝ)}

/-- A map into `T*E` has the derivative of the map into `E × E*`. -/
theorem hasMFDerivAt_ofPair {g' : F →L[ℝ] E × (E →L[ℝ] ℝ)} {x : F} (hg : HasFDerivAt g g' x) :
    HasMFDerivAt 𝓘(ℝ, F) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun y => ofPair (g y)) x g' := by
  refine ⟨(continuous_ofPair.continuousAt.comp hg.continuousAt :), ?_⟩
  simp only [mfld_simps, extChartAt, chartAt_self_eq, chartAt_cotangentModel_apply,
    Function.comp_def, writtenInExtChartAt]
  exact hg.hasFDerivWithinAt

/-- A map into `T*E` is smooth when the map into `E × E*` is smooth. -/
theorem contMDiff_ofPair (hg : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y => ofPair (g y)) := by
  refine fun x => contMDiffAt_iff.2
    ⟨(continuous_ofPair.continuousAt.comp hg.continuous.continuousAt :), ?_⟩
  simp only [mfld_simps, extChartAt, chartAt_self_eq, chartAt_cotangentModel_apply,
    Function.comp_def]
  exact hg.contDiffAt.contDiffWithinAt

/-- The product `E × E*` is homeomorphic to `T*E`. -/
theorem isEmbedding_ofPair : Topology.IsEmbedding
    (ofPair : E × (E →L[ℝ] ℝ) → Manifold.CotangentBundle 𝓘(ℝ, E) E) :=
  LeftInverse.isEmbedding (f := toPair) (fun _ => rfl) continuous_toPair continuous_ofPair

/-- A smooth topological embedding into `E × E*` whose derivatives are injective is a smooth
embedding into `T*E`. -/
theorem isSmoothEmbedding_ofPair [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hg : ContDiff ℝ ∞ g) (hd : ∀ x, Injective (fderiv ℝ g x)) (he : Topology.IsEmbedding g) :
    IsSmoothEmbedding 𝓘(ℝ, F) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y => ofPair (g y)) := by
  refine ⟨?_, isEmbedding_ofPair.comp he⟩
  have h1 := contMDiff_ofPair hg
  have h2 (x : F) : Injective
      (mfderiv 𝓘(ℝ, F) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun y => ofPair (g y)) x) := by
    rw [(hasMFDerivAt_ofPair (hg.differentiable (by simp) x).hasFDerivAt).mfderiv]
    exact hd x
  let _ : ChartedSpace (E × (E →L[ℝ] ℝ)) (Manifold.CotangentBundle 𝓘(ℝ, E) E) :=
    inferInstanceAs (ChartedSpace (ModelProd E (E →L[ℝ] ℝ)) _)
  have h3 : IsManifold (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (Manifold.CotangentBundle 𝓘(ℝ, E) E) :=
    inferInstance
  rw [← modelWithCornersSelf_prod] at h1 h2 h3 ⊢
  have : IsManifold 𝓘(ℝ, E × (E →L[ℝ] ℝ)) ∞ (Manifold.CotangentBundle 𝓘(ℝ, E) E) := h3
  exact isImmersion_of_injective_mfderiv (by simp) h1 h2

/-- A smooth topological embedding `(g, h)` into `(E × E*) × G` whose derivatives are injective is a
smooth embedding into `T*E × G`. -/
theorem isSmoothEmbedding_ofPair_prodMk [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {h : F → G}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hd : ∀ x, Injective (fderiv ℝ (fun y => (g y, h y)) x))
    (he : Topology.IsEmbedding fun y => (g y, h y)) :
    IsSmoothEmbedding 𝓘(ℝ, F) ((𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, G)) ∞
      (fun y => (ofPair (g y), h y)) := by
  refine ⟨?_, (isEmbedding_ofPair.prodMap .id).comp he⟩
  have h1 := (contMDiff_ofPair hg).prodMk hh.contMDiff
  have h2 (x : F) : Injective (mfderiv 𝓘(ℝ, F)
      ((𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, G)) (fun y => (ofPair (g y), h y)) x) := by
    have hg1 := (hg.differentiable (by simp) x).hasFDerivAt
    have hh1 := (hh.differentiable (by simp) x).hasFDerivAt
    rw [((hasMFDerivAt_ofPair hg1).prodMk hh1.hasMFDerivAt).mfderiv]
    have := hd x
    rw [(hg1.prodMk hh1).fderiv] at this
    exact this
  let _ : ChartedSpace ((E × (E →L[ℝ] ℝ)) × G) (Manifold.CotangentBundle 𝓘(ℝ, E) E × G) :=
    inferInstanceAs (ChartedSpace (ModelProd (ModelProd E (E →L[ℝ] ℝ)) G) _)
  have h3 : IsManifold ((𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, G)) ∞
      (Manifold.CotangentBundle 𝓘(ℝ, E) E × G) := inferInstance
  rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod] at h1 h2 h3 ⊢
  have : IsManifold 𝓘(ℝ, (E × (E →L[ℝ] ℝ)) × G) ∞ (Manifold.CotangentBundle 𝓘(ℝ, E) E × G) := h3
  exact isImmersion_of_injective_mfderiv (by simp) h1 h2

end ComplementaryLemmas
