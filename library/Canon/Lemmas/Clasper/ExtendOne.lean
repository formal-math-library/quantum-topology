/-
Extending a circle-valued function by the constant `1` from the image of a chart of a
3-manifold.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Extension by `1` through a chart

A circle-valued function on an open set `D` of the model space `ℝ × ℂ` which is `1` outside a
compact subset of `D` is carried by an injective continuous map of `D` into a Hausdorff
3-manifold to a function on the manifold, `1` outside the image of `D`, which is continuous
wherever the given function is: by invariance of domain the map is an open embedding.
-/

open scoped Manifold ContDiff

namespace Clasper

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A continuous injective map of an open subset of `ℝ × ℂ` into a space with charts in `ℝ³` is
an open embedding of that subset: invariance of domain. -/
theorem isOpenEmbedding_domRestrict_of_injOn {D : Set (ℝ × ℂ)} (hD : IsOpen D) {χ : ℝ × ℂ → M}
    (hχ : ContinuousOn χ D) (hinj : Set.InjOn χ D) :
    Topology.IsOpenEmbedding (D.domRestrict χ) := by
  have hdim : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  have hN : ∀ p : D, ∃ φ : OpenPartialHomeomorph D (ℝ × ℂ), p ∈ φ.source := by
    intro p
    have : Nonempty D := ⟨p⟩
    exact ⟨Topology.IsOpenEmbedding.toOpenPartialHomeomorph _ hD.isOpenEmbedding_subtypeVal,
      by simp⟩
  have hM : ∀ q : M, ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), q ∈ ψ.source :=
    fun q => ⟨chartAt _ q, mem_chart_source _ q⟩
  have hcont : Continuous (D.domRestrict χ) := hχ.domRestrict
  have hinj' : Function.Injective (D.domRestrict χ) := hinj.injective
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj'
    (Brouwer.isOpenMap_of_continuous_of_injective hdim continuous_id Function.injective_id hN hM
      hcont hinj')

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Extension by `1` through a chart.**  Let `χ` be continuous and injective on the open set
`D` of `ℝ × ℂ`, with values in a Hausdorff 3-manifold, and let `f` be a circle-valued function
which is continuous on `D` off the set `Z` and equal to `1` outside the compact subset `C` of
`D`.  Then there is a function `Φ` on the manifold with `Φ (χ p) = f p` on `D`, equal to `1`
outside `χ '' C`, and continuous off `χ '' (D ∩ Z)`. -/
theorem exists_extend_one {D C Z : Set (ℝ × ℂ)} (hD : IsOpen D) (hC : IsCompact C)
    (hCD : C ⊆ D) {χ : ℝ × ℂ → M} (hχ : ContinuousOn χ D) (hinj : Set.InjOn χ D)
    {f : ℝ × ℂ → Circle} (hf : ContinuousOn f (D \ Z)) (hf1 : ∀ p, p ∉ C → f p = 1) :
    ∃ Φ : M → Circle, ContinuousOn Φ (χ '' (D ∩ Z))ᶜ ∧ (∀ p ∈ D, Φ (χ p) = f p) ∧
      ∀ y, y ∉ χ '' C → Φ y = 1 := by
  have hemb := isOpenEmbedding_domRestrict_of_injOn hD hχ hinj
  -- the extension: `f` on the image of `D`, read through the embedding, and `1` elsewhere
  let Φ : M → Circle := Function.extend (D.domRestrict χ) (fun p : D => f p) fun _ => 1
  have hΦ : ∀ p : D, Φ (χ p) = f p := fun p =>
    hemb.injective.extend_apply (fun p : D => f p) (fun _ => 1) p
  have hΦ1 : ∀ y, y ∉ χ '' C → Φ y = 1 := by
    intro y hy
    by_cases hyD : y ∈ Set.range (D.domRestrict χ)
    · obtain ⟨p, rfl⟩ := hyD
      have hp : (p : ℝ × ℂ) ∉ C := fun hpC => hy ⟨p, hpC, rfl⟩
      exact (hΦ p).trans (hf1 p hp)
    · exact Function.extend_apply' _ _ y (fun ⟨p, hp⟩ => hyD ⟨p, hp⟩)
  refine ⟨Φ, ?_, fun p hp => hΦ ⟨p, hp⟩, hΦ1⟩
  intro y hy
  by_cases hyD : y ∈ Set.range (D.domRestrict χ)
  · -- on the image of `D` the extension is `f` read through the open embedding
    obtain ⟨p, rfl⟩ := hyD
    have hpZ : (p : ℝ × ℂ) ∉ Z := fun hpZ => hy ⟨p, ⟨p.2, hpZ⟩, rfl⟩
    have hpre : D.domRestrict χ ⁻¹' (χ '' (D ∩ Z))ᶜ ⊆ {q : D | (q : ℝ × ℂ) ∉ Z} :=
      fun q hq hqZ => hq ⟨q, ⟨q.2, hqZ⟩, rfl⟩
    have hval : Filter.Tendsto (fun q : D => (q : ℝ × ℂ)) (nhdsWithin p {q : D | (q : ℝ × ℂ) ∉ Z})
        (nhdsWithin (p : ℝ × ℂ) (D \ Z)) :=
      continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin fun q hq => ⟨q.2, hq⟩
    have hfp : Filter.Tendsto (fun q : D => f q) (nhdsWithin p {q : D | (q : ℝ × ℂ) ∉ Z})
        (nhds (f p)) := (hf p ⟨p.2, hpZ⟩).tendsto.comp hval
    change Filter.Tendsto Φ (nhdsWithin (D.domRestrict χ p) (χ '' (D ∩ Z))ᶜ) (nhds (Φ (χ p)))
    rw [← hemb.map_nhdsWithin_preimage_eq, Filter.tendsto_map'_iff, hΦ p]
    refine (hfp.mono_left (nhdsWithin_mono _ hpre)).congr fun q => (hΦ q).symm
  · -- off the image of `D` the extension is `1` near `y`, the image of `C` being closed
    have hclosed : IsClosed (χ '' C) := (hC.image_of_continuousOn (hχ.mono hCD)).isClosed
    have hyC : y ∉ χ '' C := fun ⟨p, hp, hpy⟩ => hyD ⟨⟨p, hCD hp⟩, hpy⟩
    have hev : Φ =ᶠ[nhds y] fun _ => 1 :=
      Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds hyC) fun z hz => hΦ1 z hz
    exact (continuousAt_const.congr hev.symm).continuousWithinAt

end Clasper
