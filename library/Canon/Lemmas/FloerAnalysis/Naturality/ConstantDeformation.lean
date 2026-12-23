/-
Deformations of analytic data that keep the diagram.
-/
import Canon.FloerAnalysis.Naturality.Deformation
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# Deformations that keep the diagram

A deformation of analytic data for which the diagram, its complex structure and the set of almost
complex structures stand still is a family of paths in this set, as in the work of Ozsváth and
Szabó.

## Main results

* `FloerAnalysis.isDeformationFamily_const_iff`
* `FloerAnalysis.isGenericDeformation_const_iff`
-/

open scoped Manifold ContDiff Polynomial
open HeegaardFloer Set

namespace FloerAnalysis

variable {X : BasedThreeManifold} (D : AnalyticDiagram X.orientation)

/-- The identity carries a field to itself and to nothing else. -/
theorem carriesField_id_iff {D : AnalyticDiagram X.orientation}
    {K N : EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct} :
    CarriesField (D := D) (C := D) id K N ↔ K = N := by
  have h (x : D.SymProduct) (v : TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) :
      mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
        (id : D.SymProduct → D.SymProduct) x v = v :=
    congrArg (fun L => L v) mfderiv_id
  refine ⟨fun hK => funext fun x => ContinuousLinearMap.ext fun v => ?_, ?_⟩
  · exact (h x (K x v)).symm.trans ((hK x v).trans (congrArg (N x) (h x v)))
  · rintro rfl x v
    exact (h x (K x v)).trans (congrArg (K x) (h x v)).symm

/-- The diagram `D` is its own image under the identity. -/
theorem isImageDiagram_refl :
    IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D (Homeomorph.refl _) :=
  ⟨rfl, image_id _, image_id _, rfl, by simp, by simp, rfl⟩

/-- **Deformations of one diagram with one set of structures** are the families of paths in this
set. -/
theorem isDeformationFamily_const_iff (J J' : D.StructurePath) (T : ℝ)
    (U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct))
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) :
    IsDeformationFamily D J D J' T (fun _ => D) (fun _ => U) (fun _ => id) id K ↔
      IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U J J' T
        K := by
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨h0, h1, -, -, -, -, h⟩ s hs t
    obtain ⟨N, hN, hN', hK⟩ := h t s hs
    obtain rfl := carriesField_id_iff.1 hK
    exact ⟨⟨hN', hN⟩, fun ht => (h0 t ht).2 s hs, fun ht =>
      carriesField_id_iff.1 ((h1 t ht).2 s hs)⟩
  · refine ⟨fun t ht => ⟨rfl, fun s hs => (h s hs t).2.1 ht⟩,
      fun t ht => ⟨rfl, fun s hs => carriesField_id_iff.2 ((h s hs t).2.2 ht)⟩, fun _ => id,
      fun _ => ⟨_, rfl, isImageDiagram_refl D⟩, ?_, ?_,
      fun t s hs => ⟨_, (h s hs t).1.2, (h s hs t).1.1, carriesField_id_iff.2 rfl⟩⟩
    · refine ⟨fun _ => id, fun t => ⟨contMDiff_id, Function.bijective_id, fun x => ?_,
        fun x => (carries_id_iff x x).2 rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩, continuous_snd,
        contMDiffOn_snd⟩
      exact (congrArg (fun L : TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x => Function.Bijective L)
          mfderiv_id).mpr Function.bijective_id
    · have hD : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ D.inclusion := D.isDiagram.complexStructure.contMDiff
      have hI :=
        (ComplexStructurePath.contMDiff_tangent_smul_I (E := ℂ) (X := D.Surface)).continuous
      refine ((hD.continuous_tangentMap (by simp)).comp (hI.comp continuous_snd)).congr fun p => ?_
      exact congrArg (fun v : ℂ => (⟨D.inclusion p.2.1, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.inclusion p.2.1
        (Complex.I • v : ℂ)⟩ : TangentBundle (𝓡 3) X.carrier))
          (congrArg (fun L : ℂ →L[ℝ] ℂ => L p.2.2) (mfderiv_id (x := p.2.1))).symm

/-- **Generic deformations of one diagram** are the regular families of paths that lie at every time
in a contractible neighbourhood of the complex structure without spheres through the generators. -/
theorem isGenericDeformation_const_iff (J J' : D.StructurePath) (T : ℝ)
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) :
    IsGenericDeformation D J D J' T (fun _ => D) (fun _ => id) id K ↔
      IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric univ J J' T
          K ∧
        (∀ t, ∃ U, GenericPaths.IsNeighbourhoodFor D U ∧ ∀ s ∈ Icc (0 : ℝ) 1, K s t ∈ U) ∧
        IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K := by
  rw [← and_assoc, ← isDeformationFamily_const_iff]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨U, hU, h0, h1, h2, h, h3, h4, h5, hN⟩
    refine ⟨⟨h0, h1, h2, h, h3, h4, h5, fun t s hs => ?_⟩, fun t => ⟨U t, hU t, fun s hs => ?_⟩⟩
    · obtain ⟨N, -, hN⟩ := hN t s hs
      exact ⟨N, mem_univ _, hN⟩
    · obtain ⟨N, hN, -, hK⟩ := hN t s hs
      exact carriesField_id_iff.1 hK ▸ hN
  · rintro ⟨⟨h0, h1, h2, h, h3, h4, h5, hN⟩, hU⟩
    choose U hU hKU using hU
    refine ⟨U, hU, h0, h1, h2, h, h3, h4, h5, fun t s hs => ?_⟩
    obtain ⟨N, -, hN, hK⟩ := hN t s hs
    exact ⟨N, carriesField_id_iff.1 hK ▸ hKU t s hs, hN, hK⟩

end FloerAnalysis
