/-
Handleslide invariance reduces to quadruples for slides of upper circles.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.HS.UpperSlide
import Canon.Lemmas.FloerAnalysis.ISO.DualDiagram
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm
import Canon.Lemmas.Manifold3.Handlebody

/-!
# The reduction to slides of upper circles

The points that a slide respects lie off the circles of both diagrams.  A slide of lower circles
is one of upper circles of the interchanged diagrams, whose hat complexes are dual.  So quadruples
for all slides of upper circles, with invariance under isotopy, give invariance under handleslides.

## Main results

* `FloerAnalysis.HS.notMem_circles_of_isHandleslide`: the marked points stay off the circles.
* `FloerAnalysis.HS.areEquivalentForGenericPaths_of_isHandleslide`: the reduction.
-/

noncomputable section

open scoped Manifold ContDiff
open HeegaardFloer Set

namespace FloerAnalysis.HS

/-- The boundary circles of the plane pair of pants lie in it. -/
theorem sphere_subset_discWithHoles {s : Set ℂ}
    (hs : s ∈ ({Metric.sphere 0 3, Metric.sphere 0 (1 / 4), Metric.sphere 1 (1 / 4)} :
      Set (Set ℂ))) : s ⊆ Manifold3.discWithHoles 2 := by
  intro ζ hζ
  refine ⟨?_, fun n hn => ?_⟩ <;>
    rcases hs with rfl | rfl | rfl <;>
    simp only [mem_sphere_iff_norm, sub_zero] at hζ
  · norm_num [hζ]
  · norm_num [hζ]
  · have := norm_le_norm_add_norm_sub' ζ 1
    norm_num
    norm_num at this
    linarith [norm_sub_rev (1 : ℂ) ζ]
  · have := norm_sub_norm_le ζ (n : ℂ)
    interval_cases n <;> norm_num at this ⊢ <;> linarith
  · have := norm_sub_norm_le (n : ℂ) ζ
    interval_cases n <;> norm_num [norm_sub_rev (1 : ℂ) ζ] at this ⊢ <;> linarith
  · have := norm_sub_norm_le (1 : ℂ) (1 - ζ)
    interval_cases n <;> norm_num [norm_sub_rev (1 : ℂ) ζ] at this ⊢ <;> linarith

variable {D D' : PointedDiagram} {z : Finset D.Surface} {z' : Finset D'.Surface}

/-- The points that a handleslide respects lie off the new circles too. -/
theorem notMem_circles_of_isHandleslide
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i))
    (h : D.IsHandleslide (z : Set D.Surface) D' (z' : Set D'.Surface)) :
    ∀ p ∈ z', ∀ i, p ∉ range (D'.lower i) ∪ range (D'.upper i) := by
  obtain ⟨e, -, hez, h⟩ := h
  intro p hp
  obtain ⟨q, hq, rfl⟩ : p ∈ e '' (z : Set D.Surface) := hez ▸ hp
  have hinj : Function.Injective ⇑e := e.toEquiv.injective
  have kept : ∀ {γ : Fin D.d → Circle → D.Surface} {γ' : Fin D'.d → Circle → D'.Surface},
      range (fun i => range (e ∘ γ i)) = range (range ∘ γ') → (∀ i, q ∉ range (γ i)) →
      ∀ i, e q ∉ range (γ' i) := fun {γ γ'} he hγ i hi => by
    obtain ⟨l, hl⟩ : range (γ' i) ∈ range (fun i => range (e ∘ γ i)) := he ▸ mem_range_self i
    simp only at hl
    rw [← hl, range_comp, hinj.mem_set_image] at hi
    exact hγ l hi
  have slid : ∀ {γ : Fin D.d → Circle → D.Surface} {γ' : Fin D'.d → Circle → D'.Surface},
      IsSmoothHandleslide (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ γ i) γ' →
      (∀ i, q ∉ range (γ i)) → ∀ i, e q ∉ range (γ' i) := by
    rintro γ γ' ⟨σ, i₀, j₀, -, hsame, U, P, -, -, -, -, -, hoff, -, heq⟩ hγ i
    obtain ⟨l, rfl⟩ := σ.surjective i
    by_cases hl : l = j₀
    · subst hl
      intro hi
      have hmem : range (γ' (σ l)) ∈ ({P '' Metric.sphere 0 3, P '' Metric.sphere 0 (1 / 4),
          P '' Metric.sphere 1 (1 / 4)} : Set (Set D'.Surface)) := heq ▸ by simp
      refine disjoint_left.1 hoff ?_ (Or.inr hp)
      rcases hmem with hm | hm | hm <;> rw [hm] at hi <;>
        exact image_mono (sphere_subset_discWithHoles (by simp)) hi
    · rw [hsame l hl, range_comp, hinj.mem_set_image]
      exact hγ l
  have hl : ∀ i, q ∉ range (D.lower i) := fun i hi => hz q hq i (Or.inl hi)
  have hu : ∀ i, q ∉ range (D.upper i) := fun i hi => hz q hq i (Or.inr hi)
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact fun i hi => hi.elim (kept h₁ hl i) (slid h₂ hu i)
  · exact fun i hi => hi.elim (slid h₂ hl i) (kept h₁ hu i)

/-- What the construction of quadruples is to deliver: one for every slide of an upper circle,
the two diagrams having one surface through a biholomorphism. -/
def HasQuadruples : Prop :=
  ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface)
    (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface),
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
    D.IsAdmissible → D'.IsAdmissible → e '' range D.w = range D'.w →
    e '' (z : Set D.Surface) = (z' : Set D'.Surface) →
    range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower) →
    IsSmoothHandleslide (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i) D'.upper →
    HasSlideQuadruple D z D' z'

/-- A slide of upper circles gives equivalence: its reverse is one too. -/
theorem areEquivalentForGenericPaths_of_upperSlide
    (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
      D.IsAdmissible → D'.IsAdmissible →
      D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    (hmodel : HasQuadruples) (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i))
    (hz' : ∀ p ∈ z', ∀ i, p ∉ range (D'.lower i) ∪ range (D'.upper i))
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
    (hw : e '' range D.w = range D'.w) (hez : e '' (z : Set D.Surface) = (z' : Set D'.Surface))
    (hl : range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower))
    (hu : IsSmoothHandleslide (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i)
      D'.upper)
    (data : AnalyticData D) (data' : AnalyticData D') :
    AreHatEquivalentForGenericPaths data z data' z' := by
  have hw' : e.symm '' range D'.w = range D.w := by simp [← hw, image_image]
  have hez' : e.symm '' (z' : Set D'.Surface) = (z : Set D.Surface) := by
    simp [← hez, image_image]
  refine areEquivalentForGenericPaths_of_hasSlideQuadruple hiso hz hz' hD hD'
    (hmodel D D' z z' e hz hD hD' hw hez hl hu)
    (hmodel D' D z' z e.symm hz' hD' hD hw' hez' ?_ ?_) data data'
  · have := congrArg (fun A => image e.symm '' A) hl.symm
    simp only [← range_comp] at this
    refine Eq.trans ?_ (this.trans ?_)
    · exact congrArg range (funext fun i => range_comp _ _)
    · exact congrArg range (funext fun i => by simp [range_comp, image_image])
  · have := MOV.isSmoothHandleslide_pullback (MOV.d_eq_of_equiv e.toHomeomorph hw)
      (MOV.realDiffeomorph e) hu
    rwa [show ⇑(MOV.realDiffeomorph e).symm = ⇑e.symm from rfl, image_union, hw', hez'] at this

/-- **The reduction.**  Invariance under isotopy and quadruples for the slides of upper circles
give invariance under handleslides. -/
theorem areEquivalentForGenericPaths_of_isHandleslide
    (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
      D.IsAdmissible → D'.IsAdmissible →
      D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    (hmodel : HasQuadruples) (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i))
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (h : D.IsHandleslide (z : Set D.Surface) D' (z' : Set D'.Surface))
    (data : AnalyticData D) (data' : AnalyticData D') :
    AreHatEquivalentForGenericPaths data z data' z' := by
  have hz' := notMem_circles_of_isHandleslide hz h
  obtain ⟨e, hw, hez, ⟨hl, hu⟩ | ⟨hu, hl⟩⟩ := h
  · exact areEquivalentForGenericPaths_of_upperSlide hiso hmodel hz hz' hD hD' e hw hez hl hu
      data data'
  · exact Duality.areEquivalentForGenericPaths_of_dual
      (areEquivalentForGenericPaths_of_upperSlide (D := Duality.dual D) (D' := Duality.dual D')
        hiso hmodel (fun p hp i hi => hz p hp i hi.symm) (fun p hp i hi => hz' p hp i hi.symm)
        (Duality.isAdmissible_dual D hD) (Duality.isAdmissible_dual D' hD') e hw hez hu hl
        (Duality.dualData data) (Duality.dualData data'))

end FloerAnalysis.HS
