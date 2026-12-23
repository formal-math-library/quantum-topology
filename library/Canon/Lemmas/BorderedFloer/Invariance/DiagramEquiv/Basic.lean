/-
Diffeomorphisms of bordered diagrams that are the identity in the charts at the puncture.
-/
import Canon.BorderedFloer.HolomorphicCurves
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Diffeomorphisms of bordered diagrams

An identification of two bordered diagrams is an orientation preserving diffeomorphism of the
surfaces, the identity in the charts at the puncture, that carries each arc to the one with the
same number and the circles of each family to those of the other.  It carries the region of the
basepoint and the generators along, with the same occupied arcs.

## Main definitions

* `BorderedFloer.DiagramEquiv`: the identifications.
* `BorderedFloer.DiagramEquiv.generatorEquiv`: the generators correspond.

## Main results

* `BorderedFloer.DiagramEquiv.image_baseRegion`: the region of the basepoint is carried along.
* `BorderedFloer.DiagramEquiv.occupied_generatorEquiv`: the occupied arcs are the same.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- An identification of bordered diagrams with the same directions of the ends. -/
structure DiagramEquiv (H H' : AnalyticBorderedDiagram Z) where
  /-- The diffeomorphism of the surfaces. -/
  map : H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H'.Surface
  /-- It preserves orientation. -/
  positive : ∀ a, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) map a : ℂ →L[ℝ] ℂ).det
  /-- The ends have the same directions. -/
  angle_eq : H'.angle = H.angle
  /-- It carries the chart at the puncture to that of the second diagram. -/
  chart_image : map '' H.endChart.source = H'.endChart.source
  /-- In these charts it is the identity. -/
  chart_eq : ∀ a ∈ H.endChart.source, H'.endChart (map a) = H.endChart a
  /-- The renumbering of the α-circles. -/
  alphaPerm : Fin H.alphaCount ≃ Fin H'.alphaCount
  /-- The renumbering of the β-circles. -/
  betaPerm : Fin H.genus ≃ Fin H'.genus
  /-- The α-circles correspond. -/
  alpha_image : ∀ i, map '' range (H.alpha i) = range (H'.alpha (alphaPerm i))
  /-- The β-circles correspond. -/
  beta_image : ∀ j, map '' range (H.beta j) = range (H'.beta (betaPerm j))
  /-- The arcs correspond with their numbers. -/
  arc_image : ∀ i, map '' range (H.arc i) = range (H'.arc i)

namespace DiagramEquiv

variable {H H' : AnalyticBorderedDiagram Z} (e : DiagramEquiv H H')

/-- The diffeomorphism is injective. -/
theorem injective_map : Function.Injective e.map := e.map.injective

/-- The diffeomorphism as a homeomorphism. -/
def homeo : H.Surface ≃ₜ H'.Surface := e.map.toHomeomorph

/-- The homeomorphism has the values of the diffeomorphism. -/
theorem homeo_apply (a : H.Surface) : e.homeo a = e.map a := rfl

include e in
/-- The genera are equal. -/
theorem genus_eq : H'.genus = H.genus := by
  simpa using (Fintype.card_congr e.betaPerm).symm

/-- A point is carried into the chart exactly if it is in the chart. -/
theorem map_mem_source_iff {a : H.Surface} :
    e.map a ∈ H'.endChart.source ↔ a ∈ H.endChart.source := by
  rw [← e.chart_image]
  exact e.map.injective.mem_set_image

/-- The puncture is carried to the puncture. -/
theorem map_puncture : e.map H.puncture = H'.puncture := by
  obtain ⟨hp, h0, -⟩ := H.endChart_spec
  obtain ⟨hp', h0', -⟩ := H'.endChart_spec
  exact H'.endChart.injOn (e.map_mem_source_iff.2 hp) hp'
    ((e.chart_eq _ hp).trans (h0.trans h0'.symm))

/-- The inverse of the charts commute with the diffeomorphism. -/
theorem map_endChart_symm {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    e.map (H.endChart.symm z) = H'.endChart.symm z := by
  have ht : z ∈ H.endChart.target := H.endChart_spec.2.2.1 ▸ hz
  have hs := H.endChart.map_target ht
  refine H'.endChart.injOn (e.map_mem_source_iff.2 hs)
    (H'.endChart.map_target (H'.endChart_spec.2.2.1 ▸ hz)) ?_
  rw [e.chart_eq _ hs, H.endChart.right_inv ht,
    H'.endChart.right_inv (H'.endChart_spec.2.2.1 ▸ hz)]

/-- The α-curves correspond. -/
theorem image_alphaSet : e.map '' H.alphaSet = H'.alphaSet := by
  simp only [AnalyticBorderedDiagram.alphaSet, image_union, image_iUnion, image_singleton,
    e.map_puncture, e.alpha_image, e.arc_image]
  rw [e.alphaPerm.surjective.iUnion_comp fun i => range (H'.alpha i)]

/-- The β-circles correspond. -/
theorem image_betaSet : e.map '' H.betaSet = H'.betaSet := by
  simp only [AnalyticBorderedDiagram.betaSet, image_iUnion, e.beta_image]
  exact e.betaPerm.surjective.iUnion_comp fun j => range (H'.beta j)

/-- The points off the curves correspond. -/
theorem image_compl_curves :
    e.map '' (H.alphaSet ∪ H.betaSet)ᶜ = (H'.alphaSet ∪ H'.betaSet)ᶜ := by
  rw [image_compl_eq (f := e.map) ⟨e.injective_map, e.map.surjective⟩, image_union,
    e.image_alphaSet, e.image_betaSet]

/-- A point is carried into the α-curves exactly if it is on them. -/
theorem map_mem_alphaSet_iff {a : H.Surface} : e.map a ∈ H'.alphaSet ↔ a ∈ H.alphaSet := by
  rw [← e.image_alphaSet]
  exact e.map.injective.mem_set_image

/-- A point is carried into the β-circles exactly if it is on them. -/
theorem map_mem_betaSet_iff {a : H.Surface} : e.map a ∈ H'.betaSet ↔ a ∈ H.betaSet := by
  rw [← e.image_betaSet]
  exact e.map.injective.mem_set_image

/-- The rays of the basepoint correspond. -/
theorem image_baseRay : e.map '' H.baseRay = H'.baseRay := by
  rw [AnalyticBorderedDiagram.baseRay, image_image]
  exact image_congr fun r hr => e.map_endChart_symm (by simp [abs_of_pos hr.1, hr.2])

/-- **The regions of the basepoint correspond.** -/
theorem image_baseRegion : e.map '' H.baseRegion = H'.baseRegion := by
  have hcomp : ∀ a ∈ (H.alphaSet ∪ H.betaSet)ᶜ,
      e.map '' connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a =
        connectedComponentIn (H'.alphaSet ∪ H'.betaSet)ᶜ (e.map a) := fun a ha => by
    rw [← e.image_compl_curves]
    exact e.homeo.image_connectedComponentIn ha
  have hmem : ∀ a ∈ H.baseRay, a ∈ (H.alphaSet ∪ H.betaSet)ᶜ := fun a ha hc => by
    rcases hc with h | h
    · exact (DomainFiniteness.baseRay_subset H ha).2 h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (H.circle_spec.1 j).2 hj (DomainFiniteness.baseRay_subset H ha).1
  simp only [AnalyticBorderedDiagram.baseRegion, image_iUnion₂]
  rw [← e.image_baseRay, biUnion_image]
  exact iUnion₂_congr fun a ha => hcomp a (hmem a ha)

/-- A point is carried into the region of the basepoint exactly if it lies in that region. -/
theorem map_mem_baseRegion_iff {a : H.Surface} : e.map a ∈ H'.baseRegion ↔ a ∈ H.baseRegion := by
  rw [← e.image_baseRegion]
  exact e.map.injective.mem_set_image

/-- The inverse identification. -/
def symm : DiagramEquiv H' H where
  map := e.map.symm
  positive b := by
    have h := FloerAnalysis.det_mfderiv_pos_of_leftInverse (g := e.map.symm) (f := e.map)
      (x := e.map.symm b) (e.map.symm.mdifferentiable (by simp) _)
      (e.map.mdifferentiable (by simp) _) (Eventually.of_forall e.map.symm_apply_apply)
      (e.positive _)
    rwa [e.map.apply_symm_apply] at h
  angle_eq := e.angle_eq.symm
  chart_image := by
    rw [← e.chart_image, image_image]
    simp
  chart_eq b hb := by
    rw [← e.chart_eq _ (e.map_mem_source_iff.1 (by rwa [e.map.apply_symm_apply]))]
    rw [e.map.apply_symm_apply]
  alphaPerm := e.alphaPerm.symm
  betaPerm := e.betaPerm.symm
  alpha_image i := by
    conv_lhs => rw [← e.alphaPerm.apply_symm_apply i, ← e.alpha_image, image_image]
    simp
  beta_image j := by
    conv_lhs => rw [← e.betaPerm.apply_symm_apply j, ← e.beta_image, image_image]
    simp
  arc_image i := by
    rw [← e.arc_image, image_image]
    simp

/-- The inverse undoes the diffeomorphism. -/
theorem symm_map_image (s : Set H.Surface) : e.symm.map '' (e.map '' s) = s := by
  simp [symm, image_image]

/-- The image of a generator is a generator. -/
theorem isGenerator_image {x : Set H.Surface} (hx : H.IsGenerator x) :
    H'.IsGenerator (e.map '' x) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have key : ∀ s : Set H.Surface, (∃! a, a ∈ x ∧ a ∈ s) →
      ∃! b, b ∈ e.map '' x ∧ b ∈ e.map '' s := by
    rintro s ⟨a, ⟨ha, has⟩, hu⟩
    refine ⟨e.map a, ⟨mem_image_of_mem _ ha, mem_image_of_mem _ has⟩, ?_⟩
    rintro _ ⟨⟨c, hc, rfl⟩, hcs⟩
    exact congrArg e.map (hu c ⟨hc, e.map.injective.mem_set_image.1 hcs⟩)
  refine ⟨?_, fun j => ?_, fun i => ?_, fun i => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨e.map_mem_alphaSet_iff.2 (h1 ha).1.1,
      fun h => (h1 ha).1.2 (e.map.injective (h.trans e.map_puncture.symm))⟩,
      e.map_mem_betaSet_iff.2 (h1 ha).2⟩
  · rw [← e.betaPerm.apply_symm_apply j, ← e.beta_image]
    exact key _ (h2 _)
  · rw [← e.alphaPerm.apply_symm_apply i, ← e.alpha_image]
    exact key _ (h3 _)
  · rw [← e.arc_image, ← image_inter e.injective_map]
    exact (h4 i).image _

/-- **The generators correspond.** -/
def generatorEquiv : H.Generator ≃ H'.Generator where
  toFun x := ⟨e.map '' x.1, e.isGenerator_image x.2⟩
  invFun y := ⟨e.symm.map '' y.1, e.symm.isGenerator_image y.2⟩
  left_inv x := Subtype.ext (e.symm_map_image x.1)
  right_inv y := Subtype.ext (e.symm.symm_map_image y.1)

/-- The generator of an identification is the image. -/
theorem generatorEquiv_coe (x : H.Generator) : (e.generatorEquiv x).1 = e.map '' x.1 := rfl

/-- **The occupied arcs are the same.** -/
theorem occupied_generatorEquiv (x : H.Generator) :
    H'.occupied (e.generatorEquiv x) = H.occupied x := by
  classical
  ext i
  simp only [AnalyticBorderedDiagram.occupied, Finset.mem_filter, Finset.mem_univ, true_and,
    e.generatorEquiv_coe, ← e.arc_image, ← image_inter e.injective_map, image_nonempty]

end DiagramEquiv

end BorderedFloer
