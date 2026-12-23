/-
The Euler measure and the point measures of a domain under a homeomorphism of surfaces.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.IND.EulerMeasureSum
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.SymmetricProduct.Basic

/-!
# Measures of domains under homeomorphisms

A homeomorphism of surfaces carries regions, crossings and quarters to regions, crossings and
quarters.  So the Euler measure and the point measures of a function that is constant on the
regions of the image curves are those of its pullback.

## Main results

* `FloerAnalysis.eulerMeasure_image`: the Euler measure.
* `FloerAnalysis.pointMeasure_image`: the point measure at a tuple.
-/

open Set Topology Function

noncomputable section

namespace FloerAnalysis

universe u

variable {S S' : Type u} [TopologicalSpace S] [TopologicalSpace S'] (h : S ≃ₜ S') {d : ℕ}
  (a b : Fin d → Set S)

/-- The union of the image curves is the image of the union. -/
theorem curveUnion_image : curveUnion (fun k => h '' a k) = h '' curveUnion a :=
  (image_iUnion (f := h) (s := a)).symm

/-- The complement of the image curves is the image of the complement. -/
theorem offCurves_image :
    offCurves (fun k => h '' a k) (fun k => h '' b k) = h '' offCurves a b := by
  rw [offCurves, offCurves, curveUnion_image, curveUnion_image, ← image_union,
    image_compl_eq h.bijective]

/-- The regions of the image curves are the images of the regions. -/
theorem regions_image :
    regions (fun k => h '' a k) (fun k => h '' b k) = (h '' ·) '' regions a b := by
  rw [regions, regions, offCurves_image, image_image, image_image]
  exact image_congr fun p hp => (h.image_connectedComponentIn hp).symm

/-- The chart of the image that corresponds to a chart of the surface. -/
def pushChart (c : OpenPartialHomeomorph (univ : Set S) ℂ) :
    OpenPartialHomeomorph (univ : Set S') ℂ :=
  (((Homeomorph.Set.univ S').trans h.symm).trans
    (Homeomorph.Set.univ S).symm).transOpenPartialHomeomorph c

/-- The middle of a quarter goes to the middle of the quarter. -/
theorem quadrantPoint_pushChart (c : OpenPartialHomeomorph (univ : Set S) ℂ) (j : ZMod 4) :
    quadrantPoint (pushChart h c) j = h (quadrantPoint c j) :=
  rfl

variable {h a b}

/-- Crossing charts go to crossing charts. -/
theorem isCrossingChart_pushChart {p : S} {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : Manifold3.IsCrossingChart univ (curveUnion a) (curveUnion b) p c) :
    Manifold3.IsCrossingChart univ (curveUnion fun k => h '' a k) (curveUnion fun k => h '' b k)
      (h p) (pushChart h c) := by
  rw [curveUnion_image, curveUnion_image]
  refine ⟨hc.1, congrArg h hc.2.1, fun z hz => ?_⟩
  rw [show (((pushChart h c).symm z : (univ : Set S')) : S') = h (c.symm z : S) from rfl,
    h.injective.mem_set_image, h.injective.mem_set_image]
  exact hc.2.2 z hz

/-- The image of a crossing is a crossing, and every crossing of the image curves is one. -/
theorem isCrossing_image {p : S} :
    IsCrossing (fun k => h '' a k) (fun k => h '' b k) (h p) ↔ IsCrossing a b p := by
  constructor
  · rintro ⟨c, hc⟩
    have h1 := isCrossingChart_pushChart (h := h.symm) hc
    simp only [image_image, h.symm_apply_apply, image_id'] at h1
    exact ⟨_, h1⟩
  · rintro ⟨c, hc⟩
    exact ⟨_, isCrossingChart_pushChart hc⟩

variable (h) in
/-- The bijection of the crossings. -/
def crossingEquiv : {p : S // IsCrossing a b p} ≃
    {q : S' // IsCrossing (fun k => h '' a k) (fun k => h '' b k) q} :=
  h.toEquiv.subtypeEquiv fun _ => isCrossing_image.symm

/-- A region and its image have as many corners. -/
theorem cornerCount_image [ChartedSpace ℂ S] [ChartedSpace ℂ S'] {R : Set S}
    (hR : R ∈ regions a b) :
    cornerCount (fun k => h '' a k) (fun k => h '' b k) (h '' R) = cornerCount a b R := by
  set E := crossingEquiv h (a := a) (b := b)
  rw [IND.cornerCount_eq_ncard (regions_image h a b ▸ mem_image_of_mem _ hR)
      (fun q => pushChart h (crossingChart (E.symm q).2)) fun q => ?_,
    FurtherNotions.cornerCount_eq_ncard_crossings,
    ← ncard_image_of_injective _ (E.prodCongr (Equiv.refl (ZMod 4))).injective,
    Equiv.image_eq_preimage_symm]
  · congr 1
    ext ⟨q, j⟩
    rw [mem_ofPred_eq, quadrantPoint_pushChart, h.injective.mem_set_image]
    rfl
  · have h1 := isCrossingChart_pushChart (h := h) (Classical.choose_spec (E.symm q).2)
    rwa [show h (E.symm q).1 = q.1 from h.apply_symm_apply q.1] at h1

/-- **The Euler measure is carried.** -/
theorem eulerMeasure_image [ChartedSpace ℂ S] [ChartedSpace ℂ S'] {f : S' → ℤ}
    (hf : ∀ R ∈ regions (fun k => h '' a k) (fun k => h '' b k), ∀ s ∈ R,
      f s = regionValue f R) :
    eulerMeasure (fun k => h '' a k) (fun k => h '' b k) f = eulerMeasure a b (f ∘ h) := by
  rw [eulerMeasure, eulerMeasure, regions_image,
    finsum_mem_image (image_injective.2 h.injective).injOn]
  refine finsum_mem_congr rfl fun R hR => ?_
  have hv : regionValue f (h '' R) = regionValue (f ∘ h) R := by
    have hne : R.Nonempty := by
      obtain ⟨p, hp, rfl⟩ := hR
      exact ⟨p, mem_connectedComponentIn hp⟩
    rw [← hf _ (regions_image h a b ▸ mem_image_of_mem _ hR) _ (mem_image_of_mem h hne.some_mem),
      regionValue, dif_pos hne]
    rfl
  rw [hv, cornerCount_image hR, AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph (h.image R)]

/-- The point measure at one point is carried. -/
theorem pointMeasureAt_image {f : S' → ℤ}
    (hf : ∀ x ∈ offCurves (fun k => h '' a k) (fun k => h '' b k),
      ∀ y ∈ connectedComponentIn (offCurves (fun k => h '' a k) fun k => h '' b k) x, f y = f x)
    (p : S) :
    pointMeasureAt (fun k => h '' a k) (fun k => h '' b k) f (h p) =
      pointMeasureAt a b (f ∘ h) p := by
  by_cases hp : IsCrossing a b p
  · have hq : IsCrossing (fun k => h '' a k) (fun k => h '' b k) (h p) := isCrossing_image.2 hp
    obtain ⟨e₁, e₂, h₁, h₂, hflip⟩ := CornerChart.exists_quarterFlip hf
      (Classical.choose_spec hq) (isCrossingChart_pushChart (Classical.choose_spec hp))
    rw [pointMeasureAt, pointMeasureAt, dif_pos hp, dif_pos hq]
    congr 1
    refine Fintype.sum_bijective _ (IND.involutive_quarterFlip h₁ h₂).bijective _ _ fun j => ?_
    exact congrArg Int.cast (hflip j)
  · rw [pointMeasureAt, pointMeasureAt, dif_neg hp, dif_neg (mt isCrossing_image.1 hp)]

/-- **The point measure at a tuple is carried.** -/
theorem pointMeasure_image {f : S' → ℤ}
    (hf : ∀ x ∈ offCurves (fun k => h '' a k) (fun k => h '' b k),
      ∀ y ∈ connectedComponentIn (offCurves (fun k => h '' a k) fun k => h '' b k) x, f y = f x)
    (x : SymmetricProductSpace S d) :
    pointMeasure (fun k => h '' a k) (fun k => h '' b k) f (SymmetricProductSpace.map h x) =
      pointMeasure a b (f ∘ h) x := by
  rw [pointMeasure, pointMeasure, SymmetricProductSpace.points_map, Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => pointMeasureAt_image hf p)

end FloerAnalysis
