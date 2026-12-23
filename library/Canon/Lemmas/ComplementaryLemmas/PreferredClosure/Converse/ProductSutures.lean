/-
The sutures of the exterior of a knot in an attached product.
-/
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.Converse.ProductLoops
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.Converse.ThinMeridian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CappedTrace

/-!
# The sutures of the exterior of a knot in an attached product

A closure of the exterior of a knot is a thinner exterior with `S × S¹` attached.  The sutures lie
in the product, and they are null-homotopic in `S`, as they bound discs in the solid torus of the
knot.

## Main results

* `ComplementaryLemmas.PreferredClosure.nullhomotopic_fst_collarLoop`
-/

open Set Topology Function
open Knot FurtherProofs.InstantonKnot Sutured
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.PreferredClosure

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] {K : Link (𝓡 3) Z 1} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] {oY : Manifold.Orientation I Y}
  {C : γ.Closure oY} {j : M → Z} {T : Tube K} {S : Type*} [TopologicalSpace S]
  {δ : Circle → S} {i : T.exterior → Y} {k : S × Circle → Y} {oZ : Manifold.Orientation (𝓡 3) Z}

/-- **The sutures are null-homotopic** in the surface factor of the product. -/
theorem nullhomotopic_fst_collarLoop (h : IsProductAttached T δ i k)
    (hT : T.exterior ⊆ j '' (𝓡∂ 3).interior M) (hi : ∀ x hx, C.inclM x = i ⟨j x, hx⟩)
    (hE : γ.IsKnotExterior K j oZ) (hj : Injective j) (n : Fin γ.numAnnuli) :
    (ContinuousMap.fst.comp ((productCoord h hT hi).comp
      (collarLoop (γ := γ) hT hj n 0))).Nullhomotopic := by
  obtain ⟨T₁, hje, hjs, ho, hr, -, -, ht⟩ := hE
  obtain ⟨t, ht⟩ := ht n
  have hT₁ : T.exterior ⊆ interior T₁.exterior := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hT hy
    rw [← hr]
    by_contra h1
    exact ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left hx
      ((isBoundaryPoint_iff_mem_frontier hje hjs (bijective_mfderiv_of_preserves ho) x).2
        ⟨subset_closure (mem_range_self x), h1⟩)
  have hs (y : ↥(T₁.exterior ∩ T.closedTube)) :
      j (hje.toHomeomorph.symm ⟨y, hr.ge y.2.1⟩) = y :=
    congrArg Subtype.val (hje.toHomeomorph.apply_symm_apply _)
  let e : C(↥(T₁.exterior ∩ T.closedTube), {x : M // j x ∈ T.closedTube}) :=
    ⟨fun y => ⟨hje.toHomeomorph.symm ⟨y, hr.ge y.2.1⟩, (hs y).symm ▸ y.2.2⟩,
      (hje.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  let c : C(Circle, ↥(T₁.exterior ∩ T.closedTube)) :=
    ⟨fun z => ⟨j (γ.suture n z), hr.le ⟨_, rfl⟩, (collarLoop (γ := γ) hT hj n 0 z).2⟩,
      (hje.continuous.comp ((γ.collar n).contMDiff.continuous.comp (by fun_prop))).subtype_mk _⟩
  have hc : e.comp c = collarLoop hT hj n 0 := ContinuousMap.ext fun z => Subtype.ext (hj (hs _))
  rw [← hc]
  refine nullhomotopic_meridian hT₁ ((ContinuousMap.fst.comp (productCoord h hT hi)).comp e)
    ⟨δ, h.isEmbedding_boundary.continuous⟩ (fun s z hz => ?_) t c fun z => ?_
  · exact congrArg Prod.fst (productCoord_eq h hT hi (hs _))
  · obtain ⟨⟨t', w⟩, ⟨rfl, hw⟩, hz⟩ := ht.le ⟨_, mem_range_self z, rfl⟩
    exact ⟨⟨w, hw⟩, hz.symm⟩

end ComplementaryLemmas.PreferredClosure
