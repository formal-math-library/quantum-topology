/-
Homeomorphisms from maps with equal fibres, and the transfer of standard slices.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Slices
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Comparing two maps over open sets of the base

Two open continuous maps with the same fibres have homeomorphic images; a standard slice passes
to a map that is the same over the slab up to a homeomorphism of preimages.

## Main definitions

* `BranchedCover.fibreHomeomorph`: the homeomorphism between the two images.

## Main results

* `BranchedCover.IsStandardSlice.of_preimage_homeomorph`.
-/

open Set Topology Function

noncomputable section

namespace BranchedCover

variable {M M' X X' : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace X]
  [TopologicalSpace X']

variable {A : Type*} [TopologicalSpace A] [Nonempty A]

/-- Two continuous open maps with the same fibres have homeomorphic images. -/
def fibreHomeomorph (f : A → X) (f' : A → X') (hf : Continuous f) (hfo : IsOpenMap f)
    (hf' : Continuous f') (hfo' : IsOpenMap f') (h : ∀ a b, f a = f b ↔ f' a = f' b) :
    OpenPartialHomeomorph X X' where
  toFun x := f' (invFun f x)
  invFun x := f (invFun f' x)
  source := range f
  target := range f'
  map_source' x _ := mem_range_self _
  map_target' x _ := mem_range_self _
  left_inv' x hx := by
    obtain ⟨a, rfl⟩ := hx
    exact ((h _ _).2 (invFun_eq ⟨_, rfl⟩)).trans (invFun_eq ⟨a, rfl⟩)
  right_inv' x hx := by
    obtain ⟨a, rfl⟩ := hx
    exact ((h _ _).1 (invFun_eq ⟨_, rfl⟩)).trans (invFun_eq ⟨a, rfl⟩)
  open_source := hfo.isOpen_range
  open_target := hfo'.isOpen_range
  continuousOn_toFun := by
    rintro _ ⟨a, rfl⟩
    have ha : ∀ b, f' (invFun f (f b)) = f' b := fun b => (h _ _).1 (invFun_eq ⟨b, rfl⟩)
    refine ContinuousAt.continuousWithinAt (tendsto_nhds.2 fun U hU hUa => ?_)
    refine Filter.mem_of_superset ((hfo _ (hU.preimage hf')).mem_nhds ⟨a, ?_, rfl⟩) ?_
    · rwa [mem_preimage, ← ha a]
    · rintro _ ⟨b, hb, rfl⟩
      rwa [mem_preimage, ha b]
  continuousOn_invFun := by
    rintro _ ⟨a, rfl⟩
    have ha : ∀ b, f (invFun f' (f' b)) = f b := fun b => (h _ _).2 (invFun_eq ⟨b, rfl⟩)
    refine ContinuousAt.continuousWithinAt (tendsto_nhds.2 fun U hU hUa => ?_)
    refine Filter.mem_of_superset ((hfo' _ (hU.preimage hf)).mem_nhds ⟨a, ?_, rfl⟩) ?_
    · rwa [mem_preimage, ← ha a]
    · rintro _ ⟨b, hb, rfl⟩
      rwa [mem_preimage, ha b]

/-- The homeomorphism takes the first image of a point to the second. -/
theorem fibreHomeomorph_apply {f : A → X} {f' : A → X'} {hf : Continuous f} {hfo : IsOpenMap f}
    {hf' : Continuous f'} {hfo' : IsOpenMap f'} {h : ∀ a b, f a = f b ↔ f' a = f' b} (a : A) :
    fibreHomeomorph f f' hf hfo hf' hfo' h (f a) = f' a :=
  (h _ _).1 (invFun_eq ⟨a, rfl⟩)

/-- A standard slice is passed on to a map which over the slab is like a map with that slice. -/
theorem IsStandardSlice.of_preimage_homeomorph {p' : M' → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {K K' : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {θ δ : ℝ}
    (h : IsStandardSlice p' K' θ δ) (g : OpenPartialHomeomorph M M')
    (hsrc : p ⁻¹' (axisPoint '' segmentSlab θ δ) ⊆ g.source)
    (heq : ∀ x ∈ g.source, p' (g x) = p x)
    (htgt : p' ⁻¹' (axisPoint '' segmentSlab θ δ) ⊆ g.target)
    (hK : K ∩ axisPoint '' segmentSlab θ δ = K' ∩ axisPoint '' segmentSlab θ δ) :
    IsStandardSlice p K θ δ where
  pos := h.pos
  lt_pi := h.lt_pi
  branch := hK.trans h.branch
  exists_param := by
    obtain ⟨j, hj, hrange, hpj⟩ := h.exists_param
    have hmem : ∀ q, j q ∈ g.target := fun q => htgt (hrange.subset (mem_range_self q))
    have hp : ∀ q, p (g.symm (j q)) = p' (j q) := fun q => by
      rw [← heq _ (g.map_target (hmem q)), g.right_inv (hmem q)]
    refine ⟨fun q => g.symm (j q), ?_, ?_, fun q => (hp q).trans (hpj q)⟩
    · refine .of_continuous_injective_isOpenMap (g.continuousOn_symm.comp_continuous hj.continuous
        hmem) (fun a b hab => hj.injective (g.symm.injOn (hmem a) (hmem b) hab)) fun U hU => ?_
      rw [← image_image g.symm j]
      exact g.isOpen_image_symm_of_subset_target (hj.isOpenMap U hU) (by
        rintro _ ⟨q, -, rfl⟩; exact hmem q)
    · refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨q, rfl⟩
        rw [mem_preimage, hp]
        exact hrange.subset (mem_range_self q)
      · have hxs := hsrc hx
        obtain ⟨q, hq⟩ : g x ∈ range j := by
          rw [hrange, mem_preimage, heq x hxs]
          exact hx
        exact ⟨q, by simp only [hq, g.left_inv hxs]⟩

end BranchedCover
