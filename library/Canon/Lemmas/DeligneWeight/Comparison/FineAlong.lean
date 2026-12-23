/-
Products of complexes that are fine along maps.
-/
import Canon.Lemmas.DeligneWeight.Comparison.DirectImage
import Canon.Lemmas.DeligneWeight.Comparison.Product

/-!
# Fine complexes on disjoint unions

Let the space `X` be the disjoint union of open subspaces `Y i`.  If complexes on the `Y i` are fine
over small parts of a subset, then so is their product on `X`.

## Main result

* `FurtherNotions.DeligneWeight.LocalComplex.isFineAlong_product`
-/

open Topology Set

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u u' v w

variable {X : Type u} {ι : Type w} {Y : ι → Type u'} {j : ∀ i, Y i → X}
  {F : ∀ i, LocalComplex.{u', v} (Y i)} [TopologicalSpace X] [∀ i, TopologicalSpace (Y i)]

/-- Let `X` be the disjoint union of the spaces `Y i`.  If the restrictions of complexes on the
`Y i` to the traces of a subset of `X` are fine along the inclusions, then so is the restriction of
the product. -/
theorem isFineAlong_product (hj : IsOpenEmbedding fun y : Σ i, Y i => j y.1 y.2)
    (hs : ∀ x, ∃ i y, j i y = x) {C : Set X}
    (h : ∀ i, ((F i).restrict (j i ⁻¹' C)).IsFineAlong (Subtype.val : ↥(j i ⁻¹' C) → Y i)) :
    ((product j F).restrict C).IsFineAlong (Subtype.val : ↥C → X) := by
  classical
  intro x N hN
  obtain ⟨i, y, rfl⟩ := hs x
  have hji : IsOpenEmbedding (j i) := hj.comp .sigmaMk
  obtain ⟨N', hN', hN'N, hfine⟩ := h i y (j i ⁻¹' N) (hji.continuous.continuousAt hN)
  refine ⟨j i '' N', hji.isOpenMap.image_mem_nhds hN', image_subset_iff.2 hN'N, fun hne => ?_⟩
  intro M hM
  let f (w : (Subtype.val ⁻¹' N' : Set ↥(j i ⁻¹' C))) : (Subtype.val ⁻¹' (j i '' N') : Set C) :=
    ⟨⟨j i w, w.1.2⟩, mem_image_of_mem _ w.2⟩
  have hf : Continuous f := ((hji.continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  obtain ⟨w₀⟩ : Nonempty (Subtype.val ⁻¹' N' : Set ↥(j i ⁻¹' C)) := by
    obtain ⟨z, w, hw, hwz⟩ := hne
    exact ⟨⟨⟨w, show j i w ∈ C from hwz ▸ z.2⟩, hw⟩⟩
  obtain ⟨s, hs, hsP⟩ := hfine ⟨w₀.1, w₀.2⟩ (fun w => f ⁻¹' M (f w)) fun w =>
    hf.continuousAt (hM _)
  let g (a : _ → ∀ i, (F i).A) : ∀ i, (F i).A :=
    Function.update (a (f w₀)) i (s fun w => a (f w) i)
  have hgi (a) : g a i = s fun w => a (f w) i := Function.update_self ..
  have hg (a) {i'} (hi : i' ≠ i) : g a i' = a (f w₀) i' := Function.update_of_ne hi ..
  refine ⟨AddMonoidHom.mk' g fun a b => funext fun i' => ?_, fun a => funext fun i' => ?_,
    fun V hV n m a ha i' => ?_⟩ <;> rcases eq_or_ne i' i with rfl | hi
  · exact (hgi _).trans ((map_add s _ _).trans (congrArg₂ (· + ·) (hgi a).symm (hgi b).symm))
  · exact (hg _ hi).trans (congrArg₂ (· + ·) (hg a hi).symm (hg b hi).symm)
  · exact (hgi fun _ => a).trans (hs (a i'))
  · exact hg (fun _ => a) hi
  · refine mem_of_eq_of_mem (hgi a) ((F i').anti ?_ (hsP _ (hV.preimage hf) n m _ fun w =>
      (F i').anti ?_ (ha (f w) i')))
    · rintro y' ⟨_, ⟨v, hv, rfl⟩, hvy⟩
      obtain ⟨w, hw, hwv⟩ := v.2
      obtain rfl := hji.injective (hwv.trans hvy)
      let u : (Subtype.val ⁻¹' N' : Set ↥(j i' ⁻¹' C)) :=
        ⟨⟨w, show j i' w ∈ C from hvy ▸ v.1.2⟩, hw⟩
      have hu : f u = v := Subtype.ext (Subtype.ext hwv)
      exact ⟨u.1, ⟨u, show f u ∈ V from hu ▸ hv, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨_, ⟨f u, hu, rfl⟩, rfl⟩
  · refine mem_of_eq_of_mem (hg a hi) ((F i').anti ?_ (ha (f w₀) i'))
    rintro y' ⟨_, ⟨v, hv, rfl⟩, hvy⟩
    obtain ⟨w, hw, hwv⟩ := v.2
    exact (hi (congrArg Sigma.fst (hj.injective (a₁ := ⟨i, w⟩) (a₂ := ⟨i', y'⟩)
      (hwv.trans hvy))).symm).elim

end FurtherNotions.DeligneWeight.LocalComplex
