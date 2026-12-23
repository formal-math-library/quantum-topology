import Canon.Lemmas.AlgebraicGeometry.ReducedPointLocus
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenImmersionForms

/-!
# The dimension of an immersed subset

The dimension near a point of a subset of a scheme over a field, when it is the image of an
immersion of a reduced scheme, does not depend on the immersion.

## Main results

* `AlgebraicGeometry.isOpenImmersion_of_isOpen_range`: immersions with an open image.
* `ClassicalLanglands.mem_dimensionLocus_of_range_inter_eq`: the dimension.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AlgebraicGeometry

/-- An immersion with an open image in a reduced scheme is open. -/
theorem isOpenImmersion_of_isOpen_range {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
    [IsReduced X] (h : IsOpen (Set.range i)) : IsOpenImmersion i := by
  let U : X.Opens := ⟨_, h⟩
  have hU : Set.range i ⊆ Set.range U.ι := U.range_ι.ge
  let j : Z ⟶ U := IsOpenImmersion.lift U.ι i hU
  have hj : j ≫ U.ι = i := IsOpenImmersion.lift_fac _ _ _
  have : IsImmersion (j ≫ U.ι) := hj ▸ ‹_›
  have := IsImmersion.of_comp j U.ι
  have hs : Function.Surjective j := fun x => by
    obtain ⟨z, hz⟩ := x.2
    exact ⟨z, U.ι.isOpenEmbedding.injective ((congrArg (fun q : Z ⟶ X => q z) hj).trans hz)⟩
  have : Surjective j := ⟨hs⟩
  have : IsClosedImmersion j := .of_isPreimmersion j (hs.range_eq ▸ isClosed_univ)
  have : IsIso j := isIso_of_isClosedImmersion_of_surjective j
  exact hj ▸ inferInstance

end AlgebraicGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X W Z : Over (Spec (CommRingCat.of k))}

/-- **The dimension of a subset** near a point does not depend on the immersion. -/
theorem mem_dimensionLocus_of_range_inter_eq (f : W ⟶ X) (g : Z ⟶ X) [IsImmersion f.left]
    [IsImmersion g.left] [IsReduced W.left] [IsReduced Z.left] {w : W.left} {z : Z.left}
    (hwz : f.left w = g.left z) {U : X.left.Opens} (hU : f.left w ∈ U)
    (h : Set.range f.left ∩ U = Set.range g.left ∩ U) {n : ℕ} (hw : w ∈ dimensionLocus W n) :
    z ∈ dimensionLocus Z n := by
  let V : W.left.Opens := f.left ⁻¹ᵁ U
  let W' : Over (Spec (CommRingCat.of k)) := Over.mk (V.ι ≫ W.hom)
  let ι : W' ⟶ W := Over.homMk V.ι
  have : IsOpenImmersion ι.left := inferInstanceAs (IsOpenImmersion V.ι)
  have : IsReduced W'.left := isReduced_of_isOpenImmersion V.ι
  have hι (x : W'.left) : (ι ≫ f).left x ∈ U := x.2
  obtain ⟨t, ht⟩ := exists_lift_over_of_range_subset g (ι ≫ f) (by
    rintro _ ⟨x, rfl⟩
    exact (h.subset ⟨⟨ι.left x, rfl⟩, hι x⟩).1)
  have ht' (x) : g.left (t.left x) = f.left (ι.left x) :=
    congrArg (fun q : W' ⟶ X => q.left x) ht
  have hc : t.left ≫ g.left = ι.left ≫ f.left := congrArg Over.Hom.left ht
  have : IsImmersion (t.left ≫ g.left) := hc ▸ inferInstance
  have := IsImmersion.of_comp t.left g.left
  have hg := g.left.isEmbedding.injective
  have hr : Set.range t.left = g.left ⁻¹' U := by
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, rfl⟩
      exact show g.left (t.left x) ∈ U from (ht' x).symm ▸ hι x
    · obtain ⟨⟨x, hx⟩, -⟩ := h.superset ⟨⟨y, rfl⟩, hy⟩
      exact ⟨⟨x, show f.left x ∈ U from hx.symm ▸ hy⟩, hg ((ht' _).trans hx)⟩
  have := isOpenImmersion_of_isOpen_range t.left (hr ▸ U.isOpen.preimage g.left.continuous)
  have h1 := image_le_dimensionLocus t (preimage_le_dimensionLocus ι (le_refl (dimensionLocus W n)))
  exact h1 ⟨⟨w, hU⟩, hw, hg ((ht' _).trans hwz)⟩

end ClassicalLanglands
