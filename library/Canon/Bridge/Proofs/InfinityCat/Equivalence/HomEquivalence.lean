import Canon.Bridge.Proofs.InfinityCat.Equivalence.FibrewiseTrivial

/-!
# Maps that are equivalences on spaces of maps

The class of maps inducing weak equivalences on the fibres of slices over vertices contains the
trivial fibrations and is closed under composition and left cancellation.

## Main results

* `SSet.IsHomEquivalence.comp`, `SSet.IsHomEquivalence.of_comp`
* `SSet.IsHomEquivalence.of_rlp`
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace SSet

variable {X Y Z : SSet.{u}}

/-- The maps of spaces of maps compose. -/
theorem fibreMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : (Δ[0] : SSet.{u}) ⟶ X) (y : X _⦋0⦌) :
    fibreMap (f ≫ g) x y = fibreMap f x y ≫ fibreMap g (x ≫ f) (f.app _ y) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Subtype.ext rfl)

namespace IsHomEquivalence

variable {f : X ⟶ Y} {g : Y ⟶ Z}

theorem comp (hf : IsHomEquivalence f) (hg : IsHomEquivalence g) : IsHomEquivalence (f ≫ g) := by
  intro x y
  rw [fibreMap_comp f g x y]
  exact (hf x y).comp (hg (x ≫ f) (f.app _ y))

/-- The first of two maps is an equivalence on spaces of maps if the composite and the second
are. -/
theorem of_comp (hfg : IsHomEquivalence (f ≫ g)) (hg : IsHomEquivalence g) :
    IsHomEquivalence f :=
  fun x y ↦ (Canon.IsWeakEquivalence.comp_iff_left (hg (x ≫ f) (f.app _ y))).1
    (fibreMap_comp f g x y ▸ hfg x y)

/-- A trivial fibration is an equivalence on spaces of maps. -/
theorem of_rlp (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp f) : IsHomEquivalence f := by
  intro x y
  refine Canon.IsWeakEquivalence.of_rlp ?_
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨l, hl, hls, hlb⟩ := overVertex.exists_lift_boundary_of_rlp hf
    (a ≫ (vertexFibre _ x).ι) (toPt_o _ ≫ x) (b ≫ (vertexFibre _ (x ≫ f)).ι)
    (by rw [Category.assoc, vertexFibre_ι_comp]; rfl)
    (by rw [Category.assoc, ← fibreMap_ι, reassoc_of% sq.w])
    (by rw [Category.assoc, vertexFibre_ι_comp]; rfl)
  refine ⟨⟨⟨Subcomplex.lift l (range_le_vertexFibre hls), ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (vertexFibre _ x).ι, Category.assoc, Subcomplex.lift_ι, hl]
  · rw [← cancel_mono (vertexFibre _ (x ≫ f)).ι, Category.assoc, fibreMap_ι,
      ← Category.assoc, Subcomplex.lift_ι, hlb]

end IsHomEquivalence

end SSet
