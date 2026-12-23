import Canon.Lemmas.ComplementaryLemmas.ConstructibleSheaf.InverseImage
import Canon.Lemmas.FurtherTheory.AnalyticPoints

/-!
# Constructible sheaves and closed immersions

The complex points of a closed subscheme form a closed subspace. A sheaf whose stalks vanish off the
complex points of a closed subscheme is constructible exactly if its restriction to the subscheme
is.

## Main results

* `ComplementaryLemmas.isClosedEmbedding_complexPointsMap`
* `ComplementaryLemmas.isConstructibleSheaf_pullback_iff`
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace ComplementaryLemmas

variable {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} (f : X ⟶ Y)
  [IsClosedImmersion f] (hf : f ≫ sY = sX)

/-- The complex points of a closed subscheme form a closed subspace. -/
theorem isClosedEmbedding_complexPointsMap :
    Topology.IsClosedEmbedding (complexPointsMap f hf) :=
  let g : Over.mk sX ⟶ Over.mk sY := Over.homMk f hf
  have : IsClosedImmersion g.left := inferInstanceAs (IsClosedImmersion f)
  FurtherTheory.AnalyticPoints.isClosedEmbedding_map g

/-- The complex points of a closed subscheme are those whose underlying point lies on it. -/
theorem range_complexPointsMap :
    Set.range (complexPointsMap f hf) = analyticPreimage sY (Set.range f) := by
  let g : Over.mk sX ⟶ Over.mk sY := Over.homMk f hf
  have : IsClosedImmersion g.left := inferInstanceAs (IsClosedImmersion f)
  refine Set.Subset.antisymm ?_ fun p hp ↦ ?_
  · rintro _ ⟨p, rfl⟩ x
    exact ⟨p.1 x, rfl⟩
  · have h := FurtherTheory.AnalyticPoints.range_map_eq_compl (K := ℂ) g
    refine h.symm.subset fun hp' ↦ ?_
    exact hp' (show default ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial) (hp default)

/-- The complex points of a closed subscheme over a subset `S` are those over the image of `S`. -/
theorem image_analyticPreimage (S : Set X) :
    complexPointsMap f hf '' analyticPreimage sX S = analyticPreimage sY (f '' S) := by
  refine Set.Subset.antisymm ?_ fun p hp ↦ ?_
  · rintro _ ⟨p, hp, rfl⟩ x
    exact ⟨p.1 x, hp x, rfl⟩
  · obtain ⟨q, rfl⟩ := (range_complexPointsMap f hf).symm.subset
      (show p ∈ analyticPreimage sY (Set.range f) from fun x ↦ Set.image_subset_range f S (hp x))
    refine ⟨q, fun x ↦ ?_, rfl⟩
    obtain ⟨y, hy, h⟩ := hp x
    exact f.isClosedEmbedding.injective h ▸ hy

variable {k : Type} [Field k]

/-- A sheaf whose stalks vanish off the complex points of a closed subscheme is constructible
exactly if its restriction to the subscheme is constructible. -/
theorem isConstructibleSheaf_pullback_iff
    {F : (TopCat.of (ComplexPoints Y sY)).Sheaf (ModuleCat.{0} k)}
    (h : ∀ y ∉ Set.range (complexPointsMap f hf), IsZero (F.presheaf.stalk y)) :
    IsConstructibleSheaf sX ((pullback (ModuleCat.{0} k) (complexPointsHom f hf)).obj F) ↔
      IsConstructibleSheaf sY F := by
  refine ⟨?_, isConstructibleSheaf_pullback f hf⟩
  rintro ⟨ι, hι, S, hS, hd, hu, hF⟩
  refine ⟨Option ι, inferInstance, fun i ↦ i.elim (Set.range f)ᶜ fun i ↦ f '' S i, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · exact f.isClosedEmbedding.isClosed_range.isOpen_compl.isLocallyClosed
    · exact (hS i).image f.isClosedEmbedding.isInducing
        f.isClosedEmbedding.isClosed_range.isLocallyClosed
  · rintro (_ | i) (_ | j) hij
    · exact (hij rfl).elim
    · exact Set.disjoint_compl_left_iff_subset.2 (Set.image_subset_range f _)
    · exact Set.disjoint_compl_right_iff_subset.2 (Set.image_subset_range f _)
    · exact (Set.disjoint_image_iff f.isClosedEmbedding.injective).2
        (hd fun h ↦ hij (congrArg some h))
  · rw [Set.iUnion_option]
    simp [← Set.image_iUnion, hu]
  · rintro (_ | i)
    · refine isLocalSystemOn_of_isZero_stalk fun y hy ↦ h y ?_
      rw [range_complexPointsMap f hf]
      exact fun hy' ↦ hy default (hy' default)
    · change F.IsLocalSystemOn (analyticPreimage sY (f '' S i))
      rw [← image_analyticPreimage f hf]
      exact isLocalSystemOn_image (i := complexPointsHom f hf)
        (isClosedEmbedding_complexPointsMap f hf).isEmbedding (hF i)

end ComplementaryLemmas
