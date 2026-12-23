import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Sifted
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Siftedness in a larger universe

Lifting simplicial sets to an arbitrary larger universe keeps right anodyne maps right anodyne
and keeps and reflects lifting against boundaries and horns.  As cofinal maps are those which
factor as a right anodyne map followed by a right fibration with contractible fibres, a simplicial
set is sifted exactly when its lift is.

See more: Lurie, *Higher topos theory*, Proposition 4.1.1.3 and Definition 5.5.8.1.

## Main results

* `SSet.Ulift.rightAnodyne_map`
* `InfinityCat.isSifted_ulift_iff`
-/

open CategoryTheory MonoidalCategory Simplicial Limits Opposite
open CartesianMonoidalCategory (fst snd lift)

universe v u

namespace SSet.Ulift

/-- Lifting keeps and reflects lifting properties. -/
theorem hasLiftingProperty_map_iff {A B X Y : SSet.{u}} (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingProperty (uliftFunctor.{v}.map i) (uliftFunctor.{v}.map p) ↔
      HasLiftingProperty i p := by
  constructor
  · intro h
    refine ⟨fun {f g} sq ↦ ?_⟩
    have sq' := sq.map uliftFunctor.{v}
    refine ⟨⟨⟨fullyFaithful.preimage sq'.lift, fullyFaithful.map_injective ?_,
      fullyFaithful.map_injective ?_⟩⟩⟩
    · rw [Functor.map_comp, Functor.FullyFaithful.map_preimage, sq'.fac_left]
    · rw [Functor.map_comp, Functor.FullyFaithful.map_preimage, sq'.fac_right]
  · intro h
    refine ⟨fun {f g} sq ↦ ?_⟩
    obtain ⟨f, rfl⟩ := fullyFaithful.{v}.map_surjective f
    obtain ⟨g, rfl⟩ := fullyFaithful.{v}.map_surjective g
    have sq' : CommSq f i p g := ⟨fullyFaithful.map_injective (by
      simpa only [Functor.map_comp] using sq.w)⟩
    exact ⟨⟨⟨uliftFunctor.map sq'.lift, by rw [← Functor.map_comp, sq'.fac_left],
      by rw [← Functor.map_comp, sq'.fac_right]⟩⟩⟩

/-- A map is a right fibration exactly when its lift is. -/
theorem isRightFibration_map_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    IsRightFibration_o (uliftFunctor.{v}.map p) ↔ IsRightFibration_o p :=
  forall₃_congr fun _ i _ ↦ (HasLiftingProperty.iff_of_arrow_iso_left (hornArrowIso.{v} i).symm _
    ).trans (hasLiftingProperty_map_iff _ _)

/-- A map lifts against monomorphisms exactly when its lift does. -/
theorem rlp_monomorphisms_map_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    (MorphismProperty.monomorphisms SSet.{max u v}).rlp (uliftFunctor.{v}.map p) ↔
      (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
  rw [rlp_monomorphisms, rlp_monomorphisms]
  constructor
  · rintro h _ _ _ ⟨n⟩
    exact (hasLiftingProperty_map_iff.{v} _ _).1
      ((HasLiftingProperty.iff_of_arrow_iso_left (boundaryArrowIso.{v} n) _).2 (h _ ⟨n⟩))
  · rintro h _ _ _ ⟨n⟩
    exact (HasLiftingProperty.iff_of_arrow_iso_left (boundaryArrowIso.{v} n) _).1
      ((hasLiftingProperty_map_iff.{v} _ _).2 (h _ ⟨n⟩))

/-- Right anodyne maps stay right anodyne in a larger universe. -/
theorem rightAnodyne_map {A B : SSet.{u}} {i : A ⟶ B} (hi : rightAnodyne i) :
    rightAnodyne.{max u v} (uliftFunctor.{v}.map i) := by
  have : PreservesColimitsOfSize.{u, u} uliftFunctor.{v, u} :=
    inferInstanceAs (PreservesColimitsOfSize.{u, u}
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{v, u}))
  have : PreservesColimitsOfSize.{0, 0} uliftFunctor.{v, u} :=
    inferInstanceAs (PreservesColimitsOfSize.{0, 0}
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{v, u}))
  have : MorphismProperty.IsStableUnderCoproducts.{u} rightAnodyne.{max u v} :=
    MorphismProperty.IsStableUnderCoproducts.mk fun J ↦
      MorphismProperty.llp_isStableUnderCoproductsOfShape _ J
  have : MorphismProperty.IsStableUnderTransfiniteCompositionOfShape rightAnodyne.{max u v} ℕ :=
    MorphismProperty.isStableUnderTransfiniteCompositionOfShape_llp _ ℕ
  have horn : ∀ {X Y : SSet.{u}} {j : X ⟶ Y}, rightHornInclusions_o j →
      rightAnodyne (uliftFunctor.{v}.map j) := by
    intro X Y j hj
    simp only [rightHornInclusions_o, MorphismProperty.iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    exact (rightAnodyne.arrow_mk_iso_iff (hornArrowIso.{v} i.1)).2 (rightAnodyne_horn i.2.ne')
  suffices h : (MorphismProperty.coproducts.{u} rightHornInclusions_o.{u}).pushouts ≤
      rightAnodyne.{max u v}.inverseImage uliftFunctor.{v} by
    rw [rightAnodyne_eq_retracts_transfiniteCompositionsOfShape] at hi
    obtain ⟨A', B', g, r, hg⟩ := hi
    refine MorphismProperty.of_retract (r.map uliftFunctor.{v}) ?_
    obtain ⟨hg⟩ := MorphismProperty.transfiniteCompositionsOfShape_monotone ℕ h _ hg
    have : PreservesWellOrderContinuousOfShape ℕ uliftFunctor.{v, u} :=
      ⟨fun _ _ ↦ inferInstance⟩
    exact MorphismProperty.transfiniteCompositionsOfShape_le _ _ _ hg.map.mem
  rintro X Y g ⟨_, _, g', a, b, hg', sq⟩
  refine MorphismProperty.of_isPushout (P := rightAnodyne.{max u v})
    (sq.map uliftFunctor.{v}) ?_
  rw [MorphismProperty.coproducts_iff] at hg'
  obtain ⟨J, ⟨X₁, X₂, c₁, c₂, h₁, h₂, f, hf⟩⟩ := hg'
  refine MorphismProperty.colimitsOfShape_le _ (MorphismProperty.colimitsOfShape.mk'
    (X₁ ⋙ uliftFunctor.{v}) (X₂ ⋙ uliftFunctor.{v}) _ _ (isColimitOfPreserves _ h₁)
    (isColimitOfPreserves _ h₂) (Functor.whiskerRight f _) (fun j ↦ ?_) _ fun j ↦ ?_)
  · exact horn (hf j)
  · simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← Functor.map_comp,
      IsColimit.fac, NatTrans.comp_app]

/-- The diagonal lifts to the diagonal. -/
theorem map_diag (K : SSet.{u}) :
    uliftFunctor.{v}.map (lift (𝟙 K) (𝟙 K)) ≫ (tensorIso K K).hom = lift (𝟙 _) (𝟙 _) :=
  SSet.hom_ext fun _ ↦ rfl

end SSet.Ulift

namespace InfinityCat

open SSet

/-- A simplicial set is sifted exactly when its lift to a larger universe is. -/
theorem isSifted_ulift_iff (K : SSet.{u}) :
    IsSifted (uliftFunctor.{v}.obj K) ↔ IsSifted K := by
  constructor
  · intro hK
    obtain ⟨Z, i, q, -, hi, hq, hiq⟩ := exists_rightAnodyne_comp_isRightFibration (lift (𝟙 K) (𝟙 K))
    let q' : uliftFunctor.{v}.obj Z ⟶ uliftFunctor.{v}.obj K ⊗ uliftFunctor.{v}.obj K :=
      uliftFunctor.map q ≫ (Ulift.tensorIso K K).hom
    have hq' : IsRightFibration_o q' := fun n k hk ↦ by
      have := (Ulift.isRightFibration_map_iff q).2 hq n k hk
      exact HasLiftingProperty.of_comp_right _ _ _
    have hiq' : uliftFunctor.map i ≫ q' = lift (𝟙 _) (𝟙 _) := by
      rw [← Functor.map_comp_assoc, hiq, Ulift.map_diag]
    have hcof : SSet.IsCofinal q' :=
      (isCofinal_of_rightAnodyne (Ulift.rightAnodyne_map hi)).of_comp
        (hiq' ▸ (Export.isCofinal_iff_o _).1 hK.2)
    have hr : (MorphismProperty.monomorphisms _).rlp (uliftFunctor.{v}.map q) := by
      have := hq'.rlp_of_isWeakEquivalence_vertexFibre
        (hq'.isWeakEquivalence_vertexFibre_of_isCofinal hcof)
      have e : Arrow.mk q' ≅ Arrow.mk (uliftFunctor.{v}.map q) :=
        Arrow.isoMk (Iso.refl _) (Ulift.tensorIso K K).symm (by simp [q'])
      exact (MorphismProperty.arrow_mk_iso_iff _ e).1 this
    obtain ⟨t, -, ht, htq⟩ := exists_rightAnodyne_section ((Ulift.rlp_monomorphisms_map_iff q).1 hr)
    exact ⟨hK.1.map fun x ↦ x.down, isCofinal_of_rightAnodyne_factorisation hi ht htq hiq⟩
  · intro hK
    obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := ((Export.isCofinal_iff_o _).1 hK.2).exists_factorisation
    refine ⟨hK.1.map fun x ↦ ⟨x⟩, isCofinal_of_rightAnodyne_factorisation
      (Ulift.rightAnodyne_map hi) ((rightAnodyne.cancel_left_of_respectsIso
        (Ulift.tensorIso K K).inv _).2 (Ulift.rightAnodyne_map ht))
      (q := uliftFunctor.map q ≫ (Ulift.tensorIso K K).hom) ?_ ?_⟩
    · rw [Category.assoc, ← Functor.map_comp_assoc, htq, CategoryTheory.Functor.map_id,
        Category.id_comp, Iso.inv_hom_id]
    · rw [← Functor.map_comp_assoc, hiq, Ulift.map_diag]

end InfinityCat
