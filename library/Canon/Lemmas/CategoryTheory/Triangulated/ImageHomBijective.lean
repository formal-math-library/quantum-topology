import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingEquivalence

/-!
# Bijectivity on the morphisms between the objects of an image

Let `G` and `H` be composable triangulated functors. The objects `X` such that `H` is bijective on
morphisms from `G X` to every `G Y` form a triangulated subcategory of the source of `G`, closed
under the coproducts that `G` and `G ⋙ H` preserve. So it is everything as soon as it contains
compact generators. With `G` the diagrams that are constant, and `H` composition with a functor,
this is full faithfulness on mapping spaces.

## Main results

* `CategoryTheory.Functor.imageHomBijective`: the property.
* `CategoryTheory.Functor.imageHomBijective_of_compact_generators`: the criterion.
-/

universe w

namespace CategoryTheory.Functor

open Category Limits Pretriangulated Triangulated ZeroObject

variable {T U V : Type*} [Category* T] [Category* U] [Category* V] (G : T ⥤ U) (H : U ⥤ V)

/-- The objects `X` such that `H` is bijective on morphisms from the image of `X` to the image of
each object. -/
def imageHomBijective : ObjectProperty T :=
  fun X => ∀ Y : T, Function.Bijective (H.map : (G.obj X ⟶ G.obj Y) → _)

instance isClosedUnderIsomorphisms_imageHomBijective :
    (G.imageHomBijective H).IsClosedUnderIsomorphisms where
  of_iso e h Y := H.map_bijective_of_iso (G.mapIso e) (Iso.refl _) (h Y)

/-- The property is closed under the colimits of a shape that `G` and `G ⋙ H` preserve. -/
theorem isClosedUnderColimitsOfShape_imageHomBijective (J : Type*) [Category* J]
    [PreservesColimitsOfShape J G] [PreservesColimitsOfShape J (G ⋙ H)] :
    (G.imageHomBijective H).IsClosedUnderColimitsOfShape J := by
  refine ⟨fun X hX Y => ?_⟩
  obtain ⟨hX⟩ := hX
  have hg := isColimitOfPreserves G hX.isColimit
  have hc := isColimitOfPreserves (G ⋙ H) hX.isColimit
  refine ⟨fun f g h => hg.hom_ext fun j => (hX.prop_diag_obj j Y).1 ?_, fun φ => ?_⟩
  · rw [H.map_comp, H.map_comp, h]
  · choose f hf using fun j =>
      (hX.prop_diag_obj j Y).2 ((G ⋙ H).map (hX.ι.app j) ≫ φ)
    refine ⟨hg.desc ⟨G.obj Y, ⟨f, fun i j a => ?_⟩⟩, hc.hom_ext fun j => ?_⟩
    · refine (hX.prop_diag_obj i Y).1 ?_
      dsimp at hf ⊢
      rw [comp_id, H.map_comp, hf j, hf i, ← assoc, ← H.map_comp, ← G.map_comp]
      exact congrArg (fun a => H.map (G.map a) ≫ φ) (hX.w a)
    · change H.map (G.map (hX.ι.app j)) ≫ H.map _ = H.map (G.map (hX.ι.app j)) ≫ φ
      rw [← H.map_comp]
      exact (congrArg H.map (hg.fac _ j)).trans (hf j)

variable [HasShift T ℤ] [HasShift U ℤ] [HasShift V ℤ] [G.CommShift ℤ] [H.CommShift ℤ]

/-- The property passes to shifts. -/
theorem imageHomBijective_shift {X : T} (h : G.imageHomBijective H X) (m : ℤ) :
    G.imageHomBijective H (X⟦m⟧) := fun Y =>
  H.map_bijective_of_iso ((G.commShiftIso m).app X).symm
    (((G.commShiftIso m).app (Y⟦-m⟧)).symm ≪≫
      G.mapIso ((shiftFunctorCompIsoId T (-m) m (neg_add_cancel m)).app Y))
    (H.map_bijective_shift (h (Y⟦-m⟧)) m)

variable [Preadditive T] [HasZeroObject T] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] [Preadditive U] [HasZeroObject U] [∀ n : ℤ, (shiftFunctor U n).Additive]
  [Pretriangulated U] [Preadditive V] [HasZeroObject V] [∀ n : ℤ, (shiftFunctor V n).Additive]
  [Pretriangulated V] [G.IsTriangulated] [H.IsTriangulated]

instance isTriangulated_imageHomBijective : (G.imageHomBijective H).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun _ =>
    ⟨fun _ _ _ => (G.map_isZero (isZero_zero T)).eq_of_src _ _,
      fun _ => ⟨0, (H.map_isZero (G.map_isZero (isZero_zero T))).eq_of_src _ _⟩⟩⟩
  isStableUnderShiftBy m := ⟨fun _ h => G.imageHomBijective_shift H h m⟩
  toIsTriangulatedClosed₂ := .mk' fun S hS h₁ h₃ Y =>
    H.map_bijective_obj₂_left (G.map_distinguished S hS) (h₁ Y)
      (H.map_bijective_of_iso ((G.commShiftIso (1 : ℤ)).app S.obj₁) (Iso.refl _)
        (G.imageHomBijective_shift H h₁ 1 Y)).2
      (h₃ Y)
      (H.map_bijective_of_iso ((G.commShiftIso (-1 : ℤ)).app S.obj₃) (Iso.refl _)
        (G.imageHomBijective_shift H h₃ (-1) Y)).1

/-- If `G` and `G ⋙ H` preserve coproducts and `H` is bijective on morphisms from the images of
compact generators to all objects of the image, then it is bijective on all morphisms between
objects of the image. -/
theorem imageHomBijective_of_compact_generators [CategoryTheory.IsTriangulated T]
    [HasCoproducts.{w} T] [LocallySmall.{w} T]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (G ⋙ H)] {ι : Type w} (S : ι → T)
    (hc : ∀ (i : ι) (n : ℤ), CompactLocalizing.finitelySupported.{w} T ((S i)⟦n⟧))
    (hgen : ∀ X : T, (∀ (i : ι) (n : ℤ) (f : (S i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hS : ∀ i, G.imageHomBijective H (S i)) (X : T) : G.imageHomBijective H X := by
  have : ∀ J : Type w, (G.imageHomBijective H).IsClosedUnderColimitsOfShape (Discrete J) :=
    fun J => G.isClosedUnderColimitsOfShape_imageHomBijective H (Discrete J)
  exact CompactLocalizing.prop_of_compact_generators (G.imageHomBijective H) S hc hS hgen X

end CategoryTheory.Functor
