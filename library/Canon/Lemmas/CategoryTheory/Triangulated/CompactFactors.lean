import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting

/-!
# Maps from compact objects to the values of a functor

Let a fully faithful exact functor preserve coproducts and compact objects, and let its source have
compact generators. Then the maps from a compact object to its values factor through its values at
compact objects.

## Main result

* `CategoryTheory.Triangulated.exists_factor_map`
-/

universe w v v' u u'

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated CompactThick
open scoped ZeroObject

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCoproducts.{w} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [HasCoproducts.{w} D] [LocallySmall.{w} D]

omit [HasCoproducts.{w} C] [IsTriangulated D] [LocallySmall.{w} D] in
/-- The images of compact objects under a full exact functor form a triangulated subcategory. -/
theorem isTriangulated_compactImage_of_full (F : D ⥤ C) [F.CommShift ℤ] [F.IsTriangulated]
    [F.Full] : (compactImage.{w} F).IsTriangulated := by
  have : (compactImage.{w} F).IsStableUnderShift ℤ :=
    { isStableUnderShiftBy := fun n => ⟨fun X ⟨a, ha, ⟨i⟩⟩ =>
        ⟨a⟦n⟧, (factorsFiniteSums.{w} D).le_shift n a ha,
          ⟨(F.commShiftIso n).app a ≪≫ (shiftFunctor C n).mapIso i⟩⟩⟩ }
  have : (compactImage.{w} F).IsTriangulatedClosed₂ := by
    refine .mk' fun T hT ⟨a₁, ha₁, ⟨i₁⟩⟩ ⟨a₃, ha₃, ⟨i₃⟩⟩ => ?_
    obtain ⟨g, hg⟩ := F.map_surjective (i₃.hom ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map i₁.inv ≫
      (F.commShiftIso (1 : ℤ)).inv.app a₁)
    obtain ⟨a₂, α, β, hT'⟩ := distinguished_cocone_triangle₂ g
    refine ⟨a₂, (factorsFiniteSums.{w} D).ext_of_isTriangulatedClosed₂ _ hT' ha₁ ha₃, ?_⟩
    let T' := F.mapTriangle.obj (Triangle.mk α β g)
    have hT'' : T' ∈ distTriang C := F.map_distinguished _ hT'
    have comm : T'.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map i₁.hom = i₃.hom ≫ T.mor₃ := by
      change (F.map g ≫ (F.commShiftIso (1 : ℤ)).hom.app a₁) ≫
        (shiftFunctor C (1 : ℤ)).map i₁.hom = i₃.hom ≫ T.mor₃
      simp [hg, ← Functor.map_comp]
    exact ⟨Triangle.π₂.mapIso (isoTriangleOfIso₁₃ T' T hT'' hT i₁ i₃ comm)⟩
  exact
    { exists_zero := ⟨F.obj 0, F.map_isZero (isZero_zero D),
        ⟨0, (factorsFiniteSums.{w} D).prop_of_isZero (isZero_zero D), ⟨Iso.refl _⟩⟩⟩ }

/-- **Maps from compact objects** to the values of a fully faithful exact functor factor through
values at compact objects. -/
theorem exists_factor_map {F : D ⥤ C} [F.CommShift ℤ] [F.IsTriangulated] [F.Full]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
    (hF : ∀ X, factorsFiniteSums.{w} D X → factorsFiniteSums.{w} C (F.obj X)) {ι : Type w}
    {K : ι → D} (hK : ∀ i, factorsFiniteSums.{w} D (K i))
    (hK' : ∀ X : D, (∀ i (n : ℤ) (f : (K i)⟦n⟧ ⟶ X), f = 0) → IsZero X) {A : C}
    (hA : factorsFiniteSums.{w} C A) {X : D} (f : A ⟶ F.obj X) :
    ∃ P, factorsFiniteSums.{w} D P ∧ ∃ (g : A ⟶ F.obj P) (p : P ⟶ X), g ≫ F.map p = f := by
  have h1 := isTriangulated_compactImage_of_full.{w} F
  have h2 : compactImage.{w} F ≤ factorsFiniteSums.{w} C := fun Y ⟨a, ha, ⟨i⟩⟩ =>
    (factorsFiniteSums.{w} C).prop_of_iso i (hF a ha)
  let Q := mapsFactorThrough.{w} (compactImage.{w} F)
  have h3 : Q.IsTriangulated :=
    { toIsTriangulatedClosed₂ := .mk' (mapsFactorThrough_ext₂ _ h2)
      exists_zero := by
        obtain ⟨Z, hZ, hZQ⟩ := (compactImage.{w} F).exists_prop_of_containsZero
        exact ⟨Z, hZ, le_mapsFactorThrough _ Z hZQ⟩ }
  have h4 (J : Type w) : (Q.inverseImage F).IsClosedUnderColimitsOfShape (Discrete J) :=
    ⟨fun X ⟨p⟩ => Q.prop_of_iso
      ((colimit.isColimit _).coconePointUniqueUpToIso
        ((IsColimit.precomposeHomEquiv Discrete.natIsoFunctor.symm _).symm
          (isColimitOfPreserves F p.isColimit)))
      (mapsFactorThrough_sigma _ _ fun j => p.prop_diag_obj ⟨j⟩)⟩
  have h5 : localizing K ≤ Q.inverseImage F :=
    localizing_le K _ fun i => le_mapsFactorThrough _ _ ⟨K i, hK i, ⟨Iso.refl _⟩⟩
  have h6 : localizing K X := by
    obtain ⟨B, Z, a, b, δ, hT, hB, hZ⟩ := exists_colocalization K hK X
    have : IsIso a := (Triangle.isZero₃_iff_isIso₁ _ hT).1
      (hK' Z ((rightOrthogonal_localizing_iff K Z).1 hZ))
    exact (localizing K).prop_of_iso (asIso a) hB
  obtain ⟨E, g, p, ⟨P, hP, ⟨i⟩⟩, h7⟩ := h5 X h6 hA f
  exact ⟨P, hP, g ≫ i.inv, F.preimage (i.hom ≫ p), by simp [h7]⟩

end CategoryTheory.Triangulated
