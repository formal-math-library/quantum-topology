import Canon.CategoryTheory.Triangulated.BousfieldLocalization

namespace CategoryTheory

open Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

namespace ObjectProperty

/-- Localizing at the whole category: a morphism `a : A ⟶ L` is a `⊤`-localization if and only if
its target `L` is a zero object.
Catalogue: ht-def-bousfield-localization-in-a-triangulated-category. -/
theorem isBousfieldLocalization_top_iff {A L : C} (a : A ⟶ L) :
    (⊤ : ObjectProperty C).IsBousfieldLocalization a ↔ IsZero L := by
  constructor
  · intro h
    rw [IsZero.iff_id_eq_zero]
    exact h.rightOrthogonal_target (𝟙 L) trivial
  · intro hL
    obtain ⟨Z, g, k, hT⟩ := distinguished_cocone_triangle a
    exact ⟨⟨Z, g, k, hT, trivial⟩, fun _ _ _ => hL.eq_of_tgt _ _⟩

/-- Localizing at the zero objects: a morphism is a localization with respect to the subcategory
of zero objects if and only if it is an isomorphism.
Catalogue: ht-def-bousfield-localization-in-a-triangulated-category. -/
theorem isBousfieldLocalization_isZero_iff {A L : C} (a : A ⟶ L) :
    IsBousfieldLocalization (IsZero (C := C)) a ↔ IsIso a := by
  constructor
  · rintro ⟨⟨Z, g, k, hT, hZ⟩, -⟩
    exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ
  · intro ha
    obtain ⟨Z, g, k, hT⟩ := distinguished_cocone_triangle a
    exact ⟨⟨Z, g, k, hT, (Triangle.isZero₃_iff_isIso₁ _ hT).2 ha⟩,
      fun _ _ hX => hX.eq_of_src _ _⟩

/-- Two Bousfield localizations `a : A ⟶ L` and `a' : A ⟶ L'` of the same object with respect to
a triangulated subcategory `P` are isomorphic under `A`: there is an isomorphism `e : L ≅ L'`
with `a ≫ e.hom = a'`.
Catalogue: ht-def-bousfield-localization-in-a-triangulated-category. -/
theorem IsBousfieldLocalization.exists_iso {P : ObjectProperty C} [P.IsTriangulated]
    {A L L' : C} {a : A ⟶ L} {a' : A ⟶ L'} (h : P.IsBousfieldLocalization a)
    (h' : P.IsBousfieldLocalization a') : ∃ e : L ≅ L', a ≫ e.hom = a' := by
  have hL : P.trW.isLocal L := by
    rw [P.isLocal_trW]
    exact h.rightOrthogonal_target
  have hL' : P.trW.isLocal L' := by
    rw [P.isLocal_trW]
    exact h'.rightOrthogonal_target
  obtain ⟨φ, hφ⟩ := (hL' a h.mem_trW).2 a'
  obtain ⟨ψ, hψ⟩ := (hL a' h'.mem_trW).2 a
  dsimp only at hφ hψ
  refine ⟨⟨φ, ψ, (hL a h.mem_trW).1 ?_, (hL' a' h'.mem_trW).1 ?_⟩, hφ⟩
  · change a ≫ φ ≫ ψ = a ≫ 𝟙 L
    rw [reassoc_of% hφ, hψ, Category.comp_id]
  · change a' ≫ ψ ≫ φ = a' ≫ 𝟙 L'
    rw [reassoc_of% hψ, hφ, Category.comp_id]

/-- The Bousfield localization of an object of an isomorphism-closed triangulated subcategory `P`
with respect to `P` has zero target: an object both in `P` and `P`-local is zero.
Catalogue: ht-def-bousfield-localization-in-a-triangulated-category. -/
theorem IsBousfieldLocalization.isZero_of_prop {P : ObjectProperty C} [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] {A L : C} {a : A ⟶ L} (h : P.IsBousfieldLocalization a)
    (hA : P A) : IsZero L := by
  obtain ⟨Z, g, k, hT, hZ⟩ := h.mem_trW
  have hL : P L := P.ext_of_isTriangulatedClosed₂ _ hT hA hZ
  rw [IsZero.iff_id_eq_zero]
  exact h.rightOrthogonal_target (𝟙 L) hL

end ObjectProperty

end CategoryTheory
