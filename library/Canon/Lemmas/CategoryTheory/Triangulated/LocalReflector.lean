import Canon.Lemmas.CategoryTheory.Triangulated.LocalisationFamily

/-!
# The reflector onto local objects

If every object is an extension of an object right orthogonal to `P` by an object of `P`, the
inclusion of the right orthogonal has a left adjoint, whose kernel is `P`.

## Main results

* `CategoryTheory.Triangulated.HasLocalTriangles.exists_reflector`: the reflector.
-/

universe v u

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated
open scoped ZeroObject

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {P : ObjectProperty C} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

/-- The inclusion of the local objects has a left adjoint with kernel `P`. -/
theorem HasLocalTriangles.exists_reflector (hP : HasLocalTriangles P) :
    ∃ (L : C ⥤ P.rightOrthogonal.FullSubcategory) (_ : L ⊣ P.rightOrthogonal.ι),
      ∀ M, IsZero (L.obj M) ↔ P M := by
  choose k n f g h hT hk hn using hP
  have hbij : ∀ (M : C) (Y : P.rightOrthogonal.FullSubcategory), Function.Bijective
      fun φ : (⟨n M, hn M⟩ : P.rightOrthogonal.FullSubcategory) ⟶ Y => g M ≫ φ.hom := fun M Y => by
    refine ⟨fun φ ψ hφ => ObjectProperty.hom_ext _ (sub_eq_zero.1 ?_), fun ξ => ?_⟩
    · obtain ⟨χ, hχ⟩ := Triangle.yoneda_exact₃ _ (hT M) (φ.hom - ψ.hom) (by
        exact (Preadditive.comp_sub _ _ _).trans (sub_eq_zero.2 hφ))
      exact hχ.trans ((congrArg (_ ≫ ·) (Y.property χ (P.le_shift (1 : ℤ) _ (hk M)))).trans
        comp_zero)
    · obtain ⟨φ, hφ⟩ := Triangle.yoneda_exact₂ _ (hT M) ξ (Y.property _ (hk M))
      exact ⟨ObjectProperty.homMk φ, hφ.symm⟩
  let e := fun M (Y : P.rightOrthogonal.FullSubcategory) => Equiv.ofBijective _ (hbij M Y)
  have he : ∀ M Y Y' (a : Y ⟶ Y') (b : (⟨n M, hn M⟩ : P.rightOrthogonal.FullSubcategory) ⟶ Y),
      e M Y' (b ≫ a) = e M Y b ≫ P.rightOrthogonal.ι.map a := fun M Y Y' a b =>
    (assoc (g M) b.hom a.hom).symm
  refine ⟨_, Adjunction.adjunctionOfEquivLeft e he, fun M => ?_⟩
  change IsZero (⟨n M, hn M⟩ : P.rightOrthogonal.FullSubcategory) ↔ P M
  refine ⟨fun h0 => ?_, fun hM => ?_⟩
  · have : IsZero (n M) := P.rightOrthogonal.ι.map_isZero h0
    have : IsIso (f M) := (Triangle.isZero₃_iff_isIso₁ _ (hT M)).1 this
    exact P.prop_of_iso (asIso (f M)) (hk M)
  · have hnM : P (n M) := P.ext_of_isTriangulatedClosed₃ _ (hT M) (hk M) hM
    exact (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (hn M (𝟙 _) hnM))

end CategoryTheory.Triangulated
