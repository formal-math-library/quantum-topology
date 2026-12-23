import Canon.AlgebraicTopology.Quasicategory.Operad.Localization.Sanity
import Canon.InfinityCat.PresentablyMonoidal.Sanity
import Canon.InfinityCat.PresentablyStableMonoidal
import Canon.InfinityCat.SymmetricMonoidalCategory.Sanity
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.SSet.ConeSpaceInitial
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# Tests of presentably stable symmetric monoidal infinity-categories

The zero category, the symmetric monoidal infinity-category of the trivial monoid, is presentably
stable symmetric monoidal.  The truth values with conjunction are presentably symmetric monoidal
and not presentably stable: they have no zero object.
-/

namespace InfinityCat.PresentablyStableMonoidalSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  SymmetricMonoidalInfinityCategory

/-- The underlying infinity-category of the trivial monoid is a point. -/
noncomputable def isTerminalUnderlying :
    IsTerminal (underlying (SymmetricMonoidalInfinityCategorySanity.ofCommMonoid
      PUnit.{u + 1}).proj : SSet.{u}) :=
  let e := SymmetricMonoidalInfinityCategorySanity.underlyingOfCommMonoidEquiv PUnit.{u + 1}
  IsTerminal.ofUniqueHom
    (fun Y =>
      { app := fun n => TypeCat.ofHom fun _ => (e n).symm PUnit.unit
        naturality := fun _ n _ => ConcreteCategory.hom_ext _ _ fun _ =>
          (e n).injective (Subsingleton.elim _ _) })
    fun _ _ => by
      ext n y
      exact (e n).injective (Subsingleton.elim _ _)

/-- The zero category is presentably stable symmetric monoidal. -/
theorem isPresentablyStableSymmetricMonoidal_trivial :
    (SymmetricMonoidalInfinityCategorySanity.ofCommMonoid
      PUnit.{u + 1}).IsPresentablyStableSymmetricMonoidal.{w} := by
  have hT := isTerminalUnderlying.{u}
  have hs := OperadLocalizationSanity.isStableCategory_of_isTerminal hT
  have := hs.quasicategory
  refine ⟨⟨⟨hs.quasicategory, PresentableCategorySanity.isPresentable_of_contractible
    (OperadLocalizationSanity.trivialFibrations_toUnit_of_isTerminal hT)⟩,
    fun T _ => ⟨fun y => ?_, fun x => ?_⟩⟩, hs⟩ <;>
  · obtain ⟨z, hz⟩ := hs.exists_zero
    rw [hT.hom_ext (_ ≫ T) (SSet.const z)]
    exact preservesSmallColimits_const_of_isHomInitial hz.1

/-- The truth values with conjunction are presentably symmetric monoidal and not presentably
stable: no truth value is both least and greatest. -/
theorem isPresentablySymmetricMonoidal_and_not_stable_conjunction :
    (of (MeetFam.proj Prop)).IsPresentablySymmetricMonoidal.{1} ∧
      ¬ (of (MeetFam.proj Prop)).IsPresentablyStableSymmetricMonoidal.{1} := by
  refine ⟨PresentablyMonoidalSanity.isPresentablySymmetricMonoidal_frame,
    fun ⟨_, h⟩ => ?_⟩
  obtain ⟨z, hi, ht⟩ := h.exists_zero
  obtain ⟨p, hp⟩ := nerveEquiv.symm.surjective
    ((MeetFam.underlyingIso (L := Prop)).hom.app (op ⦋0⦌) z)
  have hz : IsZeroVertex (nerve Prop) (nerveEquiv.symm p) := hp ▸
    ⟨(isHomInitial_iff_of_iso (MeetFam.underlyingIso (L := Prop)) z).2 hi,
      (isHomTerminal_iff_of_iso (MeetFam.underlyingIso (L := Prop)) z).2 ht⟩
  have h0 := (isZeroVertex_nerve_iff_isZero p).1 hz
  exact leOfHom (h0.from_ True ≫ h0.to_ False) trivial

/-- Tensoring with an initial object gives an initial one, so unless the whole category is zero
the unit object is not initial: a cartesian monoidal structure, whose unit is the zero object, is
excluded. -/
theorem isHomInitial_of_isHomInitial_unit {C : SymmetricMonoidalInfinityCategory.{u}}
    (h : C.IsPresentablyStableSymmetricMonoidal.{w}) {x : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : C.IsUnitObject x) (hi : IsHomInitial (underlying C.proj : SSet.{u}) x)
    (a : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    IsHomInitial (underlying C.proj : SSet.{u}) a := by
  have := h.2.quasicategory
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct C
  obtain ⟨i⟩ := Operators.nonempty_iso_tensor_unit hT a hx
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk e (he ▸ i.isIso_hom)
  have h₀ := isHomInitial_app_of_preservesSmallColimits ((h.1.2 T hT).2 a) hi
  exact ((isStronglyInitial_of_isHomInitial h₀).of_invStruct I).isHomInitial

end InfinityCat.PresentablyStableMonoidalSanity
