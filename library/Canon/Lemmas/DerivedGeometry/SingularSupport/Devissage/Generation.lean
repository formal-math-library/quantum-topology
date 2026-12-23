import Canon.Lemmas.DerivedGeometry.SingularSupport.Devissage.Regular
import Canon.Lemmas.DerivedGeometry.SingularSupport.KoszulGeneration
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Generation by quotients with regular localisations

Let `ι` be an additive functor from modules over a ring `R` to a triangulated category that turns
short exact sequences into distinguished triangles and preserves countable coproducts, as does the
inclusion of the heart into ind-coherent sheaves. The modules sent into a triangulated subcategory
closed under countable coproducts form a dévissage class. Hence, if `R` is Noetherian and every
prime `p` contains an ideal `I` with `R ⧸ I` sent into the subcategory and regular at `p`, all
finitely generated modules are sent into it; and an object receiving no map from the shifts of
these `ι (R ⧸ I)` receives none from any finitely generated module.

## Main results

* `CategoryTheory.SingularSupportDevissage.isDevissageClass_inverseImage`.
* `CategoryTheory.SingularSupportDevissage.prop_obj_of_finite`.
* `CategoryTheory.SingularSupportDevissage.hom_eq_zero_of_finite`.
-/

universe u v w

namespace CategoryTheory.SingularSupportDevissage

open Limits Pretriangulated DirectSum ShiftedEndomorphism

variable {R : Type u} [CommRing R] {C : Type w} [Category.{v} C] [HasZeroObject C]
  [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (ι : ModuleCat.{u} R ⥤ C) [ι.Additive] [PreservesColimitsOfShape (Discrete ℕ) ι]
  (hι : ∀ S : ShortComplex (ModuleCat.{u} R), S.ShortExact →
    ∃ δ : ι.obj S.X₃ ⟶ (ι.obj S.X₁)⟦(1 : ℤ)⟧, Triangle.mk (ι.map S.f) (ι.map S.g) δ ∈ distTriang C)

include hι in
/-- The modules sent into a triangulated subcategory closed under countable coproducts form a
dévissage class. -/
theorem isDevissageClass_inverseImage (L : ObjectProperty C) [L.IsTriangulated]
    [L.IsClosedUnderIsomorphisms] [L.IsClosedUnderColimitsOfShape (Discrete ℕ)] :
    (L.inverseImage ι).IsDevissageClass where
  of_subsingleton M _ :=
    L.prop_of_isZero (ι.map_isZero (ModuleCat.isZero_of_subsingleton M))
  of_iso e h := L.prop_of_iso (ι.mapIso e) h
  obj₁ hS h₂ h₃ := L.ext_of_isTriangulatedClosed₁ _ (hι _ hS).choose_spec h₂ h₃
  obj₂ hS h₁ h₃ := L.ext_of_isTriangulatedClosed₂ _ (hι _ hS).choose_spec h₁ h₃
  obj₃ hS h₁ h₂ := L.ext_of_isTriangulatedClosed₃ _ (hι _ hS).choose_spec h₁ h₂
  directSum X hX := L.prop_of_isColimit
    (isColimitOfPreserves ι (ModuleCat.coproductCoconeIsColimit X)) fun j => hX j.as

include hι in
/-- Finitely generated modules are sent into a triangulated subcategory closed under countable
coproducts when every prime lies over a quotient sent into it of finite homological dimension
at that prime. -/
theorem prop_obj_of_finite [IsNoetherianRing R] (L : ObjectProperty C) [L.IsTriangulated]
    [L.IsClosedUnderIsomorphisms] [L.IsClosedUnderColimitsOfShape (Discrete ℕ)]
    (h : ∀ p : Ideal R, p.IsPrime → ∃ I ≤ p, L (ι.obj (ModuleCat.of R (R ⧸ I))) ∧
      ∀ [(p.map (Ideal.Quotient.mk I)).IsPrime], ∀ (M : Type u) [AddCommGroup M]
        [Module (R ⧸ I) M] [Module.Finite (R ⧸ I) M],
        ∃ n, HasProjectiveDimensionLT
          (ModuleCat.of (Localization.AtPrime (p.map (Ideal.Quotient.mk I)))
            (LocalizedModule (p.map (Ideal.Quotient.mk I)).primeCompl M)) n)
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    L (ι.obj (ModuleCat.of R M)) :=
  (isDevissageClass_inverseImage ι hι L).prop_of_finite h M

omit [HasZeroObject C] [Pretriangulated C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] in
/-- A left orthogonal is closed under colimits of every shape. -/
theorem isClosedUnderColimitsOfShape_leftOrthogonal (P : ObjectProperty C) (J : Type*)
    [Category* J] : P.leftOrthogonal.IsClosedUnderColimitsOfShape J :=
  ⟨fun _ ⟨hX⟩ _ f hY => hX.isColimit.hom_ext fun j => by
    rw [comp_zero]
    exact hX.prop_diag_obj j _ hY⟩

include hι in
/-- An object receiving no shifted map from enough quotients that are regular at the primes
receives none from any finitely generated module. -/
theorem hom_eq_zero_of_finite [IsNoetherianRing R] (F : C)
    (h : ∀ p : Ideal R, p.IsPrime → ∃ I ≤ p,
      (∀ (n : ℤ) (f : ι.obj (ModuleCat.of R (R ⧸ I)) ⟶ F⟦n⟧), f = 0) ∧
      ∀ [(p.map (Ideal.Quotient.mk I)).IsPrime], ∀ (M : Type u) [AddCommGroup M]
        [Module (R ⧸ I) M] [Module.Finite (R ⧸ I) M],
        ∃ n, HasProjectiveDimensionLT
          (ModuleCat.of (Localization.AtPrime (p.map (Ideal.Quotient.mk I)))
            (LocalizedModule (p.map (Ideal.Quotient.mk I)).primeCompl M)) n)
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] (n : ℤ)
    (f : ι.obj (ModuleCat.of R M) ⟶ F⟦n⟧) : f = 0 := by
  let P : ObjectProperty C := IsShiftOf F
  have : P.IsStableUnderShift ℤ := ⟨fun m => ⟨fun Y hY => hY.shift m⟩⟩
  have := isClosedUnderColimitsOfShape_leftOrthogonal P (Discrete ℕ)
  refine prop_obj_of_finite ι hι P.leftOrthogonal (fun p hp => ?_) M f ⟨n, ⟨Iso.refl _⟩⟩
  obtain ⟨I, hIp, hI, hdim⟩ := h p hp
  refine ⟨I, hIp, fun Y g ⟨m, ⟨e⟩⟩ => ?_, hdim⟩
  rw [← cancel_mono e.hom, zero_comp]
  exact hI m _

end CategoryTheory.SingularSupportDevissage
