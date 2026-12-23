import Canon.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedKInjective
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.CategoryTheory.LocalizationRightAdjoint
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Monad.Limits

/-!
# Products in the derived category

Products of complexes are products in the homotopy category. The derived category of a Grothendieck
abelian category is a reflective subcategory of the homotopy category, so it has products, too.

## Main results

* `ComplementaryLemmas.isLeftAdjoint_Qh_of_isGrothendieckAbelian`
* `ComplementaryLemmas.hasProductsOfShape_homotopyCategory`
* `ComplementaryLemmas.hasProductsOfShape_derivedCategory`
-/

universe w w' v u t

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace ComplementaryLemmas

variable {A : Type u} [Category.{v} A] {J : Type t}

section Preadditive

variable [Preadditive A] [HasBinaryBiproducts A] [HasProductsOfShape J A]
  {ι : Type*} {c : ComplexShape ι}

/-- A morphism to a product of complexes is homotopic to zero if its components are. -/
theorem nonempty_homotopy_zero_of_pi (hc : ∀ j, ∃ i, c.Rel i j) {I : J → HomologicalComplex A c}
    {K : HomologicalComplex A c} (f : K ⟶ ∏ᶜ I) (h : ∀ j, Nonempty (Homotopy (f ≫ Pi.π I j) 0)) :
    Nonempty (Homotopy f 0) := by
  classical
  let β (j : J) : homotopyCofiber (𝟙 K) ⟶ I j := homotopyCofiber.desc (𝟙 K) (f ≫ Pi.π I j)
    ((Homotopy.ofEq (Category.id_comp _)).trans (h j).some)
  have hβ : (𝟙 K ≫ homotopyCofiber.inr (𝟙 K)) ≫ Pi.lift β = f := by
    ext1 j
    simp [β]
  exact ⟨(Homotopy.ofEq hβ.symm).trans (((homotopyCofiber.inrCompHomotopy (𝟙 K) hc).compRight
    (Pi.lift β)).trans (Homotopy.ofEq zero_comp))⟩

/-- Products of complexes are products in the homotopy category. -/
theorem hasProductsOfShape_homotopyCategory (hc : ∀ j, ∃ i, c.Rel i j) :
    HasProductsOfShape J (HomotopyCategory A c) where
  has_limit F := by
    let Q := HomotopyCategory.quotient A c
    let I (j : J) : HomologicalComplex A c := (F.obj ⟨j⟩).as
    have hQ {K : HomologicalComplex A c} (f : K ⟶ ∏ᶜ I) (h : ∀ j, Q.map f ≫ Q.map (Pi.π I j) = 0) :
        Q.map f = 0 := by
      obtain ⟨h⟩ := nonempty_homotopy_zero_of_pi hc f fun j ↦ ⟨HomotopyCategory.homotopyOfEq _ _
        ((Q.map_comp _ _).trans ((h j).trans (Q.map_zero _ _).symm))⟩
      exact (HomotopyCategory.eq_of_homotopy _ _ h).trans (Q.map_zero _ _)
    choose l hl using fun (s : Fan fun j ↦ Q.obj (I j)) (j : J) ↦ Q.map_surjective (s.proj j)
    have : HasLimit (Discrete.functor fun j ↦ Q.obj (I j)) :=
      ⟨⟨Fan.mk _ fun j ↦ Q.map (Pi.π I j), Fan.IsLimit.mk _ (fun s ↦ Q.map (Pi.lift (l s)))
        (fun s j ↦ (Q.map_comp _ _).symm.trans ((congrArg Q.map (Pi.lift_π _ _)).trans (hl s j)))
        fun s m hm ↦ by
          obtain ⟨m, rfl⟩ := Q.map_surjective (X := s.pt.as) m
          refine sub_eq_zero.1 ((Q.map_sub).symm.trans (hQ _ fun j ↦ ?_))
          rw [Functor.map_sub, Preadditive.sub_comp, sub_eq_zero]
          refine (hm j).trans ((hl s j).symm.trans ?_)
          rw [← Functor.map_comp, Pi.lift_π]⟩⟩
    exact hasLimit_of_iso (F := Discrete.functor fun j ↦ Q.obj (I j))
      (Discrete.natIso fun j ↦ Iso.refl _)

end Preadditive

/-- A right adjoint of a localization functor is fully faithful: the counit is invertible. -/
theorem isIso_counit_of_isLocalization {C : Type*} [Category* C] {D : Type*} [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (W : MorphismProperty C) [L.IsLocalization W] :
    IsIso adj.counit := by
  let adj' : 𝟭 D ⊣ R ⋙ L := Adjunction.ofLocalizationComp W (adj.ofNatIsoLeft L.rightUnitor.symm)
  have h X : IsIso (adj'.counit.app X) := adj'.isIso_counit_app_of_iso (Iso.refl X)
  have : adj'.counit = adj.counit := by
    ext X
    simp [adj', Adjunction.ofLocalizationComp]
  rw [← this]
  exact NatIso.isIso_of_isIso_app _

section Abelian

variable [Abelian A] [IsGrothendieckAbelian.{w'} A] [HasDerivedCategory.{w} A]

/-- The localization functor from the homotopy category of a Grothendieck abelian category to the
derived category has a right adjoint. -/
theorem isLeftAdjoint_Qh_of_isGrothendieckAbelian : (DerivedCategory.Qh (C := A)).IsLeftAdjoint :=
  DerivedCategory.isLeftAdjoint_Qh fun K ↦
    let ⟨I, f, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{w'} A
    ⟨I.obj K, f.app K, (h K).2.2.1, (h K).2.1⟩

/-- The derived category of a Grothendieck abelian category has products. -/
theorem hasProductsOfShape_derivedCategory [HasProductsOfShape J A] :
    HasProductsOfShape J (DerivedCategory A) := by
  have := isLeftAdjoint_Qh_of_isGrothendieckAbelian (A := A)
  let adj := Adjunction.ofIsLeftAdjoint (DerivedCategory.Qh (C := A))
  have := isIso_counit_of_isLocalization adj (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
  have hR := adj.fullyFaithfulROfIsIsoCounit
  have := hasProductsOfShape_homotopyCategory (A := A) (J := J) (c := ComplexShape.up ℤ)
    fun j ↦ ⟨j - 1, by simp⟩
  let : Reflective (DerivedCategory.Qh (C := A)).rightAdjoint :=
    { toFull := hR.full, toFaithful := hR.faithful, L := _, adj := adj }
  exact hasLimitsOfShape_of_reflective (DerivedCategory.Qh (C := A)).rightAdjoint

end Abelian

end ComplementaryLemmas
