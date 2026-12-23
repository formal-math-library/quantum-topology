import Canon.Lemmas.Export.Higher.TrivialFibration
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Restriction along inner anodyne maps

For an inner anodyne map `i` and a quasicategory `Q`, restriction of maps into `Q` along `i` is
a trivial fibration, and a trivial fibration of quasicategories induces an equivalence of
homotopy categories.

## Main results

* `Export.isEquivalence_hoFunctor_map_of_trivialFibrations`
* `Export.isEquivalence_hoFunctor_pre_of_innerAnodyne`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

namespace Export

/-- A trivial fibration of quasicategories induces an equivalence of homotopy categories. -/
theorem isEquivalence_hoFunctor_map_of_trivialFibrations {F E : SSet.{u}}
    [SSet.Quasicategory F] [SSet.Quasicategory E] {p : F ⟶ E} (hp : SSet.trivialFibrations p) :
    (hoFunctor.map p).toFunctor.IsEquivalence := by
  have : CategoryTheory.Mono ((⊥ : E.Subcomplex).ι) := inferInstance
  have := hp _ (MorphismProperty.monomorphisms.infer_property ((⊥ : E.Subcomplex).ι))
  have sq : CommSq (Subcomplex.isInitialBot.to F) (⊥ : E.Subcomplex).ι p (𝟙 E) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨H, h₀, h₁, -⟩ := exists_interval_homotopy hp coherentIso_x₀_ne_x₁ (𝟙 F) (p ≫ sq.lift)
    (by rw [Category.assoc, sq.fac_right]; simp)
  obtain ⟨η⟩ := nonempty_iso_hoFunctor_of_edge H h₀ h₁ coherentIso.hom
    (coherentIso.invStructOfEqMapHom (g := 𝟙 coherentIso.{u}) (f := coherentIso.hom) rfl)
  have hcomp : ∀ {A B C : SSet.{u}} (k : A ⟶ B) (l : B ⟶ C),
      (hoFunctor.map (k ≫ l)).toFunctor =
        (hoFunctor.map k).toFunctor ⋙ (hoFunctor.map l).toFunctor := fun k l => by simp
  have hid : ∀ A : SSet.{u}, (hoFunctor.map (𝟙 A)).toFunctor = 𝟭 _ := fun A => by simp
  exact CategoryTheory.Functor.IsEquivalence.mk' (hoFunctor.map sq.lift).toFunctor
    ((eqToIso (hid F)).symm ≪≫ η ≪≫ eqToIso (hcomp p sq.lift))
    (eqToIso ((hcomp sq.lift p).symm.trans ((congrArg (fun k ↦ (hoFunctor.map k).toFunctor)
      sq.fac_right).trans (hid E))))

/-- Restriction along an inner anodyne map is an equivalence of homotopy categories of maps into
a quasicategory. -/
theorem isEquivalence_hoFunctor_pre_of_innerAnodyne {A B : SSet.{u}} {i : A ⟶ B}
    (hi : innerAnodyneExtensions i) (Q : SSet.{u}) [SSet.Quasicategory Q] :
    (hoFunctor.map ((pre i).app Q)).toFunctor.IsEquivalence := by
  refine isEquivalence_hoFunctor_map_of_trivialFibrations ?_
  unfold SSet.trivialFibrations
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨w, h₁, h₂⟩ :=
    InfinityCat.LocalizationExistence.liftsInverting_of_innerAnodyne (fun _ ↦ False) i hi Q n f g
      sq.w fun _ _ h ↦ h.elim
  exact ⟨⟨⟨w, h₁, h₂⟩⟩⟩

end Export
