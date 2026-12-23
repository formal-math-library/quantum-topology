import Canon.Bridge.Proofs.DerivedGeometry.SimplicialAlgebraLocalization
import Canon.Bridge.Proofs.InfinityCat.LocalizationBaseChange.LocalAlong
import Canon.DerivedGeometry.SimplicialQCoh
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.HomologyEquivalence
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.DerivedGeometry.SimplicialModules.WeakEquivalenceTransport
import Canon.Lemmas.InfinityCat.CatTransfer.DescendedSections
import Canon.Lemmas.InfinityCat.CatTransfer.DescendedSegal
import Canon.Lemmas.InfinityCat.FamilyEdgeEquivalence
import Canon.Lemmas.InfinityCat.LocalizationProducts

/-!
# Modules over simplicial algebras descend to animated algebras

Animated algebras are the localisation of simplicial algebras at weak equivalences, along which
modules transport by equivalences.  So the family of modules over simplicial algebras is the
pullback of a coCartesian family of symmetric monoidal infinity-categories over animated algebras.
Quasi-coherent sheaves on a prestack, defined by the simplicial points, are then the coCartesian
sections of the descended family over all the points, compatibly with pullback on the nose:
left fibrations are local along base changes of the localisation, so the simplicial points see
every coCartesian section.

## Main results

* `DerivedGeometry.Prestack.exists_descendedModuleFamily`
* `DerivedGeometry.isEquivalence_transport_of_isHomologyEquivAlgebraHom`: transport along maps
  that are bijective on homology.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry

open SimplicialModuleTuple in
/-- Transport of modules along a map of simplicial algebras that is bijective on homology is an
equivalence over every pointed finite set. -/
theorem isEquivalence_transport_of_isHomologyEquivAlgebraHom {k : Type u} [CommRing k]
    {A B : SimplicialObject (CommAlgCat.{u} k)} {φ : A ⟶ B} (hφ : IsHomologyEquivAlgebraHom φ)
    (n : NFin.{u + 1} _⦋0⦌)
    {a b : ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1} :
      SSet.{u + 1}) _⦋0⦌} {e : Edge a b}
    (he : e.edge = ((nerve.edgeMk φ).edge, NFin.{u + 1}.σ 0 n))
    {F : (fibre (simplicialModuleFamilyProj k) a : SSet.{u + 1}) ⟶
      fibre (simplicialModuleFamilyProj k) b}
    (hF : IsAssociatedFunctor (simplicialModuleFamilyProj k) e F) : IsEquivalence F :=
  (isCoCartesianFamily_simplicialModuleFamilyProj k).isEquivalence_transport
    (exists_isAssociatedFunctor_isEquivalence_simplicialModuleFamilyProj k hφ) he hF

/-- Transport of modules along a weak equivalence of simplicial algebras is an equivalence over
every pointed finite set. -/
theorem isEquivalence_transport_of_weakEquivalence {k : Type u} [CommRing k]
    {σ : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋1⦌}
    (hσ : nerveEdges (ProductDiagram.simplicialWeakEquivalences k) σ) {n : NFin.{u + 1} _⦋0⦌}
    {a b : ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1} :
      SSet.{u + 1}) _⦋0⦌} {e : Edge a b} (he : e.edge = (σ, NFin.{u + 1}.σ 0 n))
    {F : (fibre (simplicialModuleFamilyProj k) a : SSet.{u + 1}) ⟶
      fibre (simplicialModuleFamilyProj k) b}
    (hF : IsAssociatedFunctor (simplicialModuleFamilyProj k) e F) : IsEquivalence F :=
  isEquivalence_transport_of_isHomologyEquivAlgebraHom
    (isHomologyEquivAlgebraHom_of_weakEquivalence hσ) n
    (he.trans (congrArg (·, _) (ComposableArrows.mk₁_hom σ).symm)) hF

end DerivedGeometry

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **Modules over simplicial algebras descend to animated algebras, and quasi-coherent sheaves
are the coCartesian sections of the descended family over all points.** -/
theorem exists_descendedModuleFamily :
    ∃ (M N : SSet.{u + 1}) (q₂ : M ⟶ animatedAlgebras k ⊗ NFin.{u + 1}) (t : N ⟶ M)
      (r : N ⟶ (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1})
      (Ψ : N ⟶ simplicialModuleFamily k)
      (D : ∀ Y : Prestack k, (coCartesianSections q₂ (Y.proj ▷ NFin.{u + 1}) : SSet.{u + 1}) ⟶
        QCTensor Y),
      IsCoCartesianFamily q₂ ∧
      IsPullback t r q₂
        (animatedAlgebras.ofSimplicialAlgebraFunctor k ▷ NFin.{u + 1}) ∧
      IsEquivalenceOver r (simplicialModuleFamilyProj k) Ψ ∧
      (∀ Y : Prestack k,
        IsEquivalenceOver (coCartesianSectionsProj q₂ (Y.proj ▷ NFin.{u + 1})) (qcProj Y) (D Y)) ∧
      (∀ Y : Prestack k,
        IsSymMonFunctor (coCartesianSectionsProj q₂ (Y.proj ▷ NFin.{u + 1})) (qcProj Y) (D Y)) ∧
      (∀ Y : Prestack k,
        ∃ E : (coCartesianSections q₂ (Y.proj ▷ NFin.{u + 1}) : SSet.{u + 1}) ⟶
            coCartesianSections r (simplicialPointsOf.algebra Y ▷ NFin.{u + 1}),
          E ≫ (coCartesianSections r _).ι ≫ (ihom _).map t ▷ _ =
              (coCartesianSections q₂ _).ι ≫
                (MonoidalClosed.pre ((simplicialPointsOf Y).ι ≫ fst _ _)).app M ▷ _ ∧
            D Y ≫ (QCTensor Y).ι = E ≫ (coCartesianSections r _).ι ≫ (ihom _).map Ψ ▷ _) ∧
      ∀ {X Y : Prestack k} (f : X ⟶ Y),
        D Y ≫ qcPullback f = coCartesianSectionsRestrictTo q₂ (Hom.points f)
          (show Hom.points f ▷ NFin.{u + 1} ≫ Y.proj ▷ NFin.{u + 1} = X.proj ▷ NFin.{u + 1} by
            rw [← comp_whiskerRight, Hom.points_proj]) ≫ D X := by
  have := animatedAlgebras.quasicategory k
  have hL := isLocalizationAt_ofSimplicialAlgebraFunctor k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensorObj (animatedAlgebras k) NFin.{u + 1}
  have := quasicategory_tensorObj
    (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) NFin.{u + 1}
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨M, q₂, N, t, r, Ψ, hq₂, sq, hΨ⟩ := exists_descended_coCartesianFibration
    (isLocalizationAt_whiskerRight (B := NFin.{u + 1}) hL) hq.1
    (by rintro _ ⟨n, s, hs, rfl⟩ F hF; exact isEquivalence_transport_of_weakEquivalence hs rfl hF)
  have hrestrict : ∀ Y : Prestack k, IsEquivalence (coCartesianSectionsRestrict q₂
      (Y.proj ▷ NFin.{u + 1}) ((simplicialPointsOf Y).ι ≫ fst _ _)) := fun Y => by
    have h := isEquivalence_coCartesianSectionsRestrict_of_isLocalAlong (q := q₂)
      (χ := 𝟙 (animatedAlgebras k ⊗ NFin.{u + 1})) hq₂ Y.proj
      ((simplicialPointsOf Y).ι ≫ fst _ _) fun z T =>
        isLocalAlong_pullbackOverMap hL Y
          ⟨Over.mk (markedFamiliesProj q₂ _ T), leftFibrations_markedFamiliesProj hq₂ _ T⟩
    rwa [Category.comp_id] at h
  have key := fun Y : Prestack k => exists_descendedSections (b := simplicialPointsOf.algebra Y)
    hq.1 hq₂ sq hΨ (by ext d x; exact x.2) (hrestrict Y)
  choose E D hE hD hDe using key
  refine ⟨M, N, q₂, t, r, Ψ, D, IsCoCartesianFamily.of_isLocalizationAt hL hq hq₂ sq hΨ, sq, hΨ,
    hDe, fun Y => ?_, fun Y => ⟨E Y, hE Y, hD Y⟩, fun {X Y} f => ?_⟩
  · obtain ⟨h₁, h₂, -⟩ := CatTransfer.exists_inverse_preserving
      hq₂.isCoCartesianFibration_familiesProj hq.1.isCoCartesianFibration_familiesProj (hDe Y)
    exact ⟨h₁, h₂⟩
  · refine descendedSections_natural hq₂ sq (hE Y) (hD Y) (hE X) (hD X)
      (φ := Hom.points f) (φ' := simplicialPointsMap f) ?_ (simplicialPointsMap_algebra f) ?_ ?_
    · rw [simplicialPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst,
        Category.assoc]
    · rw [coCartesianSectionsRestrictTo, Category.assoc, Subcomplex.homOfLE_ι,
        coCartesianSectionsRestrict, Subcomplex.lift_ι]
    · rfl

end DerivedGeometry.Prestack
