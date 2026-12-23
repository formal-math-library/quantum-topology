import Canon.InfinityCat.DerivedCategory.Proofs.LocalizationClause
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConnectionSectionsEdges
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylLocalization
import Canon.Lemmas.InfinityCat.EquivalentOverFibre
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Localisations onto the sections over the points of finite type of the line

The sections of single modules with connection lie in the underlying infinity-category and invert
quasi-isomorphisms, so they extend to all complexes of modules over the Weyl algebra and through
the derived infinity-category.  Once every such map out of the derived infinity-category is an
equivalence, the extended map localises the complexes and the sections localise the tuples of
connections.

## Main results

* `DerivedGeometry.ConnectionTuples.single_comp_toNFin`;
* `DerivedGeometry.DeRhamLine.exists_lineLocalizations`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  CobordismGeneral.Localisation

namespace DerivedGeometry

/-- Single modules with connection lie over the pointed set with one element. -/
theorem ConnectionTuples.single_comp_toNFin {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    (δ : DGDerivation R) :
    nerveMap (ConnectionModule.single δ) ≫ ConnectionTuples.toNFin δ =
      SSet.const (NFin.pt.{u + 1} 1) := by
  ext Δ F
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.symm ((Category.id_comp _).trans ((Category.comp_id _).trans ?_))
  rfl

namespace DeRhamLine

open Prestack
open DerivedGeometry.ConnectionTuples (moduleQuasiIsos)

variable {k : Type u} [Field k] [CharZero k]

/-- **The localisations onto the sections over the points of finite type**, from the fact that
every map out of the derived infinity-category compatible with the sections is an equivalence. -/
theorem exists_lineLocalizations
    (hE : ∀ (L₀ : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶
        (InfinityCat.underlying (coCartesianSectionsProj (moduleFamilyProj k)
          (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})) : SSet.{u + 1}))
      (E₀ : derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ⟶
        (InfinityCat.underlying (coCartesianSectionsProj (moduleFamilyProj k)
          (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})) : SSet.{u + 1})),
      (∀ e, nerveEdges (weylQuasiIsos k) e → SSet.IsInvertibleEdge _ (L₀.app _ e)) →
      AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
          (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}))
        (nerveMap (toWeylComplex k) ≫ L₀ ≫ (InfinityCat.underlying _).ι)
        (nerveMap (ConnectionModule.single (lineDerivation k)) ≫ connectionSections k) →
      AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
          (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}))
        (derivedOfFibrant (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ≫ E₀ ≫
          (InfinityCat.underlying _).ι)
        (nerveMap (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))).ι ≫ L₀ ≫
          (InfinityCat.underlying _).ι) →
      InfinityCat.IsEquivalence E₀) :
    InfinityCat.IsLocalization (connectionSections k)
        (ConnectionTuples.quasiIsos (lineDerivation k)) ∧
    ∃ L₀ : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶
        (InfinityCat.underlying (coCartesianSectionsProj (moduleFamilyProj k)
          (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})) : SSet.{u + 1}),
      InfinityCat.IsLocalization L₀ {e | QuasiIso (show ComposableArrows
        (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) 1 from e).hom} ∧
      AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
          (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}))
        (nerveMap (toWeylComplex k) ≫ L₀ ≫ (InfinityCat.underlying _).ι)
        (nerveMap (ConnectionModule.single (lineDerivation k)) ≫ connectionSections k) ∧
      ∃ E₀ : derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ⟶
          (InfinityCat.underlying (coCartesianSectionsProj (moduleFamilyProj k)
            (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})) : SSet.{u + 1}),
        InfinityCat.IsEquivalence E₀ ∧
        AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
            (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}))
          (derivedOfFibrant (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ≫ E₀ ≫
            (InfinityCat.underlying _).ι)
          (nerveMap (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))).ι ≫ L₀ ≫
            (InfinityCat.underlying _).ι) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hq := (isCoCartesianFamily_moduleFamilyProj k).isSymmetricMonoidal_sections
    (finitePointsMap k)
  let p := coCartesianSectionsProj (moduleFamilyProj k)
    (finitePointsMap k ▷ InfinityCat.NFin.{u + 1})
  have : InnerFibration p := hq.isCoCartesianFibration.1
  have := quasicategory_fibre p (NFin.pt.{u + 1} 1)
  have hsp : (nerveMap (ConnectionModule.single (lineDerivation k)) ≫ connectionSections k) ≫ p =
      SSet.const (NFin.pt.{u + 1} 1) :=
    (Category.assoc _ _ _).trans ((congrArg (nerveMap (ConnectionModule.single _) ≫ ·)
      (connectionSections_proj k)).trans (ConnectionTuples.single_comp_toNFin _))
  let l : nerve (ConnectionModule (lineDerivation k)) ⟶
      (InfinityCat.underlying p : SSet.{u + 1}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hsp)
  have hlι : l ≫ (InfinityCat.underlying p).ι =
      nerveMap (ConnectionModule.single (lineDerivation k)) ≫ connectionSections k :=
    Subcomplex.lift_ι _ _
  have hl : ∀ e, nerveEdges (moduleQuasiIsos (lineDerivation k)) e →
      SSet.IsInvertibleEdge _ (l.app _ e) := fun e he => by
    have hin : (coCartesianSections (moduleFamilyProj k)
        (finitePointsMap k ▷ NFin.{u + 1}) : SSet.{u + 1}).IsInvertibleEdge
          ((connectionSections k).app (op ⦋1⦌)
            ((nerveMap (ConnectionModule.single (lineDerivation k))).app (op ⦋1⦌) e)) :=
      isInvertibleEdge_connectionSections he
    have hbase : p.app (op ⦋1⦌) ((connectionSections k).app (op ⦋1⦌)
        ((nerveMap (ConnectionModule.single (lineDerivation k))).app (op ⦋1⦌) e)) =
          NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hsp (op ⦋1⦌)) e
    obtain ⟨e', he', g, g', ⟨s⟩, ⟨t⟩⟩ := exists_invertible_fibre_edge (isInvertibleEdge_mk' hin) hbase
    obtain rfl : e' = l.app _ e := Subtype.ext he'
    exact isInvertibleEdge_of_left_right _ s t
  obtain ⟨L₀, hL₀inv, hL₀l⟩ := exists_extension_weylComplexes hl
  have hL₀s : AreNaturallyEquivalentOver p
      (nerveMap (toWeylComplex k) ≫ L₀ ≫ (InfinityCat.underlying p).ι)
      (nerveMap (ConnectionModule.single (lineDerivation k)) ≫ connectionSections k) := by
    have h := hL₀l.comp_fibre_ι
    rwa [Category.assoc, hlι] at h
  obtain ⟨L₁, hL₁, hι⟩ := exists_isLocalization_derivedInfinityCategory.{u}
    (ModuleCat.{u} (WeylAlgebra k (Fin 1)))
  have hL₁At := isLocalizationAt_mem_of_isLocalization hL₁
  obtain ⟨E₀, hE₀⟩ := exists_extension hL₁At inferInstance L₀ hL₀inv
  have hE₀L : AreNaturallyEquivalentOver p
      (derivedOfFibrant (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ≫ E₀ ≫
        (InfinityCat.underlying p).ι)
      (nerveMap (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))).ι ≫ L₀ ≫
        (InfinityCat.underlying p).ι) := by
    have h₁ := natEquiv_comp_right
      (natEquiv_symm (natEquiv_of_areNaturallyEquivalent hι.areNaturallyEquivalent)) E₀
    rw [Category.assoc] at h₁
    have h := (areNaturallyEquivalent_of_natEquiv
      (natEquiv_trans h₁ (natEquiv_comp_left _ hE₀))).comp_fibre_ι
    simpa only [Category.assoc] using h
  have he := hE L₀ E₀ hL₀inv hL₀s hE₀L
  have hL₀At := isLocalizationAt_of_natEquiv inferInstance inferInstance
    (isLocalizationAt_comp_of_isEquivalence hL₁At he) hE₀
  have hlAt := isLocalizationAt_of_natEquiv inferInstance inferInstance
    (isLocalizationAt_toWeylComplex_comp hL₀At) (natEquiv_of_areNaturallyEquivalent hL₀l)
  exact ⟨ConnectionTuples.isLocalization_of_isLocalizationAt_single hq (connectionSections_proj k)
      (fun _ h => isInvertibleEdge_connectionSections h)
      (fun φ hφ => isCoCartesianEdge_connectionSections φ hφ) hlι hlAt,
    L₀, isLocalization_of_isLocalizationAt_mem hL₀At, hL₀s, E₀, he, hE₀L⟩

end DeRhamLine

end DerivedGeometry
