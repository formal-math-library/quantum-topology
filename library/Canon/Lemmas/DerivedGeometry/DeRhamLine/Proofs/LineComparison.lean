import Canon.InfinityCat.DerivedCategory.Proofs.LocalizationClause
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.EvaluationColimits
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse

/-!
# The extension to the derived infinity-category extends the sections of connections

A natural equivalence over the base between maps into one fibre is a natural equivalence of maps
into the fibre.  Every complex has a natural quasi-isomorphism into a fibrant one, so a map out of
the derived infinity-category that agrees on fibrant complexes with an extension of the sections
of single modules with connection extends them after the localisation.

## Main results

* `InfinityCat.AreNaturallyEquivalentOver.of_comp_fibre_ι`;
* `DerivedGeometry.DeRhamLine.exists_localisation_comparison`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  CobordismGeneral.Localisation

namespace InfinityCat

variable {C D S : SSet.{u}}

/-- Maps into a fibre of an inner fibration that are naturally equivalent over the base after the
inclusion of the fibre are naturally equivalent. -/
theorem AreNaturallyEquivalentOver.of_comp_fibre_ι {q : D ⟶ S} {s : S _⦋0⦌}
    {F G : C ⟶ (fibre q s : SSet.{u})}
    (h : AreNaturallyEquivalentOver q (F ≫ (fibre q s).ι) (G ≫ (fibre q s).ι)) :
    AreNaturallyEquivalent F G := by
  have := h.innerFibration
  obtain ⟨H, h₀, h₁, hq, hH⟩ := h.exists_invertibleTransformation
  have hs : H ≫ q = SSet.const s := by
    rw [hq, Category.assoc, fibre_ι_comp, comp_const, comp_const]
  let K : C ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}) := Subcomplex.lift H (range_le_fibre q s H hs)
  have hK : K ≫ (fibre q s).ι = H := Subcomplex.lift_ι _ _
  refine ⟨K, ?_, ?_, fun c => ?_⟩
  · rw [← cancel_mono (fibre q s).ι, Category.assoc, hK, h₀]
  · rw [← cancel_mono (fibre q s).ι, Category.assoc, hK, h₁]
  · have hbase : q.app _ (yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ H)) = S.σ 0 s := by
      refine (app_component_eq hq c).trans (congrArg (S.σ 0) ?_)
      rw [Category.assoc, fibre_ι_comp, comp_const, const_app_zero]
    obtain ⟨e, he, he'⟩ := exists_invertible_fibre_edge (hH c) hbase
    obtain rfl : e = yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ K) := by
      refine Subtype.ext (he.trans ?_)
      exact (congrArg (fun f => yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ f)) hK.symm).trans
        ((congrArg yonedaEquiv (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ _))
    exact he'

end InfinityCat

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] [CharZero k]
  {L₀ : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶ lineSections k}
  (hinv : ∀ e, nerveEdges (weylQuasiIsos k) e → (lineSections k).IsInvertibleEdge (L₀.app _ e))
  (hL₀s : AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
      (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}))
    (nerveMap (toWeylComplex k) ≫ L₀ ≫ (InfinityCat.underlying _).ι)
    (nerveMap (ConnectionModule.single (lineDerivation k)) ≫ connectionSections k))
  {E₀ : derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ⟶ lineSections k}
  (hE₀L : AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
      (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}))
    (derivedOfFibrant (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ≫ E₀ ≫
      (InfinityCat.underlying _).ι)
    (nerveMap (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))).ι ≫ L₀ ≫
      (InfinityCat.underlying _).ι))

include hinv hL₀s hE₀L

/-- **A map out of the derived infinity-category compatible with the sections extends them**
after the localisation at quasi-isomorphisms. -/
theorem exists_localisation_comparison :
    ∃ L₁ : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶
        derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin 1))),
      IsLocalizationAt (nerveEdges (weylQuasiIsos k)) L₁ ∧
      NatEquiv (L₁ ≫ E₀) L₀ ∧
      NatEquiv ((nerveMap (toWeylComplex k) ≫ L₁) ≫ E₀) (singleSections k) := by
  have := quasicategory_lineSections k
  obtain ⟨L₁, hL₁, hι⟩ := exists_isLocalization_derivedInfinityCategory.{u}
    (ModuleCat.{u} (WeylAlgebra k (Fin 1)))
  have hL₁At : IsLocalizationAt (nerveEdges (weylQuasiIsos k)) L₁ :=
    isLocalizationAt_mem_of_isLocalization hL₁
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{u}
    (ModuleCat.{u} (WeylAlgebra k (Fin 1)))
  let ι₁ := IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))
  have hfib : NatEquiv (derivedOfFibrant (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ≫ E₀)
      (nerveMap ι₁.ι ≫ L₀) :=
    natEquiv_of_areNaturallyEquivalent (AreNaturallyEquivalentOver.of_comp_fibre_ι
      (by simpa only [Category.assoc] using hE₀L))
  have hι' : NatEquiv (nerveMap ι₁.ι ≫ L₁)
      (derivedOfFibrant (ModuleCat.{u} (WeylAlgebra k (Fin 1)))) :=
    natEquiv_of_areNaturallyEquivalent hι.areNaturallyEquivalent
  have h₀ : NatEquiv L₀ (nerveMap R ≫ nerveMap ι₁.ι ≫ L₀) := by
    have h := natEquiv_nerveMap_comp_of_app hinv η fun M => (hη M).2
    rwa [InfinityCat.nerveMap_comp_comp, show nerveMap (𝟭 (ChainComplex
      (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ)) = 𝟙 _ from rfl, Category.id_comp] at h
  have h₁ : NatEquiv (L₁ ≫ E₀) (nerveMap R ≫ nerveMap ι₁.ι ≫ L₁ ≫ E₀) := by
    have h := natEquiv_comp_right (natEquiv_nerveMap_comp_of_app hL₁At.1 η fun M => (hη M).2) E₀
    rwa [InfinityCat.nerveMap_comp_comp, show nerveMap (𝟭 (ChainComplex
      (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ)) = 𝟙 _ from rfl, Category.id_comp,
      Category.assoc, Category.assoc] at h
  have h₂ : NatEquiv (nerveMap ι₁.ι ≫ L₁ ≫ E₀) (nerveMap ι₁.ι ≫ L₀) := by
    have h := natEquiv_comp_right hι' E₀
    rw [Category.assoc] at h
    exact natEquiv_trans h hfib
  have hL : NatEquiv (L₁ ≫ E₀) L₀ :=
    natEquiv_trans h₁ (natEquiv_trans (natEquiv_comp_left (nerveMap R) h₂) (natEquiv_symm h₀))
  refine ⟨L₁, hL₁At, hL, ?_⟩
  rw [Category.assoc]
  refine natEquiv_trans (natEquiv_comp_left (nerveMap (toWeylComplex k)) hL) ?_
  refine natEquiv_of_areNaturallyEquivalent (AreNaturallyEquivalentOver.of_comp_fibre_ι ?_)
  rw [Category.assoc]
  exact (singleSections_ι k).symm ▸ hL₀s

end DerivedGeometry.DeRhamLine

end
