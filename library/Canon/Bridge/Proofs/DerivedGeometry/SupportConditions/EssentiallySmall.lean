import Canon.Bridge.Proofs.InfinityCat.EssentiallySmallFull
import Canon.DerivedGeometry.SupportedCoherent
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges
import Canon.Lemmas.DerivedGeometry.DGModule.SmallModels
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SupportedFibre
import Canon.Lemmas.InfinityCat.FullSubfamily

/-!
# Coherent modules with support form an essentially small family

Over one algebra the modules with finitely generated homology are quasi-isomorphic to members of a
small set, so the coherent ones with any support form a full subcategory of the modules that is
equivalent to a small quasicategory.  The fibres of the family of supported coherent modules over
the affines smooth over a prestack are these subcategories.

See more: Lurie, *Higher topos theory*, Proposition 5.4.1.2.

## Main results

* `DerivedGeometry.exists_small_equivalence_coherentWithSupport`
* `DerivedGeometry.Prestack.exists_small_equivalence_supportedModules`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet hiding Homotopy fullSubcomplex

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Quasi-isomorphic semifree modules are equivalent objects of the modules. -/
theorem vertexIso_moduleObject {M N : SemifreeModule R.1.obj} {g : M.toDGModule ⟶ N.toDGModule}
    (hg : DGModule.quasiIsomorphisms R.1.obj g) :
    (moduleCategory R).VertexIso (moduleObject R M) (moduleObject R N) :=
  ⟨@asIso _ _ _ _ (SSet.Truncated.HomotopyCategory.homMk
    (chainMapEdge (R := R) (DGModule.homCycleOfHom g)).toTruncated)
      (SemifreePair.isIso_homMk_chainMapEdge_ofHom hg)⟩

omit [Algebra ℚ k] in
variable (R) in
/-- The modules over `R` have few simplices on prescribed vertices. -/
theorem hasSmallSimplices_moduleCategory : HasSmallSimplices.{u} (moduleCategory R) :=
  (hasSmallSimplices_simplicialNerve (semifreeModules R).Obj).of_injective (moduleNerveIso R).inv
    fun _ ↦ ((isIso_iff_bijective _).1 inferInstance).1

/-- The coherent modules over `R` with singular support in `N` form a full subcategory of the
modules equivalent to a small quasicategory. -/
theorem exists_small_equivalence_coherentWithSupport
    (N : Set (PrimeSpectrum (DG.SingularityRing R.1))) :
    ∃ (C : SSet.{u + 1}) (φ : C ⟶ (fullSubcomplex (moduleCategory R)
        {v | IsCoherentWithSupport R N ((moduleCategoryIncl R).app _ v)} : SSet.{u + 1})),
      (∀ n, Small.{u} (C.obj n)) ∧ IsEquivalence φ := by
  have := quasicategory_moduleCategory R
  obtain ⟨S, hS, hmodel⟩ := SemifreeModule.exists_small_models R.1.obj
  refine (hasSmallSimplices_moduleCategory R).exists_small_equivalence_fullSubcomplex _
    (fun G : S ↦ moduleObject R G.1) fun x hx ↦ ?_
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  obtain ⟨hR, ha⟩ := hx
  obtain ⟨G, hG, H, f, g, hf, hg⟩ := hmodel M (ha (0 : Fin 1)).1.2
  obtain ⟨e₁⟩ := vertexIso_moduleObject hf
  obtain ⟨e₂⟩ := vertexIso_moduleObject hg
  exact ⟨⟨G, hG⟩, ⟨e₂.symm ≪≫ e₁⟩⟩

namespace Prestack

variable (Y : Prestack k) (N : SupportCondition Y)

/-- The fibres of the family of supported coherent modules over the affines smooth over `Y` are
equivalent to small quasicategories. -/
theorem exists_small_equivalence_supportedModules (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ (C : SSet.{u + 1}) (_ : ∀ n, Small.{u} (C.obj n))
      (φ : C ⟶ (fibre (supportedModulesProj Y N) y : SSet.{u + 1})), IsEquivalence φ := by
  obtain ⟨C, φ, hC, hφ⟩ := exists_small_equivalence_coherentWithSupport
    (R := algebraOf ((smoothPoints.algebra Y).app _ y)) (N y)
  have := isIso_supportedFibreMap Y N y
  have := hφ.2.1
  have := quasicategory_of_innerFibration (asIso (supportedFibreMap Y N y)).inv
  exact ⟨C, hC, φ ≫ supportedFibreMap Y N y, hφ.comp (isEquivalence_of_isIso_map _)⟩

end Prestack

end DerivedGeometry
