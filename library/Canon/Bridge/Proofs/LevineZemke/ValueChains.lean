/-
Equal disoriented classes act equally on Khovanov homology.
-/
import Canon.Bridge.Proofs.LevineZemke.HeightParts
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.HomologyEquiv
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PlainValue
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.NormalisedLift

/-!
# Equal disoriented classes act equally on Khovanov homology

The chains of Khovanov are the disoriented chains of a height, through a comparison with the
formal bracket.  So multiples of formal maps whose lifts have one class up to homotopy take a
cycle to chains that differ by a boundary.

## Main results

* `Canon.ClarkMorrisonWalker.FormalComparison.eqOnHomology_of_liftClass_eq`.
-/

noncomputable section

open CategoryTheory

attribute [local instance] Mat_.linear

namespace Canon.ClarkMorrisonWalker

open LinkHomology BarNatan
open VirtualTangleDiagram (ofLinkDiagram gaussianClass changeRingHom)

/-- A scalar after a chain map scales its action on chains. -/
theorem khChainsMap_comp_scalarMap {R : Type} [CommRing R] {ω : Rˣ} {D D' : LinkDiagram}
    {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}
    (φ : disorientedComplex D h ⟶ disorientedComplex D' h') (c : R) (r : ℤ)
    (v : KhChains R ω D r) : khChainsMap (φ ≫ scalarMap h' c) r v = c • khChainsMap φ r v := by
  funext C
  refine (khAct_apply _ _ C).trans (Eq.trans ?_
    ((congrArg (c • ·) (khAct_apply _ _ C)).trans Finset.smul_sum).symm)
  refine Finset.sum_congr rfl fun B _ => ?_
  exact (congrArg (_ ≫ ·) ((congrArg dottedMap (f_comp_scalarMap φ c r B C)).trans
    (dottedMap_smul c _))).trans (Linear.comp_smul _ _ _ _ _ _)

namespace FormalComparison

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar}
  {h : IsSquareZero GaussianInt gaussianUnitI D} {h' : IsSquareZero GaussianInt gaussianUnitI D'}
  (κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD)
  (κ' : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD')

/-- **Multiples of formal maps with one disoriented class agree on homology.** -/
theorem eqOnHomology_of_liftClass_eq (hP : D.IsPlanar) (hP' : D'.IsPlanar)
    {φ ψ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'} {c d : GaussianInt}
    (he : κ.liftClass κ' (h := h) (h' := h') (c • gaussianClass φ) =
      κ.liftClass κ' (d • gaussianClass ψ)) :
    EqOnHomology GaussianInt (c • formalChains GaussianInt φ) (d • formalChains GaussianInt ψ) := by
  have hinj : ∀ (C : Type) [Fintype C] [DecidableEq C], Function.Injective
      (plainHom (S := DisorientedSmoothing.empty) (T := DisorientedSmoothing.ofCircles C)
        GaussianInt gaussianUnitI) := fun C _ _ => plainHom_injective
  rw [gaussianClass, gaussianClass, ← Functor.map_smul, ← Functor.map_smul,
    liftClass_quotient_map, liftClass_quotient_map, lift_smul, lift_smul] at he
  have H := HomotopyCategory.homotopyOfEq _ _ he
  intro z hz
  rw [← sum_heightPart z, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s _ => ?_
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, (sub_add_cancel s 1).symm⟩
  have hv := heightPart_mem (R := GaussianInt) (r + 1) z
  have hd := khovanovDifferential_heightPart hP hz (r + 1)
  generalize heightPart GaussianInt D (r + 1) z = v at hv hd ⊢
  obtain ⟨u, hu⟩ := exists_khDifferential_eq_sub H (v := κ.chainsOfLabels (r + 1) v)
    (by rw [κ.khDifferential_chainsOfLabels hP rfl, hd, map_zero])
  obtain ⟨w, hw, rfl⟩ := κ'.exists_chainsOfLabels_eq hinj u
  rw [κ'.khDifferential_chainsOfLabels hP' rfl, khChainsMap_comp_scalarMap,
    khChainsMap_comp_scalarMap, khChainsMap_lift_chainsOfLabels,
    khChainsMap_lift_chainsOfLabels, ← map_smul (κ'.chainsOfLabels (r + 1)) c,
    ← map_smul (κ'.chainsOfLabels (r + 1)) d, ← map_sub] at hu
  refine ⟨w, κ'.injOn_chainsOfLabels hinj (khovanovDifferential_mem_heightChains hP' hw) ?_ hu⟩
  exact Submodule.sub_mem _ (Submodule.smul_mem _ c (formalChains_mem_heightChains φ hv))
    (Submodule.smul_mem _ d (formalChains_mem_heightChains ψ hv))

end FormalComparison

end Canon.ClarkMorrisonWalker

end
