/-
Maps of Khovanov chains that are the identity on homology, read on disoriented homology.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Agreement
import Canon.Bridge.Proofs.LevineZemke.ValueChains
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.HomologyEquiv

/-!
# From Khovanov chains of a drawn diagram to disoriented homology

A formal map of the bracket of a drawn record that, times a scalar, acts as the identity on the
classes of Khovanov's cycles is read as the identity of disoriented homology.

## Main results

* `ClarkMorrisonWalker.khHomologyFunctor_map_readClass_eq_id`: this, for classes;
* `ClarkMorrisonWalker.khHomologyFunctor_map_comp_eq_id`: the form for two maps and their
  scalars.
-/

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram)
open Canon.ClarkMorrisonWalker (FormalComparison plainFunctor gaussianUnitI scalarMap)
open Canon.LinkHomology (EqOnHomology formalChains khovanovDifferential)
open Canon.VirtualTangleDiagram (changeRingHom gaussianClass)

attribute [local instance] Mat_.linear

namespace ClarkMorrisonWalker

variable {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
  (κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI)
    F.toDrawing.isPlanar_ofLinkDiagram)
  (κ' : FormalComparison (plainFunctor GaussianInt gaussianUnitI)
    G.toDrawing.isPlanar_ofLinkDiagram)

/-- The lift of a multiple of a formal map acts on the chains of labels as that multiple. -/
theorem khChainsMap_lift_scalarMap_chainsOfLabels (χ : drawnBracket X F ⟶ drawnBracket Y G)
    (u : GaussianInt) (r : ℤ)
    (v : Canon.LinkHomology.Chains GaussianInt (X.toCode.1.toLinkDiagram X.toCode.2)) :
    Canon.ClarkMorrisonWalker.khChainsMap
        (κ.lift κ' (h := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
          (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
          (changeRingHom (Int.castRingHom GaussianInt) χ) ≫ scalarMap _ u)
        r (κ.chainsOfLabels r v) =
      κ'.chainsOfLabels r ((u • formalChains GaussianInt χ) v) := by
  rw [LinearMap.smul_apply, map_smul, ← κ.khChainsMap_lift_chainsOfLabels κ'
    (h := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
    (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _) χ r v]
  exact Canon.ClarkMorrisonWalker.khChainsMap_comp_scalarMap _ u r _

section complexes

variable {S : Type} [CommRing S] {K L : CochainComplex (ModuleCat.{1} S) ℤ}

/-- A chain map that changes every cycle of a degree by a boundary is the identity on homology. -/
theorem homologyMap_eq_id_of_cycles (ξ : K ⟶ K) (r : ℤ)
    (h : ∀ y, K.d r (r + 1) y = 0 → ∃ w, K.d (r - 1) r w = ξ.f r y - y) :
    HomologicalComplex.homologyMap ξ r = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨z, rfl⟩ := homologyπ_surjective r x
  obtain ⟨w, hw⟩ := h _ (d_iCycles z)
  show HomologicalComplex.homologyMap ξ r (K.homologyπ r z) = K.homologyπ r z
  rw [homologyMap_homologyπ, ← sub_eq_zero, ← map_sub, homologyπ_eq_zero_iff]
  exact ⟨w, by rw [map_sub, iCycles_cyclesMap, hw]⟩

/-- An isomorphism of complexes carries this property back. -/
theorem exists_d_eq_of_iso (T : K ≅ L) {ξ : K ⟶ K} {η : L ⟶ L}
    (hξ : ξ ≫ T.hom = T.hom ≫ η) (r : ℤ)
    (h : ∀ y, L.d r (r + 1) y = 0 → ∃ w, L.d (r - 1) r w = η.f r y - y) (y : K.X r)
    (hy : K.d r (r + 1) y = 0) : ∃ w, K.d (r - 1) r w = ξ.f r y - y := by
  obtain ⟨w, hw⟩ := h (T.hom.f r y) ((congr($(T.hom.comm r (r + 1)).hom y)).trans
    ((congrArg (T.hom.f (r + 1)) hy).trans (map_zero _)))
  refine ⟨T.inv.f (r - 1) w, ?_⟩
  have hinv : ∀ v, T.inv.f r (T.hom.f r v) = v := fun v => congr($(T.hom_inv_id).f r v)
  refine ((congr($(T.inv.comm (r - 1) r).hom w)).trans
    ((congrArg (T.inv.f r) hw).trans ?_))
  rw [map_sub, hinv]
  refine congrArg (· - y) (Eq.trans ?_ (hinv _))
  exact congrArg (T.inv.f r) (congr($(congrArg (fun χ : K ⟶ L => χ.f r) hξ).hom y)).symm

end complexes

/-- A formal map that is, times a scalar, the identity on the classes of Khovanov's cycles
changes the cycles of the chains on the drawn code by boundaries. -/
theorem exists_drawnChains_d_eq (χ : drawnBracket X F ⟶ drawnBracket X F) (u : GaussianInt)
    (hχ : EqOnHomology GaussianInt (u • formalChains GaussianInt χ) LinearMap.id) (r : ℤ)
    (y : (drawnChains X).X r) (hy : (drawnChains X).d r (r + 1) y = 0) :
    ∃ w, (drawnChains X).d (r - 1) r w =
      (((undottedSum GaussianInt gaussianUnitI).mapHomologicalComplex _).map
        (κ.lift κ (h := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
          (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
          (changeRingHom (Int.castRingHom GaussianInt) χ) ≫ scalarMap _ u)).f r y - y := by
  have hinj : ∀ (C : Type) [Fintype C] [DecidableEq C], Function.Injective
      (Canon.ClarkMorrisonWalker.plainHom
        (S := Canon.ClarkMorrisonWalker.DisorientedSmoothing.empty)
        (T := Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles C)
        GaussianInt gaussianUnitI) := fun _ _ _ => Canon.ClarkMorrisonWalker.plainHom_injective
  have hP := F.toDrawing.isPlanar
  obtain ⟨v, hv, rfl⟩ := κ.exists_chainsOfLabels_eq hinj y
  have hcycle : khovanovDifferential GaussianInt _ v = 0 := by
    refine κ.injOn_chainsOfLabels hinj (r := r + 1) ?_ (zero_mem _) ?_
    · rw [Canon.LinkHomology.totalChains_eq_iSup] at hv ⊢
      refine iSup_mono (Canon.LinkHomology.map_khovanovChains_le GaussianInt hP r) ?_
      rw [← Submodule.map_iSup]
      exact Submodule.mem_map_of_mem hv
    · rw [← κ.khDifferential_chainsOfLabels hP rfl, map_zero]
      refine Eq.trans ?_ hy
      show _ = undottedAct ((drawnComplex X).d r (r + 1)) _
      rw [Canon.ClarkMorrisonWalker.disorientedComplex_d]
      rfl
  obtain ⟨w, hw⟩ := hχ v hcycle
  refine ⟨κ.chainsOfLabels (r - 1) w, ?_⟩
  refine Eq.trans ?_ (congrArg (· - κ.chainsOfLabels r v)
    (khChainsMap_lift_scalarMap_chainsOfLabels κ κ χ u r v).symm)
  rw [← map_sub]
  refine Eq.trans ?_ (congrArg (κ.chainsOfLabels r) hw)
  refine Eq.trans ?_ (κ.khDifferential_chainsOfLabels hP (sub_add_cancel r 1) w)
  show undottedAct ((drawnComplex X).d (r - 1) r) _ = _
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, (sub_add_cancel r 1).symm⟩
  rw [add_sub_cancel_right, Canon.ClarkMorrisonWalker.disorientedComplex_d]
  rfl

/-- **A formal map that is, times a scalar, the identity on the classes of Khovanov's cycles is
read as the identity of disoriented homology.** -/
theorem khHomologyFunctor_map_readClass_eq_id (χ : drawnBracket X F ⟶ drawnBracket X F)
    (u : GaussianInt)
    (hχ : EqOnHomology GaussianInt (u • formalChains GaussianInt χ) LinearMap.id) (r : ℤ) :
    (khHomologyFunctor GaussianInt gaussianI r).map
      (Diagram.PD.readClass (ω := gaussianI) (o := X.toCode.2) (o' := X.toCode.2)
        (κ.liftClass κ (h := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
          (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _) (u • gaussianClass χ))) = 𝟙 _ := by
  rw [gaussianClass, ← Functor.map_smul, FormalComparison.liftClass_quotient_map,
    FormalComparison.lift_smul]
  exact (congrArg (khHomologyFunctor GaussianInt gaussianI r).map
    (Diagram.PD.readClass_quotient_map _)).trans (homologyMap_eq_id_of_cycles _ r
      (exists_d_eq_of_iso (recordToDrawn X) (khChains_readChainMap_comp_recordToDrawn _) r
        (exists_drawnChains_d_eq κ χ u hχ r)))

/-- **Two classes that are multiples of lifts compose to the identity of disoriented homology**
if the formal maps, times both scalars, are inverse on the classes of Khovanov's cycles. -/
theorem khHomologyFunctor_map_comp_eq_id (φ : drawnBracket X F ⟶ drawnBracket Y G)
    (φ' : drawnBracket Y G ⟶ drawnBracket X F) (c c' : GaussianInt)
    (h : EqOnHomology GaussianInt
      ((c * c') • (formalChains GaussianInt φ' ∘ₗ formalChains GaussianInt φ)) LinearMap.id)
    (r : ℤ) :
    (khHomologyFunctor GaussianInt gaussianI r).map
        (Diagram.PD.readClass (ω := gaussianI) (o := X.toCode.2) (o' := Y.toCode.2)
          (κ.liftClass κ' (h := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
            (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _) (c • gaussianClass φ))) ≫
      (khHomologyFunctor GaussianInt gaussianI r).map
        (Diagram.PD.readClass (ω := gaussianI) (o := Y.toCode.2) (o' := X.toCode.2)
          (κ'.liftClass κ (h := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
            (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _) (c' • gaussianClass φ'))) =
      𝟙 _ := by
  refine ((Functor.map_comp _ _ _).symm.trans (congrArg (khHomologyFunctor GaussianInt gaussianI r).map
    (Diagram.PD.readClass_comp _ _).symm)).trans ?_
  have e : κ.liftClass κ' (h := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
        (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _) (c • gaussianClass φ) ≫
      κ'.liftClass κ (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
        (c' • gaussianClass φ') =
      κ.liftClass κ (h := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
        (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
        ((c * c') • gaussianClass (φ ≫ φ')) := by
    rw [FormalComparison.liftClass_comp, Linear.smul_comp, Linear.comp_smul, smul_smul,
      ← Canon.VirtualTangleDiagram.gaussianClass_comp]
  refine (congrArg (fun Φ => (khHomologyFunctor GaussianInt gaussianI r).map
    (Diagram.PD.readClass Φ)) e).trans ?_
  rw [← Canon.LinkHomology.formalChains_comp] at h
  exact khHomologyFunctor_map_readClass_eq_id (F := F) κ _ _ h r

end ClarkMorrisonWalker

end
