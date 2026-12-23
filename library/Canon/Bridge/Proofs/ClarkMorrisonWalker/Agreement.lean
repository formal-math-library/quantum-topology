/-
Disoriented homology and Khovanov homology: the agreement, given the values of movies.
-/
import Canon.BarNatan.MovieHomology
import Canon.BarNatan.KhovanovGroup
import Canon.Bridge.Proofs.BarNatan.TriangleReadings
import Canon.BarNatan.MovieMap.Proofs.Functoriality
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeMaps
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DisorientedValue
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DrawnChains
import Canon.ClarkMorrisonWalker.MovieClass
import Canon.ClarkMorrisonWalker.Presentation
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Proofs
import Mathlib.Algebra.Homology.Linear

/-!
# Disoriented homology is Khovanov homology over the Gaussian integers

Khovanov's homology of a record tensored with the Gaussian integers is the disoriented homology,
through seamless surfaces and the comparison with the formal bracket of the drawn code, with both
degrees.  A movie that presents a cobordism has, on one side, the formal map of a movie of the
drawn ends up to sign and, on the other, a unit times its lift, the unit being a sign times the
quotient of the phases of the ends; with the phase as scalar the maps agree up to one sign.

## Main results

* `ClarkMorrisonWalker.plainHomologyEquiv`, natural in chain maps;
* `ClarkMorrisonWalker.exists_sign_recordHomologyEquiv`: the maps of one movie agree up to sign;
* `ClarkMorrisonWalker.exists_equiv_khovanovHomology_of_values`: **the agreement**, given that
  the maps of movies have the values of their cobordisms.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct
open BarNatan (OrientedTangleDiagram Cob3l Movie komToUndotted Kom tqftComplex khovanovTQFT
  GradedModuleCatB)
open Canon.ClarkMorrisonWalker (FormalComparison plainFunctor gaussianUnitI scalarMap)

attribute [local instance] Mat_.linear

namespace ClarkMorrisonWalker

section homology

variable {S : Type} [Ring S] {K L : CochainComplex (ModuleCat.{1} S) ℤ}

/-- The map on homology takes the class of a cycle to the class of its image. -/
theorem homologyMap_homologyπ (φ : K ⟶ L) (r : ℤ) (z : K.cycles r) :
    HomologicalComplex.homologyMap φ r (K.homologyπ r z) =
      L.homologyπ r (HomologicalComplex.cyclesMap φ r z) :=
  congr($(HomologicalComplex.homologyπ_naturality φ r).hom z)

/-- The chain of the image of a cycle. -/
theorem iCycles_cyclesMap (φ : K ⟶ L) (r : ℤ) (z : K.cycles r) :
    L.iCycles r (HomologicalComplex.cyclesMap φ r z) = φ.f r (K.iCycles r z) :=
  congr($(HomologicalComplex.cyclesMap_i φ r).hom z)

/-- An isomorphism of complexes takes the classes of the cycles in one submodule of chains onto
those in the corresponding one. -/
theorem map_homologyMap_of_iso (e : K ≅ L) (r : ℤ) (N : Submodule S (K.X r))
    (N' : Submodule S (L.X r)) (h : ∀ v, e.hom.f r v ∈ N' ↔ v ∈ N) :
    ((N.comap (K.iCycles r).hom).map (K.homologyπ r).hom).map
        (HomologicalComplex.homologyMap e.hom r).hom =
      (N'.comap (L.iCycles r).hom).map (L.homologyπ r).hom := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨_, ?_, (homologyMap_homologyπ e.hom r z).symm⟩
    show L.iCycles r _ ∈ N'
    rw [iCycles_cyclesMap]
    exact (h _).2 hz
  · rintro _ ⟨z, hz, rfl⟩
    have hback :
        HomologicalComplex.cyclesMap e.hom r (HomologicalComplex.cyclesMap e.inv r z) = z :=
      congr($((HomologicalComplex.cyclesMap_comp e.inv e.hom r).symm.trans
        ((congrArg (HomologicalComplex.cyclesMap · r) e.inv_hom_id).trans
          (HomologicalComplex.cyclesMap_id _ r))).hom z)
    refine ⟨_, ⟨HomologicalComplex.cyclesMap e.inv r z, (h _).1 ?_, rfl⟩,
      (homologyMap_homologyπ e.hom r _).trans (congrArg _ hback)⟩
    refine Set.mem_of_eq_of_mem ?_ hz
    exact (iCycles_cyclesMap e.hom r _).symm.trans (congrArg _ hback)

end homology

/-- A multiple of a chain map induces that multiple on homology. -/
theorem homologyMap_smul_apply {K L : CochainComplex (ModuleCat.{1} GaussianInt) ℤ}
    (c : GaussianInt) (φ : K ⟶ L) (r : ℤ) (x : K.homology r) :
    HomologicalComplex.homologyMap (c • φ) r x = c • HomologicalComplex.homologyMap φ r x := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective r x
  rw [homologyMap_homologyπ, homologyMap_homologyπ, ← map_smul]
  refine congrArg (L.homologyπ r) (iCycles_injective r ?_)
  rw [iCycles_cyclesMap, map_smul, iCycles_cyclesMap]
  rfl

/-- The value of Khovanov homology on a formal complex. -/
abbrev khovanovValue (r : ℤ) (Ω : Kom (Mat_ (Cob3l 0))) : ModuleCat.{0} ℤ :=
  (BarNatan.homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) r).obj ⟨Ω⟩

/-- The homology of seamless surfaces over the Gaussian integers is Khovanov's tensored with
them, cycle by cycle. -/
def plainHomologyEquiv (Ω : Kom (Mat_ (Cob3l 0))) (r : ℤ) :
    GaussianInt ⊗[ℤ] khovanovValue r Ω ≃ₗ[GaussianInt] (plainComplex Ω).homology r :=
  ((isGaussianExtension_labelledChain Ω).exists_homologyEquiv r).choose

theorem plainHomologyEquiv_tmul (Ω : Kom (Mat_ (Cob3l 0))) (r : ℤ)
    (z : (tqftComplex Ω).cycles r) (z' : (plainComplex Ω).cycles r)
    (h : (plainComplex Ω).iCycles r z' = labelledChain _ ((tqftComplex Ω).iCycles r z)) :
    plainHomologyEquiv Ω r (1 ⊗ₜ (tqftComplex Ω).homologyπ r z) =
      (plainComplex Ω).homologyπ r z' :=
  ((isGaussianExtension_labelledChain Ω).exists_homologyEquiv r).choose_spec.1 z z' h

/-- It takes the part of a degree, tensored, to the classes of the cycles of that degree. -/
theorem map_plainHomologyEquiv_homologyPart (Ω : Kom (Mat_ (Cob3l 0))) (r k : ℤ) :
    ((BarNatan.homologyPart Ω r k).baseChange GaussianInt).map
        (plainHomologyEquiv Ω r).toLinearMap =
      ((degreeFamily GaussianInt gaussianUnitI
        (plainMat.obj (BarNatan.matToUndotted.obj (Ω.obj.X r))) k).comap
          ((plainComplex Ω).iCycles r).hom).map ((plainComplex Ω).homologyπ r).hom :=
  ((isGaussianExtension_labelledChain Ω).exists_homologyEquiv r).choose_spec.2
    (BarNatan.homogeneousChains Ω r k) _ fun a b => labelledChain_mem_degreeFamily_iff Ω r k a b

/-- The map of a morphism of formal complexes on Khovanov homology. -/
abbrev khovanovValueMap (r : ℤ) {Ω Ω' : Kom (Mat_ (Cob3l 0))} (f : Ω ⟶ Ω') :
    khovanovValue r Ω ⟶ khovanovValue r Ω' :=
  (BarNatan.homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) r).map
    ((BarNatan.KomH.quotient (Mat_ (Cob3l 0))).map f)

/-- **Naturality.** -/
theorem homologyMap_plainHomologyEquiv {Ω Ω' : Kom (Mat_ (Cob3l 0))} (f : Ω ⟶ Ω') (r : ℤ)
    (t : GaussianInt ⊗[ℤ] khovanovValue r Ω) :
    HomologicalComplex.homologyMap
        ((plainChains.mapHomologicalComplex _).map (komToUndotted.map f)) r
        (plainHomologyEquiv Ω r t) =
      plainHomologyEquiv Ω' r ((khovanovValueMap r f).hom.baseChange GaussianInt t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul c x =>
    rw [LinearMap.baseChange_tmul]
    suffices h : HomologicalComplex.homologyMap
        ((plainChains.mapHomologicalComplex _).map (komToUndotted.map f)) r
        (plainHomologyEquiv Ω r (1 ⊗ₜ x)) =
        plainHomologyEquiv Ω' r (1 ⊗ₜ (khovanovValueMap r f).hom x) by
      have e : ∀ {M : Type} [AddCommGroup M] [Module ℤ M] (y : M),
          c ⊗ₜ[ℤ] y = c • ((1 : GaussianInt) ⊗ₜ[ℤ] y) := fun y => by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e, e, map_smul, map_smul, map_smul, h]
    obtain ⟨z, rfl⟩ := homologyπ_surjective (K := tqftComplex Ω) r x
    have hex : ∀ (Ω : Kom (Mat_ (Cob3l 0))) (z : (tqftComplex Ω).cycles r),
        ∃ z', (plainComplex Ω).iCycles r z' = labelledChain _ ((tqftComplex Ω).iCycles r z) :=
      fun Ω z => exists_iCycles_eq
        (((isGaussianExtension_labelledChain Ω).d_apply r (r + 1) _ rfl).trans
          ((congrArg (labelledChain _) (d_iCycles z)).trans (map_zero _)))
    obtain ⟨z', hz'⟩ := hex Ω z
    let g : tqftComplex Ω ⟶ tqftComplex Ω' :=
      (khovanovSum.mapHomologicalComplex _).map f.hom
    have hx : (khovanovValueMap r f).hom ((tqftComplex Ω).homologyπ r z) =
        (tqftComplex Ω').homologyπ r (HomologicalComplex.cyclesMap g r z) :=
      congr($(HomologicalComplex.homologyπ_naturality g r).hom z)
    rw [plainHomologyEquiv_tmul Ω r z z' hz', homologyMap_homologyπ, hx]
    refine (plainHomologyEquiv_tmul Ω' r _ _ ?_).symm
    rw [iCycles_cyclesMap, hz']
    refine (labelledChain_map (f.hom.f r) _).trans (congrArg _ ?_)
    exact (congr($(HomologicalComplex.cyclesMap_i g r).hom z)).symm

section record

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
  (κ : ∀ D : Canon.DrawnDiagram,
    FormalComparison (plainFunctor GaussianInt gaussianUnitI) D.drawing.isPlanar_ofLinkDiagram)
  (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode) (r : ℤ)

/-- Khovanov homology tensored with the Gaussian integers as disoriented homology. -/
def tensorHomologyEquiv : GaussianInt ⊗[ℤ] khovanovValue r (recordBracket X so) ≃ₗ[GaussianInt]
    (khFunctor GaussianInt gaussianI r).obj (recordComplex GaussianInt gaussianI X) :=
  (plainHomologyEquiv (recordBracket X so) r).trans
    ((HomologicalComplex.homologyFunctor _ _ r).mapIso
      (recordChainsIso X F so (κ F.drawnDiagram))).toLinearEquiv

/-- The phase of a drawn record. -/
def recordPhase : GaussianIntˣ :=
  Canon.BarNatan.gaussianI ^ (Canon.LinkHomology.windingCycle F.drawnDiagram).weight

/-- Disoriented homology as Khovanov homology tensored with the Gaussian integers, times the
phase. -/
def recordHomologyEquiv :
    (khFunctor GaussianInt gaussianI r).obj (recordComplex GaussianInt gaussianI X)
      ≃ₗ[GaussianInt] GaussianInt ⊗[ℤ] khovanovValue r (recordBracket X so) :=
  (tensorHomologyEquiv so κ X F r).symm.trans (LinearEquiv.smulOfUnit (recordPhase X F))

/-- **The parts correspond.** -/
theorem map_recordHomologyEquiv_homologyPart (j : ℤ) :
    (homologyPart (recordComplex GaussianInt gaussianI X)
        (fun _ p => X.toCode.1.stateShift X.toCode.2 p.1) r j).map
      (recordHomologyEquiv so κ X F r).toLinearMap =
    (BarNatan.khovanovHomologyPart X Fin.instLinearOrder (so X) r j).baseChange GaussianInt := by
  set k := j - (r + X.numPositive - X.numNegative)
  have hT : ((BarNatan.homologyPart (recordBracket X so) r k).baseChange GaussianInt).map
      (tensorHomologyEquiv so κ X F r).toLinearMap =
      homologyPart (recordComplex GaussianInt gaussianI X)
        (fun _ p => X.toCode.1.stateShift X.toCode.2 p.1) r j := by
    have h₁ := map_homologyMap_of_iso (recordChainsIso X F so (κ F.drawnDiagram)) r _ _
      fun v => recordChainsIso_mem_homogeneousChains_iff X F so (κ F.drawnDiagram) r j v
    refine Eq.trans ?_ h₁
    exact (Submodule.map_comp (plainHomologyEquiv (recordBracket X so) r).toLinearMap
      (HomologicalComplex.homologyMap
        (recordChainsIso X F so (κ F.drawnDiagram)).hom r).hom _).trans
      (congrArg (Submodule.map _) (map_plainHomologyEquiv_homologyPart (recordBracket X so) r k))
  rw [← hT, ← Submodule.map_comp]
  show Submodule.map _ _ =
    (BarNatan.homologyPart (recordBracket X so) r k).baseChange GaussianInt
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    show ((recordPhase X F : GaussianInt) •
      (tensorHomologyEquiv so κ X F r).symm (tensorHomologyEquiv so κ X F r t)) ∈ _
    rw [LinearEquiv.symm_apply_apply]
    exact Submodule.smul_mem _ _ ht
  · intro hy
    refine ⟨((recordPhase X F)⁻¹ : GaussianIntˣ) • y, Submodule.smul_mem _ _ hy, ?_⟩
    show (recordPhase X F : GaussianInt) • (tensorHomologyEquiv so κ X F r).symm
      (tensorHomologyEquiv so κ X F r (((recordPhase X F)⁻¹ : GaussianIntˣ) • y)) = y
    rw [LinearEquiv.symm_apply_apply, ← Units.smul_def, smul_inv_smul]

end record

section movie

variable {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}

/-- A read chain map acts on the chains as the map does on those of the drawn codes. -/
theorem khChains_readChainMap_comp_recordToDrawn
    (φ : drawnComplex X ⟶ drawnComplex Y) :
    (khChains GaussianInt gaussianI).map
        (Diagram.PD.readChainMap (R := GaussianInt) (ω := gaussianI)
          (o := X.toCode.2) (o' := Y.toCode.2) φ) ≫
        (recordToDrawn Y).hom =
      (recordToDrawn X).hom ≫
        ((undottedSum GaussianInt gaussianUnitI).mapHomologicalComplex _).map φ :=
  HomologicalComplex.hom_ext _ _ fun r => ModuleCat.hom_ext (LinearMap.ext fun v =>
    Diagram.PD.chains_readChainMap φ r v)

variable (κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI)
    F.toDrawing.isPlanar_ofLinkDiagram)
  (κ' : FormalComparison (plainFunctor GaussianInt gaussianUnitI)
    G.toDrawing.isPlanar_ofLinkDiagram)

/-- The lift of a formal map acts as the map on seamless surfaces. -/
theorem plainChains_comp_comparisonIso (ψ : drawnBracket X F ⟶ drawnBracket Y G) :
    (plainChains.mapHomologicalComplex _).map ψ ≫ (comparisonIso Y G κ').hom =
      (comparisonIso X F κ).hom ≫
        ((undottedSum GaussianInt gaussianUnitI).mapHomologicalComplex _).map
          (κ.lift κ' (Canon.VirtualTangleDiagram.changeRingHom
            (Int.castRingHom GaussianInt) ψ)) := by
  show ((undottedSum GaussianInt gaussianUnitI).mapHomologicalComplex _).map
      (((Canon.ClarkMorrisonWalker.mapMatrices _).mapHomologicalComplex _).map
        (((Canon.BarNatan.UndottedCob.changeRingMat
          (Int.castRingHom GaussianInt) 0).mapHomologicalComplex _).map ψ)) ≫ _ = _
  simp only [comparisonIso, Functor.mapIso_hom, Iso.trans_hom]
  refine ((Functor.map_comp _ _ _).symm.trans (congrArg _ ?_)).trans (Functor.map_comp _ _ _)
  simp [FormalComparison.lift, Canon.VirtualTangleDiagram.changeRingHom]

/-- A scalar after a chain map scales its map of chains. -/
theorem undottedSum_map_comp_scalarMap {D D' : Canon.LinkDiagram}
    {h : Canon.ClarkMorrisonWalker.IsSquareZero GaussianInt gaussianUnitI D}
    {h' : Canon.ClarkMorrisonWalker.IsSquareZero GaussianInt gaussianUnitI D'}
    (φ : Canon.ClarkMorrisonWalker.disorientedComplex D h ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex D' h') (c : GaussianInt) :
    ((undottedSum GaussianInt gaussianUnitI).mapHomologicalComplex _).map (φ ≫ scalarMap h' c) =
      c • ((undottedSum GaussianInt gaussianUnitI).mapHomologicalComplex _).map φ := by
  refine HomologicalComplex.hom_ext _ _ fun r => ModuleCat.hom_ext (LinearMap.ext fun v =>
    funext fun C => ?_)
  refine (undottedAct_apply ((φ ≫ scalarMap h' c).f r) v C).trans ?_
  refine Eq.trans ?_
    ((congrArg (c • ·) (undottedAct_apply (φ.f r) v C)).trans Finset.smul_sum).symm
  refine Finset.sum_congr rfl fun B _ => ?_
  exact (congrArg (v B ≫ ·) ((congrArg Canon.ClarkMorrisonWalker.dottedMap
    (Canon.ClarkMorrisonWalker.f_comp_scalarMap φ c r B C)).trans
      (Canon.ClarkMorrisonWalker.dottedMap_smul c _))).trans (Linear.comp_smul _ _ _ _ _ _)

/-- Composites of isomorphisms through a commuting square, with a scalar. -/
theorem comp_chase {W : Type*} [Category W] [Preadditive W] [Linear GaussianInt W]
    {a b d e a' b' d' e' : W} (T : a ≅ b) (B : b ≅ d) (σ : e ≅ d) (T' : a' ≅ b') (B' : b' ≅ d')
    (σ' : e' ≅ d') (u : b ⟶ b') (L : d ⟶ d') (hu : u ≫ B'.hom = B.hom ≫ L) (c : GaussianInt) :
    (T ≪≫ B ≪≫ σ.symm).hom ≫ σ.hom ≫ (c • L) =
      (c • ((T.hom ≫ u ≫ T'.inv) ≫ (T' ≪≫ B' ≪≫ σ'.symm).hom)) ≫ σ'.hom := by
  simp [hu]

/-- The read multiple of a lift on chains is that multiple of the formal map. -/
theorem recordChainsIso_comp_readChainMap
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (ψ : drawnBracket X F ⟶ drawnBracket Y G) (c : GaussianInt) :
    (recordChainsIso X F so κ).hom ≫ (khChains GaussianInt gaussianI).map
        (Diagram.PD.readChainMap (R := GaussianInt) (ω := gaussianI)
          (o := X.toCode.2) (o' := Y.toCode.2)
          (κ.lift κ' (h := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
            (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
            (Canon.VirtualTangleDiagram.changeRingHom (Int.castRingHom GaussianInt) ψ) ≫
              scalarMap _ c)) =
      c • ((plainChains.mapHomologicalComplex _).map
          ((frameIso X F so).hom ≫ ψ ≫ (frameIso Y G so).inv) ≫
        (recordChainsIso Y G so κ').hom) := by
  refine (cancel_mono (recordToDrawn Y).hom).1 ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) ((khChains_readChainMap_comp_recordToDrawn _).trans
    (congrArg (_ ≫ ·) (undottedSum_map_comp_scalarMap _ c)))).trans ?_
  rw [Functor.map_comp, Functor.map_comp]
  exact comp_chase ((plainChains.mapHomologicalComplex _).mapIso (frameIso X F so))
    (comparisonIso X F κ) (recordToDrawn X)
    ((plainChains.mapHomologicalComplex _).mapIso (frameIso Y G so)) (comparisonIso Y G κ')
    (recordToDrawn Y) _ _ (plainChains_comp_comparisonIso κ κ' ψ) c

end movie

/-- **The map of a presenting movie is, up to one sign, its map on Khovanov homology tensored with
the Gaussian integers**, given that it has the value of its cobordism. -/
theorem exists_sign_recordHomologyEquiv
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {κ : ∀ D : Canon.DrawnDiagram,
      FormalComparison (plainFunctor GaussianInt gaussianUnitI) D.drawing.isPlanar_ofLinkDiagram}
    (hκ : ∀ D : Canon.DrawnDiagram,
      (∀ B, (κ D).IsColouredAt (Canon.LinkHomology.windingColour D) B) ∧
        (κ D).IsTwistedAt (Canon.VirtualTangleDiagram.ofLinkDiagram D.diagram).orientedLayer.1
          (Canon.LinkHomology.windingCycle D).colour)
    {X Y : OrientedTangleDiagram []} {m : Movie X Y} {F : Knot.Frame X.toCode}
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)} {G : Knot.Frame Y.toCode}
    {S : Knot.LinkCobordism F.link G.link} (hm : m.toKnot.Represents F J G S)
    (hval : ∀ φ, IsMovieMap m φ → ∃ Φ : codeClass X ⟶ codeClass Y,
      S.toSlab.IsDisorientedValue F.toDrawing G.toDrawing Φ ∧
        (HomotopyCategory.quotient _ _).map φ =
          Diagram.PD.readClass (ω := gaussianI) (o := X.toCode.2) (o' := Y.toCode.2) Φ)
    {Φ : recordClass X ⟶ recordClass Y} (hΦ : IsMovieValue m Φ) :
    ∃ ε : ℤˣ, ∀ r x,
      recordHomologyEquiv so κ Y G r (((khHomologyFunctor GaussianInt gaussianI r).map Φ).hom x) =
        (ε : ℤ) • ((m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so
          r).hom.baseChange GaussianInt) (recordHomologyEquiv so κ X F r x) := by
  obtain ⟨φ, hφ⟩ := hΦ.1
  obtain ⟨Φ', hΦ', e'⟩ := hval φ hφ
  obtain ⟨g, ⟨T, M, ψ, hT, hψ, rfl⟩, he⟩ :=
    (BarNatan.stepValues_of_readings (so := so) BarNatan.hasReadings).movie m F J G S hm
  obtain ⟨φ', hφ'⟩ := Canon.ClarkMorrisonWalker.disorientedKhovanov_functorial_proved.1
    F.drawnDiagram G.drawnDiagram T M
  obtain ⟨ψ', c, hψ', hc, hcw, hlift⟩ := M.exists_gaussianClass_liftClass
    Canon.LinkHomology.windingCycle κ
    (Canon.ClarkMorrisonWalker.exists_isNormalisedStep_of_isMovieStep hκ
      (Canon.ClarkMorrisonWalker.exists_isLiftUpToUnit_and_hasValueOne hκ))
    (fun _ _ _ ⟨_, _, _, _, _, hab, hsub, hX, hY, hswept⟩ _ hψ =>
      hswept.isUnit_colourPairing hab hsub hX hY hψ) subset_rfl hφ'
  obtain ⟨H⟩ := hψ'.nonempty_homotopy hψ
  have hclass : Φ = (HomotopyCategory.quotient _ _).map
      (Diagram.PD.readChainMap (R := GaussianInt) (ω := gaussianI)
        (o := X.toCode.2) (o' := Y.toCode.2)
        ((κ F.drawnDiagram).lift (κ G.drawnDiagram)
          (h := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
          (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
          (Canon.VirtualTangleDiagram.changeRingHom (Int.castRingHom GaussianInt) ψ) ≫
            scalarMap _ c)) := by
    rw [← hΦ.2 φ hφ, e', hΦ'.eq ⟨T, M, φ', hT, hφ', rfl⟩, hlift,
      Canon.VirtualTangleDiagram.gaussianClass_eq_of_homotopy H,
      Canon.VirtualTangleDiagram.gaussianClass, ← Functor.map_smul,
      FormalComparison.liftClass_quotient_map, FormalComparison.lift_smul]
    exact Diagram.PD.readClass_quotient_map _
  replace he : (Canon.BarNatan.toKobUpToSign ℤ).map (komToUndotted.map (m.map so)) =
      (BarNatan.twistedIso so X F).hom ≫ (Canon.BarNatan.toKobUpToSign ℤ).map ψ ≫
        (BarNatan.twistedIso so Y G).inv := he
  rw [← toKobUpToSign_frameIso_hom, ← toKobUpToSign_frameIso_inv, ← Functor.map_comp,
    ← Functor.map_comp] at he
  obtain ⟨σ, ⟨Hσ⟩⟩ : ∃ σ : ℤˣ, Nonempty (Homotopy (komToUndotted.map (m.map so))
      ((σ : ℤ) • ((frameIso X F so).hom ≫ ψ ≫ (frameIso Y G so).inv))) := by
    rcases (BarNatan.toKobUpToSign_map_eq_iff _ _).1 he with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simpa using h⟩
  obtain ⟨η, hη, hcη⟩ := Canon.BarNatan.exists_sign_of_mem_phaseSpan hcw hc
  obtain ⟨η, rfl⟩ : ∃ η' : ℤˣ, (η' : ℤ) = η := by
    rcases hη with rfl | rfl
    exacts [⟨1, rfl⟩, ⟨-1, rfl⟩]
  refine ⟨σ * η, fun r x => ?_⟩
  obtain ⟨t, rfl⟩ := (tensorHomologyEquiv so κ X F r).surjective x
  let b := ((khovanovValueMap r (m.map so)).hom.baseChange GaussianInt) t
  have key : ((khHomologyFunctor GaussianInt gaussianI r).map Φ).hom
      (tensorHomologyEquiv so κ X F r t) =
      (c * ((σ : ℤ) : GaussianInt)) • tensorHomologyEquiv so κ Y G r b := by
    rw [hclass]
    have hhom := congrArg (fun χ => HomologicalComplex.homologyMap χ r)
      (recordChainsIso_comp_readChainMap (F := F) (G := G)
        (κ F.drawnDiagram)
        (κ G.drawnDiagram) so ψ c)
    simp only [HomologicalComplex.homologyMap_comp] at hhom
    refine (congr($(hhom).hom (plainHomologyEquiv (recordBracket X so) r t))).trans ?_
    refine (homologyMap_smul_apply c _ r _).trans ?_
    rw [mul_smul, HomologicalComplex.homologyMap_comp]
    refine congrArg (c • ·) ?_
    have hs := (plainChains.mapHomotopy Hσ).homologyMap_eq r
    rw [Functor.map_zsmul, ← HomologicalComplex.homologyFunctor_map,
      ← HomologicalComplex.homologyFunctor_map, Functor.map_zsmul] at hs
    have hs' := congr($(hs).hom (plainHomologyEquiv (recordBracket X so) r t))
    refine Eq.trans ?_ (congrArg (((σ : ℤ) : GaussianInt) • HomologicalComplex.homologyMap
      (recordChainsIso Y G so (κ G.drawnDiagram)).hom r ·)
        (hs'.symm.trans (homologyMap_plainHomologyEquiv (m.map so) r t)))
    have hσ : ((σ : ℤ) : GaussianInt) * ((σ : ℤ) : GaussianInt) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    erw [ModuleCat.hom_zsmul, LinearMap.smul_apply]
    rw [← Int.cast_smul_eq_zsmul GaussianInt]
    erw [map_smul, smul_smul, hσ, one_smul]
    rfl
  show recordHomologyEquiv so κ Y G r _ =
    ((σ * η : ℤˣ) : ℤ) • ((khovanovValueMap r (m.map so)).hom.baseChange GaussianInt)
      (recordHomologyEquiv so κ X F r (tensorHomologyEquiv so κ X F r t))
  rw [key]
  simp only [recordHomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, map_smul]
  show _ • ((recordPhase Y G : GaussianInt) • b) =
    _ • ((khovanovValueMap r (m.map so)).hom.baseChange GaussianInt)
      ((recordPhase X F : GaussianInt) • t)
  rw [map_smul, ← Int.cast_smul_eq_zsmul GaussianInt, smul_smul, smul_smul]
  refine congrArg (· • b) ?_
  simp only [recordPhase, Units.val_pow_eq_pow_val, Units.val_mul, Int.cast_mul]
  rw [mul_right_comm, hcη]
  ring


/-- **Disoriented homology is Khovanov homology tensored with the Gaussian integers, the maps of
movies of cobordisms agreeing up to one sign**, given that the maps of a presenting movie have the
value of its cobordism. -/
theorem exists_equiv_khovanovHomology_of_values
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (hval : ∀ {X Y : OrientedTangleDiagram []} (m : Movie X Y) (F : Knot.Frame X.toCode)
      (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)) (G : Knot.Frame Y.toCode)
      (S : Knot.LinkCobordism F.link G.link), m.toKnot.Represents F J G S →
        ∀ φ, IsMovieMap m φ → ∃ Φ : codeClass X ⟶ codeClass Y,
          S.toSlab.IsDisorientedValue F.toDrawing G.toDrawing Φ ∧
            (HomotopyCategory.quotient _ _).map φ =
              Diagram.PD.readClass (ω := gaussianI) (o := X.toCode.2) (o' := Y.toCode.2) Φ) :
    let C := fun X => (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt gaussianI).1
    let s := fun (X : OrientedTangleDiagram []) r (p : ((C X).X r).ι) =>
      X.toCode.1.stateShift X.toCode.2 p.1
    let K := fun X => (HomotopyCategory.quotient _ _).obj (C X)
    let P := khHomologyFunctor GaussianInt gaussianI
    ∃ E : ∀ X, Knot.Frame (OrientedTangleDiagram.toCode X) → ∀ r, (P r).obj (K X) ≃ₗ[GaussianInt]
        GaussianInt ⊗[ℤ] (BarNatan.khovanovHomology X Fin.instLinearOrder (so X) r).carrier,
      (∀ X F r j, (homologyPart (C X) (s X) r j).map (E X F r).toLinearMap =
        (BarNatan.khovanovHomologyPart X Fin.instLinearOrder (so X) r j).baseChange GaussianInt) ∧
      ∀ X Y F G (m : Movie X Y) J (S : Knot.LinkCobordism F.link G.link),
        m.toKnot.Represents F J G S → S.IsTrack → ∀ Φ, IsMovieValue m Φ →
          ∃ ε : ℤˣ, ∀ r x, E Y G r (((P r).map Φ).hom x) =
            (ε : ℤ) • ((m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so
              r).hom.baseChange GaussianInt) (E X F r x) := by
  intro C s K P
  obtain ⟨κ, hκ⟩ := Canon.ClarkMorrisonWalker.exists_drawnComparison
  refine ⟨fun X F r => recordHomologyEquiv so κ X F r,
    fun X F r j => map_recordHomologyEquiv_homologyPart so κ X F r j,
    fun X Y F G m J S hm _ Φ hΦ =>
      exists_sign_recordHomologyEquiv so hκ hm (hval m F J G S hm) hΦ⟩

end ClarkMorrisonWalker

end
