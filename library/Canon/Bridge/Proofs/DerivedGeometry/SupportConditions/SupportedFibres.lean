import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ZeroSectionFamily
import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentStable
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DenseTransport
import Canon.Lemmas.InfinityCat.Proofs.IndBicocontinuous
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.InfinityCat.Stable.StablePushouts
import Canon.Lemmas.InfinityCat.TransportNaturality

/-!
# The family of supported coherent modules is a family of stable infinity-categories

Over an affine smooth over a prestack, with Noetherian zeroth homology, coherence with prescribed
support passes to cofibres and fibres of modules.  So the supported coherent modules form a stable
full subcategory of the modules with right exact inclusion.  Base change of modules preserves
colimits and commutes with this inclusion, so the transports of the supported coherent modules are
right exact.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 4.4.

## Main results

* `DerivedGeometry.Prestack.isStableCategory_fibre_preimage_modulesOverPoints`
* `DerivedGeometry.Prestack.isStableCategory_supportedModulesFibre`
* `DerivedGeometry.Prestack.isRightExact_supportedModulesTransport`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet hiding fullSubcomplex

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}

/-- The modules over an affine smooth over a prestack form a stable infinity-category. -/
theorem isStableCategory_fibre_preimage_modulesOverPoints
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    IsStableCategory (InfinityCat.fibre
      ((smoothPoints Y).fromPreimage (modulesOverPoints.proj Y)) y : SSet.{u + 1}) :=
  isStableCategory_of_iso (exists_iso_fibre_preimage_modulesOverPoints y).choose
    (isStableCategory_moduleCategory _)

variable (Y N) in
/-- The supported coherent modules among the modules over the affines smooth over the prestack. -/
abbrev supportedModulesIncl : (supportedModules Y N : SSet.{u + 1}) ⟶
    ((smoothPoints Y).preimage (modulesOverPoints.proj Y) : SSet.{u + 1}) :=
  Subcomplex.homOfLE inf_le_left

variable (Y N) in
/-- The inclusion of the supported coherent modules is over the affines smooth over the
prestack. -/
theorem supportedModulesIncl_comp_fromPreimage :
    supportedModulesIncl Y N ≫
      (smoothPoints Y).fromPreimage (modulesOverPoints.proj Y) = supportedModulesProj Y N := by
  rw [← cancel_mono (smoothPoints Y).ι]
  rfl

section

variable {y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
  [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1)]

/-- The supported coherent modules over one affine are stable, and a right exact full part of the
modules. -/
theorem isStableCategory_isRightExact_supportedModulesFibre :
    IsStableCategory (InfinityCat.fibre (supportedModulesProj Y N) y : SSet.{u + 1}) ∧
      SSet.IsRightExact (InfinityCat.fibreMap (supportedModulesIncl Y N)
        (supportedModulesIncl_comp_fromPreimage Y N) y) ∧
      SSet.IsFullInclusion (InfinityCat.fibreMap (supportedModulesIncl Y N)
        (supportedModulesIncl_comp_fromPreimage Y N) y) := by
  let R := algebraOf ((smoothPoints.algebra Y).app _ y)
  have hM := isStableCategory_moduleCategory R
  have := hM.quasicategory
  obtain ⟨b, hb⟩ := exists_iso_fibre_preimage_modulesOverPoints y
  have hX := isStableCategory_fibre_preimage_modulesOverPoints y
  have := hX.quasicategory
  let f := InfinityCat.fibreMap (supportedModulesIncl Y N)
    (supportedModulesIncl_comp_fromPreimage Y N) y
  have hf : f ≫ (InfinityCat.fibre _ y).ι =
      (InfinityCat.fibre _ y).ι ≫ supportedModulesIncl Y N := Subcomplex.lift_ι _ _
  have : Mono (supportedModulesIncl Y N) :=
    mono_of_mono_fac (Subcomplex.homOfLE_ι _)
  have : Mono f := mono_of_mono_fac hf
  obtain ⟨P, hr, hP⟩ : ∃ P, Subcomplex.range f = InfinityCat.fullSubcomplex _ P ∧
      ∀ z, z ∈ P ↔ IsCoherentWithSupport R (N y)
        ((moduleCategoryIncl R).app _ (b.inv.app _ z)) := by
    refine ⟨_, range_fibreMap_preimage_inf _ _ (supportedModulesIncl_comp_fromPreimage Y N) y,
      fun z => ?_⟩
    have key : ∀ (p : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (_ : p = y.1) (m : (moduleFamily k) _⦋0⦌),
        (∃ hp : p ∈ (smoothPoints Y).obj (op ⦋0⦌),
          IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ ⟨p, hp⟩)) (N ⟨p, hp⟩)
            m) ↔ IsCoherentWithSupport R (N y) m := by
      rintro _ rfl m
      exact ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨y.2, hm⟩⟩
    have hz : (moduleCategoryIncl R).app _ (b.inv.app _ z) =
        (modulesOverPoints.module Y).app _ z.1.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hb _) z
    rw [hz]
    exact key _ (congrArg Subtype.val ((vertex_mem_fibre_iff _ y _).1 z.2)) _
  have h₀ : ∃ v ∈ P, IsZeroVertex _ v := by
    obtain ⟨v, hv⟩ := hX.exists_zero
    exact ⟨v, (hP v).2 (isCoherentWithSupport_of_isZeroVertex (v := algebraVertex R)
      (isZeroVertex_app_iso b.symm hv)), hv⟩
  have hiso : ∀ {v w}, (hoObj v ≅ hoObj w) → v ∈ P → w ∈ P := fun {v w} e hv =>
    (hP w).2 (IsCoherentWithSupport.of_iso (R := R)
      ((hoFunctor.map b.inv).toFunctor.mapIso e.symm) ((hP v).1 hv))
  have hcof : ∀ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ _,
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ P → z.app _ (unitSquareVertex 1 0) ∈ P →
      z.app _ (unitSquareVertex 1 1) ∈ P := fun z hz h h0 h1 =>
    (hP _).2 (IsCoherentWithSupport.of_isPushoutSquare (R := R) (z := z ≫ b.inv)
      (isZeroVertex_app_iso b.symm hz) ((isPushoutSquare_comp_iso_iff z b.inv).2 h)
      ((hP _).1 h0) ((hP _).1 h1))
  have hfib : ∀ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ _,
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ P → z.app _ (unitSquareVertex 1 1) ∈ P →
      z.app _ (unitSquareVertex 0 0) ∈ P := fun z hz h h0 h1 =>
    (hP _).2 (IsCoherentWithSupport.of_isPullbackSquare (R := R) (z := z ≫ b.inv)
      (isZeroVertex_app_iso b.symm hz)
      ((isPullbackSquare_iff_isPushoutSquare hM (z ≫ b.inv)
        (isZeroVertex_app_iso b.symm hz)).2 ((isPushoutSquare_comp_iso_iff z b.inv).2
          ((isPullbackSquare_iff_isPushoutSquare hX z hz).1 h)))
      ((hP _).1 h0) ((hP _).1 h1))
  have hS := InfinityCat.isStableCategory_fullSubcomplex hX h₀ hiso hcof hfib
  have hι := (InfinityCat.isExact_fullSubcomplex_ι hX h₀ hiso hcof hfib).1
  have := hS.quasicategory
  have hι' := SSet.isFullInclusion_infinityCat_fullSubcomplex P
  obtain ⟨a, ha⟩ := InfinityCat.exists_iso_of_range_eq (InfinityCat.fullSubcomplex _ P).ι f
    ((Subfunctor.range_ι _).trans hr.symm)
  have hfa : a.inv ≫ (InfinityCat.fullSubcomplex _ P).ι = f := by rw [← ha, a.inv_hom_id_assoc]
  have := (isStableCategory_of_iso a hS).quasicategory
  refine ⟨isStableCategory_of_iso a hS, ?_, ⟨‹Mono f›, fun g hg => ?_⟩⟩
  · change SSet.IsRightExact f
    rw [← hfa, isRightExact_iff_isColimitCocone]
    intro L _ h x hh
    have := (isRightExact_iff_isColimitCocone _).1 hι L (h ≫ a.inv) (a.inv.app _ x)
      (hh.comp_iso a.symm)
    rwa [Category.assoc] at this
  · obtain ⟨l, hl⟩ := hι'.exists_lift g fun t => by
      obtain ⟨s, hs⟩ := hg t
      exact ⟨a.inv.app _ s, (ConcreteCategory.congr_hom (NatTrans.congr_app hfa _) s).trans hs⟩
    exact ⟨l ≫ a.hom, by rw [Category.assoc, ha, hl]⟩

/-- **The supported coherent modules over an affine smooth over a prestack form a stable
infinity-category**, when its zeroth homology is Noetherian. -/
theorem isStableCategory_supportedModulesFibre :
    IsStableCategory (InfinityCat.fibre (supportedModulesProj Y N) y : SSet.{u + 1}) :=
  isStableCategory_isRightExact_supportedModulesFibre.1

end

/-- **Transports of supported coherent modules are right exact.** -/
theorem isRightExact_supportedModulesTransport [Quasicategory (smoothPoints Y : SSet.{u + 1})]
    (hN : IsConicalSupportCondition Y N)
    (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
    (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
      (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
        Function.Bijective (DG.tangentClassMap φ))
    {s t : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} {f : Edge s t}
    {F : (InfinityCat.fibre (supportedModulesProj Y N) s : SSet.{u + 1}) ⟶
      InfinityCat.fibre (supportedModulesProj Y N) t}
    (hF : IsAssociatedFunctor (supportedModulesProj Y N) f F) :
    SSet.IsRightExact F := by
  have := quasicategory_dgAlgebra k
  obtain ⟨τ, hτ, sq⟩ := exists_isPullback_preimage_modulesOverPoints Y
  have hq := ((isCoCartesianFibration_moduleFamilyProj k).of_isPullback
    isPullback_moduleOneProj).of_isPullback sq
  have hpres := exists_isPresentable_moduleCategory (k := k)
  obtain ⟨G, hG, hGc, -⟩ := exists_isAssociatedFunctor_moduleOne_field hpres
    (f.map (smoothPoints.algebra Y))
  obtain ⟨e, e', -, -, hG'⟩ :=
    exists_isAssociatedFunctor_of_isPullback_named sq f (f.map (smoothPoints.algebra Y))
      rfl rfl rfl hG
  have := hnoeth s
  have := hnoeth t
  obtain ⟨hs, hjs, -⟩ :=
    isStableCategory_isRightExact_supportedModulesFibre (Y := Y) (N := N) (y := s)
  obtain ⟨ht, -, hjt⟩ :=
    isStableCategory_isRightExact_supportedModulesFibre (Y := Y) (N := N) (y := t)
  have hXt := isStableCategory_fibre_preimage_modulesOverPoints t
  have hXs := isStableCategory_fibre_preimage_modulesOverPoints s
  have := hs.quasicategory
  have := ht.quasicategory
  have := hXt.quasicategory
  have := hXs.quasicategory
  have hG'x : SSet.IsRightExact (e.hom ≫ G ≫ e'.inv) :=
    (isRightExact_iff_isColimitCocone _).2 fun L _ h x hh =>
      (hGc L fun _ => Countable.toSmall _).iso_comp_iso e e'.symm h x hh
  have hc : ∀ ε, IsCoCartesianEdge (supportedModulesProj Y N) ε →
      IsCoCartesianEdge ((smoothPoints Y).fromPreimage (modulesOverPoints.proj Y))
        ((supportedModulesIncl Y N).app _ ε) := fun ε hε =>
    isCoCartesianEdge_homOfLE_preimage_inf
      ((isCoCartesianFibration_moduleFamilyProj k).of_isPullback (isPullback_modulesOverPoints Y))
      (smoothPoints Y) _ (fun _ => isCoherentWithSupport_δ_zero_of_mem hN hnoeth hfin hrel)
      (Subcomplex.lift_ι _ _) hε
  have hj := isRightExact_of_areNaturallyEquivalent (hasFiniteColimits_of_stable hXt)
    (InfinityCat.isRightExact_comp hjs hG'x)
    (hF.areNaturallyEquivalent_comp_fibreMap hq _ (supportedModulesIncl_comp_fromPreimage Y N) hc
      hG').symm
  refine (isRightExact_iff_isColimitCocone _).2 fun L _ h x hh =>
    IsColimitCocone.of_fullInclusion hjt ?_
  have := (isRightExact_iff_isColimitCocone _).1 hj L h x hh
  rwa [← Category.assoc] at this

end DerivedGeometry.Prestack

end
