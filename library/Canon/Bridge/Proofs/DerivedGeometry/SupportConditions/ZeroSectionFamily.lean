import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleSectionsStable
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SupportedModulesFamily
import Canon.Bridge.Proofs.DerivedGeometry.ZeroSectionInd
import Canon.Bridge.Proofs.InfinityCat.IndExtension.Extension
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentObjects
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.IndCompletionIso

/-!
# All modules are the fibrewise Ind-completion of the modules supported in the zero section

Over the affines smooth over a prestack, of finite type and with differentials perfect of Tor
amplitude `[0, 1]`, the family of all modules contains the family of coherent modules with
singular support in the zero section.  On each fibre the inclusion exhibits an Ind-completion and
base change preserves colimits, so the inclusion exhibits a fibrewise Ind-completion.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Theorem 4.2.6 and Section 4.4.

## Main results

* `InfinityCat.range_fibreMap_preimage_inf`: the fibres of the subfamily are full.
* `DerivedGeometry.Prestack.isFibrewiseIndCompletion_zeroSection`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet hiding fullSubcomplex

noncomputable section

namespace InfinityCat

variable {X B : SSet.{u}} {q : X ⟶ B}

/-- The fibre of the subfamily is the full subset of the fibre of the family on its vertices. -/
theorem range_fibreMap_preimage_inf (A : B.Subcomplex) (P : Set (X _⦋0⦌))
    {r : ((A.preimage q ⊓ InfinityCat.fullSubcomplex X P : X.Subcomplex) : SSet.{u}) ⟶
      (A : SSet.{u})}
    (h : Subcomplex.homOfLE inf_le_left ≫ A.fromPreimage q = r) (a : (A : SSet.{u}) _⦋0⦌) :
    Subcomplex.range (InfinityCat.fibreMap (Subcomplex.homOfLE inf_le_left) h a) =
      InfinityCat.fullSubcomplex (InfinityCat.fibre (A.fromPreimage q) a : SSet.{u})
        {z | z.1.1 ∈ P} := by
  ext d x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨z, rfl⟩ v
    exact z.1.2.2 v
  · refine ⟨⟨⟨x.1.1, x.1.2, fun v => hx v⟩, ?_⟩, rfl⟩
    subst h
    exact x.2

/-- Two monomorphisms with the same image differ by an isomorphism. -/
theorem exists_iso_of_range_eq {C C' D : SSet.{u}} (f : C ⟶ D) (g : C' ⟶ D) [Mono f] [Mono g]
    (h : Subcomplex.range f = Subcomplex.range g) : ∃ a : C ≅ C', a.hom ≫ g = f := by
  obtain ⟨i, hi⟩ : ∃ i : (Subcomplex.range f : SSet.{u}) ≅ Subcomplex.range g,
      i.hom ≫ (Subcomplex.range g).ι = (Subcomplex.range f).ι := by
    generalize Subcomplex.range g = T at h ⊢
    subst h
    exact ⟨Iso.refl _, Category.id_comp _⟩
  refine ⟨asIso (Subcomplex.toRange f) ≪≫ i ≪≫ (asIso (Subcomplex.toRange g)).symm, ?_⟩
  have hg : (asIso (Subcomplex.toRange g)).inv ≫ g = (Subcomplex.range g).ι := by
    rw [Iso.inv_comp_eq, asIso_hom, Subcomplex.toRange_ι]
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, Iso.symm_hom, hg, hi, asIso_hom,
    Subcomplex.toRange_ι]

/-- The image of a full subcategory under an isomorphism is full. -/
theorem range_fullSubcomplex_ι_comp_iso {C D : SSet.{u}} (b : C ≅ D) {P : Set (C _⦋0⦌)}
    {Q : Set (D _⦋0⦌)} (h : ∀ z, b.inv.app _ z ∈ P ↔ z ∈ Q) :
    Subcomplex.range ((InfinityCat.fullSubcomplex C P).ι ≫ b.hom) =
      InfinityCat.fullSubcomplex D Q := by
  ext d x
  refine ⟨?_, fun hx => ⟨⟨b.inv.app _ x, fun v => ?_⟩, ?_⟩⟩
  · rintro ⟨z, rfl⟩ v
    refine (h _).1 ?_
    rw [← NatTrans.naturality_apply]
    exact Set.mem_of_eq_of_mem (Iso.hom_inv_id_app_apply b _ _) (z.2 v)
  · rw [← NatTrans.naturality_apply]
    exact (h _).2 (hx v)
  · exact Iso.inv_hom_id_app_apply b d x

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The fibre of the modules over an algebra, with its inclusion in the family of modules. -/
theorem exists_moduleFibre_iso {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {v : (DGAlgebra k) _⦋0⦌} (h : algebraVertex R = v) :
    ∃ J : (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}) ≅ moduleCategory R,
      J.hom ≫ moduleCategoryIncl R = (InfinityCat.fibre (moduleOneProj k) v).ι ≫
        (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι := by
  subst h
  exact ⟨moduleFibreIso _, fibreFibreIso_hom_ι _ _ _ _⟩

namespace Prestack

variable (Y : Prestack k)

omit [Algebra ℚ k] in
/-- The modules over the affines smooth over the prestack are the base change of the modules
over semifree algebras. -/
theorem exists_isPullback_preimage_modulesOverPoints :
    ∃ t, t ≫ (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι =
        ((smoothPoints Y).preimage (modulesOverPoints.proj Y)).ι ≫ modulesOverPoints.module Y ∧
      IsPullback t ((smoothPoints Y).fromPreimage (modulesOverPoints.proj Y)) (moduleOneProj k)
        (smoothPoints.algebra Y) := by
  have sq := (LeftLocalization.isPullback_fromPreimage (modulesOverPoints.proj Y)
    (smoothPoints Y)).paste_horiz (isPullback_modulesOverPoints Y)
  have hb : (smoothPoints Y).ι ≫ lift (dgPoints.algebra Y) (SSet.const (NFin.pt.{u + 1} 1)) =
      smoothPoints.algebra Y ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) := by
    rw [comp_lift, comp_lift, comp_const, comp_const, Category.comp_id]
  rw [hb] at sq
  refine ⟨isPullback_moduleOneProj.lift _ (_ ≫ smoothPoints.algebra Y)
    (sq.w.trans (Category.assoc _ _ _).symm), isPullback_moduleOneProj.lift_fst _ _ _, ?_⟩
  refine IsPullback.of_right ?_ (isPullback_moduleOneProj.lift_snd _ _ _) isPullback_moduleOneProj
  rwa [isPullback_moduleOneProj.lift_fst]

variable {Y}

omit [Algebra ℚ k] in
/-- Over one smooth point the modules over points are the modules over its algebra. -/
theorem exists_iso_fibre_preimage_modulesOverPoints
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ b : moduleCategory (algebraOf ((smoothPoints.algebra Y).app _ y)) ≅
        (InfinityCat.fibre ((smoothPoints Y).fromPreimage (modulesOverPoints.proj Y)) y :
          SSet.{u + 1}),
      b.inv ≫ moduleCategoryIncl _ = (InfinityCat.fibre _ y).ι ≫
        ((smoothPoints Y).preimage (modulesOverPoints.proj Y)).ι ≫ modulesOverPoints.module Y := by
  obtain ⟨t, ht, sq⟩ := exists_isPullback_preimage_modulesOverPoints Y
  obtain ⟨J, hJ⟩ := exists_moduleFibre_iso
    (algebraVertex_algebraOf ((smoothPoints.algebra Y).app _ y))
  refine ⟨(fibreIsoOfIsPullback sq y ≪≫ J).symm, ?_⟩
  rw [Iso.symm_inv, Iso.trans_hom, Category.assoc, hJ, ← Category.assoc,
    fibreIsoOfIsPullback_hom_ι, Category.assoc, ht]

end Prestack

end DerivedGeometry

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] (Y : Prestack k)

/-- **All modules over the affines smooth over a prestack are the fibrewise Ind-completion of the
coherent modules with singular support in the zero section**, when these affines are of finite
type with differentials perfect of Tor amplitude `[0, 1]`. -/
theorem isFibrewiseIndCompletion_zeroSection [Quasicategory (smoothPoints Y : SSet.{u + 1})]
    (N : SupportCondition Y) (hN : IsConicalSupportCondition Y N)
    (h0 : ∀ y, N y = DG.zeroSectionLocus (algebraOf ((smoothPoints.algebra Y).app _ y)).1)
    (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hA : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, (DG.differentials
      (algebraOf ((smoothPoints.algebra Y).app _ y)).1).IsPerfectOfTorAmplitude 0 1)
    (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
      (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
        Function.Bijective (DG.tangentClassMap φ)) :
    IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N)
      ((smoothPoints Y).fromPreimage (modulesOverPoints.proj Y))
      (Subcomplex.homOfLE inf_le_left) := by
  have := quasicategory_dgAlgebra k
  have hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1) :=
    fun y => have := hft y; Algebra.FiniteType.isNoetherianRing k _
  have hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m :=
    fun y => have := hft y; (isCoherent_self _ (hA y)).2
  obtain ⟨t, ht, sq⟩ := exists_isPullback_preimage_modulesOverPoints Y
  have hone := (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  have hq := hone.of_isPullback sq
  have hr : supportedModulesProj Y N ≫ (smoothPoints Y).ι =
      (supportedModules Y N).ι ≫ modulesOverPoints.proj Y := Subcomplex.lift_ι _ _
  have hi : (Subcomplex.homOfLE inf_le_left : (supportedModules Y N : SSet.{u + 1}) ⟶ _) ≫
      (smoothPoints Y).fromPreimage (modulesOverPoints.proj Y) = supportedModulesProj Y N := by
    rw [← cancel_mono (smoothPoints Y).ι, hr]
    rfl
  refine ⟨isCoCartesianFibration_supportedModulesProj Y N hN hnoeth hfin hrel, hq,
    fun e he => isCoCartesianEdge_homOfLE_preimage_inf
      ((isCoCartesianFibration_moduleFamilyProj k).of_isPullback (isPullback_modulesOverPoints Y))
      (smoothPoints Y) _
      (fun _ => isCoherentWithSupport_δ_zero_of_mem hN hnoeth hfin hrel) hr he,
    ⟨hi, fun y => ?_⟩, fun y y' f F hF => ?_⟩
  · have := hft y
    let R := algebraOf ((smoothPoints.algebra Y).app _ y)
    obtain ⟨b, hb⟩ := exists_iso_fibre_preimage_modulesOverPoints y
    have key : ∀ (p : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (_ : p = y.1) (m : (moduleFamily k) _⦋0⦌),
        (∃ hp : p ∈ (smoothPoints Y).obj (op ⦋0⦌),
          IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ ⟨p, hp⟩)) (N ⟨p, hp⟩)
            m) ↔ IsCoherentWithSupport R (DG.zeroSectionLocus R.1) m := by
      rintro _ rfl m
      exact ⟨fun ⟨_, hm⟩ => h0 y ▸ hm, fun hm => ⟨y.2, (h0 y).symm ▸ hm⟩⟩
    have : Mono (InfinityCat.fibreMap (Subcomplex.homOfLE inf_le_left) hi y) := by
      have h : InfinityCat.fibreMap (Subcomplex.homOfLE inf_le_left) hi y ≫
          (InfinityCat.fibre _ y).ι = (InfinityCat.fibre _ y).ι ≫ Subcomplex.homOfLE inf_le_left :=
        Subcomplex.lift_ι _ _
      exact mono_of_mono_fac h
    obtain ⟨a, ha⟩ := InfinityCat.exists_iso_of_range_eq
      ((InfinityCat.fullSubcomplex (moduleCategory R) (zeroSectionObjects R)).ι ≫ b.hom)
      (InfinityCat.fibreMap (Subcomplex.homOfLE inf_le_left) hi y) (by
        refine (range_fullSubcomplex_ι_comp_iso b fun z => ?_).trans
          (range_fibreMap_preimage_inf _ _ hi y).symm
        have hz : (moduleCategoryIncl R).app _ (b.inv.app _ z) =
            (modulesOverPoints.module Y).app _ z.1.1 :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hb _) z
        change IsCoherentWithSupport R _ _ ↔ _
        rw [hz]
        exact (key _ (congrArg Subtype.val ((vertex_mem_fibre_iff _ y _).1 z.2)) _).symm)
    exact (isIndCompletion_zeroSection (hA y)).of_iso a b ha
  · have hpres := exists_isPresentable_moduleCategory (k := k)
    obtain ⟨G, hG, hGc, -⟩ := exists_isAssociatedFunctor_moduleOne_field hpres
      (f.map (smoothPoints.algebra Y))
    obtain ⟨e, e', -, -, hG'⟩ :=
      exists_isAssociatedFunctor_of_isPullback_named sq f (f.map (smoothPoints.algebra Y))
        rfl rfl rfl hG
    have := quasicategory_moduleOne hpres ((smoothPoints.algebra Y).app _ y)
    have := quasicategory_moduleOne hpres ((smoothPoints.algebra Y).app _ y')
    have := quasicategory_of_iso e.symm
    have := quasicategory_of_iso e'.symm
    exact ((preservesFilteredColimits_of_isColimitCocone_comp fun K hK _ h x =>
      hGc K hK h x).iso_comp_iso e e'.symm).of_areNaturallyEquivalent
        (hG'.areNaturallyEquivalent hq rfl hF)

end DerivedGeometry.Prestack

end
