import Canon.LanglandsStatement.SatakeFunctor.SatakeMap.Sanity.Witnesses
import Canon.LanglandsStatement.SatakeFunctor.SatakeMap.Sanity.Witnesses.ObjectMaps
import Canon.Lemmas.DerivedGeometry.DG.ModuleSections
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.DerivedGeometry.StableSheaves.Sheaves
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.StableSections.CoCartesianSections
import Canon.Lemmas.LanglandsTheory.Family.CasesObjectsDiffer
import Canon.Lemmas.LanglandsTheory.Grassmannian.SimpleWeightExamples
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Criterion
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.SheafClasses
import Canon.Lemmas.LanglandsTheory.RepresentationObject.EquivalentValues
import Canon.Lemmas.LanglandsTheory.RepresentationTests.ConstantFrame
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Point

/-!
# Maps between representations and another sheaf

For the tests of Satake functors: in the categories of representations at one moving point the
values of a retract are retracts of the values, and those of a representation have homology in
degree zero alone.  So the free module in degree one is no retract of a representation, and some
map is bijective on the maps between representations, but not on those from them to it or back.

## Main results

* `LanglandsStatement.SatakeMapSanity.forall_tupleOf_of_oneLabel_retract`: the values of retracts.
* `LanglandsStatement.SatakeMapSanity.exists_not_bijective_degreeObject`: the map.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry DerivedGeometry InfinityCat LanglandsTheory LanglandsSpectral SatakeTheory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace LanglandsStatement.SatakeMapSanity

open RepresentationFamilyFixtures CentralTwistFixtures

section Retracts

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Along a map to the family of modules over one algebra, a property of modules that passes to
retracts on homology passes to retracts. -/
theorem forall_tupleOf_app_of_retract {S : SSet.{u + 1}} (f : S ⟶ moduleFamily k)
    {v : (DGAlgebra k) _⦋0⦌} (hv : f ≫ moduleFamilyToAlgebra k = SSet.const v)
    (hone : f ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1)) {x y : S _⦋0⦌}
    (r : Retract (SSet.hoObj x) (SSet.hoObj y)) (P : ∀ {A : DGAlgCat.{u} k}, DGModule A → Prop)
    (hP : ∀ {A : DGAlgCat.{u} k} {M N : DGModule A} (g : M ⟶ N) (h : N ⟶ M),
      (∀ n, ∀ z ∈ M.cycles n, h.toLinearMap (g.toLinearMap z) - z ∈ M.boundaries n) →
        P N → P M)
    (hy : ∀ a, P ((tupleOf (f.app _ y)).obj a).toDGModule) :
    ∀ a, P ((tupleOf (f.app _ x)).obj a).toDGModule := by
  let g : S ⟶ (underlying (modProj v) : SSet.{u + 1}) :=
    SSet.Subcomplex.lift (SSet.Subcomplex.lift f (range_le_fibre _ _ _ hv))
      (range_le_fibre _ _ _ ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans hone))
  exact forall_tupleOf_of_retract (r.map (mapHomotopyCategory ((SSet.truncation 2).map g))) P hP hy

end Retracts

section Objects

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {σ : ComposableArrows O 1} {r : Fin (π.obj (σ.obj 1)).card} (hr : ∀ i, i = r)

/-- Where a tuple has no endomorphism but the identity, a retract among the objects of sections
over it is one of sections. -/
theorem nonempty_retract_of_ofOutputSections (hid : ∀ f : σ.obj 1 ⟶ σ.obj 1, f = 𝟙 _)
    [SSet.InnerFibration (correspondenceFamily.proj ω β (moduleFamilyProj k))]
    {y y' : (outputSections ω β (moduleFamilyProj k) r : SSet.{u + 1}) _⦋0⦌}
    (e : Retract (SSet.hoObj ((ofOutputSections ω β (moduleFamilyProj k) hr).app _ y))
      (SSet.hoObj ((ofOutputSections ω β (moduleFamilyProj k) hr).app _ y'))) :
    Nonempty (Retract (SSet.hoObj y) (SSet.hoObj y')) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp := (isCoCartesianFamily_moduleFamilyProj k).1
  have := (hp.isCoCartesianFibration_familiesProj
    (g := partSpace.base ω β (endPart (π := π) r) ▷ NFin.{u + 1})).1
  have : SSet.Quasicategory (outputSections ω β (moduleFamilyProj k) r) := quasicategory_fibre _ _
  have key {y y' : (outputSections ω β (moduleFamilyProj k) r : SSet.{u + 1}) _⦋0⦌}
      (φ : SSet.hoObj ((ofOutputSections ω β (moduleFamilyProj k) hr).app _ y) ⟶
        SSet.hoObj ((ofOutputSections ω β (moduleFamilyProj k) hr).app _ y')) :=
    existsUnique_ofOutputSections_map hr hp (x := .mk y) (y := .mk y') (φ := φ) (ω := ω) (β := β)
      (IsHomLift.of_fac _ _ φ rfl rfl (hid _).symm)
  obtain ⟨i, hi, -⟩ := key e.i
  obtain ⟨j, hj, -⟩ := key e.r
  refine ⟨⟨i, j, (key (𝟙 _)).unique ?_ (CategoryTheory.Functor.map_id _ _)⟩⟩
  exact (CategoryTheory.Functor.map_comp _ _ _).trans ((congrArg₂ (· ≫ ·) hi hj).trans e.retract)

end Objects

section Value

variable {k : Type u} [CommRing k] {K : SSet.{u + 1}} (a : K ⟶ DGAlgebra k) (x : K _⦋0⦌)

/-- The values at a point lie over its algebra. -/
theorem valueAt_toAlgebra :
    valueAt a x ≫ moduleFamilyToAlgebra k = SSet.const (a.app _ x) := by
  refine (congrArg (valueAt a x ≫ ·) (lift_fst (moduleFamilyToAlgebra k)
    (moduleFamilyToNFin k)).symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ fst _ _) ((Category.assoc _ _ _).trans (congrArg
    (lift (SSet.const x) (𝟙 _) ≫ ·) (sectionsEvaluation_comp (moduleFamilyProj k) a)))).trans ?_
  rw [Category.assoc, lift_fst, lift_fst_assoc]
  exact SSet.const_comp _ _

end Value

/-- The only endomorphism of the tuple of one Hecke colour with one label is the identity. -/
theorem eq_id_of_oneLabel {c : FactorisationOperad.{u}}
    (hc : c = ⟨FinPtd.of 1, fun _ => FactorisationColour.whole 0 true⟩) (f : c ⟶ c) : f = 𝟙 c := by
  subst hc
  refine FactorisationOperad.Hom.ext_of (funext fun a => ?_)
    (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _) fun b j a a' => ⟨fun h => ?_, False.elim⟩
  · obtain ⟨a', h, -⟩ := f.exists_eq_label (0 : Fin 1) rfl (0 : Fin 1)
    obtain rfl : a' = a := Subsingleton.elim (α := Fin 1) _ _
    exact h.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  · obtain rfl : a' = a := Subsingleton.elim (α := Fin 1) _ _
    exact f.before_irrefl b j _ h

/-- **Retracts at one moving point**: a property of modules that passes to retracts on homology
holds for the values of a retract in the homotopy category if it does for those of the object. -/
theorem forall_tupleOf_of_oneLabel_retract {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
    (t : Δ[0] ⟶ wholePartPoints X BG 0) {s s' : wholePartPoints X BG 0 ⟶ moduleFamily k} {hs hs'}
    (e : Retract (SSet.hoObj (X := representationFamily X BG) ⟨wholeVertex 0, s, hs⟩)
      (SSet.hoObj (X := representationFamily X BG) ⟨wholeVertex 0, s', hs'⟩))
    (P : ∀ {A : DGAlgCat.{u} k}, DGModule A → Prop)
    (hP : ∀ {A : DGAlgCat.{u} k} {M N : DGModule A} (g : M ⟶ N) (h : N ⟶ M),
      (∀ n, ∀ z ∈ M.cycles n, h.toLinearMap (g.toLinearMap z) - z ∈ M.boundaries n) →
        P N → P M)
    (h : ∀ a, P ((tupleOf (SSet.yonedaEquiv (t ≫ s'))).obj a).toDGModule) :
    ∀ a, P ((tupleOf (SSet.yonedaEquiv (t ≫ s))).obj a).toDGModule := by
  let ω := pullback.fst (representationPoints.toAlgebras X BG) (toAnimated k) ≫
    representationPoints.toOperation X BG
  let β := pullback.snd (representationPoints.toAlgebras X BG) (toAnimated k)
  let c : FactorisationOperad.{u + 1} := ⟨FinPtd.of 1, fun _ => FactorisationColour.whole 0 true⟩
  let r : Fin (FactorisationOperad.toFinPtd.obj ((ComposableArrows.mk₁ (𝟙 c)).obj 1)).card :=
    (0 : Fin 1)
  have hr : ∀ i, i = r := fun _ => Subsingleton.elim (α := Fin 1) _ _
  let q := t ≫ partPoints.toIdentity hr ω 0 ≫ toOutputSpace ω r
  have hq : lift (SSet.const (SSet.yonedaEquiv q)) (𝟙 _) =
      t ≫ partPoints.toSpace hr ω (toOutputSpace ω r) 0 := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine (lift_fst _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (t ≫ ·) (lift_fst _ _))).symm)
    exact (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
  have hv {y s hs} (hy : (ofOutputSections ω β (moduleFamilyProj k) hr).app _ y =
      (⟨wholeVertex 0, s, hs⟩ : (representationFamily X BG) _⦋0⦌)) :
      (valueAt _ (SSet.yonedaEquiv q)).app _ y = SSet.yonedaEquiv (t ≫ s) := by
    have h : sectionsToSimplex hr ω (moduleFamilyProj k) _ (toOutputSpace ω r) y = s :=
      congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hy).2)
    refine SSet.yonedaEquiv.symm.injective ((yonedaEquiv_symm_valueAt _ _ y).trans ?_)
    exact (congrArg (· ≫ _) hq).trans ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) h).trans
      (Equiv.symm_apply_apply _ _).symm))
  obtain ⟨y, hy⟩ := exists_ofOutputSections_eq (ω := ω) (β := β) (p := moduleFamilyProj k) hr
    (z := (⟨wholeVertex 0, s, hs⟩ : (representationFamily X BG) _⦋0⦌)) rfl
  obtain ⟨y', hy'⟩ := exists_ofOutputSections_eq (ω := ω) (β := β) (p := moduleFamilyProj k) hr
    (z := (⟨wholeVertex 0, s', hs'⟩ : (representationFamily X BG) _⦋0⦌)) rfl
  have hP' : SSet.InnerFibration (correspondenceFamily.proj ω β (moduleFamilyProj k)) :=
    (isCoCartesianFibration_representationFamily X BG).1
  obtain ⟨e'⟩ := nonempty_retract_of_ofOutputSections hr (eq_id_of_oneLabel rfl)
    (y := y) (y' := y') (ω := ω) (β := β) (hy ▸ hy' ▸ e)
  have key := forall_tupleOf_app_of_retract (valueAt _ (SSet.yonedaEquiv q))
    (valueAt_toAlgebra _ _) ((valueAt_toNFin _ _).trans (fibre_ι_comp _ _)) e' P hP
  rw [hv hy, hv hy'] at key
  exact key h

section Maps

variable {k : Type u} [Field k] [CharZero k]

/-- Two sections of the family of modules over a map to the algebras are joined by a map, through
the zero section. -/
theorem nonempty_hom_sections {K : SSet.{u + 1}} (a : K ⟶ DGAlgebra k)
    (x y : (moduleSectionsUnderlying a : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (SSet.hoObj x ⟶ SSet.hoObj y) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hpres (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
      ∃ h : SSet.Quasicategory (moduleCategory R),
        @InfinityCat.IsPresentable.{u} (moduleCategory R) h :=
    ⟨quasicategory_moduleCategory R,
      @StableSheaves.isPresentable_moduleCategory _ _ _ R (quasicategory_moduleCategory R)⟩
  have hsmall (i : Fin 3) (n : SimplexCategoryᵒᵖ) : Small.{u} ((Λ[2, i] : SSet.{u + 1}).obj n) :=
    have : Finite ((Λ[2, i] : SSet.{u + 1}).obj n) := Subtype.finite
    Countable.toSmall _
  obtain ⟨Ψ, -⟩ := exists_moduleSectionsIso hM a
  have hS := InfinityCat.isStableCategory_of_iso Ψ (isStableCategory_coCartesianSections
    (hM.of_isPullback isPullback_moduleOneProj) rfl
    (isStableCategory_moduleOne fun R => StableSheaves.isStableCategory_moduleCategory R)
    (fun v => exists_isFinalCone_moduleOne hpres v (hsmall 2))
    (fun v => hasColimitsOfShape_moduleOne hpres v (hsmall 0)) fun f => by
      obtain ⟨F, hF, hFc, hF₀⟩ := exists_isAssociatedFunctor_moduleOne hpres hM
        (fun R => StableSheaves.isStableCategory_moduleCategory R) (fun R S φ =>
          let ⟨F, F₁, G, hF, _, hF₁, _, h⟩ := exists_transport_restriction (R := R) (S := S) φ
          ⟨F, F₁, G, hF, hF₁, h⟩) f
      exact ⟨F, hF, hFc _ (hsmall 0), hF₀⟩)
  have := hS.quasicategory
  obtain ⟨z, hz⟩ := hS.exists_zero
  exact ⟨(isZero_hoObj hz).from_ _ ≫ (isZero_hoObj hz).to_ _⟩

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k} {σ : ComposableArrows O 1}

/-- A map of simplicial sets takes maps in the homotopy category to such maps. -/
theorem nonempty_hom_app {A B : SSet.{u}} (h : A ⟶ B) {x y : A _⦋0⦌}
    (f : Nonempty (SSet.hoObj x ⟶ SSet.hoObj y)) :
    Nonempty (SSet.hoObj (h.app _ x) ⟶ SSet.hoObj (h.app _ y)) :=
  f.map (SSet.hoFunctor.map h).toFunctor.map

/-- Two objects over a tuple with one position are joined by a map. -/
theorem nonempty_hom_of_obj_eq {r : Fin (π.obj (σ.obj 1)).card} (hr : ∀ i, i = r)
    {F G : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌}
    (hF : F.1.obj 0 = σ.obj 1) (hG : G.1.obj 0 = σ.obj 1) :
    Nonempty (SSet.hoObj F ⟶ SSet.hoObj G) := by
  obtain ⟨y, rfl⟩ := exists_ofOutputSections_eq hr hF
  obtain ⟨y', rfl⟩ := exists_ofOutputSections_eq hr hG
  exact nonempty_hom_app _ (nonempty_hom_sections _ y y')

/-- Two objects over one moving point are joined by a map. -/
theorem nonempty_hom_of_oneLabel {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
    {F G : (representationFamily X BG) _⦋0⦌} (hF : F.1 = wholeVertex 0) (hG : G.1 = wholeVertex 0) :
    Nonempty (SSet.hoObj F ⟶ SSet.hoObj G) :=
  nonempty_hom_of_obj_eq (σ := ComposableArrows.mk₁ (𝟙 _)) (r := (0 : Fin 1))
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) (congrArg (·.obj 0) hF) (congrArg (·.obj 0) hG)

end Maps

section Degree

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Representations have no homology in degree one: where the bundle at the marked point is trivial,
the value of the object that one gives has none. -/
theorem homologyVanishes_of_isGivenByRepresentation {X : Over (Spec (CommRingCat.of k))}
    {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} {t : Δ[0] ⟶ wholePartPoints X BG 0}
    (ht : t ≫ wholePartPoints.algebra X BG 0 = SSet.yonedaEquiv.symm (groundPoint k))
    (e : TorsorFrame (powerClassifyingMap η (0 + 1))
      ((markedEvaluation X BG 0).app _ (SSet.yonedaEquiv t)))
    {V : PowerRepresentation k H (0 + 1)} {s : wholePartPoints X BG 0 ⟶ moduleFamily k} {hs}
    (h : IsGivenByRepresentation X η 0 V ⟨wholeVertex 0, s, hs⟩) :
    ∀ a, ((tupleOf (SSet.yonedaEquiv (t ≫ s))).obj a).toDGModule.HomologyVanishes 1 := by
  obtain ⟨_, E, hE, hF⟩ := h
  replace hF : AreNaturallyEquivalentOver (moduleFamilyProj k) s
      (markedEvaluation X BG 0 ≫ Prestack.sectionMap _ E) := (Category.id_comp s) ▸ hF
  have hN : s ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    have h := congrArg (· ≫ snd _ _)
      (hs.1.trans (RepresentationObjectSanity.unitObject X (BG := BG) 0).2.2.1.symm)
    simp only [Category.assoc, moduleFamilyProj, lift_snd] at h
    refine h.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (unitSection_toNFin k)).trans
      (SSet.comp_const _ _)))
  let y := (markedEvaluation X BG 0).app _ (SSet.yonedaEquiv t)
  have hA : (Prestack.sheafPair E y).alg = groundSemifree k := by
    refine (Prestack.alg_sheafPair E y).trans (congrArg algebraOf (a₂ := groundPoint k) ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (RepresentationObjectSanity.markedEvaluation_algebra X 0) (op ⦋0⦌)) _).trans ?_
    exact (SSet.yonedaEquiv_comp t _).symm.trans
      ((congrArg SSet.yonedaEquiv ht).trans (Equiv.apply_symm_apply _ _))
  have hv := homologyVanishes_sheafPair (isRepresentationSheaf_iff.1 hE) e 1 (by
    rw [hA]
    exact fun r hr _ => ⟨0, zero_mem _, (map_zero _).trans
      (eq_zero_of_mem_groundDeg k one_ne_zero hr).symm⟩)
  rw [SSet.yonedaEquiv_comp]
  refine LanglandsTheory.RepresentationObject.forall_tupleOf_of_areNaturallyEquivalentOver hF
    (SSet.yonedaEquiv t) (ConcreteCategory.congr_hom (NatTrans.congr_app hN (op ⦋0⦌)) _)
    (fun M => M.HomologyVanishes 1) (fun g g' hg hN => hN.of_maps g g' hg) ?_
  have hT : tupleOf ((Prestack.sectionMap _ E).app _ y) = (Prestack.sheafPair E y).tuple :=
    (Prestack.tupleOf_sectionMap E y).trans (Prestack.tuple_sheafPair E y).symm
  change ∀ a, ((tupleOf ((Prestack.sectionMap _ E).app _ y)).obj a).toDGModule.HomologyVanishes 1
  rw [hT]
  exact fun _ => hv

/-- For a constant map to two points the free module in degree one is no retract, in the homotopy
category, of an object given by a representation. -/
theorem isEmpty_retract_degreeObject {V : PowerRepresentation k H (0 + 1)} {F}
    (hF : IsGivenByRepresentation (spectrum k) (constantClassifying k H false) 0 V F) :
    IsEmpty (Retract (SSet.hoObj (degreeObject k false)) (SSet.hoObj F)) := by
  obtain ⟨σ, s, hs⟩ := F
  obtain rfl : σ = wholeVertex 0 := hF.choose
  obtain ⟨e⟩ := nonempty_torsorFrame_partVertex (k := k) H false
  have := (isSmoothIntegral_ground k).isDomain
  refine ⟨fun r => Grassmannian.not_homologyVanishes_free_one (A := groundAlgebra k) ?_⟩
  have key := forall_tupleOf_of_oneLabel_retract (partVertex k false) r
    (fun M => M.HomologyVanishes 1) (fun g g' hg hN => hN.of_maps g g' hg)
    (homologyVanishes_of_isGivenByRepresentation (LanglandsTheory.algebra_partVertex false) e hF)
  rw [SSet.yonedaEquiv_comp, constObject_app_partVertex] at key
  exact key (0 : Fin 1)

variable (k H) in
/-- Some map is bijective on the maps between representations, but neither on those from them to the
free module in degree one nor on those back. -/
theorem exists_not_bijective_degreeObject :
    ∃ (D : SSet.{u + 1}) (T : representationFamily (spectrum k) (twoPoints k) ⟶ D), ∀ V F,
      IsGivenByRepresentation (spectrum k) (constantClassifying k H false) 0 V F →
        (∀ W G, IsGivenByRepresentation (spectrum k) (constantClassifying k H false) 0 W G →
          Function.Bijective ((SSet.hoFunctor.map T).toFunctor.map (X := .mk F) (Y := .mk G))) ∧
        ¬ Function.Bijective ((SSet.hoFunctor.map T).toFunctor.map (X := .mk F)
          (Y := .mk (degreeObject k false))) ∧
        ¬ Function.Bijective ((SSet.hoFunctor.map T).toFunctor.map
          (X := .mk (degreeObject k false)) (Y := .mk F)) := by
  let P : ObjectProperty (SSet.hoFunctor.obj (representationFamily (spectrum k) (twoPoints k))) :=
    fun z => ∃ V F, IsGivenByRepresentation (spectrum k) (constantClassifying k H false) 0 V F ∧
      z = .mk F
  have hw : ¬ PassesThrough P (𝟙 (SSet.hoObj (degreeObject k false))) := by
    rintro ⟨_, g, g', ⟨V, F, hF, rfl⟩, e⟩
    exact (isEmpty_retract_degreeObject hF).false ⟨g, g', e⟩
  refine ⟨_, ofHoFunctor (withMaps P (SSet.hoObj (degreeObject k false))), fun V F hF => ?_⟩
  obtain ⟨f⟩ := nonempty_hom_of_oneLabel hF.choose (G := degreeObject k false) rfl
  obtain ⟨g⟩ := nonempty_hom_of_oneLabel (F := degreeObject k false) rfl hF.choose
  have h := not_surjective_withMaps_map hw ⟨V, F, hF, rfl⟩ f g
  exact ⟨fun W G hG => (bijective_ofHoFunctor_map_iff _ _ _).2
      (bijective_withMaps_map _ ⟨V, F, hF, rfl⟩ ⟨W, G, hG, rfl⟩),
    fun e => h.1 ((bijective_ofHoFunctor_map_iff _ _ _).1 e).2,
    fun e => h.2 ((bijective_ofHoFunctor_map_iff _ _ _).1 e).2⟩

end Degree

end LanglandsStatement.SatakeMapSanity

end
