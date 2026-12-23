import Canon.DerivedGeometry.NegatedSheaves.Sanity
import Canon.LanglandsStatement.SatakeFunctor.RepresentationObject.Sanity
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.OutputValues
import Canon.Lemmas.SatakeTheory.Existence.Scalars.FibreScalars

/-!
# An endomorphism of the trivial line

For the tests of Satake functors: in the categories of representations at one moving point the
trivial line has another endomorphism than the identity, multiplication by minus one.

## Main results

* `LanglandsStatement.SatakeMapSanity.exists_ne_id`: the endomorphism.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry DerivedGeometry InfinityCat LanglandsTheory LanglandsSpectral SatakeTheory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace LanglandsStatement.SatakeMapSanity

open RepresentationObjectSanity RepresentationFamilyFixtures

section Value

variable {k : Type u} [CommRing k] {K : SSet.{u + 1}} (a : K ⟶ DGAlgebra k) (x : K _⦋0⦌)

/-- The value of sections of the family of modules at a point. -/
def valueAt : (underlying (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})) :
    SSet.{u + 1}) ⟶ moduleFamily k :=
  lift (SSet.const x) (𝟙 _) ≫ sectionsEvaluation (moduleFamilyProj k) a

/-- The values of sections have the positions of the sections. -/
theorem valueAt_toNFin : valueAt a x ≫ moduleFamilyToNFin k =
    (underlying (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1}))).ι ≫
      coCartesianSectionsProj (moduleFamilyProj k) _ := by
  refine Eq.trans ?_ (fibre_ι_comp _ _).symm
  refine Eq.trans ?_ ((congrArg (fun f => lift (SSet.const x) (𝟙 _) ≫ f ≫ snd _ _)
    (sectionsEvaluation_comp (moduleFamilyProj k) a)).trans ?_)
  · refine (Category.assoc _ _ _).trans (congrArg (lift (SSet.const x) (𝟙 _) ≫ ·) ?_)
    exact (congrArg (sectionsEvaluation (moduleFamilyProj k) a ≫ ·)
      (lift_snd (moduleFamilyToAlgebra k) (moduleFamilyToNFin k)).symm).trans
        (Category.assoc _ _ _).symm
  · rw [lift_snd, SSet.comp_const]

/-- The value of a simplex of sections. -/
theorem yonedaEquiv_symm_valueAt {d : SimplexCategoryᵒᵖ} (y : (underlying (coCartesianSectionsProj
      (moduleFamilyProj k) (a ▷ NFin.{u + 1})) : SSet.{u + 1}).obj d) :
    SSet.yonedaEquiv.symm ((valueAt a x).app d y) = lift (SSet.const x) (𝟙 _) ≫
      K ◁ SSet.yonedaEquiv.symm y ≫ sectionsEvaluation (moduleFamilyProj k) a := by
  refine (SSet.yonedaEquiv_symm_comp y (valueAt a x)).symm.trans ?_
  rw [valueAt, ← Category.assoc, ← Category.assoc, comp_lift, lift_whiskerLeft, SSet.comp_const,
    Category.comp_id, Category.id_comp]

/-- The value of a multiple is that multiple of the value. -/
theorem valueAt_scale {d : SimplexCategoryᵒᵖ} (y : (underlying (coCartesianSectionsProj
      (moduleFamilyProj k) (a ▷ NFin.{u + 1})) : SSet.{u + 1}).obj d)
    (G : ComposableArrows (ScaledSet.{u + 1} k) d.unop.len) (hG) (hG') :
    (valueAt a x).app d (((sectionScaling a).onFibre (NFin.pt 1)).scale y G hG) =
      moduleFamilyScaling.scale ((valueAt a x).app d y) G hG' := by
  refine SSet.yonedaEquiv.symm.injective ((yonedaEquiv_symm_valueAt a x _).trans ?_)
  refine (congrArg (lift (SSet.const x) (𝟙 _) ≫ ·) (whiskerLeft_scale hG)).trans ?_
  refine Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm
  refine (comp_scaledMap _ _ _ (lift (SSet.const x) (𝟙 _)) ?_).symm.trans
    (scaledMap_congr _ _ _ (yonedaEquiv_symm_scalars hG') (yonedaEquiv_symm_valueAt a x y).symm ?_)
  · exact (Category.assoc _ _ _).trans ((congrArg (lift (SSet.const x) (𝟙 _) ≫ ·)
      (sectionsEvaluation_toNFin hG)).trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_snd _ _)).trans
      (Category.id_comp _))

/-- The value at a point takes multiplication by a scalar to multiplication by it. -/
theorem map_valueAt_sectionScalar (M : ((SSet.truncation 2).obj (underlying
      (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})) :
        SSet.{u + 1})).HomotopyCategory) (c : k) :
    (mapHomotopyCategory ((SSet.truncation 2).map (valueAt a x))).map (sectionScalar M c) =
      moduleFamilyScaling.scalarMap _ fun _ => c :=
  Scaling.map_scalarMap _ moduleFamilyScaling (valueAt_toNFin a x)
    (fun e G hG hG' => valueAt_scale a x e G hG hG') M
    (extendScalars_congr (congrArg (fun f => FinPtd.card (nerveEquiv (f.app (op ⦋0⦌) M.as.as)))
      (valueAt_toNFin a x).symm) c)

end Value

variable {k : Type u} [Field k] [CharZero k]

/-- On the ground ring as a module multiplication by minus one is not the identity. -/
theorem scalarMap_unit_ne_id {x : (moduleFamily k) _⦋0⦌}
    (hx : x = tupleVertex (NegatedSheavesSanity.unitTuple k)) :
    moduleFamilyScaling.scalarMap (HomotopyCategory.mk x) (fun _ => -1) ≠ 𝟙 _ := by
  subst hx
  intro h
  have := quasicategory_moduleFamily k
  let X := NegatedSheavesSanity.unitTuple k
  let N := moduleFamilyScaling.scaleEdge (SSet.Edge.id (tupleVertex X)) (extendScalars fun _ :
    Fin ((indexFunctor (moduleFamilyToNFin k)).obj (HomotopyCategory.mk (tupleVertex X))).card =>
      -1)
  have hN : N.edge = X.negEdge := scaleEdge_id_neg_one (k := k)
    (v := (moduleFamilyToAlgebra k).app _ (tupleVertex X))
    ⟨tupleVertex X, (vertex_mem_fibre_iff _ _ _).2 rfl⟩ rfl
  have hid : (SSet.Edge.id (tupleVertex X)).edge =
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (𝟙 (show (moduleTuples k).Obj from X))) :=
    CoherentNerve.σ_ofNerve_mk₀ (show (moduleTuples k).Obj from X)
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff (SSet.Edge.id (tupleVertex X))
    (SSet.Edge.id (tupleVertex X)) N).2 ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans ((HomotopyCategory.homMk_id _).trans h.symm)))
  exact NegatedSheavesSanity.not_exists_homotopy_negEdge_id (k := k)
    ⟨c.simplex, c.d₀.trans hid, c.d₁.trans hN, c.d₂.trans hid⟩

section Objects

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k} {σ : ComposableArrows O 1}
  {r : Fin (π.obj (σ.obj 1)).card} (hr : ∀ i, i = r)

/-- Sections with the ground ring as a value have another endomorphism than the identity, and so
has their object in a family on correspondences. -/
theorem exists_ne_id_of_valueAt_eq
    [SSet.InnerFibration (correspondenceFamily.proj ω β (moduleFamilyProj k))]
    {y : (outputSections ω β (moduleFamilyProj k) r : SSet.{u + 1}) _⦋0⦌} {x}
    (hx : (valueAt _ x).app _ y = tupleVertex (NegatedSheavesSanity.unitTuple k)) :
    ∃ f : (.mk ((ofOutputSections ω β (moduleFamilyProj k) hr).app _ y) :
      SSet.hoFunctor.obj (correspondenceFamily ω β (moduleFamilyProj k))) ⟶ .mk _, f ≠ 𝟙 _ := by
  suffices h : (mapHomotopyCategory ((SSet.truncation 2).map (ofOutputSections ω β _ hr))).map
      (sectionScalar (.mk y) (-1)) ≠ 𝟙 _ from ⟨_, h⟩
  refine fun h => scalarMap_unit_ne_id hx ?_
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp := (isCoCartesianFamily_moduleFamilyProj k).1
  have := (hp.isCoCartesianFibration_familiesProj
    (g := partSpace.base ω β (endPart (π := π) r) ▷ NFin.{u + 1})).1
  have : SSet.Quasicategory (outputSections ω β (moduleFamilyProj k) r) := quasicategory_fibre _ _
  have key := existsUnique_ofOutputSections_map hr hp (x := .mk y) (y := .mk y) (φ := 𝟙 _)
    (ω := ω) (β := β) (IsHomLift.id rfl)
  exact (map_valueAt_sectionScalar _ x (.mk y) (-1)).symm.trans ((congrArg _
    (key.unique h (CategoryTheory.Functor.map_id _ _))).trans (CategoryTheory.Functor.map_id _ _))

end Objects

/-- **The trivial line has another endomorphism** than the identity, where the space of one moving
point has a point over the ground field. -/
theorem exists_ne_id {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
    (t : Δ[0] ⟶ wholePartPoints X BG 0)
    (ht : t ≫ wholePartPoints.algebra X BG 0 = SSet.yonedaEquiv.symm (groundPoint k)) :
    ∃ f : (.mk (unitObject X 0) : SSet.hoFunctor.obj (representationFamily X BG)) ⟶ .mk _,
      f ≠ 𝟙 _ := by
  let ω := pullback.fst (representationPoints.toAlgebras X BG) (toAnimated k) ≫
    representationPoints.toOperation X BG
  let β := pullback.snd (representationPoints.toAlgebras X BG) (toAnimated k)
  let c : FactorisationOperad.{u + 1} := ⟨FinPtd.of 1, fun _ => FactorisationColour.whole 0 true⟩
  let r : Fin (FactorisationOperad.toFinPtd.obj ((ComposableArrows.mk₁ (𝟙 c)).obj 1)).card :=
    (0 : Fin 1)
  have hr : ∀ i, i = r := fun _ => Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨y, hy⟩ := exists_ofOutputSections_eq (ω := ω) (β := β) (p := moduleFamilyProj k) hr
    (z := unitObject X (BG := BG) 0) rfl
  have hs : sectionsToSimplex hr ω (moduleFamilyProj k) _ (toOutputSpace ω r) y =
      wholePartPoints.algebra X BG 0 ≫ unitSection k :=
    congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hy).2)
  let q := t ≫ partPoints.toIdentity hr ω 0 ≫ toOutputSpace ω r
  have hq : lift (SSet.const (SSet.yonedaEquiv q)) (𝟙 _) =
      t ≫ partPoints.toSpace hr ω (toOutputSpace ω r) 0 := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine (lift_fst _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (t ≫ ·) (lift_fst _ _))).symm)
    exact (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
  have hP : SSet.InnerFibration (correspondenceFamily.proj ω β (moduleFamilyProj k)) :=
    (isCoCartesianFibration_representationFamily X BG).1
  have key : ∀ {z}, (ofOutputSections ω β (moduleFamilyProj k) hr).app _ y = z →
      ∃ f : (.mk z : SSet.hoFunctor.obj (representationFamily X BG)) ⟶ .mk z, f ≠ 𝟙 _ := by
    rintro _ rfl
    refine exists_ne_id_of_valueAt_eq hr (x := SSet.yonedaEquiv q)
      (SSet.yonedaEquiv.symm.injective ((yonedaEquiv_symm_valueAt _ _ y).trans ?_))
    refine (congrArg (· ≫ _) hq).trans ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) hs).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ unitSection k) ht).trans
        ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_))))))
    exact (tupleVertex_tupleOf _).symm.trans (congrArg tupleVertex (tupleOf_unitSection _))
  exact key hy

end LanglandsStatement.SatakeMapSanity

end
