import Canon.InfinityCat.CorrespondenceFibre.Sanity
import Canon.LanglandsStatement.PointFamily
import Canon.Lemmas.DerivedGeometry.FreeSheaf
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.StructureSheaf
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.LanglandsTheory.Sections.FromComplexes
import Canon.Lemmas.LanglandsTheory.Sections.PointPullback
import Canon.Lemmas.LanglandsSpectral.CF.SectionsPullback
import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures
import Canon.Lemmas.MainEquivalence.Families.ConstantSpace
import Canon.Lemmas.SatakeTheory.Existence.Scalars.TensorScalars

/-!
# Tests for the complexes over the operations of Hecke actions

The family is the symmetric monoidal infinity-category of complexes, sheaves on the point with their
tensor product, pulled back to the operators along their map to pointed finite sets.

Over each operation the space is a point: its dg points are the dg algebras, with no further
datum, whatever the labels of the output.  So the complexes over the module without labels are
seen faithfully, the structure sheaf and the zero sheaf give different objects, and pullback to
the spectral spaces keeps the colours.

Every tuple of colours carries complexes, at least two as soon as it has a position, and free
modules stay free of the same degree when pulled back to the spectral spaces.

Complexes are all that lies over the module without labels: a complex gives its module over each
algebra, so `k[l]` gives the free module on one generator of degree `l`.  Pullback to the spectral
spaces keeps the colours and the coCartesian edges; over the module without labels it is pullback of
sheaves from the point to the prestack of local systems and takes `k[l]` to `O[l]`.
-/

namespace LanglandsStatement.PointFamily.Sanity

universe w u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat

section General

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {X : O}
  {r : Fin (π.obj X).card} (hr : ∀ s, s = r) {B E W K : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w}) (a : K ⟶ B)
  (j : pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
    Δ[0] ⟶ nerve (Operation π)) ω ⟶ K)
  (hj : j ≫ a = pullback.snd _ _ ≫ β)

variable (X r) in
/-- The parts of a constant chain with the whole interval, by their levels. -/
def wholeParts (n : ℕ) : Fin (n + 1) ⥤ SubOperation π (constChain X n) where
  obj l := ⟨0, l, Fin.last n, Fin.zero_le l, Fin.le_last l, r⟩
  map f := ⟨le_rfl, leOfHom f, le_rfl, congrFun (positionMap_id π X) r⟩
  map_id _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  map_comp _ _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _

variable (X r) in
/-- The whole parts, as a simplicial map. -/
def wholePartsMap (n : ℕ) : (Δ[n] : SSet.{w}) ⟶ nerve (SubOperation π (constChain X n)) where
  app _ := ↾fun f => (SSet.stdSimplex.objEquiv f).toOrderHom.monotone.functor ⋙ wholeParts X r n
  naturality _ _ _ := rfl

theorem wholePartsMap_levelMap (n : ℕ) :
    wholePartsMap (π := π) X r n ≫ SubOperation.levelMap (constChain X n) = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun f => ?_)
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
  rfl

include hr in
/-- When every object of the space comes from the identity operation, the simplices of sections
are determined by their values on the parts. -/
theorem mono_sectionsToFibre [IsSplitEpi j] :
    Mono (correspondenceFamily.sectionsToFibre hr ω β p a j hj) := by
  have : ∀ d, Function.Injective ((correspondenceFamily.ofSections hr ω β p a j hj).app d) := by
    rintro ⟨⟨n⟩⟩ x y h
    have hs : sectionsToSimplex hr ω p a j x = sectionsToSimplex hr ω p a j y :=
      congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
    let t : K ⊗ (Δ[n] : SSet.{w}) ⟶ partPoints ω (constChain X n) :=
      pullback.lift (snd _ _ ≫ wholePartsMap X r n)
        (fst _ _ ≫ section_ j ≫ pullback.snd _ _) (by
          refine (congrArg ((snd K (Δ[n] : SSet.{w}) ≫ wholePartsMap X r n) ≫ ·)
            (congrArg nerveMap (SubOperation.toOperation_constChain hr n))).trans ?_
          refine Eq.trans (b := SSet.const (nerveEquiv.symm (Operation.identity X r))) rfl ?_
          refine Eq.symm ((Category.assoc _ _ _).trans ?_)
          refine (congrArg (fst K (Δ[n] : SSet.{w}) ≫ ·) ((Category.assoc _ _ _).trans
            (congrArg (section_ j ≫ ·) pullback.condition.symm))).trans ?_
          exact (congrArg (fst K (Δ[n] : SSet.{w}) ≫ ·)
            ((congrArg (section_ j ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _))).trans
            (SSet.comp_const _ _))
    have ht : t ≫ partPoints.toSpace hr ω j n = 𝟙 _ := by
      rw [partPoints.toSpace, comp_lift]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, Category.id_comp]
        have : t ≫ partPoints.toIdentity hr ω n = fst _ _ ≫ section_ j := by
          refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
          rw [Category.assoc, partPoints.toIdentity, pullback.lift_snd, pullback.lift_snd,
            Category.assoc]
        rw [← Category.assoc, this, Category.assoc, IsSplitEpi.id, Category.comp_id]
      · rw [lift_snd, Category.id_comp, pullback.lift_fst_assoc, Category.assoc,
          wholePartsMap_levelMap, Category.comp_id]
    have he : K ◁ SSet.yonedaEquiv.symm x ≫ sectionsEvaluation p a =
        K ◁ SSet.yonedaEquiv.symm y ≫ sectionsEvaluation p a := by
      have := congrArg (t ≫ ·) hs
      simpa only [sectionsToSimplex, ← Category.assoc, ht, Category.id_comp] using this
    rw [sectionsEvaluation, ← MonoidalClosed.uncurry_natural_left,
      ← MonoidalClosed.uncurry_natural_left] at he
    have h₁ := congrArg SSet.yonedaEquiv (MonoidalClosed.uncurry_injective he)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h₁
    have q : ∀ z : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}).obj _,
        (coCartesianSectionsProj p (a ▷ NFin.{w})).app (op ⦋n⦌) z.1 =
          (SSet.const (NFin.pt.{w} 1) :
            (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) ⟶ NFin.{w}).app
              (op ⦋n⦌) z := fun z =>
      congrArg (fun φ : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) ⟶
        NFin.{w} => φ.app (op ⦋n⦌) z) (fibre_ι_comp _ _)
    exact Subtype.ext (Subtype.ext (Prod.ext h₁ ((q x).trans (q y).symm)))
  have hmono : Mono (correspondenceFamily.ofSections hr ω β p a j hj) :=
    (NatTrans.mono_iff_mono_app _).2 fun d => (CategoryTheory.mono_iff_injective _).2 (this d)
  have hfac : correspondenceFamily.sectionsToFibre hr ω β p a j hj ≫
      (fibre (correspondenceFamily.proj ω β p) (nerveEquiv.symm X)).ι =
      correspondenceFamily.ofSections hr ω β p a j hj :=
    SSet.Subcomplex.lift_ι _ _
  exact mono_of_mono_fac hfac

end General

variable (k : Type u) [Field k] [CharZero k]

/-- The dg points over one operation. -/
noncomputable abbrev pointsOver (ρ : HeckeOperation.{u}) : SSet.{u + 1} :=
  pullback (SSet.const (nerveEquiv.symm ρ) : Δ[0] ⟶ nerve HeckeOperation.{u})
    (pullback.fst (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k) ≫ fst _ _)

omit [CharZero k] in
/-- Over every operation, with whatever labels, the points are the dg algebras. -/
theorem isIso_pointsOver (ρ : HeckeOperation.{u}) :
    IsIso (pullback.snd _ _ ≫ pullback.snd _ _ : pointsOver k ρ ⟶ DGAlgebra k) := by
  refine ⟨⟨pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
    (pullback.lift (lift (SSet.const (nerveEquiv.symm ρ)) (toAnimated k)) (𝟙 _)
      (by rw [lift_snd, Category.id_comp])) ?_, ?_, ?_⟩⟩
  · exact (SSet.comp_const _ _).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans (lift_fst _ _)).symm
  · refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    refine ((Category.assoc _ _ _).trans ?_).trans (Category.id_comp _).symm
    refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · refine (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_fst _ _))).trans
          (SSet.comp_const _ _)).trans ?_
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        exact ((congrArg (pullback.fst _ _ ≫ ·) rfl).trans pullback.condition).symm.trans
          (SSet.comp_const _ _) |>.symm
      · rw [Category.assoc, lift_snd, Category.assoc, Category.assoc]
        exact congrArg (pullback.snd _ _ ≫ ·) pullback.condition.symm
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id]
  · rw [pullback.lift_snd_assoc, pullback.lift_snd]

/-- A point over the identity of the module, as a dg point of the point. -/
noncomputable abbrev identityDGPoint (r : Fin (HeckeActionOperad.toFinPtd.obj
    (HeckeActionOperad.moduleObject.{u + 1} 0)).card) :
    pointFamily.identityPoints k r ⟶ Prestack.dgPoints (Prestack.point k) :=
  SSet.Subcomplex.lift _ (pointFamily.range_identityPoints_le k r)

omit [CharZero k] in
/-- Read at the module without labels, they are all dg points of the point. -/
theorem isIso_identityPoints (r : Fin (HeckeActionOperad.toFinPtd.obj
    (HeckeActionOperad.moduleObject.{u + 1} 0)).card) : IsIso (identityDGPoint k r) := by
  have := isIso_pointsOver k (Operation.identity (HeckeActionOperad.moduleObject.{u + 1} 0) r)
  have hm : Mono (Prestack.dgPoints.algebra (Prestack.point k)) := by
    refine (NatTrans.mono_iff_mono_app _).2 fun d => (CategoryTheory.mono_iff_injective _).2 ?_
    intro x y h
    exact Subtype.ext (Prod.ext
      (x.2.trans ((congrArg ((toAnimated k).app d) h).trans y.2.symm)) h)
  have hfac : SSet.Subcomplex.lift _ (pointFamily.range_identityPoints_le k r) ≫
      Prestack.dgPoints.algebra (Prestack.point k) = pullback.snd _ _ ≫ pullback.snd _ _ :=
    (SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)
  have : IsSplitEpi (Prestack.dgPoints.algebra (Prestack.point k)) :=
    IsSplitEpi.mk' ⟨inv (pullback.snd _ _ ≫ pullback.snd _ _ :
        pointsOver k (Operation.identity _ r) ⟶ DGAlgebra k) ≫
      SSet.Subcomplex.lift _ (pointFamily.range_identityPoints_le k r), by
        rw [Category.assoc, hfac, IsIso.inv_hom_id]⟩
  have := isIso_of_mono_of_isSplitEpi (Prestack.dgPoints.algebra (Prestack.point k))
  exact IsIso.of_isIso_fac_right hfac

/-- The complexes map faithfully to the fibre over the module without labels. -/
theorem mono_fromComplexes : Mono (pointFamily.fromComplexes k) := by
  unfold pointFamily.fromComplexes
  have := isIso_identityPoints k (⟨0, Nat.succ_pos _⟩ : Fin 1)
  exact mono_sectionsToFibre _ _ _ _ _ _ _

/-- The structure sheaf and the zero sheaf of the point give two objects over the module. -/
theorem exists_two_objects :
    ∃ x y : (fibre (pointFamily.proj k)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0)) : SSet.{u + 1}) _⦋0⦌, x ≠ y := by
  refine ⟨(pointFamily.fromComplexes k).app _ (Prestack.structureSheaf (Prestack.point k)),
    (pointFamily.fromComplexes k).app _ (Prestack.zeroSheaf (Prestack.point k)), fun h => ?_⟩
  have := mono_fromComplexes k
  have e := (CategoryTheory.mono_iff_injective ((pointFamily.fromComplexes k).app _)).1
    inferInstance h
  exact Prestack.ZeroOnPoint.not_isTensorOf_empty_of_iso (eqToIso (congrArg SSet.hoObj e))
    (Prestack.ZeroOnPoint.isTensorOf_empty_of_isUnitVertex
      (Prestack.isUnitVertex_structureSheaf_point (k := k)))

/-- Pullback to the spectral spaces sends the complexes over the module to sheaves over it. -/
theorem fromComplexes_toLocalSystems (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    (W : Prestack k) :
    pointFamily.fromComplexes k ≫
      (fibre (pointFamily.proj k)
        (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0))).ι ≫
      pointFamily.toLocalSystems X W ≫ correspondenceFamily.proj _ _ _ =
    SSet.const (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0)) := by
  rw [pointFamily.toLocalSystems_proj]
  exact (congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _)

section FreeModules

open AlgebraicGeometry RepresentationFamilyFixtures

noncomputable section

/-- The free modules of one degree at every point over a tuple of colours. -/
def freeObject (σ : ComposableArrows HeckeActionOperad.{u + 1} 0) (b : Bool) :
    (pointFamily k) _⦋0⦌ :=
  casesObject _ _ σ (SSet.const ⟨b⟩)

/-- Over every tuple of colours there are complexes. -/
theorem exists_object (σ : ComposableArrows HeckeActionOperad.{u + 1} 0) :
    ∃ F : (pointFamily k) _⦋0⦌, (pointFamily.proj k).app _ F = σ :=
  ⟨freeObject k σ true, rfl⟩

/-- Over every position of a tuple of colours there is a point: the ground field. -/
def groundVertex (σ : ComposableArrows HeckeActionOperad.{u + 1} 0)
    (r : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 0)).card) :
    Δ[0] ⟶ partPoints (pullback.fst (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k) ≫
      fst _ _) σ :=
  pullback.lift
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₀
      (⟨0, 0, 0, le_rfl, le_rfl, r⟩ : SubOperation _ σ)))
    (pullback.lift (lift (SSet.yonedaEquiv.symm (ComposableArrows.mk₀
        ((SubOperation.toOperation σ).obj ⟨0, 0, 0, le_rfl, le_rfl, r⟩)))
      (SSet.yonedaEquiv.symm (groundAnimated k)))
      (SSet.yonedaEquiv.symm (groundPoint k))
      ((lift_snd _ _).trans (SSet.yonedaEquiv_symm_comp _ _).symm))
    (by
      refine Eq.trans ?_ ((pullback.lift_fst_assoc _ _ _ _).trans (lift_fst _ _)).symm
      refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
      exact ComposableArrows.ext₀ rfl)

/-- At every colour, whatever its kind, there are two different complexes. -/
theorem exists_two_objects_over (σ : ComposableArrows HeckeActionOperad.{u + 1} 0)
    (r : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 0)).card) :
    ∃ F G : (pointFamily k) _⦋0⦌, F ≠ G ∧
      (pointFamily.proj k).app _ F = σ ∧ (pointFamily.proj k).app _ G = σ := by
  refine ⟨freeObject k σ false, freeObject k σ true, fun h => ?_, rfl, rfl⟩
  have hf := eq_of_heq (Sigma.mk.inj h).2
  have hb := casesSection_separates (congrArg
    (fun f => f.1.app (op ⦋0⦌) (SSet.yonedaEquiv (groundVertex k σ r))) hf)
  exact Bool.false_ne_true (congrArg ULift.down hb)

/-- Pullback to the spectral spaces takes free modules to free modules of the same degree. -/
theorem toLocalSystems_freeObject (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
    (σ : ComposableArrows HeckeActionOperad.{u + 1} 0) (b : Bool) :
    (pointFamily.toLocalSystems X W).app _ (freeObject k σ b) =
      casesObject _ _ σ (SSet.const ⟨b⟩) := by
  refine CorrespondenceSimplex.ext _ _ _ rfl ?_
  refine Eq.trans ?_ (Category.id_comp _).symm
  change _ ≫ lift _ _ ≫ casesSection k = lift _ _ ≫ casesSection k
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ casesSection k) ?_)
  refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ (SSet.comp_const _ _))
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ pullback.snd _ _) (pullback.lift_snd _ _ _)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))

end

end FreeModules

section Values

open AlgebraicGeometry

noncomputable section

/-- The points over the module without labels. -/
abbrev modulePoints : SSet.{u + 1} :=
  partPoints (pullback.fst (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k) ≫
    fst _ _) (constChain (HeckeActionOperad.moduleObject.{u + 1} 0) 0)

/-- The dg algebra of a point over the module. -/
abbrev moduleAlgebra : modulePoints k ⟶ DGAlgebra k :=
  pullback.snd _ _ ≫ pullback.snd _ _

/-- Complexes are the objects over the module without labels. -/
theorem isEquivalence_fromComplexes : InfinityCat.IsEquivalence (pointFamily.fromComplexes k) :=
  LanglandsTheory.Sections.isEquivalence_fromComplexes k

variable {k}

/-- At a point over the module a complex has as value its module over the algebra of the point. -/
theorem fromComplexes_value (F : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
    (z : (modulePoints k) _⦋0⦌) (y : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
    (hy : (Prestack.dgPoints.algebra (Prestack.point k)).app _ y = (moduleAlgebra k).app _ z) :
    ((pointFamily.fromComplexes k).app _ F).1.2.1.app _ z =
      ((Prestack.evaluation (Prestack.point k) y).app _ F.1).1 := by
  let j := SSet.Subcomplex.lift _
    (pointFamily.range_identityPoints_le k (⟨0, Nat.succ_pos _⟩ : Fin 1))
  have hr : ∀ s : Fin (HeckeActionOperad.toFinPtd.obj
      (HeckeActionOperad.moduleObject.{u + 1} 0)).card, s = (⟨0, Nat.succ_pos _⟩ : Fin 1) :=
    fun s => Subsingleton.elim (α := Fin 1) s _
  let y' := j.app _ ((partPoints.toIdentity hr _ 0).app _ z)
  have hy' : (Prestack.dgPoints.algebra (Prestack.point k)).app _ y' =
      (Prestack.dgPoints.algebra (Prestack.point k)).app _ y := by
    refine Eq.trans ?_ hy.symm
    have e : partPoints.toIdentity hr _ 0 ≫ j ≫ Prestack.dgPoints.algebra (Prestack.point k) =
        moduleAlgebra k := by
      refine (congrArg (_ ≫ ·) ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _))).trans ?_
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd _ _)
        (pullback.lift_snd _ _ _))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e _) z
  obtain rfl : y' = y := Subtype.ext (Prod.ext
    (y'.2.trans ((congrArg ((toAnimated k).app _) hy').trans y.2.symm)) hy')
  refine (InfinityCat.CorrespondenceFibre.Sanity.sectionsToSimplex_vertex hr _
    (moduleFamilyProj k) (Prestack.dgPoints.algebra (Prestack.point k)) j F z).trans ?_
  let f := (Prestack.QCoh (Prestack.point k)).ι ≫ (Prestack.QCohTensor (Prestack.point k)).ι ≫
    fst _ _
  have h := homVertexEquiv_symm_app_eq_lift_comp_uncurry f F
  refine Eq.trans ?_ (Prestack.evaluation_eq_section (Prestack.point k) y' F.1).symm
  refine Eq.trans ?_ (congrArg (fun g : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) ⟶
    moduleFamily k => g.app (op ⦋0⦌) y') h.symm)
  refine congrArg ((MonoidalClosed.uncurry f).app _) (Prod.ext rfl ?_)
  exact (InfinityCat.const_app_zero F y').symm

/-- The complex `k[l]` has as value over an algebra its free module on one generator of degree
`l`. -/
theorem fromComplexes_freeSheaf (l : ℤ) (z : (modulePoints k) _⦋0⦌) :
    ((pointFamily.fromComplexes k).app _ (Prestack.freeSheaf (Prestack.point k) l)).1.2.1.app _ z =
      (freeSection fun _ : PUnit.{u + 1} => l).app _
        ((pullback.snd _ _ ≫ pullback.snd _ _ : modulePoints k ⟶ DGAlgebra k).app _ z) := by
  let A := (pullback.snd _ _ ≫ pullback.snd _ _ : modulePoints k ⟶ DGAlgebra k).app _ z
  let y : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toAnimated k).app _ A, A), rfl⟩
  refine (fromComplexes_value _ z y rfl).trans
    ((Prestack.evaluation_eq_section (Prestack.point k) y _).trans ?_)
  exact congrArg (fun φ : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) ⟶ moduleFamily k =>
    φ.app _ y) ((homVertexEquiv _ _).symm_apply_apply (Prestack.dgPoints.algebra _ ≫ freeSection _))

/-- Pullback takes `O[l]` to `O[l]`. -/
theorem underlyingPullback_freeSheaf {Y Z : Prestack k} (f : Y ⟶ Z) (l : ℤ) :
    (Prestack.underlyingPullback f).app _ (Prestack.freeSheaf Z l) = Prestack.freeSheaf Y l := by
  refine Subtype.ext (Subtype.ext (Prod.ext ((homVertexEquiv _ _).symm.injective ?_) ?_))
  · refine (homVertexEquiv_symm_pre_app (Prestack.dgPointsMap f) _).trans ?_
    refine (congrArg (Prestack.dgPointsMap f ≫ ·) ((homVertexEquiv _ _).symm_apply_apply _)).trans
      (Eq.trans ?_ ((homVertexEquiv _ _).symm_apply_apply _).symm)
    rw [← Category.assoc, Prestack.dgPointsMap_algebra]
  · rfl

variable (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- Pullback to the spectral spaces lies over the operators. -/
theorem toLocalSystems_proj :
    pointFamily.toLocalSystems X W ≫ spectralFamily.proj X W = pointFamily.proj k :=
  pointFamily.toLocalSystems_proj X W

/-- Pullback to the spectral spaces respects tensor products and pullback along operations. -/
theorem isCoCartesianEdge_toLocalSystems {e : (pointFamily k) _⦋1⦌}
    (he : IsCoCartesianEdge (pointFamily.proj k) e) :
    IsCoCartesianEdge (spectralFamily.proj X W) ((pointFamily.toLocalSystems X W).app _ e) :=
  LanglandsTheory.Sections.isCoCartesianEdge_toLocalSystems X W he

/-- Over the module, pullback of complexes to the spectral spaces is pullback of sheaves from the
point to the prestack of local systems. -/
theorem fromComplexes_pullback :
    pointFamily.fromComplexes k ≫ fibreMap (pointFamily.toLocalSystems X W)
        (toLocalSystems_proj X W) (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0)) =
      Prestack.underlyingPullback (Prestack.toPoint (localSystems X W)) ≫
        spectralFamily.fromSheaves X W :=
  LanglandsSpectral.fromComplexes_toLocalSystems X W

/-- The complex `k[l]` goes to the sheaf `O[l]` on the prestack of local systems. -/
theorem toLocalSystems_freeSheaf (l : ℤ) :
    (pointFamily.toLocalSystems X W).app _
        ((pointFamily.fromComplexes k).app _ (Prestack.freeSheaf (Prestack.point k) l)).1 =
      ((spectralFamily.fromSheaves X W).app _ (Prestack.freeSheaf (localSystems X W) l)).1 := by
  have h := congrArg (fun φ => (φ.app _ (Prestack.freeSheaf (Prestack.point k) l)).1)
    (fromComplexes_pullback X W)
  exact h.trans (congrArg (fun F => ((spectralFamily.fromSheaves X W).app _ F).1)
    (underlyingPullback_freeSheaf _ l))

end

end Values

section Operators

noncomputable section

/-- **Every object over the module without labels is a complex**, on the nose. -/
theorem surjective_fromComplexes :
    Function.Surjective ((pointFamily.fromComplexes k).app (op ⦋0⦌)) := by
  intro v
  let j := SSet.Subcomplex.lift _
    (pointFamily.range_identityPoints_le k (⟨0, Nat.succ_pos _⟩ : Fin 1))
  have : IsIso j := isIso_identityPoints k (⟨0, Nat.succ_pos _⟩ : Fin 1)
  have hv := (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp (pointFamily.proj k)
    (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0))) (op ⦋0⦌)) v).trans
      (InfinityCat.const_app_zero _ v)
  obtain ⟨x, hx⟩ := SatakeTheory.exists_ofSections_eq (fun s => Subsingleton.elim (α := Fin 1) s _)
    _ _ (Prestack.dgPoints.algebra (Prestack.point k)) j
      ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)) hv
  exact ⟨x, Subtype.ext hx⟩

/-- The module without labels has one position. -/
theorem toFinPtd_moduleObject : (nerveMap HeckeActionOperad.toFinPtd.{u + 1}).app (op ⦋0⦌)
    (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0)) = NFin.pt 1 :=
  ComposableArrows.ext₀ (C := FinPtd.{u + 1}) rfl

/-- The complexes with their tensor product, pulled back to the operators. -/
abbrev complexesOverOperators : SSet.{u + 1} :=
  Limits.pullback (Prestack.qcohProj (Prestack.point k))
    (nerveMap HeckeActionOperad.toFinPtd.{u + 1})

/-- A complex, over the module without labels. -/
abbrev complexesOverModule : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶
    complexesOverOperators k :=
  pullback.lift (Prestack.QCoh (Prestack.point k)).ι
    (SSet.const (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0)))
    ((fibre_ι_comp _ _).trans ((congrArg SSet.const toFinPtd_moduleObject).symm.trans
      (SSet.const_comp _ _).symm))

/-- **The family is the symmetric monoidal infinity-category of complexes over the operators**: the
complexes with their tensor product, pulled back along the map of the operators to pointed finite
sets, are equivalent to it over the operators.  Over the module without labels the equivalence is
the given map from complexes. -/
theorem exists_isEquivalenceOver_complexes :
    ∃ e : complexesOverOperators k ⟶ pointFamily k,
      IsEquivalenceOver (pullback.snd _ _) (pointFamily.proj k) e ∧
        complexesOverModule k ≫ e = pointFamily.fromComplexes k ≫ (fibre _ _).ι := by
  have : IsIso (Prestack.point k).proj := inferInstanceAs (IsIso (𝟙 _))
  have := (Prestack.isPullback_dgPoints (Prestack.point k)).isIso_snd_of_isIso
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let a := Prestack.dgPoints.algebra (Prestack.point k)
  let ζ := LanglandsTheory.Sections.pointAlgebras k ≫ inv a
  have hζ : ζ ≫ a = LanglandsTheory.Sections.pointAlgebras k := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have : IsIso (lift (LanglandsTheory.Sections.pointOperations k) ζ) := by
    rw [← lift_whiskerLeft]
    have : IsIso (lift (LanglandsTheory.Sections.pointOperations k)
      (LanglandsTheory.Sections.pointAlgebras k)) :=
        inferInstanceAs (IsIso (LanglandsTheory.Sections.pointPairsIso k).hom)
    infer_instance
  obtain ⟨e, he, h⟩ := MainEquivalence.exists_isEquivalenceOver_sections
    (ω := LanglandsTheory.Sections.pointOperations k) hζ
    (MorphismProperty.of_isIso (SSet.leftHornInclusions.{u + 1}.rlp) a) hm.1
    (LanglandsSpectral.hasPartitionExtensions_of_isCoCartesianFamily hm)
    (Prestack.isSymmetricMonoidal_qcohProj hm _)
  refine ⟨e, he, h _ _ ?_ _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)⟩
  rw [← cancel_mono a, Category.assoc, hζ]
  exact (SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)

end

end Operators

end LanglandsStatement.PointFamily.Sanity
