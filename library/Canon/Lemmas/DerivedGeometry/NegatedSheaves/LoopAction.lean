import Canon.Lemmas.DerivedGeometry.DGModule.NegationEdge
import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge
import Canon.Lemmas.DerivedGeometry.StableSheaves.ModuleStable
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive
import Canon.Lemmas.InfinityCat.Stable.HomotopyEvaluation

/-!
# The action of a loop of dg points on the values of sheaves

A loop of dg points over one algebra acts on the values of all sheaves at its base point, by
natural endomorphisms in the homotopy category.  A sheaf is negated by the loop exactly when its
endomorphism is minus the identity.

## Main definitions and results

* `DerivedGeometry.Prestack.loopEvaluation`: the homotopy of evaluations along a loop.
* `DerivedGeometry.Prestack.loopAction`: its action on the homotopy category of modules.
* `DerivedGeometry.Prestack.isNegatedBy_iff`: the criterion.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The modules over a vertex of the semifree algebras are stable. -/
theorem StableSheaves.isStableCategory_underlying (v : (DGAlgebra k) _⦋0⦌) :
    IsStableCategory (underlying (modProj v) : SSet.{u + 1}) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  exact isStableCategory_moduleCategory R

/-- An endomorphism of a module is homotopic to negation exactly when it is minus the identity in
the homotopy category of modules. -/
theorem isNegationEdge_iff_eq_neg_id {v : (DGAlgebra k) _⦋0⦌}
    [Preadditive (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
    {x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌} (e : Edge x x) :
    Prestack.IsNegationEdge v x.1.1 e.edge.1.1 ↔
      Truncated.HomotopyCategory.homMk e.toTruncated =
        -𝟙 (SSet.hoObj x : hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  have := quasicategory_moduleCategory R
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    hasBinaryBiproducts_hoFunctor (StableSheaves.isStableCategory_moduleCategory R)
  exact isNegationEdge_iff e

namespace Prestack

variable {Y : Prestack k} {e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌}
  {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

omit [Algebra ℚ k] in
/-- An edge of dg points over one algebra gives a constant map to the algebras. -/
theorem yonedaEquiv_symm_comp_algebra (ha : (dgPoints.algebra Y).app _ e =
      (DGAlgebra k).σ 0 ((dgPoints.algebra Y).app _ y)) :
    SSet.yonedaEquiv.symm e ≫ dgPoints.algebra Y =
      SSet.const ((dgPoints.algebra Y).app _ y) := by
  rw [SSet.yonedaEquiv_symm_comp, ha]
  exact (Equiv.symm_apply_eq _).2 (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ =>
    (DGAlgebra k).map φ.op ((dgPoints.algebra Y).app _ y)) (Subsingleton.elim _ _))

variable (Y) in
/-- The family of modules lies over the algebras of the points. -/
theorem qcohFamily_comp_algebra :
    qcohFamily Y ≫ moduleFamilyToAlgebra k = fst _ _ ≫ dgPoints.algebra Y := by
  have h := qcohFamily_comp_proj Y =≫ fst _ _
  rwa [moduleFamilyProj, Category.assoc, Category.assoc, lift_fst, lift_fst] at h

variable (Y) in
/-- The family of modules consists of single modules. -/
theorem qcohFamily_comp_nFin :
    qcohFamily Y ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  have h := qcohFamily_comp_proj Y =≫ snd _ _
  rwa [moduleFamilyProj, Category.assoc, Category.assoc, lift_snd, lift_snd,
    SSet.comp_const] at h

/-- A family of values of sheaves over one algebra, as a map to the modules over it. -/
def toModules {T : SSet.{u + 1}} (f : T ⟶ (dgPoints Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}))
    {v : (DGAlgebra k) _⦋0⦌} (hf : f ≫ fst _ _ ≫ dgPoints.algebra Y = SSet.const v) :
    T ⟶ (underlying (modProj v) : SSet.{u + 1}) :=
  have h : Subcomplex.range (f ≫ qcohFamily Y) ≤ Mod v :=
    range_le_fibre _ _ _ (by rw [Category.assoc, qcohFamily_comp_algebra, hf])
  Subcomplex.lift (Subcomplex.lift (f ≫ qcohFamily Y) h) (range_le_fibre _ _ _ (by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ h)).trans ?_)
    rw [Category.assoc, qcohFamily_comp_nFin, SSet.comp_const]))

theorem toModules_ι {T : SSet.{u + 1}}
    (f : T ⟶ (dgPoints Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}))
    {v : (DGAlgebra k) _⦋0⦌} (hf : f ≫ fst _ _ ≫ dgPoints.algebra Y = SSet.const v) :
    toModules f hf ≫ (underlying (modProj v)).ι ≫ (Mod v).ι = f ≫ qcohFamily Y := by
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ (Mod v).ι) (Subcomplex.lift_ι _ _)).trans (Subcomplex.lift_ι _ _)

/-- Evaluation at a point is the family of values there. -/
theorem toModules_const : toModules (lift (SSet.const y) (𝟙 (QCoh Y : SSet.{u + 1})))
    (v := (dgPoints.algebra Y).app _ y) (by rw [lift_fst_assoc, SSet.const_comp]) =
      underlyingEvaluation Y y := by
  rw [← cancel_mono ((underlying (modProj ((dgPoints.algebra Y).app _ y))).ι ≫ (Mod _).ι),
    toModules_ι]
  refine Eq.trans ?_ ((congrArg (· ≫ (Mod _).ι) (Subcomplex.lift_ι _ _)).symm.trans
    (Category.assoc _ _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg ((QCoh Y).ι ≫ ·) (show evaluation Y y ≫ (Mod _).ι =
    coCartesianSectionsEval (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) y from
      Subcomplex.lift_ι _ _)).symm
  ext d z
  rfl

/-- The values of sheaves along an edge of dg points over one algebra, as modules over it. -/
def loopEvaluation (ha : (dgPoints.algebra Y).app _ e =
      (DGAlgebra k).σ 0 ((dgPoints.algebra Y).app _ y)) :
    (QCoh Y : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1}) :=
  toModules (lift (snd _ _ ≫ SSet.yonedaEquiv.symm e) (fst _ _)) (by
    rw [lift_fst_assoc, Category.assoc, yonedaEquiv_symm_comp_algebra ha, SSet.comp_const])

theorem ι₀_loopEvaluation (ha : (dgPoints.algebra Y).app _ e =
      (DGAlgebra k).σ 0 ((dgPoints.algebra Y).app _ y))
    (h : (dgPoints Y : SSet.{u + 1}).δ 1 e = y) :
    ι₀ ≫ loopEvaluation ha = underlyingEvaluation Y y := by
  rw [← toModules_const, ← cancel_mono ((underlying (modProj _)).ι ≫ (Mod _).ι), toModules_ι,
    Category.assoc, loopEvaluation, toModules_ι, comp_lift_assoc, ι₀_fst, ← Category.assoc ι₀,
    ι₀_snd, SSet.const_comp, yonedaEquiv_symm_app_zero, h]

theorem ι₁_loopEvaluation (ha : (dgPoints.algebra Y).app _ e =
      (DGAlgebra k).σ 0 ((dgPoints.algebra Y).app _ y))
    (h : (dgPoints Y : SSet.{u + 1}).δ 0 e = y) :
    ι₁ ≫ loopEvaluation ha = underlyingEvaluation Y y := by
  rw [← toModules_const, ← cancel_mono ((underlying (modProj _)).ι ≫ (Mod _).ι), toModules_ι,
    Category.assoc, loopEvaluation, toModules_ι, comp_lift_assoc, ι₁_fst, ← Category.assoc ι₁,
    ι₁_snd, SSet.const_comp, yonedaEquiv_symm_app_one, h]

/-- The simplices of a map to modules. -/
theorem toModules_app_val {T : SSet.{u + 1}}
    (f : T ⟶ (dgPoints Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}))
    {v : (DGAlgebra k) _⦋0⦌} (hf : f ≫ fst _ _ ≫ dgPoints.algebra Y = SSet.const v)
    {d : SimplexCategoryᵒᵖ} (t : T.obj d) :
    ((toModules f hf).app d t).1.1 = (qcohFamily Y).app d (f.app d t) :=
  rfl

/-- The value of a sheaf at a point, as a module. -/
theorem underlyingEvaluation_app_val (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    ((underlyingEvaluation Y y).app _ F).1.1 = (sectionMap Y F).app _ y := by
  rw [sectionMap_eq_qcohFamily]
  refine (congrArg (fun φ : (QCoh Y : SSet.{u + 1}) ⟶
    (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1}) =>
      (φ.app (op ⦋0⦌) F).1.1) toModules_const.symm).trans ?_
  refine (toModules_app_val _ _ F).trans (congrArg ((qcohFamily Y).app _) ?_)
  exact Prod.ext (InfinityCat.const_app_zero y F) (InfinityCat.const_app_zero F y).symm

/-- The value of a sheaf along an edge of dg points over one algebra. -/
theorem component_loopEvaluation_val (ha : (dgPoints.algebra Y).app _ e =
      (DGAlgebra k).σ 0 ((dgPoints.algebra Y).app _ y)) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (SSet.yonedaEquiv (lift (SSet.const F) (𝟙 Δ[1]) ≫ loopEvaluation ha)).1.1 =
      (sectionMap Y F).app _ e := by
  rw [sectionMap_eq_qcohFamily]
  refine (congrArg (fun z : (underlying (modProj ((dgPoints.algebra Y).app _ y)) :
    SSet.{u + 1}) _⦋1⦌ => z.1.1) (SSet.yonedaEquiv_comp _ _)).trans ?_
  refine (toModules_app_val _ _ _).trans (congrArg ((qcohFamily Y).app _) ?_)
  refine Prod.ext ?_ ?_
  · exact (SSet.yonedaEquiv_comp (𝟙 _) (SSet.yonedaEquiv.symm e)).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans (Equiv.apply_symm_apply _ e))
  · exact (const_app_one F (SSet.yonedaEquiv (𝟙 Δ[1]))).trans (const_app_one F e).symm

variable [Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1})]

/-- **The action of a loop** of dg points over one algebra on the values of sheaves at its base
point. -/
def loopAction (h₁ : (dgPoints Y : SSet.{u + 1}).δ 1 e = y)
    (h₀ : (dgPoints Y : SSet.{u + 1}).δ 0 e = y) (ha : (dgPoints.algebra Y).app _ e =
      (DGAlgebra k).σ 0 ((dgPoints.algebra Y).app _ y)) :
    (hoFunctor.map (underlyingEvaluation Y y)).toFunctor ⟶
      (hoFunctor.map (underlyingEvaluation Y y)).toFunctor :=
  hoNatTrans (loopEvaluation ha) (ι₀_loopEvaluation ha h₁) (ι₁_loopEvaluation ha h₀)

/-- **A loop negates a sheaf exactly when it acts by minus one** on the value at its base point. -/
theorem isNegatedBy_iff
    [Preadditive (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1}))]
    (h₁ : (dgPoints Y : SSet.{u + 1}).δ 1 e = y)
    (h₀ : (dgPoints Y : SSet.{u + 1}).δ 0 e = y) (ha : (dgPoints.algebra Y).app _ e =
      (DGAlgebra k).σ 0 ((dgPoints.algebra Y).app _ y)) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    IsNegatedBy Y F e ↔ (loopAction h₁ h₀ ha).app (SSet.hoObj F) = -𝟙 _ := by
  subst h₁
  have hy : ((underlyingEvaluation Y ((dgPoints Y : SSet.{u + 1}).δ 1 e)).app _ F).1.1 =
      (sectionMap Y F).app _ ((dgPoints Y : SSet.{u + 1}).δ 1 e) :=
    underlyingEvaluation_app_val F
  have he : (MapEdge.component (loopEvaluation ha) (ι₀_loopEvaluation ha rfl)
      (ι₁_loopEvaluation ha h₀) F).edge.1.1 = (sectionMap Y F).app _ e :=
    component_loopEvaluation_val ha F
  refine Iff.trans (Iff.of_eq ?_) (isNegationEdge_iff_eq_neg_id (MapEdge.component
    (loopEvaluation ha) (ι₀_loopEvaluation ha rfl) (ι₁_loopEvaluation ha h₀) F))
  rw [hy, he]
  rfl

end Prestack

end DerivedGeometry

end
