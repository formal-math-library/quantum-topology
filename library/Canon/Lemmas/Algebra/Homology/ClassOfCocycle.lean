import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Cohomology classes of cocycles in complexes of abelian groups

A cohomology class has a cocycle `z` as representative when it is the image of a cycle over `z`.
Representatives map along maps of complexes, the connecting map of a short exact sequence is
computed on them by the diagram chase, and an exact functor takes them to representatives.

## Main definitions

* `CochainComplex.IsClassOf`: `c` is the class of the cocycle `z`.

## Main results

* `CochainComplex.IsClassOf.connecting`: the connecting map on representatives.
* `CochainComplex.isClassOf_mapHomologyIso_inv`: representatives under exact functors.
-/

noncomputable section

universe u v

open CategoryTheory Limits

namespace CochainComplex

variable {K L : CochainComplex AddCommGrpCat.{u} ℤ} {q : ℤ}

/-- `c` is the cohomology class of the cocycle `z`. -/
def IsClassOf (K : CochainComplex AddCommGrpCat.{u} ℤ) (q : ℤ) (z : K.X q) (c : K.homology q) :
    Prop :=
  ∃ w : K.cycles q, K.iCycles q w = z ∧ K.homologyπ q w = c

theorem IsClassOf.unique {z : K.X q} {c c' : K.homology q} (h : IsClassOf K q z c)
    (h' : IsClassOf K q z c') : c = c' := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  exact congrArg _ ((AddCommGrpCat.mono_iff_injective _).1 inferInstance (hw.trans hw'.symm))

theorem IsClassOf.map {z : K.X q} {c : K.homology q} (h : IsClassOf K q z c) (φ : K ⟶ L) :
    IsClassOf L q (φ.f q z) (HomologicalComplex.homologyMap φ q c) := by
  obtain ⟨w, rfl, rfl⟩ := h
  exact ⟨HomologicalComplex.cyclesMap φ q w,
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ q) w,
    (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ q) w).symm⟩

/-- In a complex in degree `0` an element is the representative of itself. -/
theorem isClassOf_single (A : AddCommGrpCat.{u}) (t : A) :
    IsClassOf ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.up ℤ) 0).obj A) 0
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv t)
      ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 A).inv t) :=
  ⟨(HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) 0 A).inv t,
    ConcreteCategory.congr_hom
      (HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles (ComplexShape.up ℤ) 0 A) t,
    ConcreteCategory.congr_hom
      (HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ (ComplexShape.up ℤ) 0 A) t⟩

/-- An element as a map from the integers. -/
private def point {G : AddCommGrpCat.{u}} (g : G) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ G :=
  AddCommGrpCat.ofHom ((zmultiplesHom G g).comp AddEquiv.ulift.toAddMonoidHom)

private theorem point_comp {G H : AddCommGrpCat.{u}} (g : G) (f : G ⟶ H) :
    point g ≫ f = point (f g) :=
  AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun n ↦ map_zsmul f.hom n.down g

private theorem point_one {G : AddCommGrpCat.{u}} (g : G) : point g ⟨1⟩ = g :=
  one_zsmul g

/-- **The connecting map on representatives**: lift, apply the differential, pull back. -/
theorem IsClassOf.connecting {S : ShortComplex (CochainComplex AddCommGrpCat.{u} ℤ)}
    (hS : S.ShortExact) {i j : ℤ} (hij : (ComplexShape.up ℤ).Rel i j) {z₃ : S.X₃.X i}
    {c : S.X₃.homology i} (h : IsClassOf S.X₃ i z₃ c) (u : S.X₂.X i) (hu : S.g.f i u = z₃)
    (z₁ : S.X₁.X j) (h₁ : S.f.f j z₁ = S.X₂.d i j u) :
    IsClassOf S.X₁ j z₁ (hS.δ i j hij c) := by
  obtain ⟨w, rfl, rfl⟩ := h
  have hd : point (S.X₃.iCycles i w) ≫ S.X₃.d i j = 0 := by
    rw [← point_comp, Category.assoc, S.X₃.iCycles_d, comp_zero]
  have key := hS.δ_eq i j hij (point (S.X₃.iCycles i w)) hd (point u)
    (by rw [point_comp, hu]) (point z₁) (by rw [point_comp, point_comp, h₁]) (j + 1) (by simp)
  refine ⟨_, ?_, ((ConcreteCategory.congr_hom key ⟨1⟩).symm.trans ?_ :)⟩
  · exact (ConcreteCategory.congr_hom (HomologicalComplex.liftCycles_i _ _ _ _ _) _).trans
      (point_one z₁)
  · refine congrArg (fun w' ↦ hS.δ i j hij (S.X₃.homologyπ i w'))
      ((AddCommGrpCat.mono_iff_injective (S.X₃.iCycles i)).1 inferInstance ?_)
    exact (ConcreteCategory.congr_hom (HomologicalComplex.liftCycles_i _ _ _ _ _) _).trans
      (point_one _)

variable {A : Type*} [Category.{v} A] [Preadditive A] [CategoryWithHomology A]
  (F : A ⥤ AddCommGrpCat.{u}) [F.Additive] [F.PreservesHomology] (N : CochainComplex A ℤ)

/-- Under an exact functor the image of a class is the class of the image of the cycle. -/
theorem isClassOf_mapHomologyIso_inv (q : ℤ) (w : F.obj (N.cycles q)) :
    IsClassOf ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj N) q (F.map (N.iCycles q) w)
      (((N.sc q).mapHomologyIso F).inv (F.map (N.homologyπ q) w)) := by
  let l := (N.sc q).leftHomologyData
  let m := l.map F
  refine ⟨m.cyclesIso.inv (F.map l.cyclesIso.hom w), ?_, ?_⟩
  · refine (ConcreteCategory.congr_hom m.cyclesIso_inv_comp_iCycles _).trans ?_
    exact (ConcreteCategory.congr_hom (F.map_comp l.cyclesIso.hom l.i) w).symm.trans
      (ConcreteCategory.congr_hom (congrArg F.map l.cyclesIso_hom_comp_i) w)
  · rw [l.mapHomologyIso_eq F]
    change _ = m.homologyIso.inv (F.map l.homologyIso.hom (F.map (N.sc q).homologyπ w))
    have h := ConcreteCategory.congr_hom
      (congrArg F.map l.homologyπ_comp_homologyIso_hom) w
    rw [Functor.map_comp, Functor.map_comp] at h
    refine Eq.trans ?_ (congrArg m.homologyIso.inv h.symm)
    exact (ConcreteCategory.congr_hom m.π_comp_homologyIso_inv _).symm

end CochainComplex

end
