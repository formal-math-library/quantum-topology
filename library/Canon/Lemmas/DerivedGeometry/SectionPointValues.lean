import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleCategoryBaseChange
import Canon.Lemmas.InfinityCat.FamilyTransportUnique
import Canon.Lemmas.InfinityCat.InverseOverBase

/-!
# The values of sections of modules over a family of algebras

For algebras varying over a simplicial set `K`, coCartesian sections of the family of modules
have at a vertex over the semifree algebra `R` a module over `R`.  Along an edge over `φ : R → S`
the value at the end is naturally the base change of that at the start.

## Main definitions and results

* `DerivedGeometry.sectionPointValue`: the value.
* `DerivedGeometry.areNaturallyEquivalent_sectionPointValue`: along an edge.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.MarkedPair

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The fibre of the family over one algebra and one position is the modules over the algebra. -/
def modulePointIso (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (fibre (moduleFamilyProj k) (modulePoint R) : SSet.{u + 1}) ≅ moduleCategory R :=
  (semifreeFibreIso R).symm ≪≫ moduleNerveIso R

theorem modulePointIso_hom_incl (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (modulePointIso R).hom ≫ moduleCategoryIncl R = (fibre (moduleFamilyProj k) (modulePoint R)).ι :=
  (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 (semifreeFibreIso_hom_ι R).symm)

theorem modulePointIso_inv_ι (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (modulePointIso R).inv ≫ (fibre (moduleFamilyProj k) (modulePoint R)).ι =
      moduleCategoryIncl R := by
  rw [← modulePointIso_hom_incl, Iso.inv_hom_id_assoc]

variable [Algebra ℚ k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {K : SSet.{u + 1}}
  {a : K ⟶ DGAlgebra k} {g : K ⊗ NFin.{u + 1} ⟶ DGAlgebra k ⊗ NFin.{u + 1}}
  (hg : a ▷ NFin.{u + 1} = g) {y y' : K _⦋0⦌}

omit [Algebra ℚ k] in
include hg in
/-- The family of sections lies over the algebras and one position. -/
theorem sectionFamily_comp_moduleFamilyProj :
    sectionFamily (moduleFamilyProj k) g (NFin.pt.{u + 1} 1) ≫ moduleFamilyProj k =
      fst _ _ ≫ lift a (SSet.const (NFin.pt.{u + 1} 1)) := by
  subst hg
  refine sectionFamily_comp.trans (congrArg (fst _ _ ≫ ·) ?_)
  ext d x <;> rfl

omit [Algebra ℚ k] in
include hg in
/-- The modules of all sections at a vertex lie over its algebra and one position. -/
theorem sectionFamily_point_comp_proj (hy : a.app _ y = algebraVertex R) :
    (lift (SSet.const y) (𝟙 _) ≫ sectionFamily (moduleFamilyProj k) g (NFin.pt.{u + 1} 1)) ≫
      moduleFamilyProj k = SSet.const (modulePoint R) := by
  rw [Category.assoc, sectionFamily_comp_moduleFamilyProj hg, lift_fst_assoc, comp_lift,
    SSet.const_comp, SSet.comp_const, hy]
  ext d x <;> rfl

/-- The value of sections at a vertex over `R`: a module over `R`. -/
def sectionPointValue (hy : a.app _ y = algebraVertex R) :
    (sectionsAt (moduleFamilyProj k) g (NFin.pt.{u + 1} 1) : SSet.{u + 1}) ⟶ moduleCategory R :=
  Subcomplex.lift
      (lift (SSet.const y) (𝟙 _) ≫ sectionFamily (moduleFamilyProj k) g (NFin.pt.{u + 1} 1))
    (range_le_fibre _ _ _ (sectionFamily_point_comp_proj hg hy)) ≫ (modulePointIso R).hom

omit [Algebra ℚ k] in
/-- The value lies in the family of the sections. -/
theorem sectionPointValue_incl (hy : a.app _ y = algebraVertex R) :
    sectionPointValue hg hy ≫ moduleCategoryIncl R =
      lift (SSet.const y) (𝟙 _) ≫ sectionFamily (moduleFamilyProj k) g (NFin.pt.{u + 1} 1) := by
  rw [sectionPointValue, Category.assoc, modulePointIso_hom_incl, Subcomplex.lift_ι]

/-- **The value at the end of an edge is the base change of that at the start.** -/
theorem areNaturallyEquivalent_sectionPointValue (φ : R.1 ⟶ S.1)
    (hy : a.app _ y = algebraVertex R) (hy' : a.app _ y' = algebraVertex S) (e : SSet.Edge y y')
    (he : a.app _ e.edge = (algebraEdge φ).edge) :
    AreNaturallyEquivalent (sectionPointValue hg hy')
      (sectionPointValue hg hy ≫ moduleCategoryBaseChange φ) := by
  let Q : SSet.{u + 1} := sectionsAt (moduleFamilyProj k) g (NFin.pt.{u + 1} 1)
  let sf : K ⊗ Q ⟶ moduleFamily k := sectionFamily (moduleFamilyProj k) g (NFin.pt.{u + 1} 1)
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := hq.1
  let h : Q ⊗ Δ[1] ⟶ moduleFamily k :=
    lift (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (fst _ _) ≫ sf
  let a : Q ⟶ (fibre (moduleFamilyProj k) (modulePoint R) : SSet.{u + 1}) :=
    sectionPointValue hg hy ≫ (modulePointIso R).inv
  let h' : Q ⊗ Δ[1] ⟶ moduleFamily k := a ▷ Δ[1] ≫ baseChangeTransport φ
  have hp : h ≫ moduleFamilyProj k =
      snd _ _ ≫ lift (SSet.yonedaEquiv.symm (algebraEdge φ).edge) (SSet.const (NFin.pt 1)) := by
    rw [Category.assoc, sectionFamily_comp_moduleFamilyProj hg, lift_fst_assoc, Category.assoc,
      comp_lift (SSet.yonedaEquiv.symm e.edge), SSet.comp_const, SSet.yonedaEquiv_symm_comp, he]
  have hp' : h' ≫ moduleFamilyProj k = h ≫ moduleFamilyProj k := by
    rw [hp, Category.assoc, baseChangeTransport_comp_proj, whiskerRight_snd_assoc]
  have h₀ : ι₀ ≫ h = sectionPointValue hg hy ≫ moduleCategoryIncl R := by
    rw [sectionPointValue_incl, comp_lift_assoc, ι₀_snd_yonedaEquiv_symm, ι₀_fst, e.src_eq]
  have h₀' : ι₀ ≫ h' = ι₀ ≫ h := by
    rw [h₀, ι₀_comp_assoc, ι₀_comp_baseChangeTransport, Category.assoc, modulePointIso_inv_ι]
  have h₁ : ι₁ ≫ h = sectionPointValue hg hy' ≫ moduleCategoryIncl S := by
    rw [sectionPointValue_incl, comp_lift_assoc, ι₁_snd_yonedaEquiv_symm, ι₁_fst, e.tgt_eq]
  have h₁' : ι₁ ≫ h' = (sectionPointValue hg hy ≫ moduleCategoryBaseChange φ) ≫ moduleCategoryIncl S := by
    rw [ι₁_comp_assoc, ← fibreBaseChange_ι, ← modulePointIso_hom_incl]
    simp only [a, modulePointIso, fibreBaseChange, moduleCategoryBaseChange, Iso.trans_inv,
      Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc]
  have hh : ∀ F : Q _⦋0⦌, IsCoCartesianEdge (moduleFamilyProj k)
      (SSet.yonedaEquiv (lift (SSet.const F) (𝟙 Δ[1]) ≫ h)) := fun F => by
    have hF := MarkedPair.isCoCartesianEdge_sectionFamily (q := moduleFamilyProj k)
      (g := g) (t := InfinityCat.NFin.pt.{u + 1} 1)
      e.edge F
    refine cast (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_) hF
    rw [← Category.assoc, SSet.yonedaEquiv_comp, comp_lift, lift_snd_assoc, lift_fst,
      Category.id_comp]
    refine congrArg ((sf).app _) (Prod.ext ?_ ?_)
    · exact (SSet.yonedaEquiv.apply_symm_apply _).symm
    · exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => Q.map r.op F)
        (Subsingleton.elim _ _)
  have hh' : ∀ F : Q _⦋0⦌, IsCoCartesianEdge (moduleFamilyProj k)
      (SSet.yonedaEquiv (lift (SSet.const F) (𝟙 Δ[1]) ≫ h')) := fun F => by
    rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact isCoCartesianEdge_baseChangeTransport φ _
  obtain ⟨c, c₀, c₁, cp, hc⟩ := hq.exists_invertible_between_ends h h' hp' h₀' hh hh'
  have cp' : c ≫ moduleFamilyProj k = SSet.const (modulePoint S) := by
    rw [cp, hp, ι₁_snd_assoc]
    ext d x
    · exact congrArg (fun z => (DGAlgebra k).map (d.unop.const ⦋0⦌ 0).op z) (algebraEdge φ).tgt_eq
    · rfl
  let c' := Subcomplex.lift c (range_le_fibre (moduleFamilyProj k) (modulePoint S) _ cp')
  have hc' : IsInvertibleTransformation c' := fun x => by
    obtain ⟨w, hw, hwi⟩ := exists_invertible_fibre_edge (q := moduleFamilyProj k)
      (s := modulePoint S) (hc x)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app cp' _) _).trans
        (const_app_one (modulePoint S) (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1])))))
    refine isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' w) (Subtype.ext (hw.trans ?_)) hwi
    change yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ c) = (fibre (moduleFamilyProj k)
      (modulePoint S)).ι.app _ (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ c'))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Subcomplex.lift_ι]
  have := quasicategory_moduleCategory S
  have : Quasicategory (fibre (moduleFamilyProj k) (modulePoint S) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  refine ⟨c' ≫ (modulePointIso S).hom, ?_, ?_, IsInvertibleTransformation.image hc' _⟩
  · rw [← cancel_mono (moduleCategoryIncl S), Category.assoc, Category.assoc,
      modulePointIso_hom_incl, Subcomplex.lift_ι, c₀, h₁]
  · rw [← cancel_mono (moduleCategoryIncl S), Category.assoc, Category.assoc,
      modulePointIso_hom_incl, Subcomplex.lift_ι, c₁, h₁', Category.assoc]

end DerivedGeometry

end
