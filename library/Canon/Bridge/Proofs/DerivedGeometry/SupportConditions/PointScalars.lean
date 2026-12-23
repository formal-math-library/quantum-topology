import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.UnitShifts
import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.RightActionScalars
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.FamilyTensor.PointEvaluation
import Canon.Lemmas.ModularExtension.EquivalentExtensionLinear

/-!
# The scalars of the colours over a point

Over a point whose algebra is a semifree algebra the colours of the sections are the modules over
it, compatibly with the fibre of the family of modules.  So they form a preadditive monoidal
category, and an endomorphism of their unit that is multiplication by a function acts by
tensoring on every colour as multiplication by it.

## Main results

* `DerivedGeometry.exists_monoidalPreadditive_pointSections`
* `DerivedGeometry.exists_pointModules_scalarEnd`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityCat.SegalFibration (mapHo)
open DerivedGeometry.PerfectStacks (rightAct)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace CategoryTheory

/-- A monoidal functor carries the action of an endomorphism of the unit to that of its
conjugate. -/
theorem Functor.map_rightAct {C E : Type*} [Category C] [MonoidalCategory C] [Category E]
    [MonoidalCategory E] (F : C ⥤ E) [F.Monoidal] (a : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    F.map (rightAct a X) = rightAct
      (Functor.LaxMonoidal.ε F ≫ F.map a ≫ Functor.OplaxMonoidal.η F) (F.obj X) := by
  simp only [rightAct, Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_rightUnitor_inv,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp

end CategoryTheory

namespace DerivedGeometry

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {P : SSet.{u + 1}} {f : P ⟶ DGAlgebra k}
  {c : P _⦋0⦌} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hv : f.app _ c = algebraVertex R)

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
include hv in
/-- The modules over the algebra of the point, as the member there. -/
theorem isPullback_mod_of_vertex :
    IsPullback (Mod (algebraVertex R)).ι (modProj (algebraVertex R)) (moduleFamilyProj k)
      (lift (SSet.const (f.app _ c)) (𝟙 InfinityCat.NFin.{u + 1})) := by
  rw [hv]
  exact Prestack.isPullback_mod _

/-- The modules over the algebra of a point, in the fibre of the family of modules there. -/
def moduleToFibre :
    moduleCategory R ⟶
      (InfinityCat.fibre (familyOver.proj (moduleFamilyProj k) f (NFin.pt.{u + 1} 1)) c :
        SSet.{u + 1}) :=
  familyOver.memberToFibre (D := modTensorCategory R) (isPullback_mod_of_vertex hv)

/-- Its modules. -/
theorem moduleToFibre_toTotal :
    moduleToFibre hv ≫ (InfinityCat.fibre (familyOver.proj (moduleFamilyProj k) f
      (NFin.pt.{u + 1} 1)) c).ι ≫ familyOver.toTotal _ f _ = moduleCategoryIncl R :=
  familyOver.memberToFibre_ι_toTotal _

/-- The colours back to the homotopy category, up to isomorphism. -/
theorem coloursToUnderlying_comp_underlyingToColours (C : SymmetricMonoidalInfinityCategory.{u}) :
    coloursToUnderlying C ⋙ underlyingToColours C = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl)
    fun _ _ m => heq_of_eq (underlyingToColours_map_underlyingHom C m)

variable (R) in
omit [Quasicategory (DGAlgebra k)] in
/-- Functions act on all modules through the comparison of colours. -/
theorem exists_unitScalar_coloursToUnderlying :
    (coloursToUnderlying (modTensorCategory R)).IsEquivalence ∧
    ∃ s : R.1.zeroHomology ≃* End (𝟙_ (HomotopyMod R)), ∀ t X,
      (coloursToUnderlying (modTensorCategory R)).map (rightAct (s t) X) = scalarEnd t _ ∧
      (coloursToUnderlying (modTensorCategory R)).map (s t) = scalarEnd t _ := by
  let C := modTensorCategory R
  let LD := underlyingToColours C
  have : LD.IsEquivalence := isEquivalence_underlyingToColours C
  let τ : coloursToUnderlying C ≅ LD.inv :=
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ LD.asEquivalence.unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (eqToIso (coloursToUnderlying_comp_underlyingToColours C)) _ ≪≫
          Functor.leftUnitor _
  refine ⟨Functor.isEquivalence_of_iso τ.symm, ?_⟩
  obtain ⟨s, hs⟩ := PerfectStacks.exists_unitScalar (R := R)
  have key : ∀ t {X : HomotopyMod R} (g : X ⟶ X), LD.inv.map g = scalarEnd t _ →
      (coloursToUnderlying C).map g = scalarEnd t _ := fun t X g hg =>
    (cancel_mono (τ.hom.app X)).1 ((τ.hom.naturality g).trans
      ((congrArg (τ.hom.app X ≫ ·) hg).trans (scalarEnd_naturality t (τ.hom.app X))))
  exact ⟨s, fun t X => ⟨key t _ (inv_map_rightAct_eq_scalarEnd hs t X), key t _ (hs t)⟩⟩

include hv in
/-- **The colours over a point are preadditive monoidal.** -/
theorem exists_monoidalPreadditive_pointSections :
    ∃ _ : Preadditive (Colours (isOperatorCategory_homotopyIndex
        (familyOver.pointSections hq f c))),
      MonoidalPreadditive (Colours (isOperatorCategory_homotopyIndex
        (familyOver.pointSections hq f c))) := by
  obtain ⟨e, he, hE, -⟩ := familyOver.exists_pointColours (hq := hq)
    (D := modTensorCategory R) (isPullback_mod_of_vertex hv)
  obtain ⟨P₀, hP₀⟩ := exists_monoidalPreadditive_homotopyMod R
  let E := colourFunctor (isOperatorCategory_homotopyIndex (familyOver.pointSections hq f c))
    (isOperatorCategory_homotopyIndex (modTensorCategory R)) (ofSymMon he)
  have : E.IsEquivalence := hE
  let : Preadditive _ := Preadditive.ofFullyFaithful (Functor.FullyFaithful.ofFullyFaithful E)
  have : E.Additive := ⟨fun {X Y a b} => E.map_preimage _⟩
  exact ⟨inferInstance, monoidalPreadditive_of_faithful E⟩

/-- **The colours over a point are the modules, unit scalars acting as multiplications.** -/
theorem exists_pointModules_scalarEnd :
    ∃ F : Colours (isOperatorCategory_homotopyIndex (familyOver.pointSections hq f c)) ⥤
        SSet.hoFunctor.obj (moduleCategory R), F.IsEquivalence ∧
      familyOver.colourFibre hq f c = F ⋙ mapHo (moduleToFibre hv) ∧
      ∀ (t : R.1.zeroHomology) σ₀, F.map σ₀ = scalarEnd t _ →
        ∀ A, F.map (rightAct σ₀ A) = scalarEnd t _ := by
  obtain ⟨e, he, hE, hfac⟩ := familyOver.exists_pointColours (hq := hq)
    (D := modTensorCategory R) (isPullback_mod_of_vertex hv)
  obtain ⟨hK, s, hs⟩ := exists_unitScalar_coloursToUnderlying R
  let E := colourFunctor (isOperatorCategory_homotopyIndex (familyOver.pointSections hq f c))
    (isOperatorCategory_homotopyIndex (modTensorCategory R)) (ofSymMon he)
  let K : HomotopyMod R ⥤ SSet.hoFunctor.obj (moduleCategory R) :=
    coloursToUnderlying (modTensorCategory R)
  have : E.IsEquivalence := hE
  have : K.IsEquivalence := hK
  refine ⟨E ⋙ K, @Functor.isEquivalence_trans _ _ _ _ _ _ E K _ _, hfac, fun t σ₀ h₀ A => ?_⟩
  have hσ : Functor.LaxMonoidal.ε E ≫ E.map σ₀ ≫ Functor.OplaxMonoidal.η E = s t := by
    refine K.map_injective ?_
    rw [K.map_comp, K.map_comp]
    refine ((congrArg (fun z => K.map (Functor.LaxMonoidal.ε E) ≫ z ≫ _) h₀).trans ?_).trans
      (hs t (𝟙_ _)).2.symm
    refine (congrArg (K.map (Functor.LaxMonoidal.ε E) ≫ ·)
      (scalarEnd_naturality t (K.map (Functor.OplaxMonoidal.η E))).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((K.map_comp _ _).symm.trans
      ((congrArg K.map (Functor.Monoidal.ε_η E)).trans (K.map_id _)))).trans (Category.id_comp _))
  change K.map (E.map (rightAct σ₀ A)) = _
  rw [E.map_rightAct, hσ]
  exact (hs t _).1

end DerivedGeometry

end
