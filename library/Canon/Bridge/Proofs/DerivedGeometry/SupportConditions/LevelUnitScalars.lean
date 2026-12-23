import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.LevelMember
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SemiLevels
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelNerve
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.KoszulModel
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.Proofs.TwistScalar

/-!
# The scalars of the unit at the semisimplices

Along the levels of a quasi-smooth stack the scalars of the unit of the pushed systems are, at
each semisimplex, the multiplications in the modules over the level by the functions to which the
ambient functions restrict.

## Main results

* `DerivedGeometry.Prestack.exists_levelUnitScalars`: the scalars at the semisimplices.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.DerivedRectification (nerveMapOfSmallHom)
open InfinityCat.FreeSections (fibreι)
open DerivedGeometry.tuplePower
open DerivedGeometry.SupportConditions (levelNerve levelObjIso surjective_cycleValue)

attribute [local instance] uliftCategory

noncomputable section

namespace DerivedGeometry.Prestack

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)] {Y : Prestack k}
  (j : (nerve InjectiveIndex.{u} : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}))
  {R : FintypeCat.{0} ⥤ CommRingCat.{u}}
  (ρ : ∀ (S : FintypeCat.{0}) [Nonempty S],
    R.obj S ≃+* CommDGAlgCat.zeroHomology (levelAlgebra j (pointIndex S)).1)
  {r : SmallIndex.{u} ⥤ CommAlgCat.{u} k} {F : InjectiveIndex.{u} ⥤ SemifreeAlgebraMaps k}
  (π : F ⋙ inducedFunctor _ ⟶
    (wideSubcategoryInclusion injectiveMaps.{u} ⋙ r) ⋙ degreeZeroAlgebras k)
  (hπ : ∀ s, IsHomologyBijective (π.app s))
  {H : nerve InjectiveIndex.{u} ⊗ Δ[1] ⟶ DGAlgebra k}
  (h₀ : ι₀ ≫ H = CoherentNerve.nerveToCoherent (F ⋙ algebraConstantForms k))
  (h₁ : ι₁ ≫ H = (j ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y)
  (τ : ∀ (S : FintypeCat.{0}) [Nonempty S],
    (levelNerve (AsSmall.up ⋙ r)).obj S →+* R.obj S)
  (hτH : ∀ (S : FintypeCat.{0}) [hS : Nonempty S]
    (ψ : (F.obj (pointIndex S)).1 ⟶ (levelAlgebra j (pointIndex S)).1),
    SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm (pointIndex S))) (𝟙 Δ[1]) ≫ H) =
      (algebraEdge ψ).edge →
    ∀ z : CommDGAlgCat.zeroCycles (F.obj (pointIndex S)).1, ∀ c,
      (show (r.obj (AsSmall.up.obj ⟨S, hS⟩) : Type u) from
          (π.app (pointIndex S)).hom.toAlgHom z.1) =
          (levelObjIso (AsSmall.up ⋙ r) S hS).hom.hom c →
        CommDGAlgCat.zeroHomologyMap ψ (CommDGAlgCat.toZeroHomology _ z) = ρ S (τ S c))
  {G : nerve (IndexedModule (wideSubcategoryInclusion injectiveMaps.{u} ⋙ r)) ⊗ Δ[1] ⟶
    moduleFamily k}
  (hG : G ≫ moduleFamilyProj k = lift
    (nerveMap (IndexedModule.proj (wideSubcategoryInclusion injectiveMaps.{u} ⋙ r)) ▷ Δ[1] ≫ H)
      (SSet.const (NFin.pt.{u + 1} 1)))
  (hG₀ : ι₀ ≫ G = DGModulePair.sectionMap (IndexedModule.toPair π))

include hπ h₀ h₁ hτH hG₀ in
/-- **At a semisimplex the scalars of the unit are the multiplications by the restrictions of the
ambient functions**, in the modules over the level. -/
theorem exists_levelUnitScalars
    (e₁ : CategoryTheory.Prod.sectL InjectiveIndex.{u} (ULift.up 1) ⋙
        cylinderFunctor (unitSection_comp_moduleFamilyProj H) ≅
      IndexedModule.ringSection (wideSubcategoryInclusion injectiveMaps.{u} ⋙ r) ⋙
        CategoryTheory.Prod.sectL _ (ULift.up 1) ⋙ cylinderFunctor hG)
    (hcomp : ∀ i, (cylinderFunctor (unitSection_comp_moduleFamilyProj H)).map
        (cylinderArrow InjectiveIndex.{u} i) ≫ e₁.hom.app i =
      eqToHom (Functor.congr_obj (sectL_zero_cylinderFunctor_unit π h₀) i) ≫
        (nerveHoFunctor (unitPairMap₀ π h₀)).map (cylinderArrow InjectiveIndex.{u} i) ≫
          eqToHom (Functor.congr_obj (sectL_one_unitPairMap₀ π h₀ hG hG₀) i) ≫
            (cylinderFunctor hG).map (cylinderArrow
              (IndexedModule (wideSubcategoryInclusion injectiveMaps.{u} ⋙ r))
              ((IndexedModule.ringSection
                (wideSubcategoryInclusion injectiveMaps.{u} ⋙ r)).obj i)))
    (σ : ∀ b, (wideSubcategoryInclusion injectiveMaps.{u} ⋙ r).obj (semiIndex.obj b) →
      (HomotopyCategory.mk (V := (truncation 2).obj
          (InfinityCat.fibre (levelProj (nerveMapOfSmallHom.{u + 1, u + 1} semiIndex.{u} ≫
            (j ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y)) (nerveEquiv.symm b) : SSet.{u + 1}))
          (unitFibre (nerveMapOfSmallHom.{u + 1, u + 1} semiIndex.{u} ≫
            (j ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y) b) ⟶
        HomotopyCategory.mk (V := (truncation 2).obj
          (InfinityCat.fibre (levelProj (nerveMapOfSmallHom.{u + 1, u + 1} semiIndex.{u} ≫
            (j ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y)) (nerveEquiv.symm b) : SSet.{u + 1}))
          (unitFibre (nerveMapOfSmallHom.{u + 1, u + 1} semiIndex.{u} ≫
            (j ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y) b)))
    (hσ : ∀ b c, (mapHo (toCylinderEnd (endBase_cylinderBase semiIndex.{u} h₁))).map
        ((fibreι (levelProj (nerveMapOfSmallHom.{u + 1, u + 1} semiIndex.{u} ≫
          (j ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y)) b).map (σ b c)) ≫
          eqToHom (Functor.congr_obj (nerveHoFunctor_levelUnitSection h₁ semiIndex.{u}) b) ≫
            e₁.hom.app (semiIndex.obj b) =
      eqToHom (Functor.congr_obj (nerveHoFunctor_levelUnitSection h₁ semiIndex.{u}) b) ≫
        e₁.hom.app (semiIndex.obj b) ≫
          (CategoryTheory.Prod.sectL _ (ULift.up 1) ⋙ cylinderFunctor hG).map
            ((IndexedModule.ofModuleAt (semiIndex.obj b)).map (SupportConditions.pointHom
              (M := ModuleCat.of
                ((wideSubcategoryInclusion injectiveMaps.{u} ⋙ r).obj (semiIndex.obj b))
                ((wideSubcategoryInclusion injectiveMaps.{u} ⋙ r).obj (semiIndex.obj b))) c)))
    (n : ℕ) :
    let b : ULift.{u + 1} SemiSimplexCategory := ULift.up ⦋n⦌ₛ
    let S := FintypeCat.ofSimplex.obj ⦋n⦌
    let g := nerveMapOfSmallHom.{u + 1, u + 1} semiIndex.{u} ≫
      (j ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y
    let ω : moduleCategory (levelAlgebra j (pointIndex S)) ⟶
        (InfinityCat.fibre (levelProj g) (nerveEquiv.symm b) : SSet.{u + 1}) :=
      moduleToFibre (levelBase_app_eq (j := j) semiLevels_app_vertex b)
    let O := HomotopyCategory.mk (V := (truncation 2).obj
      (InfinityCat.fibre (levelProj g) (nerveEquiv.symm b) : SSet.{u + 1})) (unitFibre g b)
    ∃ hO : (mapHo ω).obj (SSet.hoObj (unitObject (levelAlgebra j (pointIndex S)))) = O,
      ∀ (x : (wideSubcategoryInclusion injectiveMaps.{u} ⋙ r).obj (pointIndex S))
        (x' : (levelNerve (AsSmall.up ⋙ r)).obj S),
        x = (levelObjIso (AsSmall.up ⋙ r) S inferInstance).hom.hom x' →
        σ b x = eqToHom hO.symm ≫ (mapHo ω).map (scalarEnd (ρ S (τ S x'))
          (SSet.hoObj (unitObject (levelAlgebra j (pointIndex S))))) ≫ eqToHom hO := by
  intro b S g ω O
  obtain ⟨f, hf, hO, hs⟩ := exists_algebraMap_scalars π h₀ h₁ hG hG₀ semiIndex.{u} e₁ hcomp b
    (levelAlgebra j (pointIndex S))
    (levelBase_app_eq (j := j) semiLevels_app_vertex b).symm ω
    (moduleToFibre_toTotal (levelBase_app_eq (j := j) semiLevels_app_vertex b))
  refine ⟨hO, fun x x' hx => ?_⟩
  obtain ⟨a, ha⟩ := surjective_cycleValue (hπ (pointIndex S)) x
  have hx' : ρ S (τ S x') =
      CommDGAlgCat.toZeroHomology _ (CommDGAlgCat.zeroCyclesMap f a) :=
    (hτH S f ((app_nerveCylinderIso_cylinderArrow H (pointIndex S)).symm.trans hf.symm) a x'
      (ha.trans hx)).symm
  rw [hx']
  exact hs a (σ b x) ((hσ b x).trans (by rw [← ha]; rfl))

end DerivedGeometry.Prestack
