import Canon.Lemmas.StatementNotions.WebsterWilliamson.Hypercohomology
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# Linearity of cohomology under equivalences with derived categories of modules

## Main results

* `DerivedCategory.exists_homologyFunctor_map_eq`: classes in cohomology are values of maps out of
  the translates of the free module.
* `DerivedCategory.linear_inv_comp_homologyFunctor`: linearity is seen on these maps.
-/

universe u v w

open CategoryTheory

noncomputable section

namespace DerivedCategory

variable {D : Type u} [Ring D] [HasDerivedCategory.{u} (ModuleCat.{u} D)]

/-- Classes in cohomology are values of maps out of the translates of the free module. -/
theorem exists_homologyFunctor_map_eq {n : ℤ} {K : DerivedCategory (ModuleCat.{u} D)}
    (x : (homologyFunctor (ModuleCat.{u} D) n).obj K) :
    ∃ (f : (singleFunctor _ n).obj (ModuleCat.of D D) ⟶ K) (u : _),
      ((homologyFunctor (ModuleCat.{u} D) n).map f).hom u = x := by
  let H := homologyFunctor (ModuleCat.{u} D) n
  let L := Q.objPreimage K
  let e : Q.obj L ≅ K := Q.objObjPreimageIso K
  let h := homologyFunctorFactors (ModuleCat.{u} D) n
  let P := (HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj (ModuleCat.of D D)
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).1 inferInstance
    ((H.map e.inv ≫ h.hom.app L).hom x)
  let g : P ⟶ L := HomologicalComplex.mkHomFromSingle
    (ModuleCat.ofHom (LinearMap.toSpanSingleton D _ z) ≫ L.iCycles n) fun k _ => by simp
  have hg : HomologicalComplex.cyclesMap g n =
      (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n (ModuleCat.of D D)).hom ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton D _ z) := by
    rw [← cancel_mono (L.iCycles n), HomologicalComplex.cyclesMap_i, Category.assoc]
    simp [g, P, HomologicalComplex.singleObjCyclesSelfIso_hom, HomologicalComplex.mkHomFromSingle_f]
  let c := HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n (ModuleCat.of D D)
  have h₁ : ModuleCat.ofHom (LinearMap.toSpanSingleton D _ z) ≫ L.homologyπ n =
      c.inv ≫ P.homologyπ n ≫ HomologicalComplex.homologyMap g n := by
    rw [HomologicalComplex.homologyπ_naturality, hg, Category.assoc, Iso.inv_hom_id_assoc]
  let y := (P.homologyπ n).hom (c.inv.hom (1 : D))
  have h₂ : (HomologicalComplex.homologyMap g n).hom y = (L.homologyπ n).hom z :=
    (ConcreteCategory.congr_hom h₁ (1 : D)).symm.trans (congrArg (L.homologyπ n).hom (one_smul D z))
  have h₃ : H.map e.inv ≫ H.map e.hom = 𝟙 _ := by rw [← H.map_comp, e.inv_hom_id, H.map_id]
  refine ⟨Q.map g ≫ e.hom, (h.inv.app P).hom y, (congrArg (fun f => f.hom ((h.inv.app P).hom y))
    (H.map_comp (Q.map g) e.hom)).trans (Eq.trans (congrArg (H.map e.hom).hom ?_)
      (ConcreteCategory.congr_hom h₃ x))⟩
  refine (ConcreteCategory.congr_hom (h.inv.naturality g) y).symm.trans
    ((congrArg (h.inv.app L).hom (h₂.trans hz)).trans ?_)
  exact ConcreteCategory.congr_hom (h.hom_inv_id_app L) ((H.map e.inv).hom x)

variable {k : Type u} [Field k] [Algebra k D] {C : Type v} [Category.{w} C] [Preadditive C]
  [Linear k C]

open StatementNotions.WebsterWilliamson in
/-- Cohomology after the inverse of an equivalence is linear, if the equivalence is linear on maps
out of the translates of the free module. -/
theorem linear_inv_comp_homologyFunctor {E : DerivedCategory (ModuleCat.{u} D) ⥤ C}
    [E.IsEquivalence] (h : ∀ {n : ℤ} {K : DerivedCategory (ModuleCat.{u} D)}
      (f : (singleFunctor _ n).obj (ModuleCat.of D D) ⟶ K) (a : k),
        E.map (a • f) = E.map f ≫ (a • 𝟙 _)) (n : ℤ) : (E.inv ⋙ homologyFunctor (ModuleCat.{u} D) n).Linear k := by
  have := linear_homologyFunctor (R := k) (C := ModuleCat.{u} D) n
  rw [Functor.linear_iff]
  intro Y a
  let H := homologyFunctor (ModuleCat.{u} D) n
  let t := E.inv.map (a • 𝟙 Y)
  have ht : E.map t = a • 𝟙 _ := by
    let ε : E.inv ⋙ E ≅ 𝟭 C := E.asEquivalence.counitIso
    refine (cancel_mono (ε.hom.app Y)).1 ((ε.hom.naturality (a • 𝟙 Y)).trans ?_)
    simp [ε]
  ext x
  obtain ⟨g, u, rfl⟩ := exists_homologyFunctor_map_eq x
  have hg : g ≫ t = a • g := E.map_injective (by
    rw [E.map_comp, ht, h])
  have h' : H.map g ≫ H.map t = a • H.map g := by rw [← H.map_comp, hg, H.map_smul]
  exact ConcreteCategory.congr_hom h' u

end DerivedCategory

end
