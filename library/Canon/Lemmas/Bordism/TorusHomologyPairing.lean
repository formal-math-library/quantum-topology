/-
Poincaré duality and the first integral homology of the flat torus of dimension two.
-/
import Canon.Lemmas.Bordism.PoincareDualityMap
import Canon.Lemmas.LinearAlgebra.LagrangianTransport
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.Manifold.TorusCap
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Manifold.TorusFirstCohomology
import Mathlib.RingTheory.OrzechProperty

/-!
# Poincaré duality in degree one on the torus

The first integral homology of the torus `ℝ² / ℤ²` is spanned by the classes of two loops, by
the Hurewicz theorem, and the Poincaré duality map from its first integral cohomology is
bijective.

## Main results

* `Manifold.FlatTorus.span_loopClass_eq_top`: the classes of the loops along the two sides of
  the unit square span the first integral homology of the torus.
* `Manifold.FlatTorus.isPoincareDual_dualEquiv`: Poincaré duality in degree one on the torus.
-/

open CategoryTheory AlgebraicTopology

namespace Manifold.FlatTorus

/-- The identification of the coefficient module of integral singular homology with the
integers. -/
noncomputable abbrev coeffEquiv : (ModuleCat.of ℤ (ULift.{0} ℤ) : ModuleCat.{0} ℤ) ≃ₗ[ℤ] ℤ :=
  ULift.moduleEquiv

/-- A first homology class of the torus read in the product of two circles and back is
itself. -/
theorem map_ofProd_map_toProd_homology
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ofProd)).hom
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom toProd)).hom y) = y := by
  have h0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom toProd) ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ofProd) = 𝟙 _ := by
    rw [← Functor.map_comp, ← TopCat.ofHom_comp, ofProd_comp_toProd]
    exact CategoryTheory.Functor.map_id _ _
  exact congrArg (fun g => g.hom y) h0

end Manifold.FlatTorus

namespace Manifold.FlatTorus

/-- The class of a loop of the product of two circles, in the first homology of the torus. -/
noncomputable def loopClassHom : Additive (FundamentalGroup TorusCup.Torus TorusCup.base) →+
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2)) :=
  ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ofProd)).hom.toAddMonoidHom).comp
      (Hurewicz.loopClass coeffEquiv TorusCup.base)

/-- Every first homology class of the torus is the class of a loop: the Hurewicz theorem. -/
theorem loopClassHom_surjective : Function.Surjective loopClassHom := by
  intro y
  obtain ⟨p, hp⟩ := Hurewicz.loopClass_surjective coeffEquiv TorusCup.base
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom toProd)).hom y)
  refine ⟨p, ?_⟩
  refine Eq.trans ?_ (map_ofProd_map_toProd_homology y)
  exact congrArg _ hp

/-- The classes of the loops along the two sides of the unit square span the first integral
homology of the torus. -/
theorem span_loopClass_eq_top :
    Submodule.span ℤ {loopClassHom TorusCup.loopOne, loopClassHom TorusCup.loopTwo} = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨p, rfl⟩ := loopClassHom_surjective y
  have hp := TorusCup.eq_zsmul_loopOne_add_zsmul_loopTwo p
  have h2 : loopClassHom p = TorusCup.windOne p • loopClassHom TorusCup.loopOne +
      TorusCup.windTwo p • loopClassHom TorusCup.loopTwo := by
    conv_lhs => rw [hp]
    rw [map_add, map_zsmul, map_zsmul]
  rw [h2]
  have h3 : loopClassHom TorusCup.loopOne ∈ Submodule.span ℤ
      {loopClassHom TorusCup.loopOne, loopClassHom TorusCup.loopTwo} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have h4 : loopClassHom TorusCup.loopTwo ∈ Submodule.span ℤ
      {loopClassHom TorusCup.loopOne, loopClassHom TorusCup.loopTwo} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  exact add_mem (zsmul_mem h3 _) (zsmul_mem h4 _)

end Manifold.FlatTorus

namespace Manifold.FlatTorus

/-- The Poincaré duality map of the torus `ℝ² / ℤ²` in degree one. -/
noncomputable def dualMap : singularCohomologyB ℤ (FlatTorus 2) ℤ 1 →ₗ[ℤ]
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))) :=
  BordismB.flatTorus.poincareDualMap (q := 1) (p := 1)

/-- On the torus, the value of a class `a` on the Poincaré dual of a class `b` is the period
form of `a` and `b`. -/
theorem kronecker_dualMap (a b : singularCohomologyB ℤ (FlatTorus 2) ℤ 1) :
    singularCohomologyB.kronecker ℤ (FlatTorus 2) ℤ 1 a (dualMap b) = periodForm ℤ a b :=
  BordismB.ClosedOrientedManifold.IsCupPairing.kronecker_poincareDualMap (M := BordismB.flatTorus)
    (q := 1) (p := 1) (BordismB.isIntersectionForm_flatTorus_periodForm ℤ) a b

/-- On the torus, the value of the first winding class on the Poincaré dual of a class `b` is
the second period of `b`. -/
theorem kronecker_windingClassOne_dualMap (b : singularCohomologyB ℤ (FlatTorus 2) ℤ 1) :
    singularCohomologyB.kronecker ℤ (FlatTorus 2) ℤ 1 (windingClassOne ℤ) (dualMap b) =
      periodTwo ℤ b :=
  (kronecker_dualMap _ b).trans (periodForm_windingClassOne ℤ b)

/-- On the torus, the value of the second winding class on the Poincaré dual of a class `b` is
minus the first period of `b`. -/
theorem kronecker_windingClassTwo_dualMap (b : singularCohomologyB ℤ (FlatTorus 2) ℤ 1) :
    singularCohomologyB.kronecker ℤ (FlatTorus 2) ℤ 1 (windingClassTwo ℤ) (dualMap b) =
      -periodOne ℤ b := by
  rw [kronecker_dualMap, periodForm_apply, periodOne_windingClassTwo, periodTwo_windingClassTwo]
  ring

/-- Poincaré duality in degree one on the torus is injective. -/
theorem dualMap_injective : Function.Injective dualMap := by
  refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
  have h1 := kronecker_windingClassOne_dualMap b
  have h2 := kronecker_windingClassTwo_dualMap b
  rw [hb, map_zero] at h1 h2
  have hp1 : periodOne ℤ b = 0 := neg_eq_zero.1 h2.symm
  have hp2 : periodTwo ℤ b = 0 := h1.symm
  calc b = periodOne ℤ b • windingClassOne ℤ + periodTwo ℤ b • windingClassTwo ℤ :=
        eq_periodOne_smul_add_periodTwo_smul ℤ b
    _ = (0 : ℤ) • windingClassOne ℤ + (0 : ℤ) • windingClassTwo ℤ := by rw [hp1, hp2]
    _ = 0 := by rw [zero_smul, zero_smul, add_zero]

/-- The values of the two winding classes on a first homology class of the torus. -/
noncomputable def windingValues :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))) →ₗ[ℤ] ℤ × ℤ :=
  (singularCohomologyB.kronecker ℤ (FlatTorus 2) ℤ 1 (windingClassOne ℤ)).prod
    (singularCohomologyB.kronecker ℤ (FlatTorus 2) ℤ 1 (windingClassTwo ℤ))

/-- The combination of the classes of the loops along the two sides of the unit square with
given coefficients. -/
noncomputable def loopCombination : ℤ × ℤ →ₗ[ℤ]
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))) :=
  (LinearMap.toSpanSingleton ℤ _ (loopClassHom TorusCup.loopOne)).coprod
    (LinearMap.toSpanSingleton ℤ _ (loopClassHom TorusCup.loopTwo))

/-- Every first homology class of the torus is a combination of the classes of the two loops. -/
theorem loopCombination_surjective : Function.Surjective loopCombination := by
  intro y
  have hy : y ∈ Submodule.span ℤ
      {loopClassHom TorusCup.loopOne, loopClassHom TorusCup.loopTwo} := by
    rw [span_loopClass_eq_top]
    exact Submodule.mem_top
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hy
  refine ⟨(a, b), ?_⟩
  rw [← hab]
  simp [loopCombination]

/-- The values of the winding classes on the Poincaré dual of the class
`s • y - t • x`, for the winding classes `x` and `y`, are `s` and `t`. -/
theorem windingValues_dualMap (s t : ℤ) :
    windingValues (dualMap (s • windingClassTwo ℤ - t • windingClassOne ℤ)) = (s, t) := by
  refine Prod.ext ?_ ?_
  · change singularCohomologyB.kronecker ℤ (FlatTorus 2) ℤ 1 (windingClassOne ℤ) (dualMap _) = s
    rw [kronecker_windingClassOne_dualMap, map_sub, map_smul, map_smul,
      periodTwo_windingClassTwo, periodTwo_windingClassOne]
    simp
  · change singularCohomologyB.kronecker ℤ (FlatTorus 2) ℤ 1 (windingClassTwo ℤ) (dualMap _) = t
    rw [kronecker_windingClassTwo_dualMap, map_sub, map_smul, map_smul,
      periodOne_windingClassTwo, periodOne_windingClassOne]
    simp

/-- **The winding classes detect the first homology of the torus**: a first integral homology
class of the torus is determined by the values of the two winding classes on it. -/
theorem windingValues_injective : Function.Injective windingValues := by
  have hsurj : Function.Surjective (windingValues ∘ₗ loopCombination) := by
    rw [LinearMap.coe_comp]
    exact Function.Surjective.comp (fun c => ⟨_, windingValues_dualMap c.1 c.2⟩)
      loopCombination_surjective
  have hinj := OrzechProperty.injective_of_surjective_endomorphism _ hsurj
  intro y y' h
  obtain ⟨c, rfl⟩ := loopCombination_surjective y
  obtain ⟨c', rfl⟩ := loopCombination_surjective y'
  have h' : (windingValues ∘ₗ loopCombination) c = (windingValues ∘ₗ loopCombination) c' := h
  exact congrArg _ (hinj h')

/-- Poincaré duality in degree one on the torus is surjective. -/
theorem dualMap_surjective : Function.Surjective dualMap := fun y =>
  ⟨_, windingValues_injective (windingValues_dualMap (windingValues y).1 (windingValues y).2)⟩

/-- **Poincaré duality in degree one on the torus**: the Poincaré duality map from the first
integral cohomology of the torus `ℝ² / ℤ²` to its first integral homology is bijective. -/
theorem dualMap_bijective : Function.Bijective dualMap :=
  ⟨dualMap_injective, dualMap_surjective⟩

/-- The class in the first integral homology of the torus of the lower side of the unit
square: the circle in the first direction. -/
noncomputable def circleOne : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2)) :=
  cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 2)) 1
    ((singularChainLinearEquivFinsupp ℤ (FlatTorus 2) 1).symm
      (affineChain (projMap 2) ![pt 0 0, pt 1 0]))

/-- The class in the first integral homology of the torus of the left side of the unit square:
the circle in the second direction. -/
noncomputable def circleTwo : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2)) :=
  cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 2)) 1
    ((singularChainLinearEquivFinsupp ℤ (FlatTorus 2) 1).symm
      (affineChain (projMap 2) ![pt 0 0, pt 0 1]))

/-- The Poincaré dual of the second winding class of the torus is the class of the circle in
the first direction. -/
theorem dualMap_windingClassTwo : dualMap (windingClassTwo ℤ) = circleOne := by
  have h := (BordismB.ClosedOrientedManifold.isPoincareDual_mk_iff (q := 1) (p := 1)
    (M := BordismB.flatTorus) (windingCocycleTwo ℤ) isFundamentalCycle_fundamentalCycle).1
      (BordismB.ClosedOrientedManifold.isPoincareDual_poincareDualMap _)
  exact h.trans (congrArg (fun c => cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 2)) 1
    ((singularChainLinearEquivFinsupp ℤ (FlatTorus 2) 1).symm c))
      capChain_windingCocycleTwo_fundamentalCycle)

/-- The left side of the unit square is a cycle of the torus. -/
theorem singularChainBoundary_leftSide :
    singularChainBoundary (FlatTorus 2) 1 (affineChain (projMap 2) ![pt 0 0, pt 0 1]) = 0 := by
  have h := BordismB.ClosedOrientedManifold.singularChainBoundary_capChain_cocycle (q := 1)
    (p := 1) (M := BordismB.flatTorus) (windingCocycleOne ℤ) isFundamentalCycle_fundamentalCycle
  have h' : singularChainBoundary (FlatTorus 2) 1
      (-affineChain (projMap 2) ![pt 0 0, pt 0 1]) = 0 :=
    (congrArg (singularChainBoundary (FlatTorus 2) 1)
      capChain_windingCocycleOne_fundamentalCycle.symm).trans h
  rw [map_neg, neg_eq_zero] at h'
  exact h'

/-- The Poincaré dual of the first winding class of the torus is minus the class of the circle
in the second direction. -/
theorem dualMap_windingClassOne : dualMap (windingClassOne ℤ) = -circleTwo := by
  have h := (BordismB.ClosedOrientedManifold.isPoincareDual_mk_iff (q := 1) (p := 1)
    (M := BordismB.flatTorus) (windingCocycleOne ℤ) isFundamentalCycle_fundamentalCycle).1
      (BordismB.ClosedOrientedManifold.isPoincareDual_poincareDualMap _)
  refine h.trans ((congrArg (fun c => cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 2)) 1
    ((singularChainLinearEquivFinsupp ℤ (FlatTorus 2) 1).symm c))
      capChain_windingCocycleOne_fundamentalCycle).trans ?_)
  rw [map_neg]
  exact cycleClass_neg ℤ 1 _
    (isCycle_singularChainLinearEquivFinsupp_symm _ singularChainBoundary_leftSide)

/-- Poincaré duality of the torus `ℝ² / ℤ²` in degree one, as an isomorphism of its first
integral cohomology with its first integral homology. -/
noncomputable def dualEquiv : singularCohomologyB ℤ (FlatTorus 2) ℤ 1 ≃ₗ[ℤ]
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))) :=
  LinearEquiv.ofBijective dualMap dualMap_bijective

/-- The Poincaré duality isomorphism of the torus is the Poincaré duality map. -/
theorem dualEquiv_apply (γ : singularCohomologyB ℤ (FlatTorus 2) ℤ 1) :
    dualEquiv γ = dualMap γ :=
  rfl

/-- The Poincaré duality isomorphism of the torus sends every class to its Poincaré dual. -/
theorem isPoincareDual_dualEquiv (γ : singularCohomologyB ℤ (FlatTorus 2) ℤ 1) :
    BordismB.ClosedOrientedManifold.IsPoincareDual (q := 1) (p := 1) BordismB.flatTorus γ
      (dualEquiv γ) :=
  BordismB.ClosedOrientedManifold.isPoincareDual_poincareDualMap (M := BordismB.flatTorus)
    (q := 1) (p := 1) γ

/-- The form on the first integral homology of the torus carried by Poincaré duality from the
period form on its first cohomology: the intersection pairing of the torus. -/
noncomputable def homologyForm : LinearMap.BilinForm ℤ
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))) :=
  (periodForm ℤ).compl₁₂ (dualEquiv.symm : _ →ₗ[ℤ] singularCohomologyB ℤ (FlatTorus 2) ℤ 1)
    (dualEquiv.symm : _ →ₗ[ℤ] singularCohomologyB ℤ (FlatTorus 2) ℤ 1)

/-- The form on homology, on two Poincaré duals, is the period form. -/
theorem homologyForm_dualMap (a b : singularCohomologyB ℤ (FlatTorus 2) ℤ 1) :
    homologyForm (dualMap a) (dualMap b) = periodForm ℤ a b := by
  change periodForm ℤ (dualEquiv.symm (dualEquiv a)) (dualEquiv.symm (dualEquiv b)) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The form on the first homology of the torus vanishes on the diagonal. -/
theorem homologyForm_self (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))) : homologyForm x x = 0 :=
  periodForm_self ℤ _

/-- The circle in the first direction and the circle in the second direction of the torus have
the intersection number `1`. -/
theorem homologyForm_circleOne_circleTwo : homologyForm circleOne circleTwo = 1 := by
  have h2 : circleTwo = dualMap (-windingClassOne ℤ) := by
    rw [map_neg, dualMap_windingClassOne, neg_neg]
  rw [← dualMap_windingClassTwo, h2, homologyForm_dualMap, map_neg,
    periodForm_windingClassTwo_windingClassOne, neg_neg]

/-- The circle in the second direction and the circle in the first direction of the torus have
the intersection number `-1`. -/
theorem homologyForm_circleTwo_circleOne : homologyForm circleTwo circleOne = -1 := by
  have h2 : circleTwo = dualMap (-windingClassOne ℤ) := by
    rw [map_neg, dualMap_windingClassOne, neg_neg]
  rw [← dualMap_windingClassTwo, h2, homologyForm_dualMap, map_neg, LinearMap.neg_apply,
    periodForm_windingClassOne_windingClassTwo]

/-- The form on homology, on the images of two classes under the Poincaré duality isomorphism,
is the period form. -/
theorem homologyForm_dualEquiv (a b : singularCohomologyB ℤ (FlatTorus 2) ℤ 1) :
    homologyForm (dualEquiv a) (dualEquiv b) = periodForm ℤ a b :=
  homologyForm_dualMap a b

/-- **Lagrangian subgroups of the homology and of the cohomology of the torus correspond under
Poincaré duality**: the Poincaré dual of a subgroup `L` of the first cohomology is Lagrangian
for the intersection pairing of the first homology if and only if `L` is Lagrangian for the
period form. -/
theorem isLagrangianB_homologyForm_map_dualEquiv_iff
    (L : Submodule ℤ (singularCohomologyB ℤ (FlatTorus 2) ℤ 1)) :
    homologyForm.IsLagrangianB (L.map (dualEquiv : _ →ₗ[ℤ] _)) ↔
      (periodForm ℤ).IsLagrangianB L :=
  LinearMap.BilinForm.isLagrangianB_map_equiv_iff dualEquiv homologyForm_dualEquiv L

/-- The Poincaré dual of the subgroup spanned by the second winding class of the torus is the
subgroup of the first homology spanned by the class of the circle in the first direction. -/
theorem map_dualEquiv_span_windingClassTwo :
    (Submodule.span ℤ {windingClassTwo ℤ}).map (dualEquiv : _ →ₗ[ℤ] _) =
      Submodule.span ℤ {circleOne} := by
  rw [Submodule.map_span, Set.image_singleton]
  exact congrArg (fun x => Submodule.span ℤ {x}) dualMap_windingClassTwo

end Manifold.FlatTorus
