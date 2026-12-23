/-
Pullbacks of cyclic subquotients.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackFree
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackSections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientCyclic
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Pullbacks of cyclic subquotients

Pulling back sections pairs the sheaf of a subquotient with the bimodule of a morphism.  If the
subquotient is cyclic over every open and the morphism has free functions, this makes the derived
pullback of the sheaf that of the pulled back subquotient, in degree zero.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.Subquotient.pullbackPairing`
* `AlgebraicGeometry.GradedRingDiagram.Subquotient.nonempty_derivedPullback_iso`
-/

open CategoryTheory CategoryTheory.Linear Matrix

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.Subquotient

open CategoryTheory.Linear.RightModule

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} (φ : Map X Y) {ι : Type} (S : Y.Subquotient ι)

theorem pullback_section_mem {A : Y.Site} {B : X.Site} (h : A.pos ≤ φ.base B.pos)
    {v : ι → Y.ring A.pos} (hv : v ∈ S.weightPart A) {y : X.ring B.pos}
    (hy : y ∈ φ.homTo A B) :
    y • (φ.app B.pos ∘ (Y.res h ∘ v)) ∈ (S.pullbackSpan φ).weightPart B :=
  ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, S.res_num h v hv.1, rfl⟩), fun i => by
    rw [show B.wt - (S.pullbackSpan φ).exp i = (B.wt - A.wt) + (A.wt - S.exp i) by
      show B.wt - S.exp i = _
      ring]
    exact mul_mem_piece hy.1 (φ.app_mem_piece (res_mem_piece h (hv.2 i)))⟩

/-- A section pulled back and multiplied by a function. -/
def pullSection {A : Y.Site} {B : X.Site} (h : A.pos ≤ φ.base B.pos) :
    S.weightPart A →ₗ[ℂ] φ.homTo A B →ₗ[ℂ] (S.pullbackSpan φ).weightPart B :=
  LinearMap.mk₂ ℂ (fun v y => ⟨y.1 • (φ.app B.pos ∘ (Y.res h ∘ v.1)),
      pullback_section_mem φ S h v.2 y.2⟩)
    (fun v v' y => Subtype.ext (funext fun i => by simp [mul_add]))
    (fun c v y => Subtype.ext (funext fun i => by simp))
    (fun v y y' => Subtype.ext (funext fun i => by simp [add_mul]))
    fun c v y => Subtype.ext (funext fun i => by simp)

open scoped Classical in
/-- The value of the pairing. -/
def pullValueAt (A : Y.Site) (B : X.Site) :
    S.toModule.obj.obj A →ₗ[ℂ] φ.homTo A B →ₗ[ℂ] (S.pullbackSpan φ).toModule.obj.obj B :=
  if h : A.pos ≤ φ.base B.pos then
    Submodule.liftQ (S.weightZero A)
      ((pullSection φ S h).compr₂ ((S.pullbackSpan φ).weightZero B).mkQ)
      fun v hv => LinearMap.ext fun y =>
        (Submodule.Quotient.mk_eq_zero ((S.pullbackSpan φ).weightZero B)
          (x := pullSection φ S h v y)).2
          (show y.1 • (φ.app B.pos ∘ (Y.res h ∘ v.1)) ∈ (S.pullbackSpan φ).den B.pos from
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, S.res_den h v.1 hv, rfl⟩))
  else 0

theorem pullValueAt_mk {A : Y.Site} {B : X.Site} (h : A.pos ≤ φ.base B.pos) (v : S.weightPart A)
    (y : φ.homTo A B) :
    pullValueAt φ S A B (Submodule.Quotient.mk v) y =
      Submodule.Quotient.mk ⟨y.1 • (φ.app B.pos ∘ (Y.res h ∘ v.1)),
        pullback_section_mem φ S h v.2 y.2⟩ := by
  exact LinearMap.congr_fun (LinearMap.congr_fun (show pullValueAt φ S A B = _ from dif_pos h)
    (Submodule.Quotient.mk v)) y

/-- **The pairing of a subquotient with the bimodule of a morphism.** -/
def pullbackPairing : Pairing φ.bimodule S.toModule (S.pullbackSpan φ).toModule where
  app := pullValueAt φ S
  naturality A {B B'} g x y := by
    change φ.homTo A B at y
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    by_cases hA : A.pos ≤ φ.base B.pos
    swap
    · obtain rfl : y = 0 := Subtype.ext (y.2.2 hA)
      exact ((congrArg (pullValueAt φ S A B' _) (map_zero _)).trans (map_zero _)).trans
        ((congrArg _ (map_zero (pullValueAt φ S A B _))).trans (map_zero _)).symm
    by_cases hB : B.pos ≤ B'.pos
    swap
    · obtain rfl : g = 0 := Subtype.ext (g.2.2 hB)
      rw [Functor.map_zero, Functor.map_zero]
      exact map_zero (pullValueAt φ S A B' _)
    refine (pullValueAt_mk φ S (hA.trans (φ.base_monotone hB)) v _).trans ?_
    refine Eq.trans ?_ (congrArg ((S.pullbackSpan φ).toModule.obj.map g)
      (pullValueAt_mk φ S hA v y)).symm
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    show Map.resMul g y.1 • _ = act g (y.1 • (φ.app B.pos ∘ (Y.res hA ∘ v.1)))
    rw [act_of_le g hB, Map.resMul_apply g hB]
    funext i
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, φ.natural, Y.res_trans]
    ring
  balanced {A' A} f B x y := by
    change φ.homTo A B at y
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    by_cases hA : A.pos ≤ φ.base B.pos
    swap
    · obtain rfl : y = 0 := Subtype.ext (y.2.2 hA)
      exact (map_zero _).trans ((congrArg _ (map_zero _)).trans (map_zero _)).symm
    by_cases h : A'.pos ≤ A.pos
    swap
    · obtain rfl : f = 0 := Subtype.ext (f.2.2 h)
      rw [Functor.map_zero]
      refine (LinearMap.congr_fun (map_zero (pullValueAt φ S A B)) y).trans (Eq.symm ?_)
      refine (congrArg (pullValueAt φ S A' B _) (Subtype.ext ?_)).trans (map_zero _)
      show φ.pullFun (0 : A' ⟶ A) B.pos * y.1 = 0
      rw [φ.pullFun_of_le _ hA]
      show φ.app _ (Y.res hA 0) * y.1 = 0
      rw [map_zero, map_zero, zero_mul]
    refine (pullValueAt_mk φ S hA _ y).trans ?_
    refine Eq.trans ?_ (pullValueAt_mk φ S (h.trans hA) v _).symm
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    show y.1 • (φ.app B.pos ∘ (Y.res hA ∘ act f v.1)) =
      (φ.pullFun f B.pos * y.1) • (φ.app B.pos ∘ (Y.res (h.trans hA) ∘ v.1))
    rw [φ.pullFun_of_le f hA, act_of_le f h]
    funext i
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, Y.res_trans]
    ring

variable [Fintype ι]

/-- **The derived pullback of a cyclic subquotient along free functions** is the pullback. -/
theorem nonempty_derivedPullback_iso [φ.HasFreeFunctions]
    (hS : ∀ U : P, ∃ (g c : ι → Y.ring (φ.base U)) (η : ℤ) (I : Ideal (Y.ring (φ.base U))),
      S.IsCyclicBy (φ.base U) g c η I) :
    Nonempty ((derivedPullback φ).obj
        ((DerivedCategory.singleFunctor Y.Modules 0).obj S.toModule) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj (S.pullbackSpan φ).toModule) := by
  choose g c η I h using hS
  have hex : ∀ i : ℤ, i ≠ 0 → ((bar φ.bimodule).obj S.toModule).ExactAt i :=
    fun i hi => RightModule.exactAt_bar φ.bimodule S.toModule hi
  let L := (S.pullbackSpan φ).toModule
  let β := pullbackPairing φ S
  let e (U : P) := ((h U).pullback φ).totEquiv
  have hfin : ∀ U, Module.Finite (X.ring U) (Tot L U) := fun U =>
    Module.Finite.equiv (e U).symm
  have hiso : ∀ U, Nonempty ((ModuleCat.extendScalars (φ.app U).toRingHom).obj
      ((totFunctor (φ.base U)).obj S.toModule) ≅ (totFunctor U).obj L) := fun U => by
    let := (φ.app U).toRingHom.toAlgebra
    exact ⟨(ModuleCat.extendScalars (φ.app U).toRingHom).mapIso
        (h U).totEquiv.toModuleIso ≪≫
      (show (ModuleCat.extendScalars (φ.app U).toRingHom).obj
          (ModuleCat.of (Y.ring (φ.base U)) (Y.ring (φ.base U) ⧸ I U)) ≅
          ModuleCat.of (X.ring U) (X.ring U ⧸ (I U).map (φ.app U).toRingHom) from
        ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot (X.ring U)
          (I U)).toLinearEquiv.symm).toModuleIso) ≪≫ (e U).symm.toModuleIso⟩
  have hsurj : ∀ U, Function.Surjective (totMap U β.descTensor) := fun U => by
    let A : Y.Site := ⟨φ.base U, η U⟩
    let B : X.Site := ⟨U, η U⟩
    let v : S.weightPart A := ⟨g U, (h U).mem_num, (h U).isHomogeneous⟩
    let z := ((tensorProj φ.bimodule).app S.toModule).hom.app B
      (incl (fun A => φ.bimodule.obj (Opposite.op A)) S.toModule A B
        (Submodule.Quotient.mk v ⊗ₜ BarOpen.one φ U (η U)))
    have hz : β.descTensor.hom.app B z =
        pullValueAt φ S A B (Submodule.Quotient.mk v) (BarOpen.one φ U (η U)) :=
      (congr($(β.tensorProj_descTensor).hom.app B _)).trans (β.desc_app_incl A B _ _)
    have h1 : e U (totMap U β.descTensor (totOf _ U (η U) z)) = 1 := by
      refine (congrArg (e U) (show totMap U β.descTensor (totOf _ U (η U) z) =
        totOf L U (η U) (β.descTensor.hom.app B z) from totMapLin_totOf _ _ _)).trans ?_
      rw [hz, pullValueAt_mk φ S (A := A) (B := B) le_rfl]
      refine (((h U).pullback φ).totEquiv_totOf _ _).trans ?_
      refine (congrArg (Ideal.Quotient.mk _) ?_).trans (map_one _)
      show (φ.app U ∘ c U) ⬝ᵥ ((1 : X.ring U) • (φ.app U ∘ (Y.res le_rfl ∘ g U))) = 1
      rw [one_smul, show Y.res le_rfl ∘ g U = g U from funext fun i => Y.res_self _ _]
      exact ((φ.app U).toRingHom.map_dotProduct (c U) (g U)).symm.trans
        (by rw [(h U).dot_eq_one]; exact map_one _)
    intro w
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (e U w)
    refine ⟨r • totOf _ U (η U) z, (e U).injective ?_⟩
    rw [map_smul, map_smul, h1, ← hr]
    exact (Algebra.smul_def r 1).trans (mul_one _)
  have := isIso_descTensor_of_surjective φ hex β hfin hiso hsurj
  exact ⟨derivedSingleTensorIso φ.bimodule S.toModule hex ≪≫
    (DerivedCategory.singleFunctor X.Modules 0).mapIso (asIso β.descTensor)⟩

end AlgebraicGeometry.GradedRingDiagram.Subquotient

end
