/-
Pullback along morphisms that identify the rings of functions.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Pullback
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Representable

/-!
# Pullback along morphisms that identify the rings of functions

If the pullback of functions of an equivariant morphism `φ : X ⟶ Y` is bijective at every open,
as for a reindexing isomorphism, opens and weights of `X` map to those of `Y` linearly and the
derived pullback along `φ` is restriction along this functor.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.Map.siteFunctor`
* `AlgebraicGeometry.GradedRingDiagram.derivedPullbackIsoRestrict`
-/

open CategoryTheory CategoryTheory.Linear LaurentPolynomial LaurentCoaction

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

namespace Map

variable (φ : Map X Y) (hφ : ∀ U, Function.Bijective (φ.app U))

include hφ in
theorem mem_piece_of_app_mem {U : P} {f : Y.ring (φ.base U)} {d : ℤ}
    (hf : φ.app U f ∈ X.piece U d) : f ∈ Y.piece (φ.base U) d := by
  refine (mem_piece _).2 (LaurentPolynomial.ext fun e => (hφ U).1 ?_)
  refine (coeff_eval₂_C_comp (φ.app U).toRingHom _ e).symm.trans ?_
  rw [← φ.equivariant, (mem_piece _).1 hf, coeff_C_mul_T, coeff_C_mul_T]
  split_ifs
  · rfl
  · exact (map_zero _).symm

/-- The pullback of functions as an equivalence. -/
def appEquiv (U : P) : Y.ring (φ.base U) ≃ₐ[ℂ] X.ring U :=
  AlgEquiv.ofBijective (φ.app U) (hφ U)

theorem appEquiv_symm_mem {A B : X.Site} (f : A ⟶ B) :
    (φ.appEquiv hφ B.pos).symm f.1 ∈
      Site.homSubmodule (X := Y) ⟨φ.base A.pos, A.wt⟩ ⟨φ.base B.pos, B.wt⟩ := by
  refine ⟨φ.mem_piece_of_app_mem hφ ?_, fun h => ?_⟩
  · show φ.appEquiv hφ B.pos _ ∈ _
    rw [AlgEquiv.apply_symm_apply]
    exact f.2.1
  · rw [f.2.2 fun h' => h (φ.base_monotone h'), map_zero]

/-- The functor of opens and weights. -/
def siteFunctor : X.Site ⥤ Y.Site where
  obj B := ⟨φ.base B.pos, B.wt⟩
  map {A B} f := ⟨(φ.appEquiv hφ B.pos).symm f.1, φ.appEquiv_symm_mem hφ f⟩
  map_id A := Subtype.ext (map_one (φ.appEquiv hφ A.pos).symm)
  map_comp {A B D} f g := Subtype.ext <| (hφ D.pos).1 <| by
    show φ.appEquiv hφ D.pos _ = φ.app D.pos
      (Site.compVal (X := Y) ⟨φ.base A.pos, A.wt⟩ (B := ⟨φ.base B.pos, B.wt⟩)
        (D := ⟨φ.base D.pos, D.wt⟩) ((φ.appEquiv hφ B.pos).symm f.1)
        ((φ.appEquiv hφ D.pos).symm g.1))
    rw [AlgEquiv.apply_symm_apply]
    by_cases h : B.pos ≤ D.pos
    · rw [show (f ≫ g).1 = X.res h f.1 * g.1 from Site.compVal_eq f.2.2 _ h,
        Site.compVal_eq (φ.appEquiv_symm_mem hφ f).2 _ (φ.base_monotone h), map_mul,
        ← φ.natural h]
      exact congrArg₂ (fun a b => X.res h a * b) ((φ.appEquiv hφ _).apply_symm_apply f.1).symm
        ((φ.appEquiv hφ _).apply_symm_apply g.1).symm
    · rw [show g = 0 from Subtype.ext (g.2.2 h), Limits.comp_zero]
      show (0 : X.ring D.pos) = φ.app D.pos
        (Site.compVal (X := Y) ⟨φ.base A.pos, A.wt⟩ (B := ⟨φ.base B.pos, B.wt⟩)
          (D := ⟨φ.base D.pos, D.wt⟩) ((φ.appEquiv hφ B.pos).symm f.1)
          ((φ.appEquiv hφ D.pos).symm 0))
      simp [Site.compVal]

instance : (φ.siteFunctor hφ).Additive where
  map_add := Subtype.ext (map_add _ _ _)

instance : (φ.siteFunctor hφ).Linear ℂ where
  map_smul _ _ := Subtype.ext (map_smul _ _ _)

theorem siteFunctor_map_app {A B : X.Site} (f : A ⟶ B) :
    φ.app B.pos ((φ.siteFunctor hφ).map f).1 = f.1 :=
  (φ.appEquiv hφ B.pos).apply_symm_apply f.1

/-- The values of the bimodule are the morphisms to the image. -/
def bimoduleValueEquiv (A : Y.Site) (B : X.Site) :
    (A ⟶ (⟨φ.base B.pos, B.wt⟩ : Y.Site)) ≃ₗ[ℂ] (φ.bimodule.obj (Opposite.op A)).obj.obj B where
  toFun f := ⟨φ.app B.pos f.1, φ.app_mem_piece f.2.1, fun h => by rw [f.2.2 h, map_zero]⟩
  invFun y := ⟨(φ.appEquiv hφ B.pos).symm y.1,
    φ.mem_piece_of_app_mem hφ (by
      show φ.appEquiv hφ B.pos _ ∈ _
      rw [AlgEquiv.apply_symm_apply]
      exact y.2.1),
    fun h => by rw [y.2.2 h, map_zero]⟩
  left_inv f := Subtype.ext ((φ.appEquiv hφ B.pos).symm_apply_apply f.1)
  right_inv y := Subtype.ext ((φ.appEquiv hφ B.pos).apply_symm_apply y.1)
  map_add' f g := Subtype.ext (map_add (φ.app B.pos) f.1 g.1)
  map_smul' r f := Subtype.ext (map_smul (φ.app B.pos) r f.1)

theorem bimoduleValueEquiv_comp {A' A : Y.Site} (h : A' ⟶ A) (B : X.Site)
    (f : A ⟶ (⟨φ.base B.pos, B.wt⟩ : Y.Site)) :
    φ.bimoduleValueEquiv hφ A' B (h ≫ f) =
      (φ.bimodule.map h.op).hom.app B (φ.bimoduleValueEquiv hφ A B f) := Subtype.ext <| by
  show φ.app B.pos (Site.compVal A' h.1 f.1) = φ.pullFun h B.pos * φ.app B.pos f.1
  by_cases hA : A.pos ≤ φ.base B.pos
  · rw [φ.pullFun_of_le h hA, ← map_mul]
    exact congrArg (φ.app B.pos) (Site.compVal_eq h.2.2 _ hA)
  · rw [Site.compVal_of_not_le _ f hA, f.2.2 hA, map_zero, mul_zero]

theorem bimoduleValueEquiv_map (A : Y.Site) {B B' : X.Site} (g : B ⟶ B')
    (f : A ⟶ (⟨φ.base B.pos, B.wt⟩ : Y.Site)) :
    φ.bimoduleValueEquiv hφ A B'
        (CategoryStruct.comp (Z := (⟨φ.base B'.pos, B'.wt⟩ : Y.Site)) f
          ((φ.siteFunctor hφ).map g)) =
      (φ.bimodule.obj (Opposite.op A)).obj.map g (φ.bimoduleValueEquiv hφ A B f) :=
  Subtype.ext <| by
    show φ.app B'.pos (Site.compVal (X := Y) A (B := ⟨φ.base B.pos, B.wt⟩)
        (D := ⟨φ.base B'.pos, B'.wt⟩) f.1 ((φ.appEquiv hφ B'.pos).symm g.1)) =
      resMul g (φ.app B.pos f.1)
    by_cases h : B.pos ≤ B'.pos
    · rw [resMul_apply g h, Site.compVal_eq f.2.2 _ (φ.base_monotone h), map_mul,
        φ.natural h]
      exact congrArg (φ.app B'.pos (Y.res _ f.1) * ·)
        ((φ.appEquiv hφ B'.pos).apply_symm_apply g.1)
    · rw [show g.1 = 0 from g.2.2 h, map_zero]
      simp [Site.compVal, resMul, h]

end Map

/-- **The underived pullback along such a morphism is restriction.** -/
def pullbackIsoRestrict (φ : Map X Y) (hφ : ∀ U, Function.Bijective (φ.app U)) :
    RightModule.tensorWith φ.bimodule ≅ RightModule.restrict (k := ℂ) (φ.siteFunctor hφ) :=
  RightModule.tensorWithIsoRestrict (φ.bimoduleValueEquiv hφ)
    (φ.bimoduleValueEquiv_comp hφ) (φ.bimoduleValueEquiv_map hφ)

/-- **The derived pullback along such a morphism is restriction.** -/
def derivedPullbackIsoRestrict (φ : Map X Y) (hφ : ∀ U, Function.Bijective (φ.app U)) :
    derivedPullback φ ≅
      (RightModule.restrict (k := ℂ) (φ.siteFunctor hφ)).mapDerivedCategory :=
  RightModule.derivedTotalisationIsoRestrict (φ.bimoduleValueEquiv hφ)
    (φ.bimoduleValueEquiv_comp hφ) (φ.bimoduleValueEquiv_map hφ)

end AlgebraicGeometry.GradedRingDiagram

end
