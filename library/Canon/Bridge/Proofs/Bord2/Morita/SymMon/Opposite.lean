/-
The covariant comparison of the two Morita bicategories.
-/
import Canon.Bridge.Proofs.Bord2.Morita.Bimodule
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Opposite algebras: a covariant comparison of the Morita bicategories

A `B`-`A`-bimodule, a 1-cell `A ⟶ B` of `Canon.Alg2 k`, is an `Aᵐᵒᵖ`-`Bᵐᵒᵖ`-bimodule, a 1-cell
`Aᵐᵒᵖ ⟶ Bᵐᵒᵖ` of `Morita.Alg2 k`. This is a homomorphism of bicategories, the identity on maps of
bimodules; on composites it exchanges the two tensor factors.

## Main definitions

* `Canon.Bridge.opAlg`, `Canon.Bridge.opBim`, `Canon.Bridge.opBimMap`: the three assignments.
* `Canon.Bridge.opMorita k`: the homomorphism `Canon.Alg2 k ⥤ᵖ Morita.Alg2 k`.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open Morita.Bimodule (tmul)

noncomputable section

namespace Canon.Bridge

variable {k : Type u} [CommRing k] {A B C : Alg2 k}

/-- The opposite of an algebra of `Canon.Alg2`, in `Morita.Alg2`. -/
abbrev opAlg (A : Alg2 k) : _root_.Morita.Alg2 k :=
  _root_.Morita.Alg2.of k (A : Type u)ᵐᵒᵖ

/-- A `B`-`A`-bimodule as an `Aᵐᵒᵖ`-`Bᵐᵒᵖ`-bimodule. -/
def opBim (M : A ⟶ B) : opAlg A ⟶ opAlg B :=
  _root_.Morita.BimoduleCat.of (X := Alg2.space M)
    { lsmul := ractHom M
      rsmul := (lactHom M).comp (AlgEquiv.opOp k (B : Type u)).symm.toAlgHom
      lsmul_rsmul := fun a b m => Alg2.ract_lact M b.unop.unop m a.unop }

/-- An element of a bimodule as an element of the opposite one. -/
def opElt (M : A ⟶ B) : Alg2.space M ≃ₗ[k] (opBim M).carrier :=
  LinearEquiv.refl k _

/-- A map of bimodules as a map of the opposite bimodules. -/
def opBimMap {M N : A ⟶ B} (φ : M ⟶ N) : opBim M ⟶ opBim N :=
  _root_.Morita.BimoduleCat.Hom.mk'
    ((opElt N).toLinearMap.comp ((Alg2.app φ).comp (opElt M).symm.toLinearMap))
    ⟨fun a m => Alg2.app_ract φ m a.unop, fun b m => Alg2.app_lact φ b.unop.unop m⟩

@[simp]
theorem opBimMap_apply {M N : A ⟶ B} (φ : M ⟶ N) (m : Alg2.space M) :
    opBimMap φ (opElt M m) = opElt N (Alg2.app φ m) :=
  rfl

/-- Identity bimodules correspond. -/
def opBimId (A : Alg2 k) : opBim (𝟙 A) ≅ 𝟙 (opAlg A) :=
  _root_.Morita.BimoduleCat.isoMk (M := opBim (𝟙 A)) (N := 𝟙 (opAlg A))
    ((opElt (𝟙 A)).symm.trans (opLinearEquiv k) : (opBim (𝟙 A)).carrier ≃ₗ[k] (A : Type u)ᵐᵒᵖ)
    ⟨fun a m => congrArg op (Alg2.ract_id (A := A) m a.unop),
      fun b m => congrArg op (Alg2.lact_id (A := A) b.unop.unop m)⟩

section Comp

variable (f : A ⟶ B) (g : B ⟶ C)

/-- Pure tensors of the opposite bimodules, as a balanced map. -/
def opCmk : Alg2.space g →ₗ[k] Alg2.space f →ₗ[k] (opBim f ≫ opBim g).carrier :=
  ((tmul (opBim f).str (opBim g).str).compl₁₂ (opElt f).toLinearMap (opElt g).toLinearMap).flip

/-- The comparison of composites, on elements. -/
def opCompEquiv : (opBim f ≫ opBim g).carrier ≃ₗ[k] (opBim (f ≫ g)).carrier :=
  LinearEquiv.ofLinearMap
    ((opElt (f ≫ g)).toLinearMap.comp
      (_root_.Morita.Bimodule.Tensor.lift (s := (opBim f).str) (t := (opBim g).str)
        ((Alg2.cmk f g).compl₁₂ (opElt g).symm.toLinearMap (opElt f).symm.toLinearMap).flip
        fun b m n => (Alg2.cmk_ract f g n b.unop m).symm))
    ((Alg2.cdesc (opCmk f g) fun n b m =>
      (_root_.Morita.Bimodule.tmul_rsmul (s := (opBim f).str) (t := (opBim g).str) (op b) m
        n).symm).comp (opElt (f ≫ g)).symm.toLinearMap)
    (LinearMap.ext fun x => by
      obtain ⟨x, rfl⟩ := (opElt (f ≫ g)).surjective x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        LinearMap.id_apply]
      refine congrArg (opElt (f ≫ g)) ?_
      induction x using Alg2.cmk_induction f g with
      | zero => simp only [map_zero]
      | tmul n m => exact congrArg _ (Alg2.cdesc_cmk f g (opCmk f g) _ n m)
      | add x y hx hy => simp only [map_add, hx, hy])
    (_root_.Morita.Bimodule.Tensor.ext (LinearMap.ext₂ fun m n =>
      Alg2.cdesc_cmk f g (opCmk f g) _ n m))

/-- A composite corresponds to the composite. -/
def opBimComp : opBim (f ≫ g) ≅ opBim f ≫ opBim g :=
  (_root_.Morita.BimoduleCat.isoMk (M := opBim f ≫ opBim g) (N := opBim (f ≫ g))
    (opCompEquiv f g)
    (_root_.Morita.Bimodule.Tensor.isHom_of_tmul
      (fun a m n => (congrArg (opElt (f ≫ g)) (Alg2.ract_cmk f g n m a.unop)).symm)
      fun c m n => (congrArg (opElt (f ≫ g)) (Alg2.lact_cmk f g c.unop.unop n m)).symm)).symm

@[simp]
theorem opBimComp_inv_tmul (n : Alg2.space g) (m : Alg2.space f) :
    (opBimComp f g).inv (tmul (opBim f).str (opBim g).str (opElt f m) (opElt g n)) =
      opElt (f ≫ g) (Alg2.cmk f g n m) :=
  rfl

@[simp]
theorem opBimComp_hom_cmk (n : Alg2.space g) (m : Alg2.space f) :
    (opBimComp f g).hom (opElt (f ≫ g) (Alg2.cmk f g n m)) =
      tmul (opBim f).str (opBim g).str (opElt f m) (opElt g n) := by
  rw [← opBimComp_inv_tmul]
  exact _root_.Morita.Alg2.inv_hom_apply (opBimComp f g) _

end Comp

/-- Maps out of the opposite of a composite agree if they agree on pure tensors. -/
theorem opComp_ext {f : A ⟶ B} {g : B ⟶ C} {R : opAlg A ⟶ opAlg C} {p q : opBim (f ≫ g) ⟶ R}
    (h : ∀ n m, p (opElt (f ≫ g) (Alg2.cmk f g n m)) = q (opElt (f ≫ g) (Alg2.cmk f g n m))) :
    p = q :=
  _root_.Morita.Alg2.hom₂_ext_apply fun z => by
    obtain ⟨z, rfl⟩ := (opElt (f ≫ g)).surjective z
    induction z using Alg2.cmk_induction f g with
    | zero => simp only [map_zero]
    | tmul n m => exact h n m
    | add x y hx hy => simp only [map_add, hx, hy]

open _root_.Morita.Alg2 in
/-- The homomorphism `A ↦ Aᵐᵒᵖ` between the two Morita bicategories. -/
def opMorita (k : Type u) [CommRing k] : Alg2 k ⥤ᵖ _root_.Morita.Alg2 k where
  obj := opAlg
  map := opBim
  map₂ := opBimMap
  map₂_id M := hom₂_ext_apply fun x => congrArg (opElt M) (Alg2.app_id ((opElt M).symm x))
  map₂_comp {_ _ M N P} φ ψ := hom₂_ext_apply fun x =>
    congrArg (opElt P) (Alg2.app_comp φ ψ ((opElt M).symm x))
  mapId := opBimId
  mapComp f g := opBimComp f g
  map₂_whisker_left {_ _ _} f {g g'} η := opComp_ext fun n m => by
    simp only [opBimMap_apply, comp₂_apply, opBimComp_hom_cmk, Alg2.app_whiskerLeft_cmk]
    rfl
  map₂_whisker_right {_ _ _ f f'} η g := opComp_ext fun n m => by
    simp only [opBimMap_apply, comp₂_apply, opBimComp_hom_cmk, Alg2.app_whiskerRight_cmk]
    rfl
  map₂_associator {_ _ _ _} f g h := opComp_ext fun p x => by
    induction x using Alg2.cmk_induction f g with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul n m =>
      simp only [opBimMap_apply, comp₂_apply, opBimComp_hom_cmk, Alg2.app_associator_hom_cmk]
      exact ((congrArg (fun z => (opBimComp f (g ≫ h)).inv ((opBim f ◁ (opBimComp g h).inv)
        ((α_ (opBim f) (opBim g) (opBim h)).hom
          (tmul (opBim f ≫ opBim g).str (opBim h).str z (opElt h p)))))
        (opBimComp_hom_cmk f g n m)).trans rfl).symm
  map₂_left_unitor {_ _} f := opComp_ext fun m a => by
    simp only [opBimMap_apply, comp₂_apply, opBimComp_hom_cmk]
    exact (congrArg (opElt f) (Alg2.app_leftUnitor_hom_cmk f m a)).trans rfl
  map₂_right_unitor {_ _} f := opComp_ext fun b m => by
    simp only [opBimMap_apply, comp₂_apply, opBimComp_hom_cmk]
    exact (congrArg (opElt f) (Alg2.app_rightUnitor_hom_cmk f b m)).trans rfl

end Canon.Bridge
