/-
Bimodules of the two Morita bicategories.
-/
import Canon.Lemmas.Morita.Ext
import Canon.Morita.Conjugate
import Canon.Other.Proofs.Algebra.MoritaBicategory.Opposite

/-!
# Bimodules in the two descriptions of the Morita bicategory

A `B`-`A`-bimodule is a 1-cell `A ⟶ B` of `Canon.Alg2 k`, given by a bimodule object of
`k`-modules, and a 1-cell `B ⟶ A` of `Morita.Alg2 k`, given by two actions. The algebras are the
same, and the correspondence reverses composition.

## Main definitions

* `Canon.Bridge.toMorita`, `Canon.Bridge.ofMorita`: the correspondence on algebras.
* `Canon.Bridge.toBim`, `Canon.Bridge.ofBim`: the correspondence on bimodules.
* `Canon.Bridge.toBimMap`, `Canon.Bridge.preimageBim`: the bijection on maps of bimodules.
* `Canon.Bridge.toBimComp`: a composite corresponds to the composite in the other order.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open Morita.Bimodule (tmul)

noncomputable section

namespace Canon.Bridge

variable {k : Type u} [CommRing k] {A B C : Alg2 k}

/-- An algebra of `Canon.Alg2` as an algebra of `Morita.Alg2`. -/
abbrev toMorita (A : Alg2 k) : _root_.Morita.Alg2 k :=
  _root_.Morita.Alg2.of k A.carrier

/-- An algebra of `Morita.Alg2` as an algebra of `Canon.Alg2`. -/
abbrev ofMorita (A : _root_.Morita.Alg2 k) : Alg2 k :=
  ⟨A.carrier⟩

/-- The left action of a bimodule as a map of algebras. -/
def lactHom (M : A ⟶ B) : B →ₐ[k] Module.End k (Alg2.space M) :=
  AlgHom.ofLinearMap (Alg2.lact M) (LinearMap.ext fun m => Alg2.lact_one M m)
    fun b b' => LinearMap.ext fun m => Alg2.lact_mul M b b' m

/-- The right action of a bimodule as a map of algebras out of the opposite algebra. -/
def ractHom (M : A ⟶ B) : (A : Type u)ᵐᵒᵖ →ₐ[k] Module.End k (Alg2.space M) :=
  AlgHom.ofLinearMap ((Alg2.ract M).flip.comp (opLinearEquiv k).symm.toLinearMap)
    (LinearMap.ext fun m => Alg2.ract_one M m)
    fun a a' => LinearMap.ext fun m => Alg2.ract_mul M m a'.unop a.unop

/-- A `B`-`A`-bimodule of `Canon.Alg2` as a bimodule of `Morita.Alg2`. -/
def toBim (M : A ⟶ B) : toMorita B ⟶ toMorita A :=
  _root_.Morita.BimoduleCat.of (X := Alg2.space M)
    { lsmul := lactHom M
      rsmul := ractHom M
      lsmul_rsmul := fun b a m => (Alg2.ract_lact M b m a.unop).symm }

/-- An element of a bimodule as an element of the corresponding one. -/
def toBimElt (M : A ⟶ B) : Alg2.space M ≃ₗ[k] (toBim M).carrier :=
  LinearEquiv.refl k _

/-- The left action is kept. -/
@[simp]
theorem lsmul_toBimElt (M : A ⟶ B) (b : B) (m : Alg2.space M) :
    (toBim M).str.lsmul b (toBimElt M m) = toBimElt M (Alg2.lact M b m) :=
  rfl

/-- The right action is kept. -/
@[simp]
theorem rsmul_toBimElt (M : A ⟶ B) (a : (A : Type u)ᵐᵒᵖ) (m : Alg2.space M) :
    (toBim M).str.rsmul a (toBimElt M m) = toBimElt M (Alg2.ract M m a.unop) :=
  rfl

/-- A bimodule of `Morita.Alg2` as a bimodule of `Canon.Alg2`. -/
def ofBim (N : toMorita B ⟶ toMorita A) : A ⟶ B :=
  Alg2.ofActions k A B (ModuleCat.of k N.carrier) N.str.lsmul.toLinearMap
    (N.str.rsmul.toLinearMap.comp (opLinearEquiv k).toLinearMap).flip
    (fun x => LinearMap.congr_fun (map_one N.str.lsmul) x)
    (fun b b' x => LinearMap.congr_fun (map_mul N.str.lsmul b b') x)
    (fun x => LinearMap.congr_fun (map_one N.str.rsmul) x)
    (fun x a a' => LinearMap.congr_fun (map_mul N.str.rsmul (op a') (op a)) x)
    (fun b x a => (N.str.lsmul_rsmul b (op a) x).symm)

/-- An element of a bimodule as an element of the corresponding one, in the other direction. -/
def ofBimElt (N : toMorita B ⟶ toMorita A) : N.carrier ≃ₗ[k] Alg2.space (ofBim N) :=
  LinearEquiv.refl k _

/-- Going back and forth gives an isomorphic bimodule. -/
def toBimOfBim (N : toMorita B ⟶ toMorita A) : toBim (ofBim N) ≅ N :=
  _root_.Morita.BimoduleCat.isoMk (M := toBim (ofBim N)) (N := N)
    ((toBimElt (ofBim N)).symm ≪≫ₗ (ofBimElt N).symm) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The isomorphism of a bimodule with its double translation is the identity on elements. -/
@[simp]
theorem toBimOfBim_hom_apply (N : toMorita B ⟶ toMorita A) (x : N.carrier) :
    (toBimOfBim N).hom (toBimElt (ofBim N) (ofBimElt N x)) = x :=
  rfl

/-- A map of bimodules as a map of the corresponding bimodules. -/
def toBimMap {M N : A ⟶ B} (φ : M ⟶ N) : toBim M ⟶ toBim N :=
  _root_.Morita.BimoduleCat.Hom.mk'
    ((toBimElt N).toLinearMap.comp ((Alg2.app φ).comp (toBimElt M).symm.toLinearMap))
    ⟨fun b m => Alg2.app_lact φ b m, fun a m => Alg2.app_ract φ m a.unop⟩

/-- The corresponding map has the same values. -/
@[simp]
theorem toBimMap_apply {M N : A ⟶ B} (φ : M ⟶ N) (m : Alg2.space M) :
    toBimMap φ (toBimElt M m) = toBimElt N (Alg2.app φ m) :=
  rfl

/-- An isomorphism of bimodules as an isomorphism of the corresponding ones. -/
@[simps]
def toBimIso {M N : A ⟶ B} (φ : M ≅ N) : toBim M ≅ toBim N where
  hom := toBimMap φ.hom
  inv := toBimMap φ.inv
  hom_inv_id := _root_.Morita.Alg2.hom₂_ext_apply fun m => Alg2.app_inv_app_hom φ m
  inv_hom_id := _root_.Morita.Alg2.hom₂_ext_apply fun m => Alg2.app_hom_app_inv φ m

/-- The map of bimodules corresponding to a map of their translations. -/
def preimageBim {M N : A ⟶ B} (φ : toBim M ⟶ toBim N) : M ⟶ N :=
  Alg2.homMk ((toBimElt N).symm.toLinearMap.comp
      ((_root_.Morita.BimoduleCat.Hom.toLinearMap φ).comp (toBimElt M).toLinearMap))
    (fun b m => _root_.Morita.Alg2.map_lsmul φ b (toBimElt M m))
    (fun m a => _root_.Morita.Alg2.map_rsmul φ (op a) (toBimElt M m))

/-- The translated map has the same values. -/
@[simp]
theorem app_preimageBim {M N : A ⟶ B} (φ : toBim M ⟶ toBim N) (m : Alg2.space M) :
    Alg2.app (preimageBim φ) m = (toBimElt N).symm (φ (toBimElt M m)) :=
  rfl

/-- The isomorphism corresponding to an isomorphism of translations. -/
def preimageBimIso {M N : A ⟶ B} (φ : toBim M ≅ toBim N) : M ≅ N where
  hom := preimageBim φ.hom
  inv := preimageBim φ.inv
  hom_inv_id := Alg2.hom₂_ext fun m => _root_.Morita.Alg2.hom_inv_apply φ (toBimElt M m)
  inv_hom_id := Alg2.hom₂_ext fun m => _root_.Morita.Alg2.inv_hom_apply φ (toBimElt N m)

/-- The values of the isomorphism corresponding to an isomorphism of translations. -/
@[simp]
theorem app_preimageBimIso_hom {M N : A ⟶ B} (φ : toBim M ≅ toBim N) (m : Alg2.space M) :
    Alg2.app (preimageBimIso φ).hom m = (toBimElt N).symm (φ.hom (toBimElt M m)) :=
  rfl

/-- The values of the inverse isomorphism corresponding to an isomorphism of translations. -/
@[simp]
theorem app_preimageBimIso_inv {M N : A ⟶ B} (φ : toBim M ≅ toBim N) (m : Alg2.space N) :
    Alg2.app (preimageBimIso φ).inv m = (toBimElt M).symm (φ.inv (toBimElt N m)) :=
  rfl

/-- Identity bimodules correspond. -/
def toBimId (A : Alg2 k) : toBim (𝟙 A) ≅ 𝟙 (toMorita A) :=
  _root_.Morita.BimoduleCat.isoMk (M := toBim (𝟙 A)) (N := 𝟙 (toMorita A))
    ((toBimElt (𝟙 A)).symm : (toBim (𝟙 A)).carrier ≃ₗ[k] (A : Type u))
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The correspondence of identities is the identity on elements. -/
@[simp]
theorem toBimId_hom_apply (a : A) : (toBimId A).hom (toBimElt (𝟙 A) a) = (a : A) :=
  rfl

section Comp

variable (f : A ⟶ B) (g : B ⟶ C)

/-- Pure tensors of translations, as a balanced map. -/
def compToBim : Alg2.space g →ₗ[k] Alg2.space f →ₗ[k] (toBim g ≫ toBim f).carrier :=
  (tmul (toBim g).str (toBim f).str).compl₁₂ (toBimElt g).toLinearMap (toBimElt f).toLinearMap

/-- The comparison of composites, on elements. -/
def toBimCompEquiv : (toBim (f ≫ g)).carrier ≃ₗ[k] (toBim g ≫ toBim f).carrier :=
  LinearEquiv.ofLinearMap
    ((Alg2.cdesc (compToBim f g) fun n b m =>
      _root_.Morita.Bimodule.tmul_rsmul (s := (toBim g).str) (t := (toBim f).str) b n m).comp
      (toBimElt (f ≫ g)).symm.toLinearMap)
    ((toBimElt (f ≫ g)).toLinearMap.comp
      (_root_.Morita.Bimodule.Tensor.lift (s := (toBim g).str) (t := (toBim f).str)
        ((Alg2.cmk f g).compl₁₂ (toBimElt g).symm.toLinearMap (toBimElt f).symm.toLinearMap)
        fun b n m => Alg2.cmk_ract f g n b m))
    (_root_.Morita.Bimodule.Tensor.ext (LinearMap.ext₂ fun n m => Alg2.cdesc_cmk f g _ _ n m))
    (LinearMap.ext fun x => by
      obtain ⟨x, rfl⟩ := (toBimElt (f ≫ g)).surjective x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        LinearMap.id_apply]
      refine congrArg (toBimElt (f ≫ g)) ?_
      induction x using Alg2.cmk_induction f g with
      | zero => simp only [map_zero]
      | tmul n m => exact congrArg _ (Alg2.cdesc_cmk f g (compToBim f g) _ n m)
      | add x y hx hy => simp only [map_add, hx, hy])

/-- A composite corresponds to the composite in the other order. -/
def toBimComp : toBim (f ≫ g) ≅ toBim g ≫ toBim f :=
  (_root_.Morita.BimoduleCat.isoMk (M := toBim g ≫ toBim f) (N := toBim (f ≫ g))
    (toBimCompEquiv f g).symm
    (_root_.Morita.Bimodule.Tensor.isHom_of_tmul
      (fun c n m => (congrArg (toBimElt (f ≫ g)) (Alg2.lact_cmk f g c n m)).symm)
      fun a n m => (congrArg (toBimElt (f ≫ g)) (Alg2.ract_cmk f g n m a.unop)).symm)).symm

/-- The comparison of composites on a pure tensor. -/
@[simp]
theorem toBimComp_hom_cmk (n : Alg2.space g) (m : Alg2.space f) :
    (toBimComp f g).hom (toBimElt (f ≫ g) (Alg2.cmk f g n m)) =
      tmul (toBim g).str (toBim f).str (toBimElt g n) (toBimElt f m) :=
  Alg2.cdesc_cmk f g (compToBim f g) (fun n b m =>
    _root_.Morita.Bimodule.tmul_rsmul (s := (toBim g).str) (t := (toBim f).str) b n m) n m

/-- The inverse comparison of composites on a pure tensor. -/
@[simp]
theorem toBimComp_inv_tmul (n : Alg2.space g) (m : Alg2.space f) :
    (toBimComp f g).inv (tmul (toBim g).str (toBim f).str (toBimElt g n) (toBimElt f m)) =
      toBimElt (f ≫ g) (Alg2.cmk f g n m) :=
  rfl

end Comp

end Canon.Bridge
