/-
The comparison of the symmetric monoidal Morita bicategories is an equivalence.
-/
import Canon.Bridge.Proofs.Bord2.Morita.SymMon.Axioms
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Equivalence

/-!
# `A ↦ Aᵐᵒᵖ` as an equivalence of symmetric monoidal bicategories

Every algebra is the opposite of an algebra, and passing to opposite bimodules is an equivalence
on bimodules and their maps; so the homomorphism is an equivalence of symmetric monoidal
bicategories.

## Main definitions

* `Canon.Bridge.opMoritaHom k`: the homomorphism.
* `Canon.Bridge.isEquivalence_opMoritaHom`: it is an equivalence.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct Pseudofunctor.StrongTrans

noncomputable section

namespace Canon.Bridge

variable {k : Type u} [CommRing k]

/-- The homomorphism `A ↦ Aᵐᵒᵖ` between the symmetric monoidal Morita bicategories. -/
def opMoritaHom (k : Type u) [CommRing k] :
    @Canon.SymmetricMonoidalHomomorphism (Alg2 k) _ _ (_root_.Morita.Alg2.{u} k) _
      (moritaData k) :=
  letI := moritaData k
  { toSymmetricMonoidalHomomorphismData := opMoritaData k
    hta1 := opMoritaData_hta1
    hta2 := opMoritaData_hta2
    bha1 := opMoritaData_bha1
    bha2 := opMoritaData_bha2
    sha1 := opMoritaData_sha1 }

section Bimodules

variable {A B : Alg2 k}

/-- A bimodule over two opposite algebras as the opposite of a bimodule. -/
def ofOpBim (N : opAlg A ⟶ opAlg B) : A ⟶ B :=
  Alg2.ofActions k A B (ModuleCat.of k N.carrier)
    (N.str.rsmul.toLinearMap.comp
      (((opLinearEquiv k).trans (opLinearEquiv k)) : (B : Type u) ≃ₗ[k] (B : Type u)ᵐᵒᵖᵐᵒᵖ).toLinearMap)
    (N.str.lsmul.toLinearMap.comp (opLinearEquiv k).toLinearMap).flip
    (fun x => LinearMap.congr_fun (map_one N.str.rsmul) x)
    (fun b b' x => LinearMap.congr_fun (map_mul N.str.rsmul (op (op b)) (op (op b'))) x)
    (fun x => LinearMap.congr_fun (map_one N.str.lsmul) x)
    (fun x a a' => LinearMap.congr_fun (map_mul N.str.lsmul (op a') (op a)) x)
    (fun b x a => N.str.lsmul_rsmul (op a) (op (op b)) x)

/-- The opposite of `ofOpBim N` is `N`. -/
def opBimOfOpBim (N : opAlg A ⟶ opAlg B) : opBim (ofOpBim N) ≅ N :=
  _root_.Morita.BimoduleCat.isoMk
    ((opElt (ofOpBim N)).symm : (opBim (ofOpBim N)).carrier ≃ₗ[k] N.carrier)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The map of bimodules with a given opposite. -/
def preimageOpBim {M N : A ⟶ B} (φ : opBim M ⟶ opBim N) : M ⟶ N :=
  Alg2.homMk ((opElt N).symm.toLinearMap.comp
      ((_root_.Morita.BimoduleCat.Hom.toLinearMap φ).comp (opElt M).toLinearMap))
    (fun b m => _root_.Morita.Alg2.map_rsmul φ (op (op b)) (opElt M m))
    (fun m a => _root_.Morita.Alg2.map_lsmul φ (op a) (opElt M m))

theorem isEquivalence_opBim (A B : Alg2 k) :
    ((opMorita k).mapFunctor A B).IsEquivalence :=
  { faithful := ⟨fun {M N _ _} h => Alg2.hom₂_ext fun m =>
      congrArg (fun χ : opBim M ⟶ opBim N => (opElt N).symm (χ (opElt M m))) h⟩
    full := ⟨fun {_ _} φ => ⟨preimageOpBim φ,
      _root_.Morita.Alg2.hom₂_ext_apply fun _ => rfl⟩⟩
    essSurj := ⟨fun N => ⟨ofOpBim N, ⟨opBimOfOpBim N⟩⟩⟩ }

end Bimodules

theorem isBiequivalence_opMorita (k : Type u) [CommRing k] :
    IsBiequivalence (opMorita k) where
  essSurj c :=
    let E := companionEquivalence (X := opAlg (⟨(c.carrier)ᵐᵒᵖ⟩ : Alg2 k)) (Y := c)
      (AlgEquiv.opOp k c.carrier).symm
    ⟨⟨(c.carrier)ᵐᵒᵖ⟩, E.hom, E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩
  isEquivalence_mapFunctor := isEquivalence_opBim

theorem isEquivalence_opMoritaHom (k : Type u) [CommRing k] :
    @Canon.SymmetricMonoidalHomomorphism.IsEquivalence (Alg2 k) _ _ (_root_.Morita.Alg2.{u} k) _
      (moritaData k) (opMoritaHom k) :=
  isBiequivalence_opMorita k

end Canon.Bridge
