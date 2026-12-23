/-
The opposite bimodules of the monoidal Morita bicategory, on named generators.
-/
import Canon.Bridge.Proofs.Bord2.Morita.SymMon.Opposite
import Canon.Lemmas.Morita.CompanionRep
import Canon.Other.Proofs.Algebra.MoritaBicategory.Naturality
import Mathlib.LinearAlgebra.TensorProduct.Opposite

/-!
# Named generators of opposite bimodules

The bimodules of isomorphisms of algebras in `Canon.Alg2` become marked companions under
`A ↦ Aᵐᵒᵖ`; named generators of opposite bimodules pass to composites and tensor products, and
the coherence cells and structure squares of `Canon.Alg2` act on them by permuting names.

## Main definitions

* `Canon.Bridge.opTensorEquiv`: the isomorphism `Aᵐᵒᵖ ⊗ Bᵐᵒᵖ ≃ (A ⊗ B)ᵐᵒᵖ`.
* `Canon.Bridge.PtNames`: the named element of the opposite of the bimodule of an algebra map is
  its distinguished element.
-/

universe u

open CategoryTheory Bicategory MulOpposite CategoryTheory.Prod
open scoped TensorProduct
open Morita.Bimodule (tmul)

noncomputable section

namespace Canon.Bridge

open _root_.Morita.Alg2 (Names NameMap NameIso CompanionRep)

variable {k : Type u} [CommRing k] {A A' A'' B B' C C' : Alg2 k}

/-- The opposite of a tensor product of algebras. -/
abbrev opTensorEquiv (A B : Alg2 k) :
    ((_root_.Morita.Alg2.tensor k).obj (opAlg A, opAlg B)).carrier ≃ₐ[k]
      (opAlg (Alg2.tensorAlg A B)).carrier :=
  Algebra.TensorProduct.opAlgEquiv k k (A : Type u) (B : Type u)

/-- Names for a bimodule from those of an isomorphic one. -/
@[reducible]
def namesOfIso {X Y : _root_.Morita.Alg2 k} {M N : X ⟶ Y} (e : M ≅ N) [Names N] : Names M where
  Name := Names.Name N
  gen i := e.inv (Names.gen i)
  induction {motive} zero add h x := by
    rw [← _root_.Morita.Alg2.hom_inv_apply e x]
    refine Names.induction (motive := fun y => motive (e.inv y)) ?_ (fun y z hy hz => ?_)
      (fun a i => ?_) (e.hom x)
    · rw [map_zero]; exact zero
    · rw [map_add]; exact add _ _ hy hz
    · rw [_root_.Morita.Alg2.map_lsmul]; exact h a i

@[reducible]
instance namesOpId (A : Alg2 k) : Names (opBim (𝟙 A)) :=
  namesOfIso (opBimId A)

@[reducible]
instance namesOpComp (f : A ⟶ B) (g : B ⟶ C) [Names (opBim f)] [Names (opBim g)] :
    Names (opBim (f ≫ g)) :=
  namesOfIso (opBimComp f g)

/-- Names of the opposite of a tensor product. -/
@[reducible]
def namesOpTensor (f : A ⟶ A') (g : B ⟶ B') [Names (opBim f)] [Names (opBim g)] :
    Names (opBim (Alg2.tensorBimodule f g)) where
  Name := Names.Name (opBim f) × Names.Name (opBim g)
  gen p := opElt _ (Alg2.tmk f g ((opElt f).symm (Names.gen p.1)) ((opElt g).symm (Names.gen p.2)))
  induction {motive} zero add h x := by
    obtain ⟨x, rfl⟩ := (opElt (Alg2.tensorBimodule f g)).surjective x
    induction x using Alg2.tmk_induction with
    | zero => rw [map_zero]; exact zero
    | add x y hx hy => rw [map_add]; exact add _ _ hx hy
    | tmul m m' =>
      refine Names.induction (M := opBim f) (motive := fun y => ∀ z,
        motive (opElt _ (Alg2.tmk f g ((opElt f).symm y) ((opElt g).symm z)))) (fun z => ?_)
        (fun y y' hy hy' z => ?_) (fun a i z => ?_) (opElt f m) (opElt g m')
      · simp only [map_zero, LinearMap.zero_apply]; exact zero
      · simp only [map_add, LinearMap.add_apply]; exact add _ _ (hy z) (hy' z)
      · refine Names.induction (M := opBim g) (motive := fun z =>
          motive (opElt _ (Alg2.tmk f g ((opElt f).symm ((opBim f).str.lsmul a (Names.gen i)))
            ((opElt g).symm z)))) ?_ (fun z z' hz hz' => ?_) (fun b j => ?_) z
        · simp only [map_zero]; exact zero
        · simp only [map_add]; exact add _ _ hz hz'
        · exact h (op (a.unop ⊗ₜ[k] b.unop)) (i, j)

@[reducible]
instance namesOpTensorBimodule (f : A ⟶ A') (g : B ⟶ B') [Names (opBim f)] [Names (opBim g)] :
    Names (opBim (Alg2.tensorBimodule f g)) :=
  namesOpTensor f g

/-- The name of the unit in the opposite of the bimodule of an isomorphism of algebras. -/
@[reducible]
def namesOpOfEquiv (e : (A : Type u) ≃ₐ[k] (B : Type u)) :
    Names (opBim (Alg2.ofAlgHom e.toAlgHom)) :=
  Names.marked (opElt _ (Alg2.pt (Alg2.ofAlgHom e.toAlgHom))) fun x =>
    ⟨op (e.symm x), (one_mul (M := (B : Type u)) (e (e.symm x))).trans (e.apply_symm_apply x)⟩

@[reducible]
instance namesOpOfAlgHom (e : (A : Type u) ≃ₐ[k] (B : Type u)) :
    Names (opBim (Alg2.ofAlgHom (no_index e.toAlgHom))) :=
  namesOpOfEquiv e

instance unique_nameOpId (A : Alg2 k) : Unique (Names.Name (opBim (𝟙 A))) :=
  inferInstanceAs (Unique PUnit)

instance unique_nameOpComp (f : A ⟶ B) (g : B ⟶ C) [Names (opBim f)] [Names (opBim g)]
    [Unique (Names.Name (opBim f))] [Unique (Names.Name (opBim g))] :
    Unique (Names.Name (opBim (f ≫ g))) :=
  inferInstanceAs (Unique (Names.Name (opBim f ≫ opBim g)))

instance unique_nameOpOfAlgHom (e : (A : Type u) ≃ₐ[k] (B : Type u)) :
    Unique (Names.Name (opBim (Alg2.ofAlgHom (no_index e.toAlgHom)))) :=
  inferInstanceAs (Unique PUnit)

instance nameIsoOpBimId (A : Alg2 k) : NameIso (opBimId A) where
  map := .refl _
  map_gen _ := rfl

instance nameIsoOpBimComp (f : A ⟶ B) (g : B ⟶ C) [Names (opBim f)] [Names (opBim g)] :
    NameIso (opBimComp f g) where
  map := .refl _
  map_gen _ := _root_.Morita.Alg2.inv_hom_apply (opBimComp f g) _

/-! ### Distinguished elements -/

/-- The named element is the distinguished element of the bimodule of an algebra map. -/
class PtNames (f : A ⟶ B) [Alg2.AlgHomRep f] [Names (opBim f)] : Prop where
  gen_eq : ∀ i : Names.Name (opBim f), Names.gen i = opElt f (Alg2.pt f)

instance ptNamesId (A : Alg2 k) : PtNames (𝟙 A) :=
  ⟨fun _ => rfl⟩

instance ptNamesComp (f : A ⟶ B) (g : B ⟶ C) [Alg2.AlgHomRep f] [Alg2.AlgHomRep g]
    [Names (opBim f)] [Names (opBim g)] [PtNames f] [PtNames g] : PtNames (f ≫ g) :=
  ⟨fun i => (congrArg₂ (fun x y => (opBimComp f g).inv (tmul (opBim f).str (opBim g).str x y))
    (PtNames.gen_eq i.1) (PtNames.gen_eq i.2)).trans
      ((opBimComp_inv_tmul f g _ _).trans (congrArg (opElt (f ≫ g)) (Alg2.pt_comp f g).symm))⟩

instance ptNamesTensor (f : A ⟶ A') (g : B ⟶ B') [Alg2.AlgHomRep f] [Alg2.AlgHomRep g]
    [Names (opBim f)] [Names (opBim g)] [PtNames f] [PtNames g] :
    PtNames (Alg2.tensorBimodule f g) :=
  ⟨fun i => congrArg₂ (fun x y => opElt (Alg2.tensorBimodule f g)
    (Alg2.tmk f g ((opElt f).symm x) ((opElt g).symm y)))
      (PtNames.gen_eq i.1) (PtNames.gen_eq i.2)⟩

instance ptNamesOfAlgHom (e : (A : Type u) ≃ₐ[k] (B : Type u)) :
    PtNames (Alg2.ofAlgHom (no_index e.toAlgHom)) :=
  ⟨fun _ => rfl⟩

instance nameMapOpBimMap {f g : A ⟶ B} [Alg2.AlgHomRep f] [Alg2.AlgHomRep g] [Names (opBim f)]
    [Names (opBim g)] [PtNames f] [PtNames g] [Unique (Names.Name (opBim g))] (φ : f ⟶ g)
    [Alg2.PreservesPt φ] : NameMap (opBimMap φ) where
  map _ := default
  map_gen i := by
    rw [PtNames.gen_eq, PtNames.gen_eq, opBimMap_apply, Alg2.PreservesPt.app_pt]

/-! ### Companions -/

/-- The opposite of the bimodule of an isomorphism of algebras is the companion of the opposite
isomorphism. -/
def opOfEquivIso (e : (A : Type u) ≃ₐ[k] (B : Type u)) :
    opBim (Alg2.ofAlgHom e.toAlgHom) ≅
      _root_.Morita.Alg2.companion (A := opAlg A) (B := opAlg B) (AlgEquiv.op e) :=
  _root_.Morita.BimoduleCat.isoMk
    ((opElt _).symm.trans (e.symm.toLinearEquiv.trans (opLinearEquiv k)) :
      (opBim (Alg2.ofAlgHom e.toAlgHom)).carrier ≃ₗ[k] (A : Type u)ᵐᵒᵖ)
    ⟨fun (a : (A : Type u)ᵐᵒᵖ) (m : (B : Type u)) => by
        show op (e.symm (m * e a.unop)) = a * op (e.symm m)
        rw [map_mul, e.symm_apply_apply, op_mul, op_unop],
      fun (b : (B : Type u)ᵐᵒᵖᵐᵒᵖ) (m : (B : Type u)) => by
        show op (e.symm (b.unop.unop * m)) = op (e.symm m) * op (e.symm b.unop.unop)
        rw [map_mul, op_mul]⟩

theorem opOfEquivIso_gen (e : (A : Type u) ≃ₐ[k] (B : Type u)) :
    (opOfEquivIso e).hom (opElt _ (Alg2.pt (Alg2.ofAlgHom e.toAlgHom))) =
      (1 : (A : Type u)ᵐᵒᵖ) :=
  congrArg op (map_one e.symm)

instance companionRepOpOfAlgHom (e : (A : Type u) ≃ₐ[k] (B : Type u)) :
    CompanionRep (opBim (Alg2.ofAlgHom (no_index e.toAlgHom))) :=
  CompanionRep.ofIso (A := opAlg A) (B := opAlg B) (AlgEquiv.op e) (opOfEquivIso e)
    (opOfEquivIso_gen e)

end Canon.Bridge
