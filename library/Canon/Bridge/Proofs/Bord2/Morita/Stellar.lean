/-
Stellar algebras in the two Morita bicategories.
-/
import Canon.Bridge.Proofs.Bord2.Morita.Context
import Canon.Morita.FrobStarBicategory
import Canon.Other.Proofs.TQFT.Extended.StellarFrobenius

/-!
# Stellar Frobenius algebras in the two descriptions of the Morita bicategory

A stellar separable symmetric Frobenius algebra in `Canon.Alg2 k` is the same as an object of
`Morita.FrobStar k`, and likewise for their morphisms.

## Main definitions

* `Canon.Bridge.toStellar`, `Canon.Bridge.ofStellar`: the correspondence of stellar structures.
* `Canon.Bridge.toFrobStarObj`, `Canon.Bridge.ofFrobStarObj`: the correspondence of objects.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open Morita.Bimodule (tmul)

noncomputable section

namespace Canon.Bridge

variable {k : Type u} [CommRing k] {A B : Alg2 k}

/-- The conjugate of an isomorphism of contexts between an algebra and its opposite. -/
@[simps]
def contextConjIso {A' : _root_.Morita.Alg2 k} {s s' : _root_.Morita.Context A' A'.op}
    (p : s ≅ s') : s.conj ≅ s'.conj where
  hom := _root_.Morita.Context.conjMap p.hom
  inv := _root_.Morita.Context.conjMap p.inv
  hom_inv_id := by
    rw [← _root_.Morita.Context.conjMap_comp, p.hom_inv_id, _root_.Morita.Context.conjMap_id]
  inv_hom_id := by
    rw [← _root_.Morita.Context.conjMap_comp, p.inv_hom_id, _root_.Morita.Context.conjMap_id]

/-- A stellar structure of `Canon.Alg2` as a stellar structure of `Morita.Alg2`. -/
def toStellar (S : StellarStructure A) : _root_.Morita.Stellar (toMorita A) where
  s := toContextToOp S.context
  σ := toContextIso S.swap ≪≫ toContextConj S.context
  conj_comp := _root_.Morita.Context.Hom.ext
    (_root_.Morita.Alg2.hom₂_ext_apply fun m =>
      congrArg (toBimElt S.context.hom) (S.swap_swap m))
    (_root_.Morita.Alg2.hom₂_ext_apply fun n =>
      congrArg (toBimElt S.context.inv) (S.swap_swap_inv n))

/-- The involution of the translated structure on the bimodule. -/
theorem toStellar_σ_f (S : StellarStructure A) (m : Alg2.space S.context.hom) :
    (toStellar S).σ.hom.f (toBimElt S.context.hom m) =
      toBimElt S.context.hom ((Alg2.toConj S.context).symm (Alg2.app S.swap.homIso.hom m)) :=
  rfl

/-- The involution of the translated structure on the inverse bimodule. -/
theorem toStellar_σ_g (S : StellarStructure A) (n : Alg2.space S.context.inv) :
    (toStellar S).σ.hom.g (toBimElt S.context.inv n) =
      toBimElt S.context.inv
        ((Alg2.toConjInv S.context).symm (Alg2.app S.swap.invIso.hom n)) :=
  rfl

/-- A context between an algebra and its opposite, read in `Canon.Alg2`. -/
abbrev ofContextToOp (s : _root_.Morita.Context (toMorita A) (toMorita A).op) :
    A ≌ Alg2.opp A :=
  ofContext (B := Alg2.opp A) s

/-- A context between an algebra and its opposite agrees with its double translation. -/
abbrev toContextOfContextToOp (s : _root_.Morita.Context (toMorita A) (toMorita A).op) :
    toContextToOp (ofContextToOp s) ≅ s :=
  toContextOfContext (B := Alg2.opp A) s

/-- The involution of a stellar structure of `Morita.Alg2`, read in `Canon.Alg2`. -/
def ofStellarSwap (S : _root_.Morita.Stellar (toMorita A)) :
    EquivalenceIso (ofContextToOp S.s) (Alg2.conjContext (ofContextToOp S.s)) :=
  ofContextIso (toContextOfContextToOp S.s ≪≫ S.σ ≪≫
    contextConjIso (toContextOfContextToOp S.s).symm ≪≫
      (toContextConj (ofContextToOp S.s)).symm)

/-- A stellar structure of `Morita.Alg2` as a stellar structure of `Canon.Alg2`. -/
def ofStellar (S : _root_.Morita.Stellar (toMorita A)) : StellarStructure A where
  context := ofContextToOp S.s
  swap := ofStellarSwap S
  swap_swap m := by
    obtain ⟨m, rfl⟩ := (ofBimElt (B := Alg2.opp A) S.s.M).surjective m
    exact congrArg (ofBimElt (B := Alg2.opp A) S.s.M) (S.σ_f_σ_f m)
  swap_swap_inv n := by
    obtain ⟨n, rfl⟩ := (ofBimElt (A := Alg2.opp A) (B := A) S.s.N).surjective n
    exact congrArg (ofBimElt (A := Alg2.opp A) (B := A) S.s.N) (S.σ_g_σ_g n)

/-- The double translation of a stellar structure agrees with it, involutions included. -/
theorem toStellar_ofStellar_σ (S : _root_.Morita.Stellar (toMorita A)) :
    (toStellar (ofStellar S)).σ.hom ≫
        _root_.Morita.Context.conjMap (toContextOfContextToOp S.s).hom =
      (toContextOfContextToOp S.s).hom ≫ S.σ.hom :=
  contextHom_ext_f (_root_.Morita.Alg2.hom₂_ext_apply fun _ => rfl) <| by
    intro m
    obtain ⟨m, hm⟩ : ∃ m', S.σ.hom.f m' = m := ⟨_, S.σ_f_σ_f m⟩
    exact ⟨toBimElt _ (ofBimElt (B := Alg2.opp A) S.s.M m), hm⟩

/-- An object of `Canon.StellarFrobenius` as an object of `Morita.FrobStar`. -/
def toFrobStarObj (X : StellarFrobenius k) : _root_.Morita.FrobStar k where
  A := toMorita X.algebra
  stellar := toStellar X.stellar
  e := X.frobenius.copairing
  form := X.frobenius.counit
  separable := X.isSeparable
  frobenius :=
    ⟨⟨X.frobenius.central, X.frobenius.counit_left, X.frobenius.counit_right⟩,
      X.isSymmetric.trace⟩
  compatible n m := X.compatible n m

/-- An object of `Morita.FrobStar` as an object of `Canon.StellarFrobenius`. -/
def ofFrobStarObj (Y : _root_.Morita.FrobStar k) : StellarFrobenius k where
  algebra := ofMorita Y.A
  frobenius :=
    { counit := Y.form
      copairing := Y.e
      central := Y.frobenius.frobenius.central
      counit_left := Y.frobenius.frobenius.counit_rTensor
      counit_right := Y.frobenius.frobenius.counit_lTensor }
  isSymmetric := Y.frobenius.symmetric
  isSeparable := Y.separable
  stellar := ofStellar (A := ofMorita Y.A) Y.stellar
  compatible n m := by
    obtain ⟨n, rfl⟩ := (ofBimElt (A := Alg2.opp (ofMorita Y.A)) (B := ofMorita Y.A)
      Y.stellar.s.N).surjective n
    obtain ⟨m, rfl⟩ := (ofBimElt (A := ofMorita Y.A) (B := Alg2.opp (ofMorita Y.A))
      Y.stellar.s.M).surjective m
    refine (congrArg Y.form (unitPairing_ofContext (A := ofMorita Y.A)
      (B := Alg2.opp (ofMorita Y.A)) Y.stellar.s _ _)).trans ?_
    refine (Y.compatible n m).trans ?_
    exact (congrArg Y.form (unitPairing_ofContext (A := ofMorita Y.A)
      (B := Alg2.opp (ofMorita Y.A)) Y.stellar.s _ _)).symm

end Canon.Bridge
