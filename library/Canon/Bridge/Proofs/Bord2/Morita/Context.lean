/-
Morita contexts of the two Morita bicategories.
-/
import Canon.Bridge.Proofs.Bord2.Morita.Bimodule
import Canon.Lemmas.Morita.Pairing
import Canon.Morita.ContextMap
import Canon.Morita.Flip
import Canon.Morita.Transfer
import Canon.Other.Proofs.Algebra.MoritaBicategory.Transfer

/-!
# Morita contexts in the two descriptions of the Morita bicategory

An adjoint equivalence of `Canon.Alg2 k` and a `Morita.Context` between the corresponding algebras
are the same thing: the counit pairing of the one is the unit pairing of the other.

## Main definitions

* `Canon.Bridge.toContext`, `Canon.Bridge.ofContext`: the correspondence of contexts.
* `Canon.Bridge.toContextIso`, `Canon.Bridge.ofContextIso`: the bijection on isomorphisms.
* `Canon.Bridge.toContextTrans`, `Canon.Bridge.toContextSymm`, `Canon.Bridge.toContextOp`,
  `Canon.Bridge.toContextConj`: composites, inverses, flips and conjugates correspond.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open Morita.Bimodule (tmul)

noncomputable section

namespace Canon.Bridge

open Alg2 (counitPairing unitPairing)

variable {k : Type u} [CommRing k] {A B C : Alg2 k}

/-- The counit of the context of an adjoint equivalence. -/
def toCounit (e : A ≌ B) : toBim e.inv ≫ toBim e.hom ≅ 𝟙 (toMorita A) :=
  (toBimComp e.hom e.inv).symm ≪≫ toBimIso e.unit.symm ≪≫ toBimId A

/-- The inverse unit of the context of an adjoint equivalence. -/
def toUnitInv (e : A ≌ B) : toBim e.hom ≫ toBim e.inv ≅ 𝟙 (toMorita B) :=
  (toBimComp e.inv e.hom).symm ≪≫ toBimIso e.counit ≪≫ toBimId B

/-- The values of the counit are the unit pairing. -/
theorem toCounit_hom_tmul (e : A ≌ B) (n : Alg2.space e.inv) (m : Alg2.space e.hom) :
    (toCounit e).hom (tmul (toBim e.inv).str (toBim e.hom).str (toBimElt _ n) (toBimElt _ m)) =
      (unitPairing e n m : A) :=
  rfl

/-- The values of the inverse unit are the counit pairing. -/
theorem toUnitInv_hom_tmul (e : A ≌ B) (m : Alg2.space e.hom) (n : Alg2.space e.inv) :
    (toUnitInv e).hom (tmul (toBim e.hom).str (toBim e.inv).str (toBimElt _ m) (toBimElt _ n)) =
      (counitPairing e m n : B) :=
  rfl

/-- An adjoint equivalence of `Canon.Alg2` as a Morita context. -/
def toContext (e : A ≌ B) : _root_.Morita.Context (toMorita A) (toMorita B) :=
  _root_.Morita.Context.ofPairing (toBim e.hom) (toBim e.inv) (toCounit e) (toUnitInv e)
    (_root_.Morita.Alg2.hom₂_ext₃ fun (m : Alg2.space e.hom) (n : Alg2.space e.inv)
      (m' : Alg2.space e.hom) => (Alg2.pairing_assoc e m n m').symm)
    (_root_.Morita.Alg2.hom₂_ext₃' fun (n : Alg2.space e.inv) (m : Alg2.space e.hom)
      (n' : Alg2.space e.inv) => Alg2.pairing_assoc' e n m n')

/-- The pairing into the source algebra. -/
@[simp]
theorem pairA_toContext (e : A ≌ B) (n : Alg2.space e.inv) (m : Alg2.space e.hom) :
    (toContext e).pairA (toBimElt _ n) (toBimElt _ m) = unitPairing e n m :=
  rfl

/-- The pairing into the target algebra. -/
@[simp]
theorem pairB_toContext (e : A ≌ B) (m : Alg2.space e.hom) (n : Alg2.space e.inv) :
    (toContext e).pairB (toBimElt _ m) (toBimElt _ n) = counitPairing e m n :=
  rfl

/-- An isomorphism of adjoint equivalences as an isomorphism of Morita contexts. -/
def toContextIso {e e' : A ≌ B} (α : EquivalenceIso e e') : toContext e ≅ toContext e' :=
  _root_.Morita.Context.isoMk (c := toContext e) (c' := toContext e') (toBimIso α.homIso)
    (toBimIso α.invIso)
    (_root_.Morita.Alg2.hom₂_ext₂ fun (m : Alg2.space e.hom) (n : Alg2.space e.inv) =>
      Alg2.counitPairing_equivalenceIso α m n)
    (_root_.Morita.Alg2.hom₂_ext₂ fun (n : Alg2.space e.inv) (m : Alg2.space e.hom) =>
      Alg2.unitPairing_equivalenceIso α n m)

/-- The first map of the translated isomorphism. -/
@[simp]
theorem toContextIso_hom_f {e e' : A ≌ B} (α : EquivalenceIso e e') :
    (toContextIso α).hom.f = toBimMap α.homIso.hom :=
  rfl

/-- The second map of the translated isomorphism. -/
@[simp]
theorem toContextIso_hom_g {e e' : A ≌ B} (α : EquivalenceIso e e') :
    (toContextIso α).hom.g = toBimMap α.invIso.hom :=
  rfl

section IsoParts

variable {A' B' : _root_.Morita.Alg2 k} {c c' : _root_.Morita.Context A' B'}

/-- The isomorphism of the first bimodules of an isomorphism of Morita contexts. -/
@[simps]
def contextIsoM (p : c ≅ c') : c.M ≅ c'.M where
  hom := p.hom.f
  inv := p.inv.f
  hom_inv_id := congrArg _root_.Morita.Context.Hom.f p.hom_inv_id
  inv_hom_id := congrArg _root_.Morita.Context.Hom.f p.inv_hom_id

/-- An isomorphism of Morita contexts gives one of their inverses. -/
@[simps]
def contextSymmIso (p : c ≅ c') : c.symm ≅ c'.symm where
  hom := _root_.Morita.Context.symmMap p.hom
  inv := _root_.Morita.Context.symmMap p.inv
  hom_inv_id := by rw [← _root_.Morita.Context.symmMap_comp, Iso.hom_inv_id]; rfl
  inv_hom_id := by rw [← _root_.Morita.Context.symmMap_comp, Iso.inv_hom_id]; rfl

/-- The isomorphism of the second bimodules of an isomorphism of Morita contexts. -/
@[simps]
def contextIsoN (p : c ≅ c') : c.N ≅ c'.N where
  hom := p.hom.g
  inv := p.inv.g
  hom_inv_id := congrArg _root_.Morita.Context.Hom.g p.hom_inv_id
  inv_hom_id := congrArg _root_.Morita.Context.Hom.g p.inv_hom_id

/-- Morphisms into a context that agree on the first bimodules agree, if that map is onto. -/
theorem contextHom_ext_f {p q : c ⟶ c'} (h : p.f = q.f) (hp : Function.Surjective p.f) :
    p = q := by
  refine _root_.Morita.Context.Hom.ext h
    (_root_.Morita.Alg2.hom₂_ext_apply fun n => ?_)
  have key : ∀ m', c'.pairA (p.g n) m' = c'.pairA (q.g n) m' := fun m' => by
    obtain ⟨m, rfl⟩ := hp m'
    show c'.counit.hom (tmul c'.N.str c'.M.str (p.g n) (p.f m)) =
      c'.counit.hom (tmul c'.N.str c'.M.str (q.g n) (p.f m))
    rw [p.counit_apply]
    conv_rhs => rw [h, q.counit_apply]
  have h₁ : ∀ b : B'.carrier, c'.N.str.rsmul (op b) (p.g n) = c'.N.str.rsmul (op b) (q.g n) := by
    intro b
    have hb : (c'.unit.inv (c'.unit.hom b) : B'.carrier) = b :=
      _root_.Morita.Alg2.hom_inv_apply c'.unit b
    rw [← hb]
    induction c'.unit.hom b using _root_.Morita.Bimodule.Tensor.induction_on with
    | zero => simp
    | tmul m' n' => rw [← c'.lsmul_pairA, ← c'.lsmul_pairA, key]
    | add z w hz hw =>
      rw [map_add]
      erw [MulOpposite.op_add, map_add]
      simp only [LinearMap.add_apply]
      exact congrArg₂ (· + ·) hz hw
  simpa using h₁ 1

/-- An isomorphism of contexts is determined by its first map. -/
theorem contextIso_ext_f {p q : c ≅ c'} (h : ∀ m, p.hom.f m = q.hom.f m) : p = q :=
  Iso.ext (contextHom_ext_f (_root_.Morita.Alg2.hom₂_ext_apply h)
    fun m' => ⟨p.inv.f m', _root_.Morita.Alg2.inv_hom_apply (contextIsoM p) m'⟩)

/-- A map of contexts followed by a composite of maps, on an element with a pure image. -/
theorem comp_compMap_f_apply {X Y Z : _root_.Morita.Alg2 k} {d : _root_.Morita.Context X Z}
    {c₁ c₁' : _root_.Morita.Context X Y} {c₂ c₂' : _root_.Morita.Context Y Z}
    (p : d ⟶ c₁.comp c₂) (P : c₁ ⟶ c₁') (Q : c₂ ⟶ c₂') {x : d.M.carrier} {u : c₂.M.carrier}
    {v : c₁.M.carrier} (h : p.f x = tmul c₂.M.str c₁.M.str u v) :
    (p ≫ _root_.Morita.Context.compMap P Q).f x = tmul c₂'.M.str c₁'.M.str (Q.f u) (P.f v) := by
  rw [_root_.Morita.Context.comp_f, _root_.Morita.Alg2.comp₂_apply, h,
    _root_.Morita.Context.compMap_f_tmul]

end IsoParts

/-- An isomorphism of translated contexts as an isomorphism of adjoint equivalences. -/
def ofContextIso {e e' : A ≌ B} (p : toContext e ≅ toContext e') : EquivalenceIso e e' :=
  Alg2.equivalenceIsoOfPairing (preimageBimIso (contextIsoM p)) (preimageBimIso (contextIsoN p))
    fun m n => p.hom.unit_inv_apply (toBimElt _ m) (toBimElt _ n)

/-- Going forth and back on isomorphisms gives the isomorphism back. -/
@[simp]
theorem toContextIso_ofContextIso {e e' : A ≌ B} (p : toContext e ≅ toContext e') :
    toContextIso (ofContextIso p) = p :=
  contextIso_ext_f fun _ => rfl

/-- Translation is injective on isomorphisms. -/
theorem toContextIso_injective {e e' : A ≌ B} {α β : EquivalenceIso e e'}
    (h : toContextIso α = toContextIso β) : α = β :=
  Alg2.equivalenceIso_ext_hom fun m =>
    congrArg (fun p : toContext e ≅ toContext e' =>
      (toBimElt e'.hom).symm (p.hom.f (toBimElt e.hom m))) h

/-- Translation takes composites of isomorphisms to composites. -/
theorem toContextIso_trans {e e' e'' : A ≌ B} (α : EquivalenceIso e e')
    (β : EquivalenceIso e' e'') :
    toContextIso (α.trans β) = toContextIso α ≪≫ toContextIso β :=
  contextIso_ext_f fun _ => rfl

/-- The unit bimodule of a Morita context of `Morita.Alg2`, translated. -/
def ofUnit (c : _root_.Morita.Context (toMorita A) (toMorita B)) :
    𝟙 A ≅ ofBim c.M ≫ ofBim c.N :=
  preimageBimIso (toBimId A ≪≫ c.counit.symm ≪≫
    whiskerLeftIso c.N (toBimOfBim c.M).symm ≪≫
    whiskerRightIso (toBimOfBim c.N).symm (toBim (ofBim c.M)) ≪≫
    (toBimComp (ofBim c.M) (ofBim c.N)).symm)

/-- The counit of a Morita context of `Morita.Alg2`, translated. -/
def ofCounit (c : _root_.Morita.Context (toMorita A) (toMorita B)) :
    ofBim c.N ≫ ofBim c.M ≅ 𝟙 B :=
  preimageBimIso (toBimComp (ofBim c.N) (ofBim c.M) ≪≫
    whiskerRightIso (toBimOfBim c.M) (toBim (ofBim c.N)) ≪≫
    whiskerLeftIso c.M (toBimOfBim c.N) ≪≫ c.unit.symm ≪≫ (toBimId B).symm)

/-- The values of the translated counit. -/
theorem app_ofCounit_cmk (c : _root_.Morita.Context (toMorita A) (toMorita B))
    (m : c.M.carrier) (n : c.N.carrier) :
    Alg2.app (ofCounit c).hom (Alg2.cmk (ofBim c.N) (ofBim c.M) (ofBimElt c.M m)
      (ofBimElt c.N n)) = c.pairB m n := by
  simp only [ofCounit, app_preimageBimIso_hom, Iso.trans_hom,
    _root_.Morita.Alg2.comp₂_apply, toBimComp_hom_cmk]
  rfl

/-- The values of the translated inverse unit. -/
theorem app_ofUnit_inv_cmk (c : _root_.Morita.Context (toMorita A) (toMorita B))
    (n : c.N.carrier) (m : c.M.carrier) :
    Alg2.app (ofUnit c).inv (Alg2.cmk (ofBim c.M) (ofBim c.N) (ofBimElt c.N n)
      (ofBimElt c.M m)) = c.pairA n m := by
  simp only [ofUnit, app_preimageBimIso_inv, Iso.trans_inv, Iso.symm_inv,
    _root_.Morita.Alg2.comp₂_apply, toBimComp_hom_cmk]
  rfl

/-- A Morita context of `Morita.Alg2` as an adjoint equivalence of `Canon.Alg2`. -/
def ofContext (c : _root_.Morita.Context (toMorita A) (toMorita B)) : A ≌ B :=
  Alg2.mkContext (ofBim c.M) (ofBim c.N) (ofUnit c) (ofCounit c) fun m n m' => by
    obtain ⟨m, rfl⟩ := (ofBimElt c.M).surjective m
    obtain ⟨n, rfl⟩ := (ofBimElt c.N).surjective n
    obtain ⟨m', rfl⟩ := (ofBimElt c.M).surjective m'
    rw [app_ofCounit_cmk, app_ofUnit_inv_cmk]
    exact (c.rsmul_pairA m n m').symm

/-- The counit pairing of a translated context. -/
theorem counitPairing_ofContext (c : _root_.Morita.Context (toMorita A) (toMorita B))
    (m : c.M.carrier) (n : c.N.carrier) :
    counitPairing (ofContext c) (ofBimElt c.M m) (ofBimElt c.N n) = c.pairB m n :=
  app_ofCounit_cmk c m n

/-- The unit pairing of a translated context. -/
theorem unitPairing_ofContext (c : _root_.Morita.Context (toMorita A) (toMorita B))
    (n : c.N.carrier) (m : c.M.carrier) :
    unitPairing (ofContext c) (ofBimElt c.N n) (ofBimElt c.M m) = c.pairA n m :=
  app_ofUnit_inv_cmk c n m

/-- Going back and forth on contexts gives an isomorphic context. -/
def toContextOfContext (c : _root_.Morita.Context (toMorita A) (toMorita B)) :
    toContext (ofContext c) ≅ c :=
  _root_.Morita.Context.isoMk (c := toContext (ofContext c)) (c' := c) (toBimOfBim c.M)
    (toBimOfBim c.N)
    (_root_.Morita.Alg2.hom₂_ext₂ fun (m : c.M.carrier) (n : c.N.carrier) =>
      (counitPairing_ofContext c m n).symm)
    (_root_.Morita.Alg2.hom₂_ext₂ fun (n : c.N.carrier) (m : c.M.carrier) =>
      (unitPairing_ofContext c n m).symm)

/-- The identity context corresponds to the identity context. -/
def toContextId (A : Alg2 k) :
    toContext (Bicategory.Equivalence.id A) ≅ _root_.Morita.Context.refl (toMorita A) :=
  _root_.Morita.Context.isoMk (c := toContext (Bicategory.Equivalence.id A))
    (c' := _root_.Morita.Context.refl (toMorita A)) (toBimId A) (toBimId A)
    (_root_.Morita.Alg2.hom₂_ext₂ fun (a : A) (b : A) => (Alg2.counitPairing_id a b).symm)
    (_root_.Morita.Alg2.hom₂_ext₂ fun (b : A) (a : A) => (Alg2.unitPairing_id b a).symm)

/-- The inverse unit of a composite context, read through the comparisons of composites. -/
theorem compUnitInv_toContext (e : A ≌ B) (e' : B ≌ C) :
    ((toContext e).comp (toContext e')).unit.inv =
      ((toContext e).comp (toContext e')).M ◁ (toBimComp e'.inv e.inv).inv ≫
        (toBimComp e.hom e'.hom).inv ▷ (toContext (AdjointEquivalence.trans e e')).N ≫
          (toContext (AdjointEquivalence.trans e e')).unit.inv :=
  _root_.Morita.Alg2.hom₂_ext₂₂ fun (m' : Alg2.space e'.hom) (m : Alg2.space e.hom)
      (n : Alg2.space e.inv) (n' : Alg2.space e'.inv) =>
    ((_root_.Morita.Context.compUnitInv_hom_tmul (toContext e) (toContext e') _ _ _ _).trans
      ((Alg2.counitPairing_balance e' m' (counitPairing e m n) n').symm)).trans
        (Alg2.counitPairing_transMk e e' m' m n n').symm

/-- The counit of a composite context, read through the comparisons of composites. -/
theorem compCounit_toContext (e : A ≌ B) (e' : B ≌ C) :
    ((toContext e).comp (toContext e')).counit.hom =
      ((toContext e).comp (toContext e')).N ◁ (toBimComp e.hom e'.hom).inv ≫
        (toBimComp e'.inv e.inv).inv ▷ (toContext (AdjointEquivalence.trans e e')).M ≫
          (toContext (AdjointEquivalence.trans e e')).counit.hom :=
  _root_.Morita.Alg2.hom₂_ext₂₂ fun (n : Alg2.space e.inv) (n' : Alg2.space e'.inv)
      (m' : Alg2.space e'.hom) (m : Alg2.space e.hom) =>
    ((_root_.Morita.Context.compCounit_hom_tmul (toContext e) (toContext e') _ _ _ _).trans
      ((Alg2.unitPairing_balance e n (unitPairing e' n' m') m).symm)).trans
        (Alg2.unitPairing_transMk e e' m' m n n').symm

/-- Undoing two isomorphisms of bimodules in front of a 2-cell. -/
theorem whisker_cancel {X Y Z : _root_.Morita.Alg2 k} {M M' : X ⟶ Y} {N N' : Y ⟶ Z}
    {R : X ⟶ Z} (hM : M ≅ M') (hN : N ≅ N') (u : M ≫ N ⟶ R) {u' : M' ≫ N' ⟶ R}
    (h : u' = M' ◁ hN.inv ≫ hM.inv ▷ N ≫ u) : hM.hom ▷ N ≫ M' ◁ hN.hom ≫ u' = u := by
  rw [h, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
    ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- A composite of adjoint equivalences corresponds to the composite context. -/
def toContextTrans (e : A ≌ B) (e' : B ≌ C) :
    toContext (AdjointEquivalence.trans e e') ≅ (toContext e).comp (toContext e') :=
  _root_.Morita.Context.isoMk (c := toContext (AdjointEquivalence.trans e e'))
    (c' := (toContext e).comp (toContext e')) (toBimComp e.hom e'.hom) (toBimComp e'.inv e.inv)
    (whisker_cancel (toBimComp e.hom e'.hom) (toBimComp e'.inv e.inv) _
      (compUnitInv_toContext e e'))
    (whisker_cancel (toBimComp e'.inv e.inv) (toBimComp e.hom e'.hom) _
      (compCounit_toContext e e'))

/-- The comparison of composites on a pure tensor. -/
theorem toContextTrans_hom_f_cmk (e : A ≌ B) (e' : B ≌ C) (m' : Alg2.space e'.hom)
    (m : Alg2.space e.hom) :
    (toContextTrans e e').hom.f (toBimElt _ (Alg2.cmk e.hom e'.hom m' m)) =
      tmul (toBim e'.hom).str (toBim e.hom).str (toBimElt _ m') (toBimElt _ m) :=
  toBimComp_hom_cmk e.hom e'.hom m' m

/-- The reversed adjoint equivalence corresponds to the inverse context. -/
def toContextSymm (e : A ≌ B) :
    toContext (AdjointEquivalence.symm e) ≅ (toContext e).symm :=
  _root_.Morita.Context.isoMk (c := toContext (AdjointEquivalence.symm e))
    (c' := (toContext e).symm) (Iso.refl _) (Iso.refl _)
    (_root_.Morita.Alg2.hom₂_ext₂ fun (_ : Alg2.space e.inv) (_ : Alg2.space e.hom) => rfl)
    (_root_.Morita.Alg2.hom₂_ext₂ fun (_ : Alg2.space e.hom) (_ : Alg2.space e.inv) => rfl)

/-- The bimodule over the opposite algebras corresponds to the flip. -/
def toBimOp (M : A ⟶ B) : toBim (Alg2.opBimodule M) ≅ _root_.Morita.Alg2.flip (toBim M) :=
  _root_.Morita.BimoduleCat.isoMk (M := toBim (Alg2.opBimodule M))
    (N := _root_.Morita.Alg2.flip (toBim M))
    ((toBimElt (Alg2.opBimodule M)).symm ≪≫ₗ (Alg2.opElt M).symm ≪≫ₗ toBimElt M)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The context over the opposite algebras corresponds to the flipped context. -/
def toContextOp (e : A ≌ B) :
    toContext (Alg2.opContext e) ≅ (toContext e).flip :=
  _root_.Morita.Context.isoMk (c := toContext (Alg2.opContext e)) (c' := (toContext e).flip)
    (toBimOp e.hom) (toBimOp e.inv)
    (_root_.Morita.Alg2.hom₂_ext₂ fun (m : Alg2.space e.hom) (n : Alg2.space e.inv) =>
      (Alg2.counitPairing_opContext e m n).symm)
    (_root_.Morita.Alg2.hom₂_ext₂ fun (n : Alg2.space e.inv) (m : Alg2.space e.hom) =>
      (Alg2.unitPairing_opContext e n m).symm)

/-- The conjugate of a bimodule corresponds to the conjugate. -/
def toBimConj (M : A ⟶ Alg2.opp A) :
    toBim (Alg2.conjBimodule M) ≅
      _root_.Morita.Alg2.conjOp (A := toMorita A) (toBim M) :=
  _root_.Morita.BimoduleCat.isoMk (M := toBim (Alg2.conjBimodule M))
    (N := _root_.Morita.Alg2.conjOp (A := toMorita A) (toBim M))
    ((toBimElt (Alg2.conjBimodule M)).symm ≪≫ₗ (Alg2.conjElt M).symm ≪≫ₗ toBimElt M)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The conjugate of a bimodule in the other direction corresponds to the conjugate. -/
def toBimConjInv (N : Alg2.opp A ⟶ A) :
    toBim (Alg2.conjBimoduleInv N) ≅ _root_.Morita.Alg2.conj (A := toMorita A) (toBim N) :=
  _root_.Morita.BimoduleCat.isoMk (M := toBim (Alg2.conjBimoduleInv N))
    (N := _root_.Morita.Alg2.conj (A := toMorita A) (toBim N))
    ((toBimElt (Alg2.conjBimoduleInv N)).symm ≪≫ₗ (Alg2.conjEltInv N).symm ≪≫ₗ toBimElt N)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- A context between an algebra and its opposite, read in `Morita.Alg2`. -/
abbrev toContextToOp (s : A ≌ Alg2.opp A) :
    _root_.Morita.Context (toMorita A) (toMorita A).op :=
  toContext s

/-- The conjugate context corresponds to the conjugate context. -/
def toContextConj (s : A ≌ Alg2.opp A) :
    toContextToOp (Alg2.conjContext s) ≅ (toContextToOp s).conj :=
  _root_.Morita.Context.isoMk (c := toContextToOp (Alg2.conjContext s))
    (c' := (toContextToOp s).conj) (toBimConj s.hom) (toBimConjInv s.inv)
    (_root_.Morita.Alg2.hom₂_ext₂ fun (m : Alg2.space s.hom) (n : Alg2.space s.inv) =>
      (Alg2.counitPairing_conjContext s m n).symm)
    (_root_.Morita.Alg2.hom₂_ext₂ fun (n : Alg2.space s.inv) (m : Alg2.space s.hom) =>
      (Alg2.unitPairing_conjContext s n m).symm)

/-- The transfer of a context corresponds to the transfer. -/
def toContextTransfer (f : A ≌ B) (s : A ≌ Alg2.opp A) :
    toContextToOp (Alg2.transferContext f s) ≅
      _root_.Morita.Context.transfer (toContext f) (toContextToOp s) :=
  toContextTrans (AdjointEquivalence.trans (AdjointEquivalence.symm f) s)
      (AdjointEquivalence.symm (Alg2.opContext f)) ≪≫
    _root_.Morita.Context.compIso
      (toContextTrans (AdjointEquivalence.symm f) s ≪≫
        _root_.Morita.Context.compIso (toContextSymm f) (Iso.refl (toContextToOp s)))
      (toContextSymm (Alg2.opContext f) ≪≫ contextSymmIso (toContextOp f))

/-- The comparison of transfers on a generator. -/
theorem toContextTransfer_hom_f_mk (f : A ≌ B) (s : A ≌ Alg2.opp A) (y : Alg2.space f.inv)
    (m : Alg2.space s.hom) (x : Alg2.space f.inv) :
    (toContextTransfer f s).hom.f (toBimElt _ (Alg2.transferMk f s y m x)) =
      tmul (_root_.Morita.Alg2.flip (toBim f.inv)).str (toBim s.hom ≫ toBim f.inv).str
        (toBimElt f.inv y) (tmul (toBim s.hom).str (toBim f.inv).str (toBimElt _ m)
          (toBimElt _ x)) := by
  have h₁ := toContextTrans_hom_f_cmk (AdjointEquivalence.trans (AdjointEquivalence.symm f) s)
    (AdjointEquivalence.symm (Alg2.opContext f)) (Alg2.opElt f.inv y) (Alg2.cmk f.inv s.hom m x)
  have h₂ := toContextTrans_hom_f_cmk (AdjointEquivalence.symm f) s m x
  refine (comp_compMap_f_apply
    (toContextTrans (AdjointEquivalence.trans (AdjointEquivalence.symm f) s)
      (AdjointEquivalence.symm (Alg2.opContext f))).hom
    ((toContextTrans (AdjointEquivalence.symm f) s).hom ≫
      _root_.Morita.Context.compMap (toContextSymm f).hom (Iso.refl (toContextToOp s)).hom)
    ((toContextSymm (Alg2.opContext f)).hom ≫ (contextSymmIso (toContextOp f)).hom) h₁).trans ?_
  refine congrArg₂ (fun a b => tmul (_root_.Morita.Alg2.flip (toBim f.inv)).str
    (toBim s.hom ≫ toBim f.inv).str a b) rfl ?_
  exact (comp_compMap_f_apply (toContextTrans (AdjointEquivalence.symm f) s).hom
    (toContextSymm f).hom (Iso.refl (toContextToOp s)).hom h₂).trans rfl

end Canon.Bridge
