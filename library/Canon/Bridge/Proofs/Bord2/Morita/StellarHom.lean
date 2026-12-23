/-
Morphisms of stellar algebras in the two Morita bicategories.
-/
import Canon.Bridge.Proofs.Bord2.Morita.Stellar

/-!
# Morphisms of stellar Frobenius algebras in the two descriptions

The 1-morphisms and 2-morphisms of stellar separable symmetric Frobenius algebras agree in the two
descriptions of the Morita bicategory, up to the canonical isomorphism of transfers.

## Main definitions

* `Canon.Bridge.toFrobStarHom`, `Canon.Bridge.ofFrobStarHom`: the correspondence of 1-morphisms.
* `Canon.Bridge.toFrobStarHom₂`, `Canon.Bridge.ofFrobStarHom₂`: the bijection of 2-morphisms.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open Morita.Bimodule (tmul)

noncomputable section

namespace Canon.Bridge

variable {k : Type u} [CommRing k] {A B : Alg2 k}

/-- An isomorphism of contexts gives one of transferred contexts. -/
@[simps]
def contextTransferLeftIso {A' B' : _root_.Morita.Alg2 k}
    {f f' : _root_.Morita.Context A' B'} (α : f ≅ f') (s : _root_.Morita.Context A' A'.op) :
    _root_.Morita.Context.transfer f s ≅ _root_.Morita.Context.transfer f' s where
  hom := _root_.Morita.Context.transferMapLeft α.hom s
  inv := _root_.Morita.Context.transferMapLeft α.inv s
  hom_inv_id := by
    rw [← _root_.Morita.Context.transferMapLeft_comp, α.hom_inv_id,
      _root_.Morita.Context.transferMapLeft_id]
  inv_hom_id := by
    rw [← _root_.Morita.Context.transferMapLeft_comp, α.inv_hom_id,
      _root_.Morita.Context.transferMapLeft_id]

/-- The pure element `y ⊗ (m ⊗ x)` of the bimodule of a translated transfer. -/
def transferTmul (f : A ≌ B) (s : A ≌ Alg2.opp A) (y : Alg2.space f.inv) (m : Alg2.space s.hom)
    (x : Alg2.space f.inv) :
    (_root_.Morita.Context.transfer (toContext f) (toContextToOp s)).M.carrier :=
  tmul (_root_.Morita.Alg2.flip (toBim f.inv)).str (toBim s.hom ≫ toBim f.inv).str
    (toBimElt f.inv y)
    (tmul (toBim s.hom).str (toBim f.inv).str (toBimElt s.hom m) (toBimElt f.inv x))

/-- The inverse comparison of transfers on a generator. -/
theorem toContextTransfer_inv_f_tmul (f : A ≌ B) (s : A ≌ Alg2.opp A) (y : Alg2.space f.inv)
    (m : Alg2.space s.hom) (x : Alg2.space f.inv) :
    (toContextTransfer f s).inv.f (transferTmul f s y m x) =
      toBimElt _ (Alg2.transferMk f s y m x) :=
  (congrArg (fun z => (toContextTransfer f s).inv.f z)
      (toContextTransfer_hom_f_mk f s y m x).symm).trans
    (_root_.Morita.Alg2.hom_inv_apply (contextIsoM (toContextTransfer f s))
      (toBimElt _ (Alg2.transferMk f s y m x)))

/-- Maps out of a translated transfer that agree on generators agree. -/
theorem transfer_hom_ext {f : A ≌ B} {s : A ≌ Alg2.opp A}
    {R : (toMorita B).op ⟶ toMorita B}
    {p q : (_root_.Morita.Context.transfer (toContext f) (toContextToOp s)).M ⟶ R}
    (h : ∀ y m x, p (transferTmul f s y m x) = q (transferTmul f s y m x)) : p = q :=
  _root_.Morita.Alg2.hom₂_ext₃' fun (y : Alg2.space f.inv) (m : Alg2.space s.hom)
    (x : Alg2.space f.inv) => h y m x

/-- Translation commutes with the transfer of isomorphisms of contexts. -/
theorem toContextTransfer_inv_naturality {f f' : A ≌ B} (γ : EquivalenceIso f f')
    (s : A ≌ Alg2.opp A) :
    contextTransferLeftIso (toContextIso γ) (toContextToOp s) ≪≫ (toContextTransfer f' s).symm =
      (toContextTransfer f s).symm ≪≫
        toContextIso (B := Alg2.opp B) (Alg2.transferCongr γ s) := by
  refine Iso.ext (contextHom_ext_f (transfer_hom_ext fun y m x => ?_) ?_)
  · refine (toContextTransfer_inv_f_tmul f' s (Alg2.app γ.invIso.hom y) m
      (Alg2.app γ.invIso.hom x)).trans ?_
    exact ((congrArg (fun z => toBimMap (Alg2.transferCongr γ s).homIso.hom z)
      (toContextTransfer_inv_f_tmul f s y m x)).trans
        (congrArg (toBimElt _) (Alg2.app_transferCongr_homIso γ y m x))).symm
  · exact fun z => ⟨_, _root_.Morita.Alg2.inv_hom_apply (contextIsoM
      (contextTransferLeftIso (toContextIso γ) (toContextToOp s) ≪≫
        (toContextTransfer f' s).symm)) z⟩

section Hom

variable {X Y : StellarFrobenius k}

/-- The isomorphism of the translated transfer with the translated target. -/
def toFrobStarHomIso (F : StellarFrobenius.Hom X Y) :
    ((toStellar X.stellar).transfer (toContext F.context)).s ≅ (toStellar Y.stellar).s :=
  (toContextTransfer F.context X.stellar.context).symm ≪≫
    toContextIso (B := Alg2.opp Y.algebra) F.iso

/-- The translated isomorphism on a generator. -/
theorem toFrobStarHomIso_tmul (F : StellarFrobenius.Hom X Y) (y : Alg2.space F.context.inv)
    (m : Alg2.space X.stellar.context.hom) (x : Alg2.space F.context.inv) :
    (toFrobStarHomIso F).hom.f (transferTmul F.context X.stellar.context y m x) =
      toBimElt Y.stellar.context.hom
        (Alg2.app F.iso.homIso.hom (Alg2.transferMk F.context X.stellar.context y m x)) :=
  congrArg (fun z => toBimMap F.iso.homIso.hom z)
    (toContextTransfer_inv_f_tmul F.context X.stellar.context y m x)

/-- A 1-morphism of `Canon.StellarFrobenius` as a 1-morphism of `Morita.FrobStar`. -/
def toFrobStarHom (F : StellarFrobenius.Hom X Y) :
    _root_.Morita.FrobStar.Hom (toFrobStarObj X) (toFrobStarObj Y) where
  f := toContext F.context
  φ := toFrobStarHomIso F
  φ_comp_σ := by
    refine contextHom_ext_f (transfer_hom_ext fun y m x => ?_) ?_
    · refine (congrArg (fun z => (toStellar Y.stellar).σ.hom.f z)
        (toFrobStarHomIso_tmul F y m x)).trans ?_
      refine ((toStellar_σ_f Y.stellar _).trans ?_).trans
        (toFrobStarHomIso_tmul F x
          ((Alg2.toConj X.stellar.context).symm (Alg2.app X.stellar.swap.homIso.hom m)) y).symm
      exact congrArg (toBimElt Y.stellar.context.hom)
        ((congrArg (Alg2.toConj Y.stellar.context).symm (F.app_swap y m x)).trans
          ((Alg2.toConj Y.stellar.context).symm_apply_apply _))
    · exact fun z => ⟨_, _root_.Morita.Alg2.inv_hom_apply
        (contextIsoM (toFrobStarHomIso F ≪≫ (toStellar Y.stellar).σ)) z⟩
  compatible := _root_.Morita.Context.isCompatible_of_pairing Y.isSymmetric.trace fun m n =>
    (Alg2.isFrobeniusCompatible_iff _ _ X.isSymmetric _).1 F.frobenius_compatible m n

/-- The condition on a 2-morphism in the two descriptions. -/
theorem toFrobStarHomIso_iff {F G : StellarFrobenius.Hom X Y}
    (γ : EquivalenceIso F.context G.context) :
    _root_.Morita.Context.transferMapLeft (toContextIso γ).hom (toStellar X.stellar).s ≫
        (toFrobStarHomIso G).hom = (toFrobStarHomIso F).hom ↔
      (Alg2.transferCongr γ X.stellar.context).trans G.iso = F.iso := by
  have h : contextTransferLeftIso (toContextIso γ) (toStellar X.stellar).s ≪≫ toFrobStarHomIso G =
      (toContextTransfer F.context X.stellar.context).symm ≪≫
        toContextIso (B := Alg2.opp Y.algebra)
          ((Alg2.transferCongr γ X.stellar.context).trans G.iso) :=
    ((Iso.trans_assoc _ _ _).symm.trans
      (congrArg (· ≪≫ toContextIso (B := Alg2.opp Y.algebra) G.iso)
        (toContextTransfer_inv_naturality γ X.stellar.context))).trans
      ((Iso.trans_assoc _ _ _).trans (congrArg
        ((toContextTransfer F.context X.stellar.context).symm ≪≫ ·)
        (toContextIso_trans (B := Alg2.opp Y.algebra) _ _).symm))
  refine ⟨fun e => toContextIso_injective (B := Alg2.opp Y.algebra) ?_, fun e => ?_⟩
  · exact Iso.ext ((cancel_epi (toContextTransfer F.context X.stellar.context).inv).1
      ((congrArg Iso.hom h).symm.trans e))
  · exact (congrArg Iso.hom h).trans (congrArg
      (fun a => (toContextTransfer F.context X.stellar.context).inv ≫
        (toContextIso (B := Alg2.opp Y.algebra) a).hom) e)

/-- A 2-morphism of `Canon.StellarFrobenius` as a 2-morphism of `Morita.FrobStar`. -/
def toFrobStarHom₂ {F G : StellarFrobenius.Hom X Y} (a : F ⟶ G) :
    toFrobStarHom F ⟶ toFrobStarHom G :=
  ⟨toContextIso a.iso, (toFrobStarHomIso_iff a.iso).2 a.comp_iso⟩

/-- The 2-morphism with a given translation. -/
def ofFrobStarHom₂ {F G : StellarFrobenius.Hom X Y} (b : toFrobStarHom F ⟶ toFrobStarHom G) :
    F ⟶ G where
  iso := ofContextIso b.α
  comp_iso := (toFrobStarHomIso_iff (ofContextIso b.α)).1
    ((congrArg (fun a : toContext F.context ≅ toContext G.context =>
        _root_.Morita.Context.transferMapLeft a.hom (toStellar X.stellar).s ≫
          (toFrobStarHomIso G).hom)
      (toContextIso_ofContextIso b.α)).trans b.map_comp_φ)

variable (G : _root_.Morita.FrobStar.Hom (toFrobStarObj X) (toFrobStarObj Y))

/-- The isomorphism with the target of a 1-morphism of `Morita.FrobStar`, read in
`Canon.Alg2`. -/
def ofFrobStarHomIso :
    EquivalenceIso (Alg2.transferContext (ofContext G.f) X.stellar.context) Y.stellar.context :=
  ofContextIso (B := Alg2.opp Y.algebra)
    (toContextTransfer (ofContext G.f) X.stellar.context ≪≫
      contextTransferLeftIso (toContextOfContext G.f) (toStellar X.stellar).s ≪≫ G.φ)

/-- The isomorphism read in `Canon.Alg2`, on a generator. -/
theorem app_ofFrobStarHomIso (y : G.f.N.carrier) (m : Alg2.space X.stellar.context.hom)
    (x : G.f.N.carrier) :
    Alg2.app (ofFrobStarHomIso G).homIso.hom (Alg2.transferMk (ofContext G.f) X.stellar.context
        (ofBimElt G.f.N y) m (ofBimElt G.f.N x)) =
      (toBimElt Y.stellar.context.hom).symm
        (G.φ.hom.f (tmul (_root_.Morita.Alg2.flip G.f.N).str
          ((toStellar X.stellar).s.M ≫ G.f.N).str y
          (tmul (toStellar X.stellar).s.M.str G.f.N.str (toBimElt X.stellar.context.hom m) x))) :=
  congrArg (fun z => (toBimElt Y.stellar.context.hom).symm (G.φ.hom.f
      ((_root_.Morita.Context.transferMapLeft (toContextOfContext G.f).hom
        (toStellar X.stellar).s).f z)))
    (toContextTransfer_hom_f_mk (ofContext G.f) X.stellar.context (ofBimElt G.f.N y) m
      (ofBimElt G.f.N x))

/-- A 1-morphism of `Morita.FrobStar` as a 1-morphism of `Canon.StellarFrobenius`. -/
def ofFrobStarHom : StellarFrobenius.Hom X Y where
  context := ofContext G.f
  iso := ofFrobStarHomIso G
  swap_comp := StellarHom.swap_comp_of_app _ _ fun y m x => by
    obtain ⟨y, rfl⟩ := (ofBimElt G.f.N).surjective y
    obtain ⟨x, rfl⟩ := (ofBimElt G.f.N).surjective x
    rw [app_ofFrobStarHomIso, app_ofFrobStarHomIso]
    have h := congrArg (fun q : ((toStellar X.stellar).transfer G.f).s ⟶
        (toStellar Y.stellar).s.conj => q.f (tmul (_root_.Morita.Alg2.flip G.f.N).str
          ((toStellar X.stellar).s.M ≫ G.f.N).str y
          (tmul (toStellar X.stellar).s.M.str G.f.N.str (toBimElt X.stellar.context.hom m) x)))
      G.φ_comp_σ
    exact (LinearEquiv.symm_apply_eq _).1 (congrArg (toBimElt Y.stellar.context.hom).symm h)
  frobenius_compatible := (Alg2.isFrobeniusCompatible_iff _ _ X.isSymmetric _).2 fun m n => by
    obtain ⟨m, rfl⟩ := (ofBimElt G.f.M).surjective m
    obtain ⟨n, rfl⟩ := (ofBimElt G.f.N).surjective n
    exact (congrArg Y.frobenius.counit (counitPairing_ofContext G.f m n)).trans
      ((G.compatible.pairing m n).trans
        (congrArg X.frobenius.counit (unitPairing_ofContext G.f n m)).symm)

/-- Translating back and forth gives an isomorphic 1-morphism. -/
def toFrobStarHomOfFrobStarHom : toFrobStarHom (ofFrobStarHom G) ≅ G :=
  _root_.Morita.FrobStar.Hom.isoMk ⟨toContextOfContext G.f, by
    exact (congrArg Iso.hom
      ((congrArg ((toContextTransfer (ofContext G.f) X.stellar.context).symm ≪≫ ·)
        (toContextIso_ofContextIso (B := Alg2.opp Y.algebra)
          (toContextTransfer (ofContext G.f) X.stellar.context ≪≫
            contextTransferLeftIso (toContextOfContext G.f) (toStellar X.stellar).s ≪≫ G.φ))).trans
        (Iso.symm_self_id_assoc _ _))).symm⟩

end Hom

end Canon.Bridge
