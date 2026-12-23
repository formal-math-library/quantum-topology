/-
The two bicategories of stellar Frobenius algebras.
-/
import Canon.Bridge.Proofs.Biequivalence
import Canon.Bridge.Proofs.Bord2.Morita.StellarHom

/-!
# The two bicategories of stellar Frobenius algebras are equivalent

## Main definitions and results

* `Canon.Bridge.toFrobStar k`: the homomorphism from `Canon.StellarFrobenius k` to
  `Morita.FrobStar k`.
* `Canon.Bridge.isBiequivalence_toFrobStar`, `Canon.Bridge.isEquivalence_toFrobStar`: it is an
  equivalence of bicategories.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open Morita.Bimodule (tmul)

noncomputable section

namespace Canon.Bridge

variable {k : Type u} [CommRing k]

section Induction

variable {A B C D : Alg2 k}

/-- Maps out of a translated composite agree when they agree on pure tensors. -/
theorem toBimComp_ext_apply {f : A ⟶ B} {g : B ⟶ C} {R : toMorita C ⟶ toMorita A}
    {p q : toBim (f ≫ g) ⟶ R}
    (h : ∀ n m, p (toBimElt (f ≫ g) (Alg2.cmk f g n m)) =
      q (toBimElt (f ≫ g) (Alg2.cmk f g n m)))
    (z : (toBim (f ≫ g)).carrier) : p z = q z := by
  obtain ⟨z, rfl⟩ := (toBimElt (f ≫ g)).surjective z
  induction z using Alg2.cmk_induction f g with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul n m => exact h n m
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Maps out of a translated threefold composite agree when they agree on pure tensors. -/
theorem toBimComp_ext₃_apply {f : A ⟶ B} {g : B ⟶ C} {l : C ⟶ D}
    {R : toMorita D ⟶ toMorita A} {p q : toBim ((f ≫ g) ≫ l) ⟶ R}
    (h : ∀ x y w, p (toBimElt ((f ≫ g) ≫ l) (Alg2.cmk (f ≫ g) l x (Alg2.cmk f g y w))) =
      q (toBimElt ((f ≫ g) ≫ l) (Alg2.cmk (f ≫ g) l x (Alg2.cmk f g y w))))
    (z : (toBim ((f ≫ g) ≫ l)).carrier) : p z = q z := by
  refine toBimComp_ext_apply (fun x v => ?_) z
  induction v using Alg2.cmk_induction f g with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul y w => exact h x y w
  | add v v' hv hv' => rw [map_add, map_add, map_add, map_add, hv, hv']

end Induction

variable {X Y Z : StellarFrobenius k}

/-- The identity 1-morphism corresponds to the identity 1-morphism. -/
def toFrobStarId (X : StellarFrobenius k) :
    toFrobStarHom (StellarFrobenius.Hom.id X) ≅ _root_.Morita.FrobStar.Hom.id (toFrobStarObj X) :=
  _root_.Morita.FrobStar.Hom.isoMk ⟨toContextId X.algebra, by
    refine contextHom_ext_f (transfer_hom_ext fun y m x => ?_) ?_
    · obtain ⟨y, rfl⟩ := (Alg2.idEltInv X.algebra).surjective y
      obtain ⟨x, rfl⟩ := (Alg2.idEltInv X.algebra).surjective x
      refine Eq.trans ?_ (toFrobStarHomIso_tmul (StellarFrobenius.Hom.id X) _ m _).symm
      exact congrArg (toBimElt X.stellar.context.hom)
        (Alg2.app_transferId_homIso (s := X.stellar.context) y m x).symm
    · exact fun z => ⟨_, _root_.Morita.Alg2.inv_hom_apply (contextIsoM
        (contextTransferLeftIso (toContextId X.algebra) (toStellar X.stellar).s ≪≫
          _root_.Morita.Context.transferRefl (toStellar X.stellar).s)) z⟩⟩

/-- A composite 1-morphism corresponds to the composite. -/
def toFrobStarComp (F : StellarFrobenius.Hom X Y) (G : StellarFrobenius.Hom Y Z) :
    toFrobStarHom (F.comp G) ≅ (toFrobStarHom F).comp (toFrobStarHom G) :=
  (_root_.Morita.FrobStar.Hom.isoMk
    (F := (toFrobStarHom F).comp (toFrobStarHom G)) (G := toFrobStarHom (F.comp G))
    ⟨(toContextTrans F.context G.context).symm, by
      refine contextHom_ext_f
        (_root_.Morita.Alg2.hom₂_ext_flip₂₃ fun (yf : Alg2.space F.context.inv)
          (yg : Alg2.space G.context.inv) (m : Alg2.space X.stellar.context.hom)
          (xf : Alg2.space F.context.inv) (xg : Alg2.space G.context.inv) => ?_) ?_
      · refine (toFrobStarHomIso_tmul (F.comp G) (Alg2.transMkInv F.context G.context yf yg) m
          (Alg2.transMkInv F.context G.context xf xg)).trans ?_
        refine (congrArg (toBimElt Z.stellar.context.hom)
          (StellarHom.app_compIso F.toStellarHom G.toStellarHom yf yg m xf xg)).trans ?_
        refine (toFrobStarHomIso_tmul G yg _ xg).symm.trans ?_
        exact congrArg (fun a => (toFrobStarHomIso G).hom.f
          (tmul (_root_.Morita.Alg2.flip (toBim G.context.inv)).str
            (toBim Y.stellar.context.hom ≫ toBim G.context.inv).str (toBimElt G.context.inv yg)
            (tmul (toBim Y.stellar.context.hom).str (toBim G.context.inv).str a
              (toBimElt G.context.inv xg)))) (toFrobStarHomIso_tmul F yf m xf).symm
      · exact fun z => ⟨_, _root_.Morita.Alg2.inv_hom_apply (contextIsoM
          (contextTransferLeftIso (toContextTrans F.context G.context).symm
              (toStellar X.stellar).s ≪≫ toFrobStarHomIso (F.comp G))) z⟩⟩).symm

/-- The homomorphism from `Canon.StellarFrobenius k` to `Morita.FrobStar k`. -/
def toFrobStar (k : Type u) [CommRing k] : StellarFrobenius k ⥤ᵖ _root_.Morita.FrobStar k where
  obj := toFrobStarObj
  map F := toFrobStarHom F
  map₂ a := toFrobStarHom₂ a
  map₂_id _ := _root_.Morita.Stellar.Hom₂.ext (contextIso_ext_f fun _ => rfl)
  map₂_comp _ _ := _root_.Morita.Stellar.Hom₂.ext (contextIso_ext_f fun _ => rfl)
  mapId := toFrobStarId
  mapComp F G := toFrobStarComp F G
  map₂_whisker_left F G G' η := _root_.Morita.Stellar.Hom₂.ext <| contextIso_ext_f fun z => by
    refine toBimComp_ext_apply (f := F.context.hom) (g := G.context.hom) (fun n m => ?_) z
    refine Eq.trans ?_ (congrArg (fun v => ((toBimMap η.iso.homIso.hom ▷ toBim F.context.hom ≫
      toBim G'.context.hom ◁ 𝟙 (toBim F.context.hom)) ≫
        (toBimComp F.context.hom G'.context.hom).inv) v)
      (toBimComp_hom_cmk F.context.hom G.context.hom n m).symm)
    exact congrArg (toBimElt _) (Alg2.app_whiskerLeft_cmk F.context.hom G.context.hom
      η.iso.homIso.hom n m)
  map₂_whisker_right {a b c F G} η H := _root_.Morita.Stellar.Hom₂.ext <|
    contextIso_ext_f fun z => by
      refine toBimComp_ext_apply (f := F.context.hom) (g := H.context.hom) (fun n m => ?_) z
      refine Eq.trans ?_ (congrArg (fun v => ((𝟙 (toBim H.context.hom) ▷ toBim F.context.hom ≫
        toBim H.context.hom ◁ toBimMap η.iso.homIso.hom) ≫
          (toBimComp G.context.hom H.context.hom).inv) v)
        (toBimComp_hom_cmk F.context.hom H.context.hom n m).symm)
      exact congrArg (toBimElt _) (Alg2.app_whiskerRight_cmk F.context.hom H.context.hom
        η.iso.homIso.hom n m)
  map₂_associator F G H := _root_.Morita.Stellar.Hom₂.ext <| contextIso_ext_f fun z => by
    refine toBimComp_ext₃_apply (f := F.context.hom) (g := G.context.hom) (l := H.context.hom)
      (fun x y w => ?_) z
    refine Eq.trans ?_ (congrArg
      (fun v => ((𝟙 (toBim H.context.hom) ▷ toBim (F.context.hom ≫ G.context.hom) ≫
        toBim H.context.hom ◁ (toBimComp F.context.hom G.context.hom).hom) ≫
        (α_ (toBim H.context.hom) (toBim G.context.hom) (toBim F.context.hom)).inv ≫
          ((toBimComp G.context.hom H.context.hom).inv ▷ toBim F.context.hom ≫
            toBim (G.context.hom ≫ H.context.hom) ◁ 𝟙 (toBim F.context.hom)) ≫
            (toBimComp F.context.hom (G.context.hom ≫ H.context.hom)).inv) v)
      (toBimComp_hom_cmk (F.context.hom ≫ G.context.hom) H.context.hom x _).symm)
    refine Eq.trans ?_ (congrArg (fun v =>
      ((α_ (toBim H.context.hom) (toBim G.context.hom) (toBim F.context.hom)).inv ≫
        ((toBimComp G.context.hom H.context.hom).inv ▷ toBim F.context.hom ≫
          toBim (G.context.hom ≫ H.context.hom) ◁ 𝟙 (toBim F.context.hom)) ≫
          (toBimComp F.context.hom (G.context.hom ≫ H.context.hom)).inv)
        (tmul (toBim H.context.hom).str (toBim G.context.hom ≫ toBim F.context.hom).str
          (toBimElt H.context.hom x) v))
      (toBimComp_hom_cmk F.context.hom G.context.hom y w).symm)
    exact congrArg (toBimElt _)
      (Alg2.app_associator_hom_cmk F.context.hom G.context.hom H.context.hom x y w)
  map₂_left_unitor {a b} F := _root_.Morita.Stellar.Hom₂.ext <| contextIso_ext_f fun z => by
    refine toBimComp_ext_apply (f := 𝟙 a.algebra) (g := F.context.hom) (fun n m => ?_) z
    refine Eq.trans ?_ (congrArg (fun v => ((𝟙 (toBim F.context.hom) ▷ toBim (𝟙 a.algebra) ≫
      toBim F.context.hom ◁ (toBimId a.algebra).hom) ≫ (ρ_ (toBim F.context.hom)).hom) v)
      (toBimComp_hom_cmk (𝟙 a.algebra) F.context.hom n m).symm)
    exact congrArg (toBimElt _) (Alg2.app_leftUnitor_hom_cmk F.context.hom n m)
  map₂_right_unitor {a b} F := _root_.Morita.Stellar.Hom₂.ext <| contextIso_ext_f fun z => by
    refine toBimComp_ext_apply (f := F.context.hom) (g := 𝟙 b.algebra) (fun n m => ?_) z
    refine Eq.trans ?_ (congrArg (fun v => (((toBimId b.algebra).hom ▷ toBim F.context.hom ≫
      𝟙 (toMorita b.algebra) ◁ 𝟙 (toBim F.context.hom)) ≫ (λ_ (toBim F.context.hom)).hom) v)
      (toBimComp_hom_cmk F.context.hom (𝟙 b.algebra) n m).symm)
    exact congrArg (toBimElt _) (Alg2.app_rightUnitor_hom_cmk F.context.hom n m)

/-- The functor on each category of 1-morphisms is faithful. -/
theorem faithful_mapFunctor_toFrobStar (X Y : StellarFrobenius k) :
    ((toFrobStar k).mapFunctor X Y).Faithful where
  map_injective h := StellarHom.Hom₂.ext
    (toContextIso_injective (congrArg _root_.Morita.Stellar.Hom₂.α h))

/-- The functor on each category of 1-morphisms is full. -/
theorem full_mapFunctor_toFrobStar (X Y : StellarFrobenius k) :
    ((toFrobStar k).mapFunctor X Y).Full where
  map_surjective b := ⟨ofFrobStarHom₂ b,
    _root_.Morita.Stellar.Hom₂.ext (toContextIso_ofContextIso b.α)⟩

/-- The functor on each category of 1-morphisms is essentially surjective. -/
theorem essSurj_mapFunctor_toFrobStar (X Y : StellarFrobenius k) :
    ((toFrobStar k).mapFunctor X Y).EssSurj where
  mem_essImage G := ⟨ofFrobStarHom G, ⟨toFrobStarHomOfFrobStarHom G⟩⟩

section EssSurj

variable {U V : _root_.Morita.FrobStar k}

/-- A 1-morphism from objects with the same algebra and form and isomorphic stellar structures. -/
def frobStarHomOfStellarIso {A : _root_.Morita.Alg2 k} {S T : _root_.Morita.Stellar A}
    (p : S.s ≅ T.s) (hp : S.σ.hom ≫ _root_.Morita.Context.conjMap p.hom = p.hom ≫ T.σ.hom) :
    _root_.Morita.Stellar.Hom S T where
  f := _root_.Morita.Context.refl A
  φ := _root_.Morita.Context.transferRefl S.s ≪≫ p
  φ_comp_σ :=
    ((Category.assoc _ _ _).trans
      ((congrArg ((_root_.Morita.Context.transferRefl S.s).hom ≫ ·) hp.symm).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _root_.Morita.Context.conjMap p.hom)
            (_root_.Morita.Context.transferRefl_comp_conj S.σ.hom))))).trans
      ((Category.assoc _ _ _).trans (congrArg
        (((S.transfer (_root_.Morita.Context.refl A)).σ.hom) ≫ ·)
        (_root_.Morita.Context.conjMap_comp _ _).symm))

/-- The law for the inverse of an isomorphism of stellar structures. -/
theorem stellarIso_symm_law {A : _root_.Morita.Alg2 k} {S T : _root_.Morita.Stellar A}
    (p : S.s ≅ T.s) (hp : S.σ.hom ≫ _root_.Morita.Context.conjMap p.hom = p.hom ≫ T.σ.hom) :
    T.σ.hom ≫ _root_.Morita.Context.conjMap p.inv = p.inv ≫ S.σ.hom := by
  rw [← cancel_epi p.hom, ← Category.assoc, ← hp, Category.assoc,
    ← _root_.Morita.Context.conjMap_comp, p.hom_inv_id, _root_.Morita.Context.conjMap_id,
    Category.comp_id, Iso.hom_inv_id_assoc]

/-- The composite of an isomorphism of stellar structures with its inverse is the identity. -/
def frobStarHomOfStellarIsoComp {A : _root_.Morita.Alg2 k} {S T : _root_.Morita.Stellar A}
    (p : S.s ≅ T.s) (hp : S.σ.hom ≫ _root_.Morita.Context.conjMap p.hom = p.hom ≫ T.σ.hom) :
    _root_.Morita.Stellar.Hom₂ (_root_.Morita.Stellar.Hom.id S)
      ((frobStarHomOfStellarIso p hp).comp
        (frobStarHomOfStellarIso p.symm (stellarIso_symm_law p hp))) :=
  _root_.Morita.Stellar.Hom₂.symm
    ⟨_root_.Morita.Context.leftUnitor (_root_.Morita.Context.refl A),
      (_root_.Morita.Context.transferMapLeft_leftUnitor (_root_.Morita.Context.refl A)
        (_root_.Morita.Context.transferRefl S.s).hom).trans
        (congrArg ((_root_.Morita.Context.transferComp _ _ S.s).hom ≫ ·) (by
          show _ = _root_.Morita.Context.transferMap _
              ((_root_.Morita.Context.transferRefl S.s).hom ≫ p.hom) ≫
            (_root_.Morita.Context.transferRefl T.s).hom ≫ p.inv
          rw [_root_.Morita.Context.transferMap_comp, Category.assoc,
            _root_.Morita.Context.transferRefl_naturality_assoc p.hom, p.hom_inv_id,
            Category.comp_id]))⟩

/-- Objects with the same algebra and form and isomorphic stellar structures are equivalent. -/
theorem areEquivalentObjects_of_stellarIso {A : _root_.Morita.Alg2 k}
    {S T : _root_.Morita.Stellar A} {e e' : TensorProduct k A.carrier A.carrier}
    {l : A.carrier →ₗ[k] k} {hs hs' hf hf' hS hT}
    (p : S.s ≅ T.s) (hp : S.σ.hom ≫ _root_.Morita.Context.conjMap p.hom = p.hom ≫ T.σ.hom) :
    AreEquivalentObjects (B := _root_.Morita.FrobStar k) ⟨A, S, e, l, hs, hf, hS⟩
      ⟨A, T, e', l, hs', hf', hT⟩ :=
  ⟨⟨frobStarHomOfStellarIso p hp, _root_.Morita.Context.isCompatible_refl hf.symmetric⟩,
    ⟨frobStarHomOfStellarIso p.symm (stellarIso_symm_law p hp),
      _root_.Morita.Context.isCompatible_refl hf.symmetric⟩,
    ⟨_root_.Morita.FrobStar.Hom.isoMk (frobStarHomOfStellarIsoComp p hp)⟩,
    ⟨(_root_.Morita.FrobStar.Hom.isoMk
      (frobStarHomOfStellarIsoComp p.symm (stellarIso_symm_law p hp))).symm⟩⟩

end EssSurj

set_option maxRecDepth 4000 in
/-- An object of `Morita.FrobStar` is equivalent to its double translation. -/
theorem areEquivalentObjects_ofFrobStarObj (Y : _root_.Morita.FrobStar k) :
    AreEquivalentObjects (toFrobStarObj (ofFrobStarObj Y)) Y :=
  areEquivalentObjects_of_stellarIso (A := Y.A) (T := Y.stellar)
    (S := toStellar (ofStellar (A := ofMorita Y.A) Y.stellar)) (e := Y.e) (e' := Y.e) (l := Y.form)
    (toContextOfContextToOp (A := ofMorita Y.A) Y.stellar.s)
    (toStellar_ofStellar_σ (A := ofMorita Y.A) Y.stellar)

/-- The comparison of the two bicategories of stellar Frobenius algebras is a biequivalence. -/
theorem isBiequivalence_toFrobStar (k : Type u) [CommRing k] :
    IsBiequivalence (toFrobStar k) where
  essSurj Y := ⟨ofFrobStarObj Y, areEquivalentObjects_ofFrobStarObj Y⟩
  isEquivalence_mapFunctor X Y :=
    { faithful := faithful_mapFunctor_toFrobStar X Y
      full := full_mapFunctor_toFrobStar X Y
      essSurj := essSurj_mapFunctor_toFrobStar X Y }

/-- The comparison of the two bicategories of stellar Frobenius algebras is an equivalence. -/
theorem isEquivalence_toFrobStar (k : Type u) [CommRing k] : (toFrobStar k).IsEquivalence :=
  isEquivalence_of_isBiequivalence (isBiequivalence_toFrobStar k)

end Canon.Bridge
