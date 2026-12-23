/-
The scans of layers along maps of colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapMaps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairPlanar
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.StepStable

/-!
# Scans along maps of colours

The cell of the scan of a layer is carried along a map of colours which carries exchanges of
colours to the cell of the scan in the new colours, up to a planar loop, and exactly when no two
colours have one image.  So such maps commute with the scans.

## Main definitions

* `Push.movedOf`: a scanned forest carried along a map of colours.
* `Push.IsScanCarried`: its cell is carried up to a planar loop.

## Main results

* `Push.isScanCarried_scanActCell`, `Push.isScanNatural_of_isBraidNatural`.
* `Push.scanActCell_map_of_injective`: maps without two colours of one image commute exactly.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer tensorHom tensorIso tensorId)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r : ℕ}
  {L L' : List PUnit.{u + 1}}

/-- A scanned forest carried along a map of colours. -/
abbrev movedOf (F : ColourMap D q r)
    (h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r) (s : NestScanned q L) :
    NestScanned r L :=
  ⟨(s.effect.moved D F h).count, (s.effect.moved D F h).effect,
    s.colouring.map (s.effect.moved D F h).map.toFun⟩

/-- The cell of a scanned forest is carried to a given one up to a planar loop. -/
def IsScanCarried (F : ColourMap D q r)
    (h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r)
    {g : nest (letterValue D) L ⟶ nest (letterValue D) L'} {c : NestColouring q L'}
    (s : NestScanned q L)
    (C : g ≫ Forest.openForest D.mul D.unit q c ≅
      Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D)
    (σ : Σ t : NestScanned r L, g ≫ Forest.openForest D.mul D.unit r (c.map F.toFun) ≅
      Forest.openForest D.mul D.unit t.count t.colouring ≫ t.effect.hom D) : Prop :=
  ∃ S z, IsEffectPlanar D (movedOf F h s) z ∧ (Function.Injective F.toFun → z = Iso.refl _) ∧
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.idSides g) (Forest.mapSquare F h c))
      (BicatSquare.paste (Forest.mapSquare (s.effect.moved D F h).map (s.effect.moved D F h).cups
        s.colouring) (s.effect.moved D F h).square.symm) C S ∧
    σ = ⟨movedOf F h s, S ≪≫ z⟩

variable (F : ColourMap D q r) (h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r)
  (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
  (hF : F.IsBraidNatural D.unit D.braid D.assoc D.leftUnit)

/-- The identity of the slots carries a colour naturally. -/
theorem isCompatible_carriesId {x : Fin q} :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) (BicatSquare.id F.hom))
        (F.carries x))
      (BicatSquare.paste (F.carries x) (BicatSquare.id F.hom))
      (Forest.Carries.id (Forest.act D.mul q x))
      (Forest.Carries.id (Forest.act D.mul r (F.toFun x))) := by
  have k := ((Canon.BicatSquare.isCompatible_tensor_id (𝟙 D.obj) F.hom).pasteRight
    (F.carries x)).trans ((Canon.BicatSquare.isCompatible_id_paste _).trans
      (Canon.BicatSquare.isCompatible_paste_id _).symm)
  convert k using 1 <;>
  · ext
    simp [Forest.Carries.id]

/-- A loop in front of the unit of the slots is undone. -/
theorem keep_loop {B : Type*} [Bicategory B] {W Q : B} {O : W ⟶ Q} {g : W ⟶ Q} (E : g ≅ O)
    (z : O ≅ O) :
    ((E ≪≫ z) ≪≫ (ρ_ O).symm) ≪≫ (whiskerRightIso z (𝟙 Q)).symm = E ≪≫ (ρ_ O).symm := by
  ext
  simp

include hF in
/-- The passage of two colours is carried to a passage or to an exchange of one colour. -/
theorem exists_pass_carried (c d : Fin q) :
    ∃ p : Forest.Carries (Forest.shift (Forest.act D.mul r (F.toFun c)))
        (Forest.act D.mul r (F.toFun c)) (Forest.act D.mul r (F.toFun d)),
      IsPassLike D p ∧
      (Function.Injective F.toFun → p = Forest.pass D.mul D.assoc D.braid r _ _) ∧
      BicatSquare.IsCompatible
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) (F.carries d))
          (F.carries c))
        (BicatSquare.paste (F.carries c).shift (F.carries d))
        (Forest.pass D.mul D.assoc D.braid q c d) p := by
  by_cases hcd : c = d
  · subst hcd
    have k := Forest.isCompatible_passSelf D.braid D.assoc (F.carries c) (hF.merge c)
    refine ⟨_, .inr (.self _), fun _ => ?_, ?_⟩
    · simp [Forest.pass]
    · simpa [Forest.pass] using k
  · by_cases he : F.toFun c = F.toFun d
    · obtain ⟨p, hp, k⟩ := hF.collide c d hcd he
      refine ⟨p, .inr hp, fun hi => absurd (hi he) hcd, ?_⟩
      simpa [Forest.pass, hcd] using k
    · refine ⟨_, .inl rfl, fun _ => rfl, ?_⟩
      simpa [Forest.pass, hcd, he] using hF.pass c d hcd he

include hb hF in
/-- An exchange at the head is carried. -/
theorem isScanCarried_swap (L : List PUnit.{u + 1})
    (c : NestColouring q (PUnit.unit :: PUnit.unit :: L)) :
    IsScanCarried F h (scanAct (Layer.swap PUnit.unit PUnit.unit L) c)
      (scanActCell D (Layer.swap PUnit.unit PUnit.unit L) c)
      ⟨scanAct (Layer.swap PUnit.unit PUnit.unit L) (c.map F.toFun),
        scanActCell D (Layer.swap PUnit.unit PUnit.unit L) (c.map F.toFun)⟩ := by
  obtain ⟨x, y, cs⟩ := c
  obtain ⟨p, hp, hi, k⟩ := exists_pass_carried F hF y x
  have hcube := (Forest.isCompatible_mapSquare_exchange (i := D.unit) h k cs).trans
    (Canon.BicatSquare.isCompatible_paste_id
      (Forest.mapSquare F h (L := PUnit.unit :: PUnit.unit :: L) (y, x, cs))).symm
  by_cases hinj : Function.Injective F.toFun
  · obtain rfl := hi hinj
    refine ⟨Forest.exchangeCell (Forest.pass D.mul D.assoc D.braid r (F.toFun y) (F.toFun x))
      (cs.map F.toFun) ≪≫ (ρ_ _).symm, _, isEffectPlanar_refl _, fun _ => rfl, ?_, ?_⟩
    · exact hcube
    · exact Sigma.ext rfl (heq_of_eq (Iso.trans_refl _).symm)
  · obtain ⟨z, hz, e⟩ := exists_exchangeCell_passLike hb hp (cs.map F.toFun)
    refine ⟨Forest.exchangeCell p (cs.map F.toFun) ≪≫ (ρ_ _).symm,
      (whiskerRightIso z (𝟙 (Forest.slots D.obj r))).symm,
      (IsEffectPlanar.ofOpen (⟨r, .keep, (F.toFun y, F.toFun x, cs.map F.toFun)⟩ :
        NestScanned r (PUnit.unit :: PUnit.unit :: L)) hz).symm,
      fun hi' => absurd hi' hinj, ?_, ?_⟩
    · exact hcube
    · refine Sigma.ext rfl (heq_of_eq ?_)
      change Forest.exchangeCell (Forest.pass D.mul D.assoc D.braid r (F.toFun y) (F.toFun x))
        (cs.map F.toFun) ≪≫ (ρ_ _).symm = _
      rw [e]
      exact (keep_loop _ z).symm

include hF in
/-- A layer at the head is carried exactly. -/
theorem isScanCarried_of : ∀ {L L' : List PUnit.{u + 1}} (g : RibbonLayer L L')
    (c : NestColouring q L'),
    IsScanCarried F h (scanAct (Layer.of g) c) (scanActCell D (Layer.of g) c)
      ⟨scanAct (Layer.of g) (c.map F.toFun), scanActCell D (Layer.of g) (c.map F.toFun)⟩
  | _, _, .pants L, c => by
    refine ⟨_, _, isEffectPlanar_refl _, fun _ => rfl, ?_,
      Sigma.ext rfl (heq_of_eq (Iso.trans_refl _).symm)⟩
    exact Forest.isCompatible_mapSquare_keep F h (pantsLayerIso D L)
      (Forest.isCompatible_mapSquare_merge D.assoc h (hF.merge c.1) c.2)
  | _, _, .cup L, c => by
    refine ⟨_, _, isEffectPlanar_refl _, fun _ => rfl, ?_,
      Sigma.ext rfl (heq_of_eq (Iso.trans_refl _).symm)⟩
    exact Forest.isCompatible_mapSquare_keep F h (cupLayerIso D L)
      (Forest.isCompatible_mapSquare_unit D.leftUnit h (hF.absorb c.1) c.2)
  | _, _, .cap L, c => by
    refine ⟨whiskerRightIso (capLayerIso D L) _ ≪≫
        Forest.capCellOf D.counit D.rightUnit (Forest.movedAdd D.unit F h c), _,
      isEffectPlanar_refl _, fun _ => rfl,
      ((Canon.BicatSquare.isCompatible_idSides (capLayerIso D L)).pasteRight _).trans
        (Forest.isCompatible_mapSquare_cap D.counit D.rightUnit F h c), ?_⟩
    rw [Iso.trans_refl]
    exact congrArg
      (fun A : Σ ds : NestColouring (r + 1) L,
          Forest.openForest D.mul D.unit r (c.map F.toFun) ≫
              Forest.cupHead D.unit (Forest.slots D.obj r) ≅
            Forest.openForest D.mul D.unit (r + 1) ds =>
        (⟨⟨r + 1, .colour, (0, A.1)⟩, whiskerRightIso (capLayerIso D L) _ ≪≫
            Forest.capCellOf D.counit D.rightUnit A.2⟩ :
          Σ t : NestScanned r (PUnit.unit :: L),
            layerValue D (.cap L) ≫ Forest.openForest D.mul D.unit r (c.map F.toFun) ≅
              Forest.openForest D.mul D.unit t.count t.colouring ≫ t.effect.hom D))
      (Forest.mapped_add_behind F h c)
  | _, _, .pair L, c => by
    refine ⟨_, _, isEffectPlanar_refl _, fun _ => rfl, ?_,
      Sigma.ext rfl (heq_of_eq (Iso.trans_refl _).symm)⟩
    have k := Forest.isCompatible_mapSquare_pair (F := F) (i := D.unit) h (D.unit ≫ D.comul)
      c.1 c.2.1 c.2.2
    rw [← pairPass_eq] at k
    exact ((Canon.BicatSquare.isCompatible_idSides (pairLayerIso D L)).pasteRight _).trans k

include hb hF in
/-- A letter is carried past a pair. -/
theorem exists_pair_carried {a b x : Fin q} (col : NestColouring r L) :
    ∃ (r' : Forest.Carries (Forest.act D.mul r (F.toFun x)) (Forest.act D.mul r (F.toFun x))
        ((Effect.pair (F.toFun a) (F.toFun b)).hom D))
      (z : Forest.openForest D.mul D.unit r
            (frontScanned ⟨r, .pair (F.toFun a) (F.toFun b), col⟩ (F.toFun x)).colouring ≫
          (Effect.pair (F.toFun a) (F.toFun b)).hom D ≅ _),
      IsEffectPlanar D (frontScanned ⟨r, .pair (F.toFun a) (F.toFun b), col⟩ (F.toFun x)) z ∧
      (Function.Injective F.toFun → z = Iso.refl _) ∧
      BicatSquare.IsCompatible
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) (F.pairNat a b)) (F.carries x))
        (BicatSquare.paste (F.carries x) (F.pairNat a b))
        ((Effect.pair a b).carries D x) r' ∧
      ∀ {L' : List PUnit.{u + 1}} {g : nest (letterValue D) L ⟶ nest (letterValue D) L'}
        {c : NestColouring r L'} (S : g ≫ Forest.openForest D.mul D.unit r c ≅
          Forest.openForest D.mul D.unit r col ≫ (Effect.pair (F.toFun a) (F.toFun b)).hom D),
        Forest.liftCellMap (F.toFun x)
            ((Effect.pair (F.toFun a) (F.toFun b)).carries D (F.toFun x)) S =
          Forest.liftCellMap (F.toFun x) r' S ≪≫ z := by
  obtain ⟨pa, ha, hia, ka⟩ := exists_pass_carried F hF x a
  obtain ⟨pb, hb', hib, kb⟩ := exists_pass_carried F hF x b
  have k := Forest.isCompatible_pairCarriesOf (D.unit ≫ D.comul) ka kb
  rw [← pairPass_eq] at k
  by_cases hinj : Function.Injective F.toFun
  · obtain rfl := hia hinj
    obtain rfl := hib hinj
    exact ⟨_, Iso.refl _, isEffectPlanar_refl _, fun _ => rfl, k,
      fun S => (Iso.trans_refl _).symm⟩
  · obtain ⟨z, hz, e⟩ := exists_pairCarries_passLike hb ha hb' col
    refine ⟨_, z.symm, hz.symm, fun hi => absurd hi hinj, k, fun S => ?_⟩
    refine ((congrArg (· ≪≫ z.symm) (e S)).trans ?_).symm
    rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

include hb hF in
/-- Past a further letter a carried cell stays carried. -/
theorem IsScanCarried.cons {g : nest (letterValue D) L ⟶ nest (letterValue D) L'}
    {c : NestColouring q L'} {s : NestScanned q L}
    {C : g ≫ Forest.openForest D.mul D.unit q c ≅
      Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D}
    {σ : Σ t : NestScanned r L, g ≫ Forest.openForest D.mul D.unit r (c.map F.toFun) ≅
      Forest.openForest D.mul D.unit t.count t.colouring ≫ t.effect.hom D}
    (hC : IsScanCarried F h s C σ) (x : Fin q) :
    IsScanCarried F h (L := PUnit.unit :: L) (L' := PUnit.unit :: L')
      (g := tensorHom (𝟙 D.obj) g) (c := (x, c))
      (frontScanned s x) (Forest.liftCellMap x (s.effect.carries D x) C)
      ⟨frontScanned σ.1 (F.toFun x),
        Forest.liftCellMap (F.toFun x) (σ.1.effect.carries D (F.toFun x)) σ.2⟩ := by
  obtain ⟨S, z, hz, hzi, hS, rfl⟩ := hC
  have hi : ∀ {t : NestScanned r L} {w : Forest.openForest D.mul D.unit t.count t.colouring ≫
      t.effect.hom D ≅ Forest.openForest D.mul D.unit t.count t.colouring ≫ t.effect.hom D}
      (y : Fin r), w = Iso.refl _ → frontLoop D t y w = Iso.refl _ := by
    rintro t w y rfl
    simp only [frontLoop, Canon.SymmetricMonoidalBicategoryData.tensorIso_refl]
    generalize Forest.mapStep (t.effect.carries D y)
      (Iso.refl (Forest.openForest D.mul D.unit t.count t.colouring ≫ t.effect.hom D)) = M
    ext
    simp
  obtain ⟨p, e, col⟩ := s
  cases e with
  | keep =>
    refine ⟨Forest.liftCellMap (F.toFun x) ((Effect.keep (q := r)).carries D (F.toFun x)) S,
      frontLoop D ⟨r, .keep, col.map F.toFun⟩ (F.toFun x) z, hz.front _,
      fun hinj => hi _ (hzi hinj), ?_, ?_⟩
    · exact Forest.isCompatible_mapSquare_lift hS (isCompatible_carriesId F)
    · refine Sigma.ext rfl (heq_of_eq ?_)
      exact liftCellMap_trans (⟨r, .keep, col.map F.toFun⟩ : NestScanned r L) S z
  | colour =>
    refine ⟨Forest.liftCellMap (F.toFun x) ((Effect.colour (q := r)).carries D (F.toFun x)) S,
      frontLoop D ⟨r + 1, .colour, col.map F.behind.toFun⟩ (F.toFun x) z, hz.front _,
      fun hinj => hi _ (hzi hinj), ?_, ?_⟩
    · exact Forest.isCompatible_mapSquare_lift (G := F.behind) hS
        (Forest.isCompatible_capCarries D.counit (F.carries x))
    · refine Sigma.ext rfl (heq_of_eq ?_)
      exact liftCellMap_trans (⟨r + 1, .colour, col.map F.behind.toFun⟩ : NestScanned r L) S z
  | pair a b =>
    obtain ⟨r', z', hz', hzi', hr, e⟩ :=
      exists_pair_carried F hb hF (a := a) (b := b) (x := x) (col.map F.toFun)
    refine ⟨Forest.liftCellMap (F.toFun x) r' S,
      z' ≪≫ frontLoop D ⟨r, .pair (F.toFun a) (F.toFun b), col.map F.toFun⟩ (F.toFun x) z,
      hz'.trans (hz.front _), fun hinj => ?_, ?_, ?_⟩
    · exact (congrArg₂ (· ≪≫ ·) (hzi' hinj) (hi _ (hzi hinj))).trans (Iso.trans_refl _)
    · exact Forest.isCompatible_mapSquare_lift hS hr
    · refine Sigma.ext rfl (heq_of_eq ?_)
      exact (liftCellMap_trans
        (⟨r, .pair (F.toFun a) (F.toFun b), col.map F.toFun⟩ : NestScanned r L) S z).trans
        ((congrArg (· ≪≫ _) (e S)).trans (Iso.trans_assoc _ _ _))

include hb hF in
/-- The cell of every scan is carried. -/
theorem isScanCarried_scanActCell : ∀ {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L')
    (c : NestColouring q L'),
    IsScanCarried F h (scanAct f c) (scanActCell D f c)
      ⟨scanAct f (c.map F.toFun), scanActCell D f (c.map F.toFun)⟩
  | _, _, .swap _ _ L, c => isScanCarried_swap F h hb hF L c
  | _, _, .of g, c => isScanCarried_of F h hF g c
  | _, _, .cons _ f, c =>
    IsScanCarried.cons F h hb hF (isScanCarried_scanActCell f c.2) c.1

include hb hF in
/-- Maps which carry exchanges commute with scans up to planar loops. -/
theorem isScanNatural_of_isBraidNatural : IsScanNatural.{w, v, u₁, u} F h := by
  intro L L' f c
  obtain ⟨S, z, hz, -, hS, e⟩ := isScanCarried_scanActCell F h hb hF f c
  obtain rfl := Forest.eq_of_mapSquare hS
  exact ⟨z, hz.isPlanarEffect, e⟩

include hb in
/-- Natural maps without two colours of one image commute with scans exactly. -/
theorem scanActCell_map_of_injective (hN : F.IsNatural D.assoc D.leftUnit)
    (hi : Function.Injective F.toFun) (f : Layer RibbonLayer L L') (c : NestColouring q L') :
    (⟨scanAct f (c.map F.toFun), scanActCell D f (c.map F.toFun)⟩ :
        Σ s : NestScanned r L, f.eval (letterValue D) (fun g => layerValue D g) ≫
          Forest.openForest D.mul D.unit r (c.map F.toFun) ≅
            Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D) =
      ⟨movedScan F h f c, movedCell F h f c⟩ := by
  obtain ⟨S, z, -, hz, hS, e⟩ :=
    isScanCarried_scanActCell F h hb (hN.isBraidNatural hi) f c
  obtain rfl := Forest.eq_of_mapSquare hS
  obtain rfl := hz hi
  rw [Iso.trans_refl] at e
  exact e

end BordismPresentation.Push
