/-
Discs glued in two layers, split along the turns of two rings.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RingShift

/-!
# Splitting along the turns

Discs glued in two layers whose image in the ring is the product of the images of the layers are
attached in turn by the comparisons of two rings glued in turn with their product glued. These
splittings follow isotopies, and the turns then match the attachments, as soon as in the slit the
splitting is that of a product.

* `RingLayers.atProduct_natural`, `inTurn_natural`, `outTurn_natural`: naturality in the rings.
* `RingLayers.LayerGlue`: discs glued in two layers over the product of rings.
* `LayerGlue.outSplit`, `intoSplit`: the splittings; `LayerGlue.IsSlitProduct`: their condition in
  the slit; `LayerGlue.toLayerSplit`, `LayerGlue.turnsMatch`: discs in two layers with those turns.
-/

universe uA w vC uC

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.RingLayers

open Elements FactorizationHomology.Surface

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P}
  {G : RingOverlap F} (L : RingLayers G) {P₀ : F.obj G.left₀} {m : F.obj G.right₀}
  {z₁ z₁' z₂ z₂' : F.obj G.ring} (g₁ : z₁ ⟶ z₁') (g₂ : z₂ ⟶ z₂')

theorem atProduct_natural :
    L.atProduct P₀ z₁ z₂ m ≫ lift ((L.mul.map g₁).app z₂ ≫ (L.mul.obj z₁').map g₂) =
      L.fourLift P₀ g₁ g₂ m ≫ L.atProduct P₀ z₁' z₂' m :=
  L.pairRings.toPair_toAlong_natural L.glueRings _ _ _ _ _ (Category.id_comp _).symm
    (L.atOuter_natural g₁ g₂) (L.atInner_natural g₁ g₂)

theorem inProduct_natural :
    L.inProduct P₀ z₁ z₂ m ≫
        lift ((G.actIn.obj m).map ((L.mul.map g₁).app z₂ ≫ (L.mul.obj z₁').map g₂)) =
      L.fourLift P₀ g₁ g₂ m ≫ L.inProduct P₀ z₁' z₂' m := by
  have h := G.pairIn.toPair_toAlong_natural G.attachIn (L.fourLift P₀ g₁ g₂ m)
    (k := L.middle ≫ G.toIn) (k' := L.middle ≫ G.toIn)
    (by rw [Category.assoc, G.toIn_fst, L.middle_marked]; rfl)
    (by rw [Category.assoc, G.toIn_snd, L.atProduct_base])
    (by rw [Category.assoc, G.toIn_fst, L.middle_marked]; rfl)
    (by rw [Category.assoc, G.toIn_snd, L.atProduct_base])
    (Category.id_comp _).symm (L.atMarked_natural g₁ g₂) (L.atProduct_natural g₁ g₂)
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  exact h

theorem outProduct_natural :
    L.outProduct P₀ z₁ z₂ m ≫
        lift ((G.actOut.obj P₀).map ((L.mul.map g₁).app z₂ ≫ (L.mul.obj z₁').map g₂)) =
      L.fourLift P₀ g₁ g₂ m ≫ L.outProduct P₀ z₁' z₂' m := by
  have h := G.pairOut.toPair_toAlong_natural G.attachOut (L.fourLift P₀ g₁ g₂ m)
    (k := L.middle ≫ G.toOut) (k' := L.middle ≫ G.toOut)
    (by rw [Category.assoc, G.toOut_fst, L.middle_left]; rfl)
    (by rw [Category.assoc, G.toOut_snd, L.atProduct_base])
    (by rw [Category.assoc, G.toOut_fst, L.middle_left]; rfl)
    (by rw [Category.assoc, G.toOut_snd, L.atProduct_base])
    (Category.id_comp _).symm (L.atBase_natural g₁ g₂) (L.atProduct_natural g₁ g₂)
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  exact h

variable (m) in
/-- The turn at the base is natural in the rings. -/
theorem outTurn_natural :
    (L.outTurn P₀ z₁ z₂ m).hom ≫
        (G.actOut.obj P₀).map ((L.mul.map g₁).app z₂ ≫ (L.mul.obj z₁').map g₂) =
      ((G.actOut.map ((G.actOut.obj P₀).map g₁)).app z₂ ≫ (G.actOut.obj _).map g₂) ≫
        (L.outTurn P₀ z₁' z₂' m).hom :=
  pathCompare_natural (L.fourLift P₀ g₁ g₂ m) _ _ (L.outTwice_natural g₁ g₂)
    (L.outProduct_natural g₁ g₂) fun _ => (Category.id_comp _).symm

variable (P₀) in
/-- The turn at the marked object is natural in the rings. -/
theorem inTurn_natural :
    (L.inTurn P₀ z₁ z₂ m).hom ≫
        (G.actIn.obj m).map ((L.mul.map g₁).app z₂ ≫ (L.mul.obj z₁').map g₂) =
      ((G.actIn.map ((G.actIn.obj m).map g₂)).app z₁ ≫ (G.actIn.obj _).map g₁) ≫
        (L.inTurn P₀ z₁' z₂' m).hom :=
  pathCompare_natural (L.fourLift P₀ g₁ g₂ m) _ _ (L.inTwice_natural g₁ g₂)
    (L.inProduct_natural g₁ g₂) fun _ => (Category.id_comp _).symm

variable {F' : DiskFunctor.{w, w + 1} (C := Surface.{w + 1} false)
    (Surface.continuous_comp false) (Surface.IsDiskUnion false)}
  (c : F'.PathCocone puncturedPlane.{w + 1} (F.obj G.ring))
  {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (x : F'.obj U) (y : F'.obj V)

/-- Discs glued in two layers, whose image in the ring is the product of those of the layers,
compatibly with isotopies. -/
structure LayerGlue where
  /-- The glued discs. -/
  union : {D : Surface.{w + 1} false // D.IsDiskUnion false}
  /-- Their object. -/
  value : F'.obj union
  /-- The gluing of the layers. -/
  glue : (U.1 ⟶ puncturedPlane.{w + 1}) → (V.1 ⟶ puncturedPlane) → (union.1 ⟶ puncturedPlane)
  continuous_glue : Continuous fun q : (U.1 ⟶ puncturedPlane) × (V.1 ⟶ puncturedPlane) =>
    glue q.1 q.2
  /-- The image of the glued discs is the product. -/
  productIso : ∀ u v, (L.mul.obj ((c.cocone.leg U u).obj x)).obj ((c.cocone.leg V v).obj y) ≅
    (c.cocone.leg union (glue u v)).obj value
  product_move : ∀ {u u' : U.1 ⟶ puncturedPlane} {v v' : V.1 ⟶ puncturedPlane} (γ : Path u u')
    (δ : Path v v'),
    (c.action.move union ((γ.prod δ).map continuous_glue)).app value ≫ (productIso u' v').inv =
      (productIso u v).inv ≫ (L.mul.map ((c.action.move U γ).app x)).app _ ≫
        (L.mul.obj _).map ((c.action.move V δ).app y)

namespace LayerGlue

variable {L} {A : Type uA} [Category.{w} A]
  {d : AttachmentPair A (F.obj G.left₀) (F.obj G.right₀)} {R : RoundAttachments d F'}
  (ρ : G.RoundFilling R) {x y} (g : L.LayerGlue ρ.cocone x y) (P₀ : F.obj G.left₀)
  (m : F.obj G.right₀) (u : U.1 ⟶ puncturedPlane) (v : V.1 ⟶ puncturedPlane)

/-- Glued discs attached to the base are the layers attached in turn, along the turn. -/
def outSplit : ((R.out.cocone.leg g.union (g.glue u v)).obj g.value).obj P₀ ≅
    ((R.out.cocone.leg V v).obj y).obj (((R.out.cocone.leg U u).obj x).obj P₀) :=
  ρ.outLeg (g.glue u v) g.value P₀ ≪≫ (G.actOut.obj P₀).mapIso (g.productIso u v).symm ≪≫
    (L.outTurn P₀ _ _ m).symm ≪≫ (ρ.outLeg v y _).symm ≪≫
      ((R.out.cocone.leg V v).obj y).mapIso (ρ.outLeg u x P₀).symm

/-- Glued discs attached to the marked object are the layers attached in turn, along the turn. -/
def intoSplit : ((R.into.cocone.leg g.union (g.glue u v)).obj g.value).obj m ≅
    ((R.into.cocone.leg U u).obj x).obj (((R.into.cocone.leg V v).obj y).obj m) :=
  ρ.inLeg (g.glue u v) g.value m ≪≫ (G.actIn.obj m).mapIso (g.productIso u v).symm ≪≫
    (L.inTurn P₀ _ _ m).symm ≪≫ (ρ.inLeg u x _).symm ≪≫
      ((R.into.cocone.leg U u).obj x).mapIso (ρ.inLeg v y m).symm

/-- The attachments to the base follow isotopies as the images in the ring do. -/
theorem outLeg_move {D : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
    {f f' : D.1 ⟶ puncturedPlane} (α : Path f f') (z : F'.obj D) :
    ((R.out.action.move D α).app z).app P₀ ≫ (ρ.outLeg f' z P₀).hom =
      (ρ.outLeg f z P₀).hom ≫ (G.actOut.obj P₀).map ((ρ.cocone.action.move D α).app z) :=
  congr_app (congr_app (ρ.out.hom.move_comm D α) z) P₀

/-- The attachments to the marked object follow isotopies as the images in the ring do. -/
theorem inLeg_move {D : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
    {f f' : D.1 ⟶ puncturedPlane} (α : Path f f') (z : F'.obj D) :
    ((R.into.action.move D α).app z).app m ≫ (ρ.inLeg f' z m).hom =
      (ρ.inLeg f z m).hom ≫ (G.actIn.obj m).map ((ρ.cocone.action.move D α).app z) :=
  congr_app (congr_app (ρ.into.hom.move_comm D α) z) m

/-- In the slit the two splittings are those of a product. -/
def IsSlitProduct : Prop :=
  ∀ (a : U.1 ⟶ Surface.plane false) (b : V.1 ⟶ Surface.plane false),
    ∃ (f : g.union.1 ⟶ Surface.plane false)
      (hf : f ≫ slitHom 0 = g.glue (a ≫ slitHom 0) (b ≫ slitHom 0))
      (β : R.disc.obj (((F'.map g.union planeDisks).obj ⟨f⟩).obj g.value) ≅
        (d.mul.obj (R.disc.obj (((F'.map U planeDisks).obj ⟨a⟩).obj x))).obj
          (R.disc.obj (((F'.map V planeDisks).obj ⟨b⟩).obj y))),
      (∀ P, (g.outSplit ρ P m _ _).hom ≫
          (discOutIso d (u := b) rfl R.disc y R.out R.outIso _).hom ≫
            (d.out.obj _).map (discOutIso d (u := a) rfl R.disc x R.out R.outIso P).hom =
        (splitOutIso d hf R.disc g.value β R.out R.outIso P).hom) ∧
      ∀ n, (g.intoSplit ρ P₀ n _ _).hom ≫
          (discIntoIso d (u := a) rfl R.disc x R.into R.intoIso _).hom ≫
            (d.into.obj _).map (discIntoIso d (u := b) rfl R.disc y R.into R.intoIso n).hom =
        (splitIntoIso d hf R.disc g.value β R.into R.intoIso n).hom

/-- Discs in two layers, split along the turns. -/
def toLayerSplit (h : g.IsSlitProduct ρ P₀ m) : LayerSplit R x y g.value where
  glue := g.glue
  continuous_glue := g.continuous_glue
  outSplit u v P := g.outSplit ρ P m u v
  intoSplit u v n := g.intoSplit ρ P₀ n u v
  out_move {u u' v v'} γ δ P :=
    moveChain (Φ := G.actOut.obj P) (oV₁ := ρ.outLeg v y _) (outLeg_move ρ P _ g.value)
      (g.product_move γ δ) (L.outTurn_natural m _ _)
      (((PathCocone.appIso ρ.out V v).app y).hom.naturality
        ((G.actOut.obj P).map ((ρ.cocone.action.move U γ).app x)))
      (τ := (R.out.action.move V δ).app y) (outLeg_move ρ _ δ y) (outLeg_move ρ P γ x)
  into_move {u u' v v'} γ δ n :=
    moveChain (Φ := G.actIn.obj n) (oV₁ := ρ.inLeg u x _) (inLeg_move ρ n _ g.value)
      (g.product_move γ δ) (L.inTurn_natural P₀ _ _)
      (((PathCocone.appIso ρ.into U u).app x).hom.naturality
        ((G.actIn.obj n).map ((ρ.cocone.action.move V δ).app y)))
      (τ := (R.into.action.move U γ).app x) (inLeg_move ρ _ γ x) (inLeg_move ρ n δ y)
  exists_slit := h
where
  moveChain {Z E : Type (w + 1)} [Category.{w} Z] [Category.{w} E] {Φ : Z ⥤ E} {Lv Lv' : E ⥤ E}
      {K K' t t₁ t' Q Q' q q' : E} {ζ ζ' p p' : Z} {oK : K ≅ Φ.obj ζ} {oK' : K' ≅ Φ.obj ζ'}
      {π : p ≅ ζ} {π' : p' ≅ ζ'} {T : t ≅ Φ.obj p} {T' : t' ≅ Φ.obj p'} {oV : Lv.obj Q ≅ t}
      {oV₁ : Lv.obj Q' ≅ t₁} {oV' : Lv'.obj Q' ≅ t'} {oU : q ≅ Q} {oU' : q' ≅ Q'} {mK : K ⟶ K'}
      {μK : ζ ⟶ ζ'} {μ : p ⟶ p'} {G₁ : Q ⟶ Q'} {A₁ : t ⟶ t₁} {A₂ : t₁ ⟶ t'} {mU : q ⟶ q'}
      (hK : mK ≫ oK'.hom = oK.hom ≫ Φ.map μK) (hπ : μK ≫ π'.inv = π.inv ≫ μ)
      (hT : T.hom ≫ Φ.map μ = (A₁ ≫ A₂) ≫ T'.hom) (hA : Lv.map G₁ ≫ oV₁.hom = oV.hom ≫ A₁)
      {τ : Lv ⟶ Lv'} (hV : τ.app Q' ≫ oV'.hom = oV₁.hom ≫ A₂)
      (hU : mU ≫ oU'.hom = oU.hom ≫ G₁) :
      mK ≫ (oK' ≪≫ Φ.mapIso π'.symm ≪≫ T'.symm ≪≫ oV'.symm ≪≫ Lv'.mapIso oU'.symm).hom =
        (oK ≪≫ Φ.mapIso π.symm ≪≫ T.symm ≪≫ oV.symm ≪≫ Lv.mapIso oU.symm).hom ≫
          Lv.map mU ≫ τ.app q' := by
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% hK, ← Functor.map_comp_assoc, hπ, Functor.map_comp_assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    rw [← cancel_mono (Lv'.map oU'.hom), ← cancel_mono oV'.hom, ← cancel_mono T'.hom]
    simp only [Category.assoc, Iso.map_inv_hom_id, Iso.inv_hom_id, Category.comp_id]
    rw [← NatTrans.naturality_assoc, reassoc_of% hV, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, Category.assoc, hU, Iso.inv_hom_id_assoc, reassoc_of% hA,
      ← Category.assoc A₁, ← hT, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]

/-- The turns at the legs match the attachments. -/
theorem turnsMatch (h : g.IsSlitProduct ρ P₀ m) : L.TurnsMatch ρ P₀ m u x v y :=
  ⟨g.union, g.value, g.toLayerSplit ρ P₀ m h, g.productIso u v,
    turnChain (g.productIso u v) (G.actOut.obj P₀) (ρ.outLeg (g.glue u v) g.value P₀)
      (L.outTurn P₀ _ _ m) ((R.out.cocone.leg V v).obj y) (ρ.outLeg v y _) (ρ.outLeg u x P₀),
    turnChain (g.productIso u v) (G.actIn.obj m) (ρ.inLeg (g.glue u v) g.value m)
      (L.inTurn P₀ _ _ m) ((R.into.cocone.leg U u).obj x) (ρ.inLeg u x _) (ρ.inLeg v y m)⟩
where
  turnChain {Z E : Type (w + 1)} [Category.{w} Z] [Category.{w} E] {K t q Q : E} {ζ p : Z}
      (π : p ≅ ζ) (Φ : Z ⥤ E) (oK' : K ≅ Φ.obj ζ)
      (T : t ≅ Φ.obj p) (Lv : E ⥤ E) (oV : Lv.obj Q ≅ t) (oU : q ≅ Q) :
      T.hom = oV.inv ≫ Lv.map oU.inv ≫
        (oK' ≪≫ Φ.mapIso π.symm ≪≫ T.symm ≪≫ oV.symm ≪≫ Lv.mapIso oU.symm).inv ≫ oK'.hom ≫
          Φ.map π.inv := by
    simp

end LayerGlue

end FactorizationHomology.Bridge.DiskFunctor.RingLayers

end
