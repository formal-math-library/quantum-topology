/-
The shift on the value at a ring, from the shift at discs of the plane without its origin.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DeterminesNatural
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedKappaLaw
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RingLayers

/-!
# The shift at a ring

Let the attachments of discs of the plane without its origin to the two values beside the ring of
an overlap be those of a cocone at the ring followed by gluing the ring. A shift then gives an
isomorphism of the ring glued to either argument, when the cocone determines the functors involved,
and this isomorphism satisfies the law of two layers at discs glued in two layers.

* `DiskFunctor.PathCocone.postcomposeCongr`: composition of a composed cocone.
* `DiskFunctor.RingOverlap.RoundFilling`: the attachments as a cocone at the ring glued.
* `RoundFilling.IsShift`: an identification of the ring glued to either argument is the shift;
  `RoundFilling.existsUnique_isShift`: there is exactly one.
* `RingLayers.TurnsMatch`, `RingLayers.lawAt_of_turnsMatch`: the law of two layers at the legs.
* `RingLayers.isLayerCocycle_of_turnsMatch`: the cocycle law of the shift.
-/

universe uA uT w' w vC uC

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

namespace PathCocone

universe vE uE v₁ u₁ v₂ u₂ v u

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {M : C}

/-- Composition of a composed cocone is composition of the cocone. -/
def postcomposeCongr {Z : Type uE} [Category.{vE} Z] {E₁ : Type u₁} [Category.{v₁} E₁]
    {E₂ : Type u₂} [Category.{v₂} E₂] {c : F.PathCocone M Z} {R : F.PathCocone M E₁} {K : Z ⥤ E₁}
    (i : R ≅ c.postcomp K) :
    R.postcompose (E' := E₂) ≅ (Functor.whiskeringLeft Z E₁ E₂).obj K ⋙ c.postcompose :=
  NatIso.ofComponents (fun Φ => postcompMapIso i Φ ≪≫ postcompComp c K Φ) fun {Φ Ψ} θ => by
    ext D f x
    change θ.app _ ≫ Ψ.map ((i.hom.hom.app D f).app x) ≫ 𝟙 _ =
      (Φ.map ((i.hom.hom.app D f).app x) ≫ 𝟙 _) ≫ θ.app _
    rw [Category.comp_id, Category.comp_id, θ.naturality]

theorem postcomposeCongr_hom_app {Z : Type uE} [Category.{vE} Z] {E₁ : Type u₁} [Category.{v₁} E₁]
    {E₂ : Type u₂} [Category.{v₂} E₂] {c : F.PathCocone M Z} {R : F.PathCocone M E₁} {K : Z ⥤ E₁}
    (i : R ≅ c.postcomp K) (Φ : E₁ ⥤ E₂) (D : {D : C // P D}) (f : D.1 ⟶ M) (x : F.obj D) :
    (((postcomposeCongr i).hom.app Φ).hom.app D f).app x =
      Φ.map ((i.hom.hom.app D f).app x) :=
  Category.comp_id _

theorem postcomposeCongr_inv_app {Z : Type uE} [Category.{vE} Z] {E₁ : Type u₁} [Category.{v₁} E₁]
    {E₂ : Type u₂} [Category.{v₂} E₂] {c : F.PathCocone M Z} {R : F.PathCocone M E₁} {K : Z ⥤ E₁}
    (i : R ≅ c.postcomp K) (Φ : E₁ ⥤ E₂) (D : {D : C // P D}) (f : D.1 ⟶ M) (x : F.obj D) :
    (((postcomposeCongr i).inv.app Φ).hom.app D f).app x =
      Φ.map ((i.inv.hom.app D f).app x) :=
  Category.id_comp _

end PathCocone

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P}
  {F' : DiskFunctor.{w, w + 1} (C := Surface.{w + 1} false)
    (Surface.continuous_comp false) (Surface.IsDiskUnion false)}

namespace RingOverlap

variable (G : RingOverlap F) {A : Type uA} [Category.{w} A]
  {d : AttachmentPair A (F.obj G.left₀) (F.obj G.right₀)} (R : RoundAttachments d F')

/-- The attachments of discs of the plane without its origin are those of a cocone at the ring,
glued. -/
structure RoundFilling where
  /-- The cocone at the ring. -/
  cocone : F'.PathCocone puncturedPlane.{w + 1} (F.obj G.ring)
  /-- Attaching to the base is gluing the ring to it. -/
  out : R.out ≅ cocone.postcomp G.actOut.flip
  /-- Attaching to the marked object is gluing the ring to it. -/
  into : R.into ≅ cocone.postcomp G.actIn.flip

variable {G R} {k : Type w'} [CommRing k] [Preadditive (F.obj G.left₀)] [Linear k (F.obj G.left₀)]
  [Preadditive (F.obj G.right₀)] [Linear k (F.obj G.right₀)] {T : Type uT} [Category.{w} T]
  [Preadditive T] [Linear k T] (Q : MarkedShift d k T) (ρ : G.RoundFilling R)

namespace RoundFilling

variable {U : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (u : U.1 ⟶ puncturedPlane)
  (x : F'.obj U)

/-- Discs attached to the base are their image in the ring glued. -/
abbrev outLeg (P₀ : F.obj G.left₀) :
    ((R.out.cocone.leg U u).obj x).obj P₀ ≅
      (G.actOut.obj P₀).obj ((ρ.cocone.cocone.leg U u).obj x) :=
  ((PathCocone.appIso ρ.out U u).app x).app P₀

/-- Discs attached to the marked object are their image in the ring glued. -/
abbrev inLeg (m : F.obj G.right₀) :
    ((R.into.cocone.leg U u).obj x).obj m ≅ (G.actIn.obj m).obj ((ρ.cocone.cocone.leg U u).obj x) :=
  ((PathCocone.appIso ρ.into U u).app x).app m

/-- The ring glued to the second argument, after the attachments. -/
def intoComparison : Q.intoCocone R ≅ G.intoRing Q.functor ⋙ ρ.cocone.postcompose :=
  Functor.isoWhiskerLeft Q.intoEval (PathCocone.postcomposeCongr ρ.into) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (intoEvalIso Q) ρ.cocone.postcompose
where
  intoEvalIso (Q : MarkedShift d k T) :
      Q.intoEval ⋙ (Functor.whiskeringLeft _ _ T).obj G.actIn.flip ≅ G.intoRing Q.functor :=
    NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _)
      fun {_ _} _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      fun {_ _} _ => NatTrans.ext (funext fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The ring glued to the first argument, after the attachments. -/
def outComparison : Q.outCocone R ≅ G.outRing Q.functor ⋙ ρ.cocone.postcompose :=
  Functor.isoWhiskerLeft Q.outEval (PathCocone.postcomposeCongr ρ.out) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (outEvalIso Q) ρ.cocone.postcompose
where
  outEvalIso (Q : MarkedShift d k T) :
      Q.outEval ⋙ (Functor.whiskeringLeft _ _ T).obj G.actOut.flip ≅ G.outRing Q.functor :=
    NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _)
      fun {_ _} _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      fun {_ _} _ => NatTrans.ext (funext fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)

/-- An isomorphism of the ring glued to either argument is the shift at discs of the ring. -/
def IsShift (κ : Q.intoCocone R ≅ Q.outCocone R)
    (Θ : G.intoRing Q.functor ≅ G.outRing Q.functor) : Prop :=
  ∀ (P₀ : F.obj G.left₀) (m : F.obj G.right₀)
    (U : {D : Surface.{w + 1} false // D.IsDiskUnion false}) (u : U.1 ⟶ puncturedPlane)
    (x : F'.obj U),
    (Θ.app (P₀, m)).hom.app ((ρ.cocone.cocone.leg U u).obj x) =
      (Q.functor.obj P₀).map (ρ.inLeg u x m).inv ≫ MarkedShift.kappaHom κ u x P₀ m ≫
        (Q.functor.map (ρ.outLeg u x P₀).hom).app m

/-- **The shift is that of exactly one isomorphism at the ring**, when the cocone determines the
functors involved. -/
theorem existsUnique_isShift (κ : Q.intoCocone R ≅ Q.outCocone R)
    (h : ∀ p q, ρ.cocone.Determines ((G.intoRing Q.functor).obj p) ((G.outRing Q.functor).obj q))
    (h' : ∀ p, ρ.cocone.Determines ((G.outRing Q.functor).obj p) ((G.intoRing Q.functor).obj p))
    (hI : ∀ p, ρ.cocone.Determines ((G.intoRing Q.functor).obj p) ((G.intoRing Q.functor).obj p))
    (hO : ∀ p, ρ.cocone.Determines ((G.outRing Q.functor).obj p) ((G.outRing Q.functor).obj p)) :
    ∃! Θ, IsShift Q ρ κ Θ := by
  obtain ⟨Θ, hΘ, hu⟩ := PathCocone.existsUnique_natIso h h' hI hO
    ((intoComparison Q ρ).symm ≪≫ κ ≪≫ outComparison Q ρ)
  refine ⟨Θ, fun P₀ m U u x => (hΘ (P₀, m) U u x).trans (value Q ρ κ P₀ m U u x),
    fun η hη => hu η fun p U u x => (hη p.1 p.2 U u x).trans (value Q ρ κ p.1 p.2 U u x).symm⟩
where
  value (Q : MarkedShift d k T) (ρ : G.RoundFilling R) (κ : Q.intoCocone R ≅ Q.outCocone R)
      (P₀ : F.obj G.left₀) (m : F.obj G.right₀)
      (U : {D : Surface.{w + 1} false // D.IsDiskUnion false}) (u : U.1 ⟶ puncturedPlane)
      (x : F'.obj U) :
      ((((intoComparison Q ρ).symm ≪≫ κ ≪≫ outComparison Q ρ).hom.app (P₀, m)).hom.app U u).app x =
        (Q.functor.obj P₀).map (ρ.inLeg u x m).inv ≫ MarkedShift.kappaHom κ u x P₀ m ≫
          (Q.functor.map (ρ.outLeg u x P₀).hom).app m := by
    simp [intoComparison, intoComparison.intoEvalIso, outComparison, outComparison.outEvalIso,
      MarkedShift.kappaHom, inLeg, outLeg, PathCocone.appIso]
    change 𝟙 _ ≫ (((PathCocone.postcomposeCongr ρ.into).inv.app
        (Q.intoEval.obj (P₀, m))).hom.app U u).app x ≫ ((κ.hom.app (P₀, m)).hom.app U u).app x ≫
      (((PathCocone.postcomposeCongr ρ.out).hom.app (Q.outEval.obj (P₀, m))).hom.app U u).app x ≫
        𝟙 _ ≫ 𝟙 _ = _
    rw [PathCocone.postcomposeCongr_inv_app, PathCocone.postcomposeCongr_hom_app]
    exact (Category.id_comp _).trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _))))

end RoundFilling

end RingOverlap

namespace RingLayers

variable {G : RingOverlap F} {A : Type uA} [Category.{w} A]
  {d : AttachmentPair A (F.obj G.left₀) (F.obj G.right₀)} {R : RoundAttachments d F'}
  (L : RingLayers G) (ρ : G.RoundFilling R)
  {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}}

/-- The two turns of the layers at discs glued in two layers are those of the attachments: the
product is the glued discs, and to compare in turn is to split. -/
def TurnsMatch (P₀ : F.obj G.left₀) (m : F.obj G.right₀) (u : U.1 ⟶ puncturedPlane) (x : F'.obj U)
    (v : V.1 ⟶ puncturedPlane) (y : F'.obj V) : Prop :=
  ∃ (K : {D : Surface.{w + 1} false // D.IsDiskUnion false}) (z : F'.obj K)
    (S : LayerSplit R x y z)
    (ε : (L.mul.obj ((ρ.cocone.cocone.leg U u).obj x)).obj ((ρ.cocone.cocone.leg V v).obj y) ≅
      (ρ.cocone.cocone.leg K (S.glue u v)).obj z),
    (L.outTurn P₀ ((ρ.cocone.cocone.leg U u).obj x) ((ρ.cocone.cocone.leg V v).obj y) m).hom =
        (ρ.outLeg v y _).inv ≫ ((R.out.cocone.leg V v).obj y).map (ρ.outLeg u x P₀).inv ≫
          (S.outSplit u v P₀).inv ≫ (ρ.outLeg (S.glue u v) z P₀).hom ≫
            (G.actOut.obj P₀).map ε.inv ∧
      (L.inTurn P₀ ((ρ.cocone.cocone.leg U u).obj x) ((ρ.cocone.cocone.leg V v).obj y) m).hom =
        (ρ.inLeg u x _).inv ≫ ((R.into.cocone.leg U u).obj x).map (ρ.inLeg v y m).inv ≫
          (S.intoSplit u v m).inv ≫ (ρ.inLeg (S.glue u v) z m).hom ≫
            (G.actIn.obj m).map ε.inv

variable {k : Type w'} [CommRing k] [Preadditive (F.obj G.left₀)] [Linear k (F.obj G.left₀)]
  [Preadditive (F.obj G.right₀)] [Linear k (F.obj G.right₀)] {T : Type uT} [Category.{w} T]
  [Preadditive T] [Linear k T] {Q : MarkedShift d k T}

/-- **The law of two layers at the legs**, where the turns are those of the attachments. -/
theorem lawAt_of_turnsMatch {κ : Q.intoCocone R ≅ Q.outCocone R}
    (hκ : Functor.isoWhiskerRight κ (PathCocone.legFunctor planeDisks (slitHom 0)) = Q.slitShift R)
    {Θ : G.intoRing Q.functor ≅ G.outRing Q.functor}
    (hΘ : RingOverlap.RoundFilling.IsShift Q ρ κ Θ) {P₀ : F.obj G.left₀} {m : F.obj G.right₀}
    {u : U.1 ⟶ puncturedPlane} {x : F'.obj U} {v : V.1 ⟶ puncturedPlane} {y : F'.obj V}
    (h : L.TurnsMatch ρ P₀ m u x v y) :
    L.LawAt P₀ ((ρ.cocone.cocone.leg U u).obj x) ((ρ.cocone.cocone.leg V v).obj y) m Q.functor
      Θ := by
  obtain ⟨K, z, S, ε, ho, hi⟩ := h
  have hn := (Θ.app (P₀, m)).hom.naturality ε.inv
  exact layersChain Q.functor (hΘ P₀ ((G.actIn.obj m).obj ((ρ.cocone.cocone.leg V v).obj y)) U u x)
    (hΘ ((G.actOut.obj P₀).obj ((ρ.cocone.cocone.leg U u).obj x)) m V v y) (hΘ P₀ m K _ z)
    (MarkedShift.kappaHom_natural_right κ u x P₀ (ρ.inLeg v y m).inv)
    (MarkedShift.kappaHom_natural_left κ v y (ρ.outLeg u x P₀).hom m)
    (MarkedShift.kappa_layers hκ S P₀ m u v)
    ((((R.out.cocone.leg V v).obj y).mapIso (ρ.outLeg u x P₀)).hom_inv_id) ho hi hn
where
  layersChain {X : Type (w + 1)} [Category.{w} X] {Y : Type (w + 1)} [Category.{w} Y]
      (B : X ⥤ Y ⥤ T) {P p p₀ q q' q₀ r r₀ r₁ : X} {M b b₀ a a' a₀ c c₀ c₁ : Y}
      {iU : a ≅ a₀} {oU : p ≅ p₀} {iV : b ≅ b₀} {oV : q' ≅ q₀} {iK : c ≅ c₀} {oK : r ≅ r₀}
      {G' : a ⟶ a'} {H : q ⟶ q'} {H' : q' ⟶ q} {si : c ≅ a'} {so : r ≅ q} {εi : c₀ ⟶ c₁}
      {εo : r₀ ⟶ r₁} {k₁ : (B.obj P).obj a ⟶ (B.obj p).obj b₀}
      {k₁₀ : (B.obj P).obj a' ⟶ (B.obj p).obj b} {k₂' : (B.obj p₀).obj b ⟶ (B.obj q').obj M}
      {k₂ : (B.obj p).obj b ⟶ (B.obj q).obj M} {kK : (B.obj P).obj c ⟶ (B.obj r).obj M}
      {t₁ : (B.obj P).obj a₀ ⟶ (B.obj p₀).obj b₀} {t₂ : (B.obj p₀).obj b₀ ⟶ (B.obj q₀).obj M}
      {tK : (B.obj P).obj c₀ ⟶ (B.obj r₀).obj M} {tP : (B.obj P).obj c₁ ⟶ (B.obj r₁).obj M}
      (h₁ : t₁ = (B.obj P).map iU.inv ≫ k₁ ≫ (B.map oU.hom).app b₀)
      (h₂ : t₂ = (B.obj p₀).map iV.inv ≫ k₂' ≫ (B.map oV.hom).app M)
      (hK : tK = (B.obj P).map iK.inv ≫ kK ≫ (B.map oK.hom).app M)
      (hr : (B.obj P).map G' ≫ k₁₀ = k₁ ≫ (B.obj p).map iV.inv)
      (hl : (B.map oU.hom).app b ≫ k₂' = k₂ ≫ (B.map H).app M)
      (hs : kK ≫ (B.map so.hom).app M = (B.obj P).map si.hom ≫ k₁₀ ≫ k₂)
      (hH : H ≫ H' = 𝟙 q) {eo : q₀ ⟶ r₁} (ho : eo = oV.inv ≫ H' ≫ so.inv ≫ oK.hom ≫ εo)
      {ei : a₀ ⟶ c₁} (hi : ei = iU.inv ≫ G' ≫ si.inv ≫ iK.hom ≫ εi)
      (hn : (B.obj P).map εi ≫ tP = tK ≫ (B.map εo).app M) :
      t₁ ≫ t₂ ≫ (B.map eo).app M = (B.obj P).map ei ≫ tP := by
    subst h₁ h₂ hK ho hi
    have hs' : kK = ((B.obj P).map si.hom ≫ k₁₀ ≫ k₂) ≫ (B.map so.inv).app M := by
      rw [← hs, Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id]
    subst hs'
    have hH' : (B.map H).app M ≫ (B.map H').app M = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← Functor.map_comp, hH, CategoryTheory.Functor.map_id,
        NatTrans.id_app]
    have hV : (B.map oV.hom).app M ≫ (B.map oV.inv).app M = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        NatTrans.id_app]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, hn, Iso.map_hom_inv_id_assoc,
      Iso.map_inv_hom_id_assoc]
    rw [← NatTrans.naturality_assoc, reassoc_of% hV, reassoc_of% hl, reassoc_of% hH',
      reassoc_of% hr]

/-- **The cocycle law of the shift**, where the turns at the legs are those of the attachments and
the cocone determines the functors involved. -/
theorem isLayerCocycle_of_turnsMatch {κ : Q.intoCocone R ≅ Q.outCocone R}
    (hκ : Functor.isoWhiskerRight κ (PathCocone.legFunctor planeDisks (slitHom 0)) = Q.slitShift R)
    {Θ : G.intoRing Q.functor ≅ G.outRing Q.functor}
    (hΘ : RingOverlap.RoundFilling.IsShift Q ρ κ Θ)
    (h₁ : ∀ (p p' : F.obj G.left₀ × F.obj G.right₀) z, ρ.cocone.Determines
      ((G.intoRing Q.functor).obj p)
      (G.actOut.obj p'.1 ⋙ G.actOut.flip.obj z ⋙ Q.functor.flip.obj p'.2))
    (h₂ : ∀ (p p' : F.obj G.left₀ × F.obj G.right₀) z, ρ.cocone.Determines
      (G.actIn.obj p.2 ⋙ G.actIn.flip.obj z ⋙ Q.functor.obj p.1)
      ((G.outRing Q.functor).obj p'))
    (h : ∀ P₀ m (U V : {D : Surface.{w + 1} false // D.IsDiskUnion false})
      (u : U.1 ⟶ puncturedPlane) (x : F'.obj U) (v : V.1 ⟶ puncturedPlane) (y : F'.obj V),
      L.TurnsMatch ρ P₀ m u x v y) :
    L.threeLayers.IsLayerCocycle (G.bothValue Q.functor) (G.theta Q.functor Θ) :=
  L.isLayerCocycle_of_legs Q.functor Θ h₁ h₂
    fun P₀ m U u x V v y => L.lawAt_of_turnsMatch ρ hκ hΘ (h P₀ m U V u x v y)

end RingLayers

end FactorizationHomology.Bridge.DiskFunctor

end
