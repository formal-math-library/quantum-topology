/-
The identification on the standard overlap given by a shift, and its cocycle law.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedLayerGlue

/-!
# The identification given by a shift

Where the cocone at the punctured plane determines a class of functors which contains the ring glued
once or twice to either argument, a shift gives an identification on the standard overlap which
satisfies the cocycle law of the standard three layers and is the shift at a disc in the slit.

* `FactorizationHomology.Bridge.RingGood`: a class of functors out of the value at the ring that
  contains the ring glued once and twice; `RingGood.existsUnique_isShift`.
* `RingGood.isLayerCocycle_theta`: the cocycle law; `exists_markedTheta`: at the standard overlap.
-/

universe uA uT w' w vC uC

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface DiskFunctor DiskFunctor.Elements

section Generic

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P} {G : RingOverlap F}
  {T : Type uT} [Category.{w} T] (B : F.obj G.left₀ ⥤ F.obj G.right₀ ⥤ T)

/-- A class of functors out of the value at the ring which contains the ring glued once and twice
to either argument and whose maps a cocone determines. -/
structure RingGood {F' : DiskFunctor.{w, w + 1} (C := Surface.{w + 1} false)
    (Surface.continuous_comp false) (Surface.IsDiskUnion false)}
    (c : F'.PathCocone puncturedPlane.{w + 1} (F.obj G.ring)) where
  /-- The class. -/
  good : (F.obj G.ring ⥤ T) → Prop
  determines : ∀ Φ Φ', good Φ → good Φ' → c.Determines Φ Φ'
  into : ∀ p, good ((G.intoRing B).obj p)
  out : ∀ p, good ((G.outRing B).obj p)
  intoTwice : ∀ (p : F.obj G.left₀ × F.obj G.right₀) z,
    good (G.actIn.obj p.2 ⋙ G.actIn.flip.obj z ⋙ B.obj p.1)
  outTwice : ∀ (p : F.obj G.left₀ × F.obj G.right₀) z,
    good (G.actOut.obj p.1 ⋙ G.actOut.flip.obj z ⋙ B.flip.obj p.2)

variable {F' : DiskFunctor.{w, w + 1} (C := Surface.{w + 1} false)
    (Surface.continuous_comp false) (Surface.IsDiskUnion false)}
  {A : Type uA} [Category.{w} A] {d : AttachmentPair A (F.obj G.left₀) (F.obj G.right₀)}
  {R : RoundAttachments d F'} {k : Type w'} [CommRing k] [Preadditive (F.obj G.left₀)]
  [Linear k (F.obj G.left₀)] [Preadditive (F.obj G.right₀)] [Linear k (F.obj G.right₀)]
  [Preadditive T] [Linear k T] {Q : MarkedShift d k T} {ρ : G.RoundFilling R}
  {κ : Q.intoCocone R ≅ Q.outCocone R}
  {Θ : G.intoRing Q.functor ≅ G.outRing Q.functor}

/-- The shift extends in exactly one way. -/
theorem RingGood.existsUnique_isShift (hρ : RingGood Q.functor ρ.cocone)
    (κ : Q.intoCocone R ≅ Q.outCocone R) :
    ∃! Θ, RingOverlap.RoundFilling.IsShift Q ρ κ Θ :=
  RingOverlap.RoundFilling.existsUnique_isShift Q ρ κ
    (fun p q => hρ.determines _ _ (hρ.into p) (hρ.out q))
    (fun p => hρ.determines _ _ (hρ.out p) (hρ.into p))
    (fun p => hρ.determines _ _ (hρ.into p) (hρ.into p))
    (fun p => hρ.determines _ _ (hρ.out p) (hρ.out p))

/-- The identification of a shift satisfies the cocycle law where the turns are the attachments. -/
theorem RingGood.isLayerCocycle_theta (hρ : RingGood Q.functor ρ.cocone) (L : RingLayers G)
    (hκ : Functor.isoWhiskerRight κ (PathCocone.legFunctor planeDisks (slitHom 0)) = Q.slitShift R)
    (hΘ : RingOverlap.RoundFilling.IsShift Q ρ κ Θ)
    (hturn : ∀ P₀ m (U V : {D : Surface.{w + 1} false // D.IsDiskUnion false})
      (u : U.1 ⟶ puncturedPlane) (x : F'.obj U) (v : V.1 ⟶ puncturedPlane) (y : F'.obj V),
      L.TurnsMatch ρ P₀ m u x v y) :
    L.threeLayers.IsLayerCocycle (G.bothValue Q.functor) (G.theta Q.functor Θ) :=
  L.isLayerCocycle_of_turnsMatch ρ hκ hΘ
    (fun p p' z => hρ.determines _ _ (hρ.into p) (hρ.outTwice p' z))
    (fun p p' z => hρ.determines _ _ (hρ.intoTwice p z) (hρ.out p')) hturn

end Generic

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  {A : Type uA} [Category.{w} A]
  {d : AttachmentPair A ((markedReading 𝔾).obj (markedOverlap h hG hr).left₀)
    ((markedReading 𝔾).obj (markedOverlap h hG hr).right₀)}
  {R : RoundAttachments d (surfaceReading 𝔾)}
  [Preadditive ((markedReading 𝔾).obj (markedOverlap h hG hr).left₀)]
  [Linear k ((markedReading 𝔾).obj (markedOverlap h hG hr).left₀)]
  [Preadditive ((markedReading 𝔾).obj (markedOverlap h hG hr).right₀)]
  [Linear k ((markedReading 𝔾).obj (markedOverlap h hG hr).right₀)]
  {T : Type uT} [Category.{w} T] [Preadditive T] [Linear k T] {Q : MarkedShift d k T}
  (iOut : R.out ≅ roundCocone (unmarked S') h hG (glueOut hr))
  (iIn : R.into ≅ roundCocone markedPlane h hG glueIn)

/-- **A shift gives an identification on the standard overlap which satisfies the cocycle law of
the standard three layers**, and is the shift at discs of the punctured plane. -/
theorem exists_markedTheta {κ : Q.intoCocone R ≅ Q.outCocone R}
    (hκ : Functor.isoWhiskerRight κ (PathCocone.legFunctor planeDisks (slitHom 0)) = Q.slitShift R)
    (hρ : RingGood (G := markedOverlap h hG hr) Q.functor (ringCocone 𝔾))
    (hslit : ∀ {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (D : DiscSum U V) x y P m,
      (markedLayerGlue h hG hr D x y).IsSlitProduct (ringFilling h hG hr iOut iIn) P m) :
    ∃ Θ, RingOverlap.RoundFilling.IsShift Q (ringFilling h hG hr iOut iIn) κ Θ ∧
      (markedLayers hr).IsLayerCocycle ((markedOverlap h hG hr).bothValue Q.functor)
        ((markedOverlap h hG hr).theta Q.functor Θ) := by
  obtain ⟨Θ, hΘ, -⟩ := RingGood.existsUnique_isShift (ρ := ringFilling h hG hr iOut iIn) hρ κ
  exact ⟨Θ, hΘ, RingGood.isLayerCocycle_theta (ρ := ringFilling h hG hr iOut iIn) hρ
    (markedRingLayers h hG hr) hκ hΘ
    fun P m U V u x v y => turnsMatch_ringFilling h hG hr iOut iIn hslit P m U V u x v y⟩

end FactorizationHomology.Bridge

end
