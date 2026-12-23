/-
The legs of attaching discs of the plane without its origin, as morphisms of elements.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedRingValue

/-!
# Attaching at a disc as gluing the pair

The comparison that identifies attaching a union of discs with gluing its image in the plane
without its origin is, among morphisms of elements, the morphism of pairs over the inclusion of
the discs followed by the gluing.

* `DiskFunctor.PairedFunctor.toPair_toAlong_pullTautLeg`: for functors of pairs.
* `toPair_toAlong_roundCoconeIso`: at a puncture and at a marked point.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor DiskFunctor.Elements

namespace DiskFunctor.PairedFunctor

universe vC uC vC' uC'

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {C' : Type uC'} [Category.{vC'} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {hC' : ContinuousComp C'} {P : C → Prop} {P' P'' : C' → Prop}
  {W : DiskFunctor.{w, w + 1} hC P} {Φ : C' ⥤ C} {hP : ∀ U, P'' U → P (Φ.obj U)}
  {A : {D : C // P D}} (Ψ : PairedFunctor W Φ hP A) (h₀ : ∀ U, P' U → P'' U)
  (hΦ : ∀ X Y : C', Continuous fun f : X ⟶ Y => Φ.map f)

/-- The picks at an object, as a pairing. -/
abbrev pairingAt (U : {U : C' // P'' U})
    (hb : ∀ {V : C} (a b : V ⟶ Ψ.functor.obj U.1), a ≫ Ψ.fst.app U.1 = b ≫ Ψ.fst.app U.1 →
      a ≫ Ψ.snd.app U.1 = b ≫ Ψ.snd.app U.1 → a = b) :
    W.Pairing A (comapObj Φ hP U) (Ψ.over U) :=
  ⟨Ψ.fst.app U.1, Ψ.snd.app U.1, hb, Ψ.isEquivalence U⟩

variable (M : {U : C' // P'' U}) {B : {D : C // P D}} (g : Ψ.functor.obj M.1 ⟶ B.1)
  (D : {U : C' // P' U}) (f : D.1 ⟶ M.1)

/-- **The comparison of the legs is gluing the pair over the map.** -/
theorem toPair_toAlong_pullTautLeg (hb hb') (x : W.obj (comapObj Φ hP ⟨D.1, h₀ D.1 D.2⟩))
    (a : W.obj A) (h₁ h₂) :
    (Ψ.pairingAt M hb).toPair a ((W.app (Φ.map f)).obj x)
        ((Ψ.pairingAt ⟨D.1, h₀ D.1 D.2⟩ hb').proj₁ a x)
        ((Ψ.pairingAt ⟨D.1, h₀ D.1 D.2⟩ hb').proj₂ a x ≫
          carry (F := W) (X := comapObj Φ hP ⟨D.1, h₀ D.1 D.2⟩) (Y := comapObj Φ hP M) (Φ.map f) x)
        (Ψ.functor.map f) h₁ h₂ ≫ (Ψ.pairingAt M hb).toAlong a _ g =
      (Ψ.pairingAt ⟨D.1, h₀ D.1 D.2⟩ hb').toAlong a x (Ψ.functor.map f ≫ g) ≫
        lift (((Ψ.pullTautLeg (hC' := hC') h₀ hΦ M g D f).hom.app x).app a) := by
  let D₁ : {U : C' // P'' U} := ⟨D.1, h₀ D.1 D.2⟩
  let p := Ψ.pairingAt D₁ hb'
  let q := Ψ.pairingAt M hb
  let σ := (Ψ.pairIso (U := D₁) (U' := M) f).hom.app (a, x)
  let j : p.pt a x ⟶ q.pt a ((W.app (Φ.map f)).obj x) := ⟨Ψ.functor.map f, σ⟩
  have hj₁ : j ≫ q.proj₁ _ _ = p.proj₁ a x := by
    refine (Hom.comp_eq _ _ (Ψ.fst_map (U := D₁) (U' := M) f)).trans (congrArg (Hom.mk _) ?_)
    let c := (W.mapComp (D := Ψ.over D₁) (D' := Ψ.over M) (D'' := A) (Ψ.functor.map f)
      (Ψ.fst.app M.1) (Ψ.fst.app D.1) (Ψ.fst_map (U := D₁) (U' := M) f)).app
        ((Ψ.pair D₁).obj (a, x))
    exact (congrArg (fun t => c.hom ≫ t ≫ ((Ψ.projFst M).app (a, _)).hom)
      (Ψ.map_fst_pairIso (U := D₁) (U' := M) f (a, x))).trans
        (chain₁ c ((Ψ.projFst D₁).app (a, x)) ((Ψ.projFst M).app (a, _)))
  have hj₂ : j ≫ q.proj₂ _ _ = p.proj₂ a x ≫
      carry (F := W) (X := comapObj Φ hP D₁) (Y := comapObj Φ hP M) (Φ.map f) x := by
    refine (Hom.comp_eq _ _ rfl).trans ?_
    refine (congrArg (Hom.mk _) ?_).trans
      (Hom.comp_eq (p.proj₂ a x) (carry (F := W) (X := comapObj Φ hP D₁) (Y := comapObj Φ hP M)
        (Φ.map f) x)
        (Ψ.snd.naturality f).symm).symm
    let c := (W.mapComp (D := Ψ.over D₁) (D' := Ψ.over M) (D'' := comapObj Φ hP M)
      (Ψ.functor.map f) (Ψ.snd.app M.1) _ rfl).app ((Ψ.pair D₁).obj (a, x))
    exact (congrArg (fun t => c.hom ≫ t ≫ ((Ψ.projSnd M).app (a, _)).hom)
      (Ψ.map_snd_pairIso (U := D₁) (U' := M) f (a, x))).trans
        (chain₂ c ((W.mapComp (D := Ψ.over D₁) (D' := comapObj Φ hP D₁) (D'' := comapObj Φ hP M)
          (Ψ.snd.app D.1) (Φ.map f) _ (Ψ.snd.naturality f).symm).app ((Ψ.pair D₁).obj (a, x)))
          ((W.app (X := comapObj Φ hP D₁) (Y := comapObj Φ hP M) (Φ.map f)).mapIso
            ((Ψ.projSnd D₁).app (a, x))) ((Ψ.projSnd M).app (a, _)))
  have e : q.toPair a _ (p.proj₁ a x) (p.proj₂ a x ≫
      carry (F := W) (X := comapObj Φ hP D₁) (Y := comapObj Φ hP M) (Φ.map f) x)
      (Ψ.functor.map f) h₁ h₂ = j :=
    (q.isPairing _ _).hom_ext ((q.toPair_proj₁ _ _ _ _ _ _ _).trans hj₁.symm)
      ((q.toPair_proj₂ _ _ _ _ _ _ _).trans hj₂.symm)
  refine (congrArg (· ≫ q.toAlong a _ g) e).trans ((Hom.comp_eq _ _ rfl).trans ?_)
  refine Eq.trans ?_ (comp_lift (p.toAlong a x (Ψ.functor.map f ≫ g)) _).symm
  refine congrArg (Hom.mk _) ?_
  rw [pullTautLeg_hom_app]
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.id_comp _).symm
where
  /-- The first pick. -/
  chain₁ {V : Type (w + 1)} [Category.{w} V] {o o' z z' : V} (c : o ≅ o') (π : o ≅ z)
      (π' : z' ≅ z) : c.hom ≫ ((c.symm ≪≫ π).hom ≫ π'.inv) ≫ π'.hom = π.hom := by
    simp
  /-- The second pick. -/
  chain₂ {V : Type (w + 1)} [Category.{w} V] {o o₁ o₂ z z' : V} (c : o ≅ o₁) (c' : o ≅ o₂)
      (π : o₂ ≅ z) (π' : z' ≅ z) :
      c.hom ≫ (((c.symm ≪≫ c') ≪≫ π).hom ≫ π'.inv) ≫ π'.hom = c'.hom ≫ π.hom ≫ 𝟙 z := by
    simp

end DiskFunctor.PairedFunctor

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)

/-- **Attaching a union of discs is gluing its image**, as morphisms of elements. -/
theorem toPair_toAlong_roundCoconeIso (X : MarkedPointSurface.{w + 1})
    (g : markedPair X (unmarked puncturedPlane) ⟶ markedOne X)
    (U : {U : Surface.{w + 1} false // U.IsDiskUnion false}) (f : U.1 ⟶ puncturedPlane)
    (x : (markedReading 𝔾).obj ⟨markedOne (unmarked U.1), trivial⟩)
    (P₀ : (markedReading 𝔾).obj ⟨markedOne X, trivial⟩) (h₁ h₂) :
    (pairPairing h hG X (unmarked puncturedPlane)).toPair P₀
        ((DiskFunctor.app (markedReading 𝔾) (X := ⟨markedOne (unmarked U.1), trivial⟩)
          (Y := ⟨markedOne (unmarked puncturedPlane), trivial⟩) (unmarkedOne.map f)).obj x)
        ((pairPairing h hG X (unmarked U.1)).proj₁ P₀ x)
        ((pairPairing h hG X (unmarked U.1)).proj₂ P₀ x ≫
          carry (F := markedReading 𝔾) (X := ⟨markedOne (unmarked U.1), trivial⟩)
            (Y := ⟨markedOne (unmarked puncturedPlane), trivial⟩) (unmarkedOne.map f) x)
        ((besideFunctor X).map f) h₁ h₂ ≫
          (pairPairing h hG X (unmarked puncturedPlane)).toAlong (V := ⟨markedOne X, trivial⟩) P₀ _
            g =
      (pairPairing h hG X (unmarked U.1)).toAlong (V := ⟨markedOne X, trivial⟩) P₀ x
          ((besideFunctor X).map f ≫ g) ≫
        lift ((((PathCocone.appIso (roundCoconeIso h hG X g) U f).app x).app P₀).hom) := by
  have key := (besideAll h hG X).toPair_toAlong_pullTautLeg
    (hC' := Surface.continuous_comp false) (P' := Surface.IsDiskUnion.{w + 1} false)
    (fun _ _ => trivial) continuous_unmarkedOne
    (⟨puncturedPlane.{w + 1}, trivial⟩ : {U : Surface.{w + 1} false // True})
    (B := ⟨markedOne X, trivial⟩) g U f
    (pairPairing h hG X (unmarked puncturedPlane)).base_ext
    (pairPairing h hG X (unmarked U.1)).base_ext x P₀ h₁ h₂
  refine key.trans (congrArg (_ ≫ ·) (congrArg lift ?_))
  exact (Category.comp_id _).symm

end FactorizationHomology.Bridge

end
