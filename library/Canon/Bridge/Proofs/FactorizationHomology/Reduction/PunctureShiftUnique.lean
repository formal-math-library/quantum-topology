/-
An endofunctor which fixes the shift at the puncture is the identity.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSlitDetect
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureShiftExists

/-!
# Uniqueness at the puncture

A cocontinuous linear endofunctor of the category at the marked surface which fixes the shift of
the puncture and the marked point presents, with the identity, one identification on the standard
overlap, so it is isomorphic to the identity.

* `DiskFunctor.throughNat`: a class conjugated by agreements, as a transformation.
* `Bridge.nonempty_iso_id_of_punctureShiftValue`: the uniqueness.
-/

universe w vC uC vE uE

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

namespace DiskFunctor

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P}
  {E : Type uE} [Category.{vE} E] {M Z T : {X : C // P X}} {Φ : F.obj Z ⥤ E} {Ψ : F.obj M ⥤ E}

/-- A class between two composites, conjugated by agreements, as a transformation. -/
def throughNat {a b : T.1 ⟶ Z.1} {p q : Z.1 ⟶ M.1} (ξ : (F.map Z M).obj ⟨p⟩ ⋙ Ψ ≅ Φ)
    (ξ' : (F.map Z M).obj ⟨q⟩ ⋙ Ψ ≅ Φ) (ρ : Path.Homotopic.Quotient (a ≫ p) (b ≫ q)) :
    (F.map T Z).obj ⟨a⟩ ⋙ Φ ⟶ (F.map T Z).obj ⟨b⟩ ⋙ Φ :=
  Functor.whiskerLeft _ ξ.inv ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight ((F.mapComp a p _ rfl).inv ≫
      (F.map T M).map (X := ⟨a ≫ p⟩) (Y := ⟨b ≫ q⟩) ρ ≫ (F.mapComp b q _ rfl).hom) Ψ ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ ξ'.hom

theorem throughNat_app {a b : T.1 ⟶ Z.1} {p q : Z.1 ⟶ M.1}
    (ξ : (F.map Z M).obj ⟨p⟩ ⋙ Ψ ≅ Φ) (ξ' : (F.map Z M).obj ⟨q⟩ ⋙ Ψ ≅ Φ)
    (ρ : Path.Homotopic.Quotient (a ≫ p) (b ≫ q)) (y : F.obj T) :
    (throughNat ξ ξ' ρ).app y = throughHom ξ ξ' ρ y :=
  congrArg (_ ≫ ·) ((Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _)))

end DiskFunctor

open DiskFunctor MarkedPointSurface

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hFH : IsMarkedSurfaceFactorizationHomology.{w + 1, w} (PrOp.proj k) 𝔾)
  {S S' : Surface.{w + 1} false} [Small.{w} S] {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  {A : Pr.{w, w, w + 1} k}
  (hA : readObj (markedData 𝔾) ⟨markedOne plane.{w + 1}, trivial⟩ = single A)
  (hslit : ∀ {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (D : DiscSum U V) x y P m,
    (markedLayerGlue h hFH.2.2.1 hr D x y).IsSlitProduct
      (ringFilling h hFH.2.2.1 hr (R := roundAttachments h hFH.2.2.1 hr hA) (Iso.refl _)
        (Iso.refl _)) P m)

attribute [local instance] markedPreadditive markedLinear

variable {T₀ : Pr.{w, w, w + 1} k}
  (eT : readObj (markedData 𝔾) ⟨markedOne (ofChart e), trivial⟩ = single T₀)

omit [Small.{w} S] in
/-- The category at the marked surface followed by a cocontinuous linear endofunctor is a leg. -/
theorem isUnaryLeg_oneEval_comp {K : T₀.carrier ⥤ T₀.carrier}
    (hK : Canon.IsCocontinuousLinear k K) :
    IsUnaryLeg 𝔾 T₀ ⟨markedOne (ofChart e), trivial⟩
      ((oneEval eT ⋙ K) ⋙ oneIncl (rfl : single T₀ = single T₀)) := by
  obtain ⟨g, hg, hgf⟩ :=
    exists_functor_eq_oneEval_comp eT K ⟨hK.additive, hK.linear, hK.preservesColimits⟩
  exact ⟨g, hg, hgf⟩

variable {P₀ M₀ : Pr.{w, w, w + 1} k}
  (eO : readObj (markedData 𝔾) ⟨markedOne (unmarked S'), trivial⟩ = single P₀)
  (eN : readObj (markedData 𝔾) ⟨markedOne markedPlane.{w + 1}, trivial⟩ = single M₀)

omit [Small.{w} S] in
include h hFH in
/-- An agreement which carries the shift presents the identification. -/
theorem theta_eq_throughHom_of_valueShift
    {κ : (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).intoCocone
        (roundAttachments h hFH.2.2.1 hr hA) ≅
      (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).outCocone
        (roundAttachments h hFH.2.2.1 hr hA)}
    (hκ : Functor.isoWhiskerRight κ (PathCocone.legFunctor planeDisks (slitHom 0)) =
      (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).slitShift
        (roundAttachments h hFH.2.2.1 hr hA))
    {Θ : (markedOverlap h hFH.2.2.1 hr).intoRing
        (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).functor ≅
      (markedOverlap h hFH.2.2.1 hr).outRing
        (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).functor}
    (hΘ : RingOverlap.RoundFilling.IsShift (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT)
      (ringFilling h hFH.2.2.1 hr (R := roundAttachments h hFH.2.2.1 hr hA) (Iso.refl _)
        (Iso.refl _)) κ Θ)
    (Φ : T₀.carrier ⥤ T₀.carrier)
    (η : (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).functor ⋙
      (Functor.whiskeringRight _ _ _).obj Φ ≅
        (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).functor)
    (hη : ∀ P a m,
      Φ.map ((punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).shift P a m).hom ≫
          (η.hom.app (((punctureAttachments h hFH.2.2.1 hr hA).out.obj a).obj P)).app m =
        (η.hom.app P).app (((punctureAttachments h hFH.2.2.1 hr hA).into.obj a).obj m) ≫
          ((punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).shift P a m).hom)
    (ξ : ((markedReading 𝔾).map ⟨markedPair (unmarked S') markedPlane, trivial⟩
        ⟨markedOne (ofChart e), trivial⟩).obj ⟨glueMu hr⟩ ⋙ oneEval eT ⋙ Φ ≅
      (markedOverlap h hFH.2.2.1 hr).bothValue
        (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).functor)
    (hξ : ∀ P m, (η.hom.app P).app m =
      (pairAgreement (pairPairing h hFH.2.2.1 (unmarked S') markedPlane) rfl rfl ξ P m).hom)
    (y : (markedReading 𝔾).obj (markedOverlap h hFH.2.2.1 hr).three) :
    ((markedOverlap h hFH.2.2.1 hr).theta
        (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).functor Θ).hom.app y =
      throughHom ξ ξ (Path.Homotopic.Quotient.mk (interchangePath hr)).symm y :=
  (nonempty_ringGood h hr hFH
      (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).bilinear).elim fun hgood =>
    (NatTrans.congr_app (natTrans_ext_slitElement h hFH.2.2.1 hr hgood
      (b := throughNat ξ ξ (Path.Homotopic.Quotient.mk (interchangePath hr).symm)) fun P x m =>
        ((valueShift_iff h hFH.2.2.1 hr hA eO eN eT hκ hΘ Φ η ξ hξ).1 hη P x m).trans
          (throughNat_app _ _ _ _).symm) y).trans (throughNat_app _ _ _ _)

omit [Small.{w} S] in
include h hFH in
/-- The agreement of a functor which carries the shift, in the values of one category. -/
theorem exists_throughHom_of_valueShift
    {κ : (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).intoCocone
        (roundAttachments h hFH.2.2.1 hr hA) ≅
      (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).outCocone
        (roundAttachments h hFH.2.2.1 hr hA)}
    (hκ : Functor.isoWhiskerRight κ (PathCocone.legFunctor planeDisks (slitHom 0)) =
      (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).slitShift
        (roundAttachments h hFH.2.2.1 hr hA))
    {Θ : (markedOverlap h hFH.2.2.1 hr).intoRing
        (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).functor ≅
      (markedOverlap h hFH.2.2.1 hr).outRing
        (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).functor}
    (hΘ : RingOverlap.RoundFilling.IsShift (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT)
      (ringFilling h hFH.2.2.1 hr (R := roundAttachments h hFH.2.2.1 hr hA) (Iso.refl _)
        (Iso.refl _)) κ Θ)
    (Φ : T₀.carrier ⥤ T₀.carrier)
    (η : (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).functor ⋙
      (Functor.whiskeringRight _ _ _).obj Φ ≅
        (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).functor)
    (hη : ∀ P a m,
      Φ.map ((punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).shift P a m).hom ≫
          (η.hom.app (((punctureAttachments h hFH.2.2.1 hr hA).out.obj a).obj P)).app m =
        (η.hom.app P).app (((punctureAttachments h hFH.2.2.1 hr hA).into.obj a).obj m) ≫
          ((punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).shift P a m).hom) :
    ∃ ξ : ((markedReading 𝔾).map ⟨markedPair (unmarked S') markedPlane, trivial⟩
        ⟨markedOne (ofChart e), trivial⟩).obj ⟨glueMu hr⟩ ⋙
          (oneEval eT ⋙ Φ) ⋙ oneIncl (rfl : single T₀ = single T₀) ≅
      (markedOverlap h hFH.2.2.1 hr).bothValue
          (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).functor ⋙
        oneIncl (rfl : single T₀ = single T₀),
      ∀ y, (Functor.isoWhiskerRight ((markedOverlap h hFH.2.2.1 hr).theta
          (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).functor Θ)
            (oneIncl (rfl : single T₀ = single T₀))).hom.app y =
        throughHom ξ ξ (Path.Homotopic.Quotient.mk (interchangePath hr)).symm y := by
  let π := pairPairing h hFH.2.2.1 (unmarked S') markedPlane
  let η' : π.along (V := ⟨markedOne (ofChart e), trivial⟩) (glueMu hr) ⋙
      (Functor.whiskeringRight _ _ _).obj (oneEval eT ⋙ Φ) ≅
        (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).functor := η
  let J := oneIncl (rfl : single T₀ = single T₀)
  exact ⟨Functor.isoWhiskerLeft _ (Iso.refl ((oneEval eT ⋙ Φ) ⋙ J)) ≪≫
    Functor.isoWhiskerRight (agreementOfAlong π η') J, fun y =>
    (congrArg J.map (theta_eq_throughHom_of_valueShift h hFH hr hA eT eO eN hκ hΘ Φ η hη
      (agreementOfAlong π η') (fun P m => (pairAgreement_agreementOfAlong π η' P m).symm) y)).trans
      (throughHom_carried J _ _ _ y).symm⟩

include h hFH hslit in
/-- **An endofunctor which fixes the shift at the puncture is the identity.** -/
theorem nonempty_iso_id_of_punctureShiftValue (K : T₀.carrier ⥤ T₀.carrier)
    (hK : Canon.IsCocontinuousLinear k K)
    (ζ : (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).functor ⋙
      (Functor.whiskeringRight _ _ _).obj K ≅
        (punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).functor)
    (hζ : ∀ P a m,
      K.map ((punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).shift P a m).hom ≫
          (ζ.hom.app (((punctureAttachments h hFH.2.2.1 hr hA).out.obj a).obj P)).app m =
        (ζ.hom.app P).app (((punctureAttachments h hFH.2.2.1 hr hA).into.obj a).obj m) ≫
          ((punctureShiftValue h hFH.2.2.1 hr hA eO eN eT).shift P a m).hom) :
    Nonempty (K ≅ 𝟭 T₀.carrier) := by
  let Q := punctureShiftValue h hFH.2.2.1 hr hA eO eN eT
  obtain ⟨κ, hκ⟩ := MarkedShift.exists_kappa_roundAttachments h hFH.2.2.1 hr hA hslit Q
  obtain ⟨Θ, hΘ, hcoc⟩ := exists_shiftTheta h hFH.2.2.1 hr hA hFH hslit Q hκ
  obtain ⟨ξ, hξ⟩ := exists_throughHom_of_valueShift h hFH hr hA eT eO eN hκ hΘ (𝟭 T₀.carrier)
    (Iso.refl Q.functor) fun P a m => (Category.comp_id _).trans (Category.id_comp _).symm
  obtain ⟨ξ', hξ'⟩ := exists_throughHom_of_valueShift h hFH hr hA eT eO eN hκ hΘ K ζ hζ
  obtain ⟨i⟩ := nonempty_iso_of_throughHom hr h hFH (hcoc.whiskerRight _)
    (isUnaryLeg_oneEval_comp eT
      (show Canon.IsCocontinuousLinear k (𝟭 T₀.carrier) from
        ⟨inferInstance, inferInstance, inferInstance⟩))
    (isUnaryLeg_oneEval_comp eT hK) ξ hξ ξ' hξ'
  exact cancel (oneIncl_comp_oneEval eT) (oneIncl_comp_oneEval _)
    (Functor.isoWhiskerLeft (oneIncl eT) (Functor.isoWhiskerRight i (oneEval rfl)))
where
  /-- Endofunctors isomorphic between a retraction. -/
  cancel {X Y W : Type (w + 1)} [Category.{w} X] [Category.{w} Y] [Category.{w} W] {I : X ⥤ Y}
      {V : Y ⥤ X} {J : X ⥤ W} {V' : W ⥤ X} {K : X ⥤ X} (e : I ⋙ V = 𝟭 X) (e' : J ⋙ V' = 𝟭 X)
      (j : I ⋙ ((V ⋙ 𝟭 X) ⋙ J) ⋙ V' ≅ I ⋙ ((V ⋙ K) ⋙ J) ⋙ V') : Nonempty (K ≅ 𝟭 X) :=
    ⟨(Functor.leftUnitor K).symm ≪≫ eqToIso (congrArg (fun t => t ⋙ K) e.symm) ≪≫
      (Functor.rightUnitor _).symm ≪≫ eqToIso (congrArg (fun t => (I ⋙ V ⋙ K) ⋙ t) e'.symm) ≪≫
        j.symm ≪≫ eqToIso (congrArg (fun t => I ⋙ V ⋙ t) e') ≪≫ eqToIso e⟩

end FactorizationHomology.Bridge

end
