/-
Shifts at a puncture factor through the shift at the glued surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureShiftValue
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedGapExtension
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPairLeg
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedRingGood
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedRoundKappa
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTheta
import Canon.Lemmas.PrOperad.Morphisms
import Canon.Lemmas.PrOperad.Multilinear

/-!
# Shifts at a puncture factor through the glued surface

A shift at the puncture gives an identification on the standard overlap with the law of three
layers, so it extends over the glued surface, and the extension carries the universal shift to the
given one.

* `DiskFunctor.throughHom_carried`, `DiskFunctor.ThreeLayers.IsLayerCocycle.whiskerRight`.
* `isCocontinuousLinear_of_unaryLeg`, `isUnaryLeg_bothValue`.
* `exists_factor_punctureShiftValue`: the factorisation.
-/

universe w uE uE' vE vE' uC vC

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

namespace DiskFunctor

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P}
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E'] {M Z T N : {X : C // P X}}
  {Φ : F.obj Z ⥤ E} (K : E ⥤ E')

/-- An agreement carried by a functor presents the carried class. -/
theorem throughHom_carried {Ψ : F.obj M ⥤ E} {Ψ' : F.obj M ⥤ E'} (ι : Ψ' ≅ Ψ ⋙ K)
    {a b : T.1 ⟶ Z.1} {p : Z.1 ⟶ M.1} (ξ : (F.map Z M).obj ⟨p⟩ ⋙ Ψ ≅ Φ)
    (ρ : Path.Homotopic.Quotient (a ≫ p) (b ≫ p)) (y : F.obj T) :
    throughHom (Functor.isoWhiskerLeft _ ι ≪≫ Functor.isoWhiskerRight ξ K)
        (Functor.isoWhiskerLeft _ ι ≪≫ Functor.isoWhiskerRight ξ K) ρ y =
      K.map (throughHom ξ ξ ρ y) := by
  simp only [throughHom, Iso.trans_hom, Iso.trans_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.assoc, Functor.map_comp]
  rw [← ι.inv.naturality_assoc, ← ι.inv.naturality_assoc, ← ι.inv.naturality_assoc]
  erw [Iso.inv_hom_id_app_assoc]
  rfl

/-- A functor carries the law of three layers. -/
theorem ThreeLayers.IsLayerCocycle.whiskerRight {S : ThreeLayers Z T N}
    {θ : (F.map T Z).obj ⟨S.left⟩ ⋙ Φ ≅ (F.map T Z).obj ⟨S.right⟩ ⋙ Φ}
    (h : S.IsLayerCocycle Φ θ) :
    S.IsLayerCocycle (Φ ⋙ K) (Functor.isoWhiskerRight θ K) := by
  refine Iso.ext (NatTrans.ext (funext fun x => ?_))
  simpa [glueAt, moveIso] using congrArg (fun i => K.map (i.hom.app x)) h

end DiskFunctor

open DiskFunctor MarkedPointSurface

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}

attribute [local instance] markedPreadditive markedLinear

/-- A leg at one member is cocontinuous and linear in its category. -/
theorem isCocontinuousLinear_of_unaryLeg {X : {_X : coveringClass.{w + 1}.Wide // True}}
    {P T : Pr.{w, w, w + 1} k} (eX : readObj (markedData 𝔾) X = single P)
    {Φ : (markedReading 𝔾).obj X ⥤ (single T).total} (hΦ : IsUnaryLeg 𝔾 T X Φ) :
    Canon.IsCocontinuousLinear k (oneIncl eX ⋙ Φ ⋙ oneEval rfl) := by
  obtain ⟨g, hg, rfl⟩ := hΦ
  exact ofSingle eX g hg
where
  /-- At families. -/
  ofSingle {X : PrOp.Fam.{w} k} {P T : Pr.{w, w, w + 1} k} (eX : X = single P)
      (g : X ⟶ single T) (hg : ∀ i, PrOp.Fam.Hom.index g i = some (0 : Fin 1)) :
      Canon.IsCocontinuousLinear k (oneIncl eX ⋙ PrOp.Fam.Hom.functor g ⋙ oneEval rfl) := by
    subst eX
    have hm := PrOp.Fam.Hom.isCocontinuousMultilinear_multi g hg
    have e : Pi.eval (fun _ : Fin 1 => P.carrier) (0 : Fin 1) ⋙
        (oneIncl rfl ⋙ PrOp.Fam.Hom.functor g ⋙ oneEval rfl) = PrOp.Fam.Hom.multi g :=
      congrArg (· ⋙ PrOp.Fam.Hom.functor g ⋙ oneEval rfl) (oneEval_comp_oneIncl (A := P) rfl)
    rw [← e] at hm
    rcases isEmpty_or_nonempty P.carrier with hC | ⟨⟨c⟩⟩
    · exact ⟨⟨fun {X} => (IsEmpty.false X).elim⟩, ⟨fun {X} => (IsEmpty.false X).elim⟩,
        ⟨fun {J} _ => ⟨fun {K} => ⟨fun {c} _ => (IsEmpty.false c.pt).elim⟩⟩⟩⟩
    · have h' := hm (0 : Fin 1) (fun _ => c)
      rw [← Functor.assoc, single_comp_eval_self] at h'
      exact ⟨h'.1, h'.2.1, h'.2.2⟩

variable (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)

include h hG in
/-- A bilinear bifunctor of the values at two members is a leg at the pair. -/
theorem isUnaryLeg_bothValue {X Y : MarkedPointSurface.{w + 1}} {P P' T : Pr.{w, w, w + 1} k}
    (eX : readObj (markedData 𝔾) ⟨markedOne X, trivial⟩ = single P)
    (eY : readObj (markedData 𝔾) ⟨markedOne Y, trivial⟩ = single P')
    {B : (markedReading 𝔾).obj ⟨markedOne X, trivial⟩ ⥤
      (markedReading 𝔾).obj ⟨markedOne Y, trivial⟩ ⥤ T.carrier}
    (hB : Canon.IsCocontinuousBilinear k B) :
    IsUnaryLeg 𝔾 T ⟨markedPair X Y, trivial⟩
      (((((markedReading 𝔾).app (X := ⟨markedPair X Y, trivial⟩) (Y := ⟨markedOne X, trivial⟩)
        (inertTo (markedPair X Y) (0 : Fin 2))).prod'
      ((markedReading 𝔾).app (X := ⟨markedPair X Y, trivial⟩) (Y := ⟨markedOne Y, trivial⟩)
        (inertTo (markedPair X Y) (1 : Fin 2)))) ⋙ Functor.uncurry.obj B) ⋙ oneIncl rfl) := by
  have key := isUnaryLeg_memberBifunctor h hG eX eY
    (isCocontinuousBilinear_whiskered hB (isCocontinuousLinear_oneIncl eX)
      (isCocontinuousLinear_oneIncl eY))
  have e : memberBifunctor eX eY (oneIncl eX ⋙ B ⋙
      (Functor.whiskeringLeft _ _ T.carrier).obj (oneIncl eY)) = B := cancel eX eY B
  exact Eq.mp (congrArg (fun t => IsUnaryLeg 𝔾 T ⟨markedPair X Y, trivial⟩
    (((((markedReading 𝔾).app (X := ⟨markedPair X Y, trivial⟩) (Y := ⟨markedOne X, trivial⟩)
        (inertTo (markedPair X Y) (0 : Fin 2))).prod'
      ((markedReading 𝔾).app (X := ⟨markedPair X Y, trivial⟩) (Y := ⟨markedOne Y, trivial⟩)
        (inertTo (markedPair X Y) (1 : Fin 2)))) ⋙ Functor.uncurry.obj t) ⋙ oneIncl rfl)) e) key
where
  /-- Including after evaluating changes no bifunctor. -/
  cancel {Y₀ Y₁ : PrOp.Fam.{w} k} {P P' : Pr.{w, w, w + 1} k} (e₀ : Y₀ = single P)
      (e₁ : Y₁ = single P') {T : Type (w + 1)} [Category.{w} T]
      (B : Y₀.total ⥤ Y₁.total ⥤ T) :
      memberBifunctor e₀ e₁
        (oneIncl e₀ ⋙ B ⋙ (Functor.whiskeringLeft _ _ T).obj (oneIncl e₁)) = B := by
    change (oneEval e₀ ⋙ oneIncl e₀) ⋙ B ⋙
      (Functor.whiskeringLeft _ _ T).obj (oneEval e₁ ⋙ oneIncl e₁) = B
    rw [oneEval_comp_oneIncl, oneEval_comp_oneIncl]
    rfl

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  {A : Pr.{w, w, w + 1} k}
  (hA : readObj (markedData 𝔾) ⟨markedOne plane.{w + 1}, trivial⟩ = single A)

variable {P₀ M₀ T₀ : Pr.{w, w, w + 1} k}
  (eO : readObj (markedData 𝔾) ⟨markedOne (unmarked S'), trivial⟩ = single P₀)
  (eN : readObj (markedData 𝔾) ⟨markedOne markedPlane.{w + 1}, trivial⟩ = single M₀)
  (eT : readObj (markedData 𝔾) ⟨markedOne (ofChart e), trivial⟩ = single T₀)

/-- The identification of a shift at the standard overlap, with the law of three layers. -/
theorem exists_shiftTheta
    (hFH : IsMarkedSurfaceFactorizationHomology.{w + 1, w} (PrOp.proj k) 𝔾)
    (hslit : ∀ {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (D : DiscSum U V) x y P m,
      (markedLayerGlue h hG hr D x y).IsSlitProduct
        (ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _) (Iso.refl _)) P m)
    {T' : Pr.{w, w, w + 1} k} (Q' : MarkedShift (punctureAttachments h hG hr hA) k T'.carrier)
    {κ : Q'.intoCocone (roundAttachments h hG hr hA) ≅ Q'.outCocone (roundAttachments h hG hr hA)}
    (hκ : Functor.isoWhiskerRight κ (PathCocone.legFunctor planeDisks (slitHom 0)) =
      Q'.slitShift (roundAttachments h hG hr hA)) :
    ∃ Θ, RingOverlap.RoundFilling.IsShift Q'
        (ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _) (Iso.refl _)) κ Θ ∧
      (markedLayers hr).IsLayerCocycle ((markedOverlap h hG hr).bothValue Q'.functor)
        ((markedOverlap h hG hr).theta Q'.functor Θ) := by
  have hρ' : Nonempty (RingGood (G := markedOverlap h hG hr) Q'.functor (ringCocone 𝔾)) :=
    nonempty_ringGood h hr hFH Q'.bilinear
  obtain ⟨hρ⟩ := hρ'
  let : @Linear k _ ((markedReading 𝔾).obj (markedOverlap h hG hr).left₀)
      ((markedReading 𝔾).obj (markedOverlap h hG hr).left₀).str
      (markedPreadditive 𝔾 ⟨markedOne (unmarked S'), trivial⟩) :=
    markedLinear 𝔾 ⟨markedOne (unmarked S'), trivial⟩
  let : @Linear k _ ((markedReading 𝔾).obj (markedOverlap h hG hr).right₀)
      ((markedReading 𝔾).obj (markedOverlap h hG hr).right₀).str
      (markedPreadditive 𝔾 ⟨markedOne markedPlane, trivial⟩) :=
    markedLinear 𝔾 ⟨markedOne markedPlane, trivial⟩
  exact exists_markedTheta h hG hr (R := roundAttachments h hG hr hA) (Q := Q')
    (Iso.refl _) (Iso.refl _) (κ := κ) hκ hρ hslit

include hG eO eN in
/-- An identification with the law of three layers is presented by an extension which is
cocontinuous and linear in the category of the glued surface. -/
theorem exists_presentation
    (hFH : IsMarkedSurfaceFactorizationHomology.{w + 1, w} (PrOp.proj k) 𝔾) [Small.{w} S]
    {T' : Pr.{w, w, w + 1} k}
    {B : (markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩ ⥤
      (markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩ ⥤ T'.carrier}
    (hB : Canon.IsCocontinuousBilinear k B)
    {θ : ((markedReading 𝔾).map _ _).obj ⟨(markedLayers hr).left⟩ ⋙
        (markedOverlap h hG hr).bothValue B ≅
      ((markedReading 𝔾).map _ _).obj ⟨(markedLayers hr).right⟩ ⋙
        (markedOverlap h hG hr).bothValue B}
    (hcoc : (markedLayers hr).IsLayerCocycle ((markedOverlap h hG hr).bothValue B) θ) :
    ∃ (Φ : T₀.carrier ⥤ T'.carrier) (_ : Canon.IsCocontinuousLinear k Φ)
      (ξ : ((markedReading 𝔾).map ⟨markedPair (unmarked S') markedPlane, trivial⟩
          ⟨markedOne (ofChart e), trivial⟩).obj ⟨glueMu hr⟩ ⋙ oneEval eT ⋙ Φ ≅
        (markedOverlap h hG hr).bothValue B),
      ∀ y, θ.hom.app y =
        throughHom ξ ξ (Path.Homotopic.Quotient.mk (interchangePath hr)).symm y := by
  obtain ⟨Φ₁, ξ₁, hΦ₁, hθ⟩ := exists_markedExtension hr h hFH
    (isUnaryLeg_bothValue h hG eO eN hB) (hcoc.whiskerRight (oneIncl rfl))
  refine ⟨oneIncl eT ⋙ Φ₁ ⋙ oneEval rfl, isCocontinuousLinear_of_unaryLeg eT hΦ₁,
    Functor.isoWhiskerLeft _
      (eqToIso (congrArg (· ⋙ Φ₁ ⋙ oneEval rfl) (oneEval_comp_oneIncl eT))) ≪≫
    Functor.isoWhiskerRight ξ₁ (oneEval rfl), fun y => ?_⟩
  exact (congrArg (oneEval (rfl : single T' = single T')).map (hθ y)).trans
    (throughHom_carried (oneEval (rfl : single T' = single T')) _ ξ₁ _ y).symm

/-- **Every shift at the puncture is carried from the one at the glued surface** by a cocontinuous
linear functor. -/
theorem exists_factor_punctureShiftValue
    (hFH : IsMarkedSurfaceFactorizationHomology.{w + 1, w} (PrOp.proj k) 𝔾) [Small.{w} S]
    (hslit : ∀ {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (D : DiscSum U V) x y P m,
      (markedLayerGlue h hG hr D x y).IsSlitProduct
        (ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _) (Iso.refl _)) P m)
    (T' : Pr.{w, w, w + 1} k) (Q' : MarkedShift (punctureAttachments h hG hr hA) k T'.carrier) :
    ∃ (Φ : T₀.carrier ⥤ T'.carrier) (_ : Canon.IsCocontinuousLinear k Φ)
      (η : (punctureShiftValue h hG hr hA eO eN eT).functor ⋙
        (Functor.whiskeringRight _ _ _).obj Φ ≅ Q'.functor),
      ∀ P a m, Φ.map ((punctureShiftValue h hG hr hA eO eN eT).shift P a m).hom ≫
          (η.hom.app (((punctureAttachments h hG hr hA).out.obj a).obj P)).app m =
        (η.hom.app P).app (((punctureAttachments h hG hr hA).into.obj a).obj m) ≫
          (Q'.shift P a m).hom := by
  obtain ⟨κ, hκ⟩ := MarkedShift.exists_kappa_roundAttachments h hG hr hA hslit Q'
  obtain ⟨Θ, hΘ, hcoc⟩ := exists_shiftTheta h hG hr hA hFH hslit Q' hκ
  obtain ⟨Φ, hΦ, ξ, hξ⟩ := exists_presentation h hG hr eO eN eT hFH Q'.bilinear hcoc
  let η : (punctureShiftValue h hG hr hA eO eN eT).functor ⋙
      (Functor.whiskeringRight _ _ _).obj Φ ≅ Q'.functor :=
    alongOfAgreement (pairPairing h hG (unmarked S') markedPlane) rfl rfl ξ
  exact ⟨Φ, hΦ, η, (valueShift_iff h hG hr hA eO eN eT hκ hΘ Φ η ξ fun _ _ => rfl).2
    fun P x m => hξ _⟩

end FactorizationHomology.Bridge

end
