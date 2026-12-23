/-
The attachments at a puncture and at a marked point round the origin.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMuPaths
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureAttachments
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitFraming

/-!
# The round attachments at a puncture and at a marked point

In the reading of marked surfaces, the gluings of the plane without its origin at a puncture and at
the marked point attach its unions of discs. A disc in the slit is carried upright to the one
attached at the end, resp. on through the south to the one attached along the collar. Carried once
round it is turned by the loop and in itself.

* `FactorizationHomology.Bridge.slitEast`, `slitWest`: the paths from the slit.
* `legAttachIso`: the leg at a disc is attaching along an isotopy; `move_legAttachIso`.
* `roundAttachments`: the round attachments; `roundAttachments_turn_out`, `_into`: their turns.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve PrTensor PrTensor.PrOp.Fam
open scoped Real unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface DiskFunctor

/-- The slit carried to the disc attached at the end of the marked plane. -/
def slitEast : Path (slitHom.{w} 0) attachSector :=
  (SectorData.straight (sectorData 0 (0 + 2 * π) (by linarith [Real.pi_pos]) (by linarith))
    eastRound).trans eastPath.symm

/-- The slit carried on to the disc attached along the collar. -/
def slitWest : Path (slitHom.{w} 0) westAttach :=
  slitEast.trans southShift.symm

/-- A loop conjugated by a path, after it. -/
theorem trans_conj_homotopic {Y : Type*} [TopologicalSpace Y] {a b : Y} (p : Path a b)
    (l : Path a a) : (l.trans p).Homotopic (p.trans ((p.symm.trans l).trans p)) := by
  refine Path.Homotopic.Quotient.exact ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)

section Site

variable (X : MarkedPointSurface.{w + 1})
  (g : markedPair X (unmarked puncturedPlane) ⟶ markedOne X)

/-- Gluing a disc of the plane without its origin is continuous in it. -/
theorem continuous_besideGlue :
    Continuous fun f : Surface.plane.{w + 1} false ⟶ puncturedPlane => besideArrow X f ≫ g :=
  (coveringClass.continuous_comp _ _ _).comp
    ((continuous_besideFunctor X _ _).prodMk continuous_const)

variable {X g} {f : Surface.plane.{w + 1} false ⟶ puncturedPlane}
  {a : markedPair X MarkedPointSurface.plane ⟶ markedOne X}

/-- The leg at a disc is attaching along an isotopy to the attachment. -/
def legAttachIso (Γ : Path (besideArrow X f ≫ g) a) :
    (roundCocone X h hG g).cocone.leg planeDisks f ≅
      ((pairPairing h hG X MarkedPointSurface.plane).along (V := ⟨markedOne X, trivial⟩) a).flip :=
  let e := ((markedReading 𝔾).map ⟨markedPair X MarkedPointSurface.plane, trivial⟩
      ⟨markedOne X, trivial⟩).mapIso
    (asIso (X := FundamentalGroupoid.mk _) (Y := ⟨_⟩) (Path.Homotopic.Quotient.mk Γ))
  NatIso.ofComponents
    (fun x => NatIso.ofComponents
      (fun P => e.app (((besidePairs X h hG).pair planeDisks).obj (P, x)))
      fun u => e.hom.naturality (((besidePairs X h hG).pair planeDisks).map
        (show (_, x) ⟶ (_, x) from (u, 𝟙 x))))
    fun {x x'} v => NatTrans.ext (funext fun P =>
      e.hom.naturality (((besidePairs X h hG).pair planeDisks).map
        (show (P, x) ⟶ (P, x') from (𝟙 P, v))))

/-- A loop of the disc acts as the loop of the attachment it is carried to. -/
theorem move_legAttachIso (Γ : Path (besideArrow X f ≫ g) a) {γ : Path f f} {L : Path a a}
    (hL : ((γ.map (continuous_besideGlue X g)).trans Γ).Homotopic (Γ.trans L))
    (x : (surfaceReading 𝔾).obj planeDisks) (P : (markedReading 𝔾).obj ⟨markedOne X, trivial⟩) :
    (((roundCocone X h hG g).action.move planeDisks γ).app x).app P ≫
        ((legAttachIso h hG Γ).hom.app x).app P =
      ((legAttachIso h hG Γ).hom.app x).app P ≫
        (((markedReading 𝔾).map ⟨markedPair X MarkedPointSurface.plane, trivial⟩
          ⟨markedOne X, trivial⟩).map (X := ⟨a⟩) (Y := ⟨a⟩) (Path.Homotopic.Quotient.mk L)).app
            ((pairPairing h hG X MarkedPointSurface.plane).value.obj (P, x)) := by
  let H := (markedReading 𝔾).map ⟨markedPair X MarkedPointSurface.plane, trivial⟩
    ⟨markedOne X, trivial⟩
  let y := ((besidePairs X h hG).pair planeDisks).obj (P, x)
  have key := congrArg (fun q : FundamentalGroupoid.mk (besideArrow X f ≫ g) ⟶ ⟨a⟩ => (H.map q).app y)
    (Path.Homotopic.Quotient.eq.2 hL)
  erw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at key
  exact (NatTrans.congr_app (H.map_comp _ _).symm y).trans
    (key.trans (NatTrans.congr_app (H.map_comp _ _) y))

end Site

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  {A : Pr.{w, w, w + 1} k}
  (hA : readObj (markedData 𝔾) ⟨markedOne MarkedPointSurface.plane.{w + 1}, trivial⟩ = single A)

/-- The slit glued to the punctured surface carried to the attachment along the collar. -/
def outSlitPath : Path (besideArrow (unmarked S') (slitHom.{w + 1} 0) ≫ glueOut hr) (insHom hr) :=
  (slitWest.map (continuous_besideGlue (unmarked S') (glueOut hr))).trans (insPath hr)

/-- The slit glued to the marked plane carried to the attachment at its end. -/
def inSlitPath : Path (besideArrow markedPlane (slitHom.{w + 1} 0) ≫ glueIn) dotHom :=
  (slitEast.map (continuous_besideGlue markedPlane glueIn)).trans dotPath

theorem outSlitPath_turn :
    (((turnLoop (slitHom.{w + 1} 0)).map (continuous_besideGlue (unmarked S') (glueOut hr))).trans
      (outSlitPath hr)).Homotopic ((outSlitPath hr).trans (insLoopPath hr)) := by
  have hs := (turnLoop_trans_path slitWest.{w + 1}).map
    ⟨_, continuous_besideGlue (unmarked S') (glueOut hr)⟩
  simp only [Path.map_trans] at hs
  exact ((Path.Homotopic.trans_assoc _ _ _).symm.trans
    ((hs.hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.trans_assoc _ _ _))).trans
      (((Path.Homotopic.refl _).hcomp (trans_conj_homotopic (insPath hr) _)).trans
        (Path.Homotopic.trans_assoc _ _ _).symm)

theorem inSlitPath_turn :
    (((turnLoop (slitHom.{w + 1} 0)).map (continuous_besideGlue markedPlane glueIn)).trans
      inSlitPath).Homotopic (inSlitPath.trans dotLoopPath) := by
  have hs := (turnLoop_trans_path slitEast.{w + 1}).map
    ⟨_, continuous_besideGlue markedPlane glueIn⟩
  simp only [Path.map_trans] at hs
  exact ((Path.Homotopic.trans_assoc _ _ _).symm.trans
    ((hs.hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.trans_assoc _ _ _))).trans
      (((Path.Homotopic.refl _).hcomp (trans_conj_homotopic dotPath _)).trans
        (Path.Homotopic.trans_assoc _ _ _).symm)

/-- The identification of a disc's value with the category of the plane. -/
def discValueIso : 𝟭 ((surfaceReading 𝔾).obj planeDisks) ≅ oneEval hA ⋙ oneIncl hA :=
  eqToIso (oneEval_comp_oneIncl hA).symm

/-- **The round attachments at a puncture and at the marked point.** -/
def roundAttachments :
    RoundAttachments (punctureAttachments h hG hr hA) (surfaceReading 𝔾) where
  disc := oneEval hA
  out := roundCocone (unmarked S') h hG (glueOut hr)
  into := roundCocone markedPlane h hG glueIn
  outIso := legAttachIso h hG (outSlitPath hr) ≪≫
    Functor.isoWhiskerRight (discValueIso hA) (punctureSite h hG hr).act
  intoIso := legAttachIso h hG inSlitPath ≪≫
    Functor.isoWhiskerRight (discValueIso hA) (pointSite h hG).act

theorem loop_eq {D : (markedReading 𝔾).DiscOperations} (O : AttachSite D)
    (P : (markedReading 𝔾).obj O.base) (x : (markedReading 𝔾).obj D.disc) :
    (O.loop P x).hom = (((markedReading 𝔾).map O.withDisc O.base).map (X := ⟨O.attach⟩)
      (Y := ⟨O.attach⟩) (Path.Homotopic.Quotient.mk O.loopPath)).app (O.pair.value.obj (P, x)) := by
  unfold AttachSite.loop Elements.pathCompare
  change inv (𝟙 _) ≫ _ ≫ 𝟙 _ = _
  rw [IsIso.inv_id, Category.id_comp]
  exact Category.comp_id _

theorem loop_natural_disc {D : (markedReading 𝔾).DiscOperations} (O : AttachSite D)
    (P : (markedReading 𝔾).obj O.base) {x x' : (markedReading 𝔾).obj D.disc} (f : x ⟶ x') :
    (O.loop P x).hom ≫ (O.act.map f).app P = (O.act.map f).app P ≫ (O.loop P x').hom := by
  rw [loop_eq, loop_eq]
  exact ((((markedReading 𝔾).map O.withDisc O.base).map (X := ⟨O.attach⟩) (Y := ⟨O.attach⟩)
    (Path.Homotopic.Quotient.mk O.loopPath)).naturality
      (O.pair.value.map (show (P, x) ⟶ (P, x') from (𝟙 P, f)))).symm

/-- The turn of a disc at the puncture. -/
theorem roundAttachments_turn_out (x : (surfaceReading 𝔾).obj planeDisks)
    (P : (markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩) :
    (((roundAttachments h hG hr hA).out.action.move planeDisks slitTurn).app x).app P ≫
        (((roundAttachments h hG hr hA).outIso.app x).app P).hom =
      (((roundAttachments h hG hr hA).outIso.app x).app P).hom ≫
        ((punctureAttachments h hG hr hA).loopOut P ((oneEval hA).obj x)).hom ≫
          ((punctureAttachments h hG hr hA).out.map ((oneEval hA).map (discTwist x))).app P := by
  rw [move_slitTurn]
  have hn := congr_app ((roundAttachments h hG hr hA).outIso.hom.naturality (discTwist x)) P
  simp only [NatTrans.comp_app, Iso.app_hom, Category.assoc] at hn ⊢
  erw [hn]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
  change _ ≫ ((legAttachIso h hG (outSlitPath hr)).hom.app x).app P ≫ _ =
    (((legAttachIso h hG (outSlitPath hr)).hom.app x).app P ≫ _) ≫ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((move_legAttachIso h hG (outSlitPath hr) (outSlitPath_turn hr) x P).trans
      (congrArg (_ ≫ ·) (loop_eq (punctureSite h hG hr) P x).symm))).trans ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (loop_natural_disc (punctureSite h hG hr) P ((discValueIso hA).hom.app x))).trans
      (Category.assoc _ _ _).symm)

/-- The turn of a disc at the marked point. -/
theorem roundAttachments_turn_into (x : (surfaceReading 𝔾).obj planeDisks)
    (m : (markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩) :
    (((roundAttachments h hG hr hA).into.action.move planeDisks slitTurn).app x).app m ≫
        (((roundAttachments h hG hr hA).intoIso.app x).app m).hom =
      (((roundAttachments h hG hr hA).intoIso.app x).app m).hom ≫
        ((punctureAttachments h hG hr hA).loopIn m ((oneEval hA).obj x)).hom ≫
          ((punctureAttachments h hG hr hA).into.map ((oneEval hA).map (discTwist x))).app m := by
  rw [move_slitTurn]
  have hn := congr_app ((roundAttachments h hG hr hA).intoIso.hom.naturality (discTwist x)) m
  simp only [NatTrans.comp_app, Iso.app_hom, Category.assoc] at hn ⊢
  erw [hn]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
  change _ ≫ ((legAttachIso h hG inSlitPath).hom.app x).app m ≫ _ =
    (((legAttachIso h hG inSlitPath).hom.app x).app m ≫ _) ≫ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((move_legAttachIso h hG inSlitPath inSlitPath_turn x m).trans
      (congrArg (_ ≫ ·) (loop_eq (pointSite h hG) m x).symm))).trans ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (loop_natural_disc (pointSite h hG) m ((discValueIso hA).hom.app x))).trans
      (Category.assoc _ _ _).symm)

end FactorizationHomology.Bridge

end
