/-
The shift on the unions of discs attached round a puncture and round a marked point.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedKappaLaw
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedRoundDetect
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedValueLinear

/-!
# The shift round a puncture

Two planes at two depths are two layers, so where layers in the slit split as products the inner of
two discs there turns by its loop. Pairs detect maps at the union of two planes, and a shift of
discs is then that of one natural isomorphism on all unions of discs of the plane without its
origin.

* `FactorizationHomology.Bridge.planesSum`: the two planes as a union of two.
* `hasTurns_roundAttachments`: the turns.
* `MarkedShift.exists_kappa_roundAttachments`: the isomorphism.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface DiskFunctor

theorem innerRadial_ne_squeeze (x y : ℝ) : innerRadial x ≠ IncreasingMap.squeeze y :=
  (squeeze_lt_innerRadial x y).ne'

/-- The two planes as a union, the second of them first. -/
def planesSum : DiscSum.{w} planeDisks planeDisks where
  union := twoDisks
  inl := unionIncl 2 1
  inr := unionIncl 2 0
  isUnion := by
    refine ⟨⟨Surface.Hom.injective _, Surface.Hom.injective _⟩,
      (isCover_unionIncl 2).disjoint (show (1 : Fin 2) ≠ 0 by decide),
      eq_univ_of_forall fun z => ?_,
      fun Z => ?_, fun Z f g _ _ hfg => ?_⟩
    · obtain ⟨i, x, rfl⟩ := (isCover_unionIncl 2).exists_eq z
      fin_cases i
      exacts [Or.inr ⟨x, rfl⟩, Or.inl ⟨x, rfl⟩]
    · exact (Homeomorph.prodComm (Surface.plane.{w + 1} false ⟶ Z) _).isEmbedding.comp
        ((Homeomorph.piFinTwo fun _ => Surface.plane.{w + 1} false ⟶ Z).isEmbedding.comp
          (Topology.IsEmbedding.subtypeVal.comp unionPlanesHomeomorph.isEmbedding))
    · exact ⟨unionGlue ⟨![g, f], fun i j hij => by
        fin_cases i <;> fin_cases j
        exacts [absurd rfl hij, hfg.symm, hfg, absurd rfl hij]⟩,
        unionIncl_comp_unionGlue _ 1, unionIncl_comp_unionGlue _ 0⟩

/-- Two planes in two layers are the planes at two depths. -/
theorem planesSum_glue (u v : Surface.plane.{w + 1} false ⟶ puncturedPlane.{w + 1}) :
    planesSum.glue u v = nestedHom innerRadial_ne_squeeze v u := by
  refine (isCover_unionIncl 2).hom_ext fun i => ?_
  fin_cases i
  · exact (planesSum.inr_glue u v).trans (unionIncl_nestedHom_fst _ v u).symm
  · exact (planesSum.inl_glue u v).trans (unionIncl_nestedHom_snd _ v u).symm

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
  {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  {A : Pr.{w, w, w + 1} k}
  (hA : readObj (markedData 𝔾) ⟨markedOne (unmarked (Surface.plane.{w + 1} false)), trivial⟩ =
    PrOp.Fam.single A)
  (hslit : ∀ {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (D : DiscSum U V) x y P m,
    (markedLayerGlue h hG hr D x y).IsSlitProduct
      (ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _) (Iso.refl _)) P m)

include hslit in
/-- Where layers in the slit split as products, pairs of discs turn by the loops. -/
theorem hasTurns_roundAttachments :
    (roundAttachments h hG hr hA).HasTurns innerRadial_ne_squeeze
      (roundPairs h hG planesSum) := by
  obtain ⟨P₀, hP₀⟩ := exists_eq_single
    (card_markedData h ⟨markedOne (unmarked S'), trivial⟩)
  obtain ⟨M₀, hM₀⟩ := exists_eq_single (card_markedData h ⟨markedOne markedPlane, trivial⟩)
  let P := (oneIncl hP₀).obj (nonempty_carrier P₀).some
  let m := (oneIncl hM₀).obj (nonempty_carrier M₀).some
  refine RoundAttachments.hasTurns_of_layerSplit innerRadial_ne_squeeze ?_
    (fun x => (oneEval hA).map (discTwist x)) (roundAttachments_turn_out h hG hr hA)
    (roundAttachments_turn_into h hG hr hA)
  rintro _ ⟨x, y, rfl⟩
  exact ⟨x, y, (markedLayerGlue h hG hr planesSum x y).toLayerSplit
    (ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _) (Iso.refl _)) P m
      (hslit planesSum x y P m), planesSum_glue⟩

attribute [local instance] markedPreadditive markedLinear

namespace MarkedShift

include hslit in
/-- **A shift is that of one isomorphism on all unions of discs round a puncture.** -/
theorem exists_kappa_roundAttachments {T₀ : Pr.{w, w, w + 1} k}
    (Q : MarkedShift (punctureAttachments h hG hr hA) k T₀.carrier) :
    ∃ κ : Q.intoCocone (roundAttachments h hG hr hA) ≅ Q.outCocone (roundAttachments h hG hr hA),
      Functor.isoWhiskerRight κ (PathCocone.legFunctor planeDisks (slitHom 0)) =
        Q.slitShift (roundAttachments h hG hr hA) := by
  refine Q.exists_kappa _ (hasTurns_roundAttachments h hG hr hA hslit) fun p α β hαβ => ?_
  obtain ⟨AU, hU⟩ := exists_eq_single
    (card_markedData h ⟨markedOne (unmarked planesSum.{w}.union.1), trivial⟩)
  obtain ⟨P₀, hP₀⟩ := exists_eq_single
    (card_markedData h ⟨markedOne (unmarked S'), trivial⟩)
  obtain ⟨M₀, hM₀⟩ := exists_eq_single (card_markedData h ⟨markedOne markedPlane, trivial⟩)
  let h₂ := nestedHom innerRadial_ne_squeeze (slitHom.{w + 1} 0) (slitHom 0)
  have eI : ((roundAttachments h hG hr hA).into.postcomp (Q.intoEval.obj p)).cocone.leg twoDisks
      h₂ = (roundCocone markedPlane h hG glueIn).cocone.leg twoDisks h₂ ⋙
        (evaluation _ _).obj p.2 ⋙ Q.functor.obj p.1 := rfl
  have eO : ((roundAttachments h hG hr hA).out.postcomp (Q.outEval.obj p)).cocone.leg twoDisks
      h₂ = (roundCocone (unmarked S') h hG (glueOut hr)).cocone.leg twoDisks h₂ ⋙
        (evaluation _ _).obj p.1 ⋙ Q.functor.flip.obj p.2 := rfl
  refine natTrans_ext_roundPairs h hG planesSum hU ?_ ?_ hαβ
  · exact (congrArg (fun Φ : (surfaceReading 𝔾).obj twoDisks ⥤ T₀.carrier =>
      Canon.IsCocontinuousLinear k (oneIncl hU ⋙ Φ)) eI).mpr
        (isCocontinuousLinear_valueLeg h hG (g := glueIn)
          (fun i => by fin_cases i <;> exact Option.some_ne_none _) hM₀ (U := twoDisks) h₂ hU p.2
          (Q.bilinear.cocontinuousLinear_left p.1))
  · exact (congrArg (fun Φ : (surfaceReading 𝔾).obj twoDisks ⥤ T₀.carrier =>
      Canon.IsCocontinuousLinear k (oneIncl hU ⋙ Φ)) eO).mpr
        (isCocontinuousLinear_valueLeg h hG (g := glueOut hr)
          (fun i => by fin_cases i <;> exact Option.some_ne_none _) hP₀ (U := twoDisks) h₂ hU p.1
          (Q.bilinear.cocontinuousLinear_right p.2))

end MarkedShift

end FactorizationHomology.Bridge

end
