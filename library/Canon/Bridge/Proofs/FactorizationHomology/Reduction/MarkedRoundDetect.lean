/-
Pairs of discs detect maps out of the attachments round a puncture and round a marked point.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.FusionColimit
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedLayerGlue
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPairDetect
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedRoundAttachments
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedValueLinear

/-!
# Pairs of discs

Attaching unions of discs along a morphism of both members of a pair is cocontinuous and linear in
the discs. The value at a union of two unions is the universal category of pairs, so maps between
such attachments followed by cocontinuous linear functors agree once they do at pairs.

* `FactorizationHomology.Bridge.isCocontinuousLinear_roundLeg`: attaching, in the discs;
  `isCocontinuousLinear_valueLeg`: the same before a cocontinuous linear functor of the values.
* `isFusion_join`: a union of two unions is their fusion.
* `roundPairs`, `natTrans_ext_roundPairs`: the pairs and the detection.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor

/-- A functor of the only member, cocontinuous and linear in it, is one of several variables. -/
theorem isCocontinuousMultilinear_of_single {k : Type w} [CommRing k] {B : PrOp.Fam.{w} k}
    {P T : Pr.{w, w, w + 1} k} (e : B = PrOp.Fam.single P) {Φ : B.total ⥤ T.carrier}
    (h : Canon.IsCocontinuousLinear k (oneIncl e ⋙ Φ)) : IsCocontinuousMultilinear k Φ := by
  have hΦ : oneEval e ⋙ oneIncl e ⋙ Φ = Φ :=
    (congrArg (· ⋙ Φ) (oneEval_comp_oneIncl e)).trans (Functor.id_comp Φ)
  rw [← hΦ]
  subst e
  exact PrOp.Fam.isCocontinuousMultilinear_eval_comp _
    ⟨h.additive, h.linear, h.preservesColimits⟩

/-- A union of two unions of discs is their fusion. -/
theorem isFusion_join {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
    (D : DiscSum U V) : IsFusion D.join.1 where
  exists_index i := ⟨(0 : Fin 1), by fin_cases i <;> rfl⟩
  exists_eq j y := by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rcases D.isUnion.2.2.1.symm.subset (mem_univ y) with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨(0 : Fin 2), rfl, x, (congrArg (fun f : unmarked U.1 ⟶ unmarked D.union.1 =>
        MarkedPointSurface.forget.map f x) (slot_eq D.join.1 (i := (0 : Fin 2)) rfl
          (f := unmarkedFunctor.map D.inl) rfl)).trans hx⟩
    · exact ⟨(1 : Fin 2), rfl, x, (congrArg (fun f : unmarked V.1 ⟶ unmarked D.union.1 =>
        MarkedPointSurface.forget.map f x) (slot_eq D.join.1 (i := (1 : Fin 2)) rfl
          (f := unmarkedFunctor.map D.inr) rfl)).trans hx⟩

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
  {X : MarkedPointSurface.{w + 1}} {g : markedPair X (unmarked puncturedPlane) ⟶ markedOne X}
  {P₀ : Pr.{w, w, w + 1} k}

/-- A morphism of both members composed with one of a member is one of both. -/
theorem index_besideArrow_comp (hg : ∀ i : Fin 2, Fam.Hom.index g.1 i ≠ none)
    {U : Surface.{w + 1} false} (u : U ⟶ puncturedPlane) (i : Fin 2) :
    Fam.Hom.index (besideArrow X u ≫ g).1 i ≠ none := by
  change Fam.Hom.index ((besideArrow X u).1 ≫ g.1) i ≠ none
  rw [Fam.Hom.index_comp]
  exact hg i

include h hG in
/-- **Attaching is cocontinuous and linear in the discs.** -/
theorem isCocontinuousLinear_roundLeg (hg : ∀ i : Fin 2, Fam.Hom.index g.1 i ≠ none)
    (hX : readObj (markedData 𝔾) ⟨markedOne X, trivial⟩ = PrOp.Fam.single P₀)
    {U : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (u : U.1 ⟶ puncturedPlane)
    {AU : Pr.{w, w, w + 1} k}
    (hU : readObj (markedData 𝔾) ⟨markedOne (unmarked U.1), trivial⟩ = PrOp.Fam.single AU)
    (P : P₀.carrier) :
    Canon.IsCocontinuousLinear k (oneIncl hU ⋙ (roundCocone X h hG g).cocone.leg U u ⋙
      (evaluation _ _).obj ((oneIncl hX).obj P) ⋙ oneEval hX) := by
  let Y : {_X : coveringClass.{w + 1}.Wide // True} := ⟨markedPair X (unmarked U.1), trivial⟩
  have hn : (readObj (markedData 𝔾) Y).1 = 2 := card_markedData h Y
  have hi : ∀ (i : Fin 2) (l : Fin (readObj (markedData 𝔾) Y).1),
      PrOp.Fam.Hom.index (readHom (markedData 𝔾) (Y := memberSingle Y i) (inertTo Y.1 i)) l ≠
        none ↔ Fin.cast hn l = i := fun i l =>
    (index_readHom_inertTo h Y i l).trans
      ⟨fun e => Fin.ext (congrArg Fin.val e :), fun e => Fin.ext (congrArg Fin.val e :)⟩
  have ha : ∀ l, PrOp.Fam.Hom.index (readHom (markedData 𝔾) (X := Y)
      (Y := ⟨markedOne X, trivial⟩) (besideArrow X u ≫ g)) l ≠ none := fun l hl =>
    index_besideArrow_comp hg u (Fin.cast hn l)
      ((index_markedData h (X := Y) (Y := ⟨markedOne X, trivial⟩) (besideArrow X u ≫ g)
        (Fin.cast hn l)).symm.trans (congrArg (Option.map _) hl))
  let f₀ := readHom (markedData 𝔾) (X := Y) (Y := ⟨markedOne X, trivial⟩)
    (inertTo Y.1 (0 : Fin 2))
  let f₁ := readHom (markedData 𝔾) (X := Y) (Y := ⟨markedOne (unmarked U.1), trivial⟩)
    (inertTo Y.1 (1 : Fin 2))
  have : ((Hom.functor f₀).prod' (Hom.functor f₁)).IsEquivalence :=
    isEquivalence_pairPicks h hG X (unmarked U.1)
  have key := isCocontinuousBilinear_pairs hX hU (f₀ := f₀) (f₁ := f₁)
    (isUniversalHom_inertTo hG Y (0 : Fin 2)) (isUniversalHom_inertTo hG Y (1 : Fin 2)) hn (hi 0)
    (hi 1) ha
    (CategoryTheory.Equivalence.mk (oneIncl hX) (oneEval hX)
      (eqToIso (oneIncl_comp_oneEval hX).symm)
      (eqToIso (oneEval_comp_oneIncl hX))) rfl (oneIncl hU)
    (by
      rw [oneIncl_comp_oneEval]
      exact ⟨inferInstance, inferInstance, inferInstance⟩)
  have pairs := isCocontinuousLinear_of_iso
    (curryIso (oneIncl hU) ((Hom.functor f₀).prod' (Hom.functor f₁)).inv
      (Hom.functor (readHom (markedData 𝔾) (X := Y) (Y := ⟨markedOne X, trivial⟩)
        (besideArrow X u ≫ g))) (oneEval hX) (oneIncl hX) P)
    (key.cocontinuousLinear_right P)
  have hleg : (roundCocone X h hG g).cocone.leg U u =
      ((besidePairs X h hG).filling continuous_unmarkedOne).fill U ⋙
        (Functor.whiskeringRight _ _ _).obj (((markedReading 𝔾).map ((besidePairs X h hG).over U)
          ⟨markedOne X, trivial⟩).obj ⟨(besideFunctor X).map u ≫ g⟩) := rfl
  have hfill : ((besidePairs X h hG).filling continuous_unmarkedOne).fill U =
      Functor.curry.obj (CategoryTheory.Prod.swap ((surfaceReading 𝔾).obj U)
        ((markedReading 𝔾).obj ⟨markedOne X, trivial⟩) ⋙ (besidePairs X h hG).pair U) := rfl
  rw [hleg, hfill]
  exact pairs
where
  /-- Pairing with a fixed object, in either order. -/
  curryIso {A WU WX O M : Type (w + 1)} [Category.{w} A] [Category.{w} WU] [Category.{w} WX]
      [Category.{w} O] [Category.{w} M] (i : A ⥤ WU) (pr : WX × WU ⥤ O) (H : O ⥤ WX)
      (e : WX ⥤ M) (ix : M ⥤ WX) (P : M) :
      (Functor.curry.obj ((ix.prod i ⋙ pr) ⋙ H ⋙ e)).flip.flip.obj P ≅
        i ⋙ (Functor.curry.obj (CategoryTheory.Prod.swap _ _ ⋙ pr) ⋙
          (Functor.whiskeringRight _ _ _).obj H) ⋙ (evaluation _ _).obj (ix.obj P) ⋙ e :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => by simp

attribute [local instance] markedPreadditive markedLinear totalPreadditive totalLinear in
include h hG in
/-- **Attaching before a cocontinuous linear functor of the values is so in the discs.** -/
theorem isCocontinuousLinear_valueLeg (hg : ∀ i : Fin 2, Fam.Hom.index g.1 i ≠ none)
    (hX : readObj (markedData 𝔾) ⟨markedOne X, trivial⟩ = PrOp.Fam.single P₀)
    {U : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (u : U.1 ⟶ puncturedPlane)
    {AU : Pr.{w, w, w + 1} k}
    (hU : readObj (markedData 𝔾) ⟨markedOne (unmarked U.1), trivial⟩ = PrOp.Fam.single AU)
    (m : (markedReading 𝔾).obj ⟨markedOne X, trivial⟩) {T₀ : Pr.{w, w, w + 1} k}
    {G : (markedReading 𝔾).obj ⟨markedOne X, trivial⟩ ⥤ T₀.carrier}
    (hG' : Canon.IsCocontinuousLinear k G) :
    Canon.IsCocontinuousLinear k (oneIncl hU ⋙ (roundCocone X h hG g).cocone.leg U u ⋙
      (evaluation _ _).obj m ⋙ G) := by
  have key := ((isCocontinuousLinear_roundLeg h hG hg hX u hU ((oneEval hX).obj m)).comp
    (isCocontinuousLinear_oneIncl hX)).comp hG'
  have hm : (oneIncl hX).obj ((oneEval hX).obj m) = m :=
    Functor.congr_obj (oneEval_comp_oneIncl hX) m
  rw [hm] at key
  have e : oneEval hX ⋙ oneIncl hX ⋙ G = G :=
    (congrArg (· ⋙ G) (oneEval_comp_oneIncl hX)).trans (Functor.id_comp G)
  rw [← e]
  exact key

variable {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (D : DiscSum U V)

/-- The objects at a union that are pairs. -/
def roundPairs : Set ((surfaceReading 𝔾).obj D.union) :=
  {z | ∃ x y, z = (unionPiece h hG D).value x y}

include hG in
/-- **Pairs detect maps of cocontinuous linear functors at a union.** -/
theorem natTrans_ext_roundPairs {AU T₀ : Pr.{w, w, w + 1} k}
    (hU : readObj (markedData 𝔾) ⟨markedOne (unmarked D.union.1), trivial⟩ = PrOp.Fam.single AU)
    {Φ Ψ : (surfaceReading 𝔾).obj D.union ⥤ T₀.carrier}
    (hΦ : Canon.IsCocontinuousLinear k (oneIncl hU ⋙ Φ))
    (hΨ : Canon.IsCocontinuousLinear k (oneIncl hU ⋙ Ψ)) {α β : Φ ⟶ Ψ}
    (hαβ : ∀ z ∈ roundPairs h hG D, α.app z = β.app z) : α = β := by
  have hu := isUniversalHom_readHom hG
    (X := ⟨markedPair (unmarked U.1) (unmarked V.1), trivial⟩)
    (Y := ⟨markedOne (unmarked D.union.1), trivial⟩) D.join (isFusion_join D)
  refine (IsUniversalHom.bijective_whiskerLeft_multi hu
    (PrOp.Fam.Hom.ofMulti Φ (isCocontinuousMultilinear_of_single hU hΦ))
    (PrOp.Fam.Hom.ofMulti Ψ (isCocontinuousMultilinear_of_single hU hΨ)) rfl).1 ?_
  ext o
  let π := pairPairing h hG (unmarked U.1) (unmarked V.1)
  let J := (markedReading 𝔾).app (X := ⟨markedPair (unmarked U.1) (unmarked V.1), trivial⟩)
    (Y := ⟨markedOne (unmarked D.union.1), trivial⟩) D.join
  have : (((markedReading 𝔾).app π.fst).prod' ((markedReading 𝔾).app π.snd)).IsEquivalence :=
    π.isEquivalence
  let xy := ((markedReading 𝔾).app π.fst).prod' ((markedReading 𝔾).app π.snd) |>.obj o
  let i : π.value.obj xy ≅ o := (((markedReading 𝔾).app π.fst).prod'
    ((markedReading 𝔾).app π.snd)).asEquivalence.unitIso.symm.app o
  exact eq_of_iso_app α β (J.mapIso i) (hαβ (J.obj (π.value.obj xy)) ⟨xy.1, xy.2, rfl⟩)
where
  /-- Components agree along an isomorphism. -/
  eq_of_iso_app {C C' : Type (w + 1)} [Category.{w} C] [Category.{w} C'] {Φ Ψ : C ⥤ C'}
      (α β : Φ ⟶ Ψ) {a b : C} (e : a ≅ b) (he : α.app a = β.app a) : α.app b = β.app b := by
    rw [← cancel_epi (Φ.map e.hom), α.naturality, β.naturality, he]

end FactorizationHomology.Bridge

end
