/-
Functors of two values given by a pair followed by a morphism of both members.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Products.PairValues
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMemberPairings
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedValueLinear

/-!
# Gluing two values

In the reading of a symmetric monoidal map, let the values at two marked surfaces and at a third be
single categories.  A morphism of both members of the pair to the third gives a functor of the two
values which is cocontinuous and linear in each variable.

* `FactorizationHomology.Bridge.isCocontinuousBilinear_curry_ofOutput`: undoing an identification
  at the output.
* `FactorizationHomology.Bridge.isCocontinuousBilinear_along`: the bilinearity.
-/

universe w

open CategoryTheory InfinityCat InfinityCat.OperadicNerve PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor

/-- A functor of two variables is cocontinuous and linear in each variable when it is so after a
functor at the output with a cocontinuous linear retraction. -/
theorem isCocontinuousBilinear_curry_ofOutput {k : Type w} [CommRing k]
    {X Y W Z C D T : Type (w + 1)}
    [Category.{w} X] [Category.{w} Y] [Category.{w} W] [Category.{w} Z]
    [Preadditive Z] [Linear k Z]
    [Category.{w} C] [Preadditive C] [Linear k C] [Category.{w} D] [Preadditive D] [Linear k D]
    [Category.{w} T] [Preadditive T] [Linear k T] {I : C ⥤ X} {I' : D ⥤ Y} {V : X × Y ⥤ W}
    {G : W ⥤ Z} {J : Z ⥤ T}
    (h : Canon.IsCocontinuousBilinear k (Functor.curry.obj ((I.prod I' ⋙ V) ⋙ G ⋙ J)))
    {J' : T ⥤ Z} (hJ' : Canon.IsCocontinuousLinear k J') (η : J ⋙ J' ≅ 𝟭 Z) :
    Canon.IsCocontinuousBilinear k
      (I ⋙ Functor.curry.obj (V ⋙ G) ⋙ (Functor.whiskeringLeft D Y Z).obj I') :=
  ⟨fun c => isCocontinuousLinear_of_iso
      (NatIso.ofComponents (fun d => η.app (G.obj (V.obj (I.obj c, I'.obj d)))) fun f => by
        simpa using η.hom.naturality
          (G.map (V.map (CategoryTheory.Prod.mkHom (𝟙 (I.obj c)) (I'.map f)))))
      ((h.cocontinuousLinear_left c).comp hJ'),
    fun d => isCocontinuousLinear_of_iso
      (NatIso.ofComponents (fun c => η.app (G.obj (V.obj (I.obj c, I'.obj d)))) fun f => by
        simpa using η.hom.naturality
          (G.map (V.map (CategoryTheory.Prod.mkHom (I.map f) (𝟙 (I'.obj d))))))
      ((h.cocontinuousLinear_right d).comp hJ')⟩

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾) {X B Z : MarkedPointSurface.{w + 1}}
  {P Q T : Pr.{w, w, w + 1} k}
  (eX : readObj (markedData 𝔾) ⟨markedOne X, trivial⟩ = single P)
  (eB : readObj (markedData 𝔾) ⟨markedOne B, trivial⟩ = single Q)
  (eZ : readObj (markedData 𝔾) ⟨markedOne Z, trivial⟩ = single T)

attribute [local instance] markedPreadditive markedLinear

include eX eB eZ in
/-- **Gluing two values is cocontinuous and linear in each variable.** -/
theorem isCocontinuousBilinear_along {g : markedPair X B ⟶ markedOne Z}
    (hg : ∀ i : Fin 2, OperadicNerve.Fam.Hom.index g.1 i ≠ none) :
    Canon.IsCocontinuousBilinear k
      ((pairPairing h hG X B).along (V := ⟨markedOne Z, trivial⟩) g) := by
  let Y : {_X : coveringClass.{w + 1}.Wide // True} := ⟨markedPair X B, trivial⟩
  have hn : (readObj (markedData 𝔾) Y).1 = 2 := card_markedData h Y
  have hi : ∀ (i : Fin 2) (l : Fin (readObj (markedData 𝔾) Y).1),
      PrOp.Fam.Hom.index (readHom (markedData 𝔾) (Y := memberSingle Y i) (inertTo Y.1 i)) l ≠
        none ↔ Fin.cast hn l = i := fun i l =>
    (index_readHom_inertTo h Y i l).trans
      ⟨fun e => Fin.ext (congrArg Fin.val e :), fun e => Fin.ext (congrArg Fin.val e :)⟩
  have ha : ∀ l, PrOp.Fam.Hom.index (readHom (markedData 𝔾) (X := Y)
      (Y := ⟨markedOne Z, trivial⟩) g) l ≠ none := fun l hl =>
    hg _ ((index_markedData h (X := Y) (Y := ⟨markedOne Z, trivial⟩) g
      (Fin.cast hn l)).symm.trans (congrArg (Option.map _) hl))
  let f₀ := readHom (markedData 𝔾) (X := Y) (Y := ⟨markedOne X, trivial⟩)
    (inertTo Y.1 (0 : Fin 2))
  let f₁ := readHom (markedData 𝔾) (X := Y) (Y := ⟨markedOne B, trivial⟩)
    (inertTo Y.1 (1 : Fin 2))
  have : ((Hom.functor f₀).prod' (Hom.functor f₁)).IsEquivalence :=
    isEquivalence_pairPicks h hG X B
  have key := isCocontinuousBilinear_pairsTo eX eB (f₀ := f₀) (f₁ := f₁)
    (isUniversalHom_inertTo hG Y (0 : Fin 2)) (isUniversalHom_inertTo hG Y (1 : Fin 2)) hn (hi 0)
    (hi 1) eZ ha (oneIncl eX)
    (by
      rw [oneIncl_comp_oneEval]
      exact ⟨inferInstance, inferInstance, inferInstance⟩)
    (oneIncl eB)
    (by
      rw [oneIncl_comp_oneEval]
      exact ⟨inferInstance, inferInstance, inferInstance⟩)
  have e' : (pairPairing h hG X B).along (V := ⟨markedOne Z, trivial⟩) g = Functor.curry.obj
      (((Hom.functor f₀).prod' (Hom.functor f₁)).inv ⋙
        Hom.functor (readHom (markedData 𝔾) (X := Y) (Y := ⟨markedOne Z, trivial⟩) g)) := rfl
  refine isCocontinuousBilinear_ofValues eX eB ?_
  rw [e']
  exact isCocontinuousBilinear_curry_ofOutput key
    (isCocontinuousLinear_toValue eZ (Iso.refl (oneIncl eZ)))
    (eqToIso (oneEval_comp_oneIncl eZ))

end FactorizationHomology.Bridge

end
