/-
Bifunctors out of two members as legs of several variables at their pair.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedDescent
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMemberPairings
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear

/-!
# Legs of two variables

A bifunctor on the categories of two marked surfaces, cocontinuous and linear in each variable,
is a functor of several variables out of the value at their pair.

* `FactorizationHomology.Bridge.exists_hom_of_keeps`: the morphism of families of categories.
* `memberBifunctor`: a bifunctor on the values at two one-member families.
* `isUnaryLeg_memberBifunctor`: it is a leg at the pair.
-/

universe w

open CategoryTheory InfinityCat InfinityCat.OperadicNerve PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface

/-- A bifunctor of the categories of two one-member families, on their products. -/
abbrev memberBifunctor {k : Type w} [CommRing k] {Y₀ Y₁ : PrOp.Fam.{w} k}
    {P P' : Pr.{w, w, w + 1} k} (e₀ : Y₀ = PrOp.Fam.single P) (e₁ : Y₁ = PrOp.Fam.single P')
    {T : Type (w + 1)} [Category.{w} T] (B : P.carrier ⥤ P'.carrier ⥤ T) :
    Y₀.total ⥤ Y₁.total ⥤ T :=
  oneEval e₀ ⋙ B ⋙ (Functor.whiskeringLeft _ _ T).obj (oneEval e₁)

/-- A bifunctor cocontinuous and linear in each variable, after two morphisms that keep the two
members, is a morphism of all the variables. -/
theorem exists_hom_of_keeps {k : Type w} [CommRing k] {X Y₀ Y₁ : PrOp.Fam.{w} k}
    {P P' T : Pr.{w, w, w + 1} k} (e₀ : Y₀ = PrOp.Fam.single P) (e₁ : Y₁ = PrOp.Fam.single P')
    {f₀ : X ⟶ Y₀} {f₁ : X ⟶ Y₁} (hU₀ : IsUniversalHom f₀) (hU₁ : IsUniversalHom f₁)
    (hn : X.1 = 2) (h₀ : ∀ i, Hom.index f₀ i ≠ none ↔ Fin.cast hn i = 0)
    (h₁ : ∀ i, Hom.index f₁ i ≠ none ↔ Fin.cast hn i = 1)
    {B : P.carrier ⥤ P'.carrier ⥤ T.carrier} (hB : Canon.IsCocontinuousBilinear k B) :
    ∃ g : X ⟶ PrOp.Fam.single T, (∀ i, Hom.index g i = some (0 : Fin 1)) ∧
      Hom.functor g = ((Hom.functor f₀).prod' (Hom.functor f₁) ⋙
        Functor.uncurry.obj (memberBifunctor e₀ e₁ B)) ⋙ oneIncl rfl := by
  subst e₀ e₁
  obtain ⟨n, C⟩ := X
  obtain rfl : n = 2 := hn
  obtain ⟨E₀, -, hE₀, he₀⟩ := hU₀.exists_comp_oneEval rfl (0 : Fin 2) fun i => h₀ i
  obtain ⟨E₁, -, hE₁, he₁⟩ := hU₁.exists_comp_oneEval rfl (1 : Fin 2) fun i => h₁ i
  let B' : (C 0).carrier ⥤ (C 1).carrier ⥤ T.carrier :=
    E₀ ⋙ B ⋙ (Functor.whiskeringLeft _ _ T.carrier).obj E₁
  let Φ : PrOp.Fam.total (⟨2, C⟩ : PrOp.Fam.{w} k) ⥤ T.carrier :=
    (Pi.eval (fun i => (C i).carrier) (0 : Fin 2)).prod'
      (Pi.eval (fun i => (C i).carrier) (1 : Fin 2)) ⋙ Functor.uncurry.obj B'
  have hΦ : IsCocontinuousMultilinear k Φ := by
    refine isCocontinuousMultilinear_of_forall_iso k _ fun i x => ?_
    fin_cases i
    · obtain ⟨h, h', h''⟩ := hE₀.comp (hB.cocontinuousLinear_right (E₁.obj (x 1)))
      exact ⟨_, h, h', h'', ⟨NatIso.ofComponents (fun a => Iso.refl _)
        fun f => bifunctor_map_fst B' f (x 1)⟩⟩
    · obtain ⟨h, h', h''⟩ := hE₁.comp (hB.cocontinuousLinear_left (E₀.obj (x 0)))
      exact ⟨_, h, h', h'', ⟨NatIso.ofComponents (fun a => Iso.refl _)
        fun f => bifunctor_map_snd B' (x 0) f⟩⟩
  refine ⟨Hom.ofMulti Φ hΦ, fun _ => rfl, ?_⟩
  have e : Φ = ((Hom.functor f₀ ⋙ oneEval rfl).prod' (Hom.functor f₁ ⋙ oneEval rfl)) ⋙
      Functor.uncurry.obj B := by
    rw [he₀, he₁]
    rfl
  exact congrArg (fun F => Functor.pi' fun _ : Fin 1 => F) e

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾) {X Y : MarkedPointSurface.{w + 1}}
  {P P' T : Pr.{w, w, w + 1} k}
  (eX : readObj (markedData 𝔾) ⟨markedOne X, trivial⟩ = PrOp.Fam.single P)
  (eY : readObj (markedData 𝔾) ⟨markedOne Y, trivial⟩ = PrOp.Fam.single P')
  {B : P.carrier ⥤ P'.carrier ⥤ T.carrier}

/-- The two picks of a pair followed by a bifunctor. -/
abbrev pairBifunctor (B : P.carrier ⥤ P'.carrier ⥤ T.carrier) :
    (markedReading 𝔾).obj ⟨markedPair X Y, trivial⟩ ⥤ T.carrier :=
  (((markedReading 𝔾).app (X := ⟨markedPair X Y, trivial⟩) (Y := ⟨markedOne X, trivial⟩)
      (inertTo (markedPair X Y) (0 : Fin 2))).prod'
    ((markedReading 𝔾).app (X := ⟨markedPair X Y, trivial⟩) (Y := ⟨markedOne Y, trivial⟩)
      (inertTo (markedPair X Y) (1 : Fin 2)))) ⋙
    Functor.uncurry.obj (memberBifunctor eX eY B)

include h hG in
/-- **A bifunctor cocontinuous and linear in each variable is a leg at the pair.** -/
theorem isUnaryLeg_memberBifunctor (hB : Canon.IsCocontinuousBilinear k B) :
    IsUnaryLeg 𝔾 T ⟨markedPair X Y, trivial⟩ (pairBifunctor eX eY B ⋙ oneIncl rfl) := by
  let Z : {_X : coveringClass.{w + 1}.Wide // True} := ⟨markedPair X Y, trivial⟩
  have hn : (readObj (markedData 𝔾) Z).1 = 2 := card_markedData h Z
  have hi : ∀ (i : Fin 2) (l : Fin (readObj (markedData 𝔾) Z).1),
      PrOp.Fam.Hom.index (readHom (markedData 𝔾) (Y := memberSingle Z i) (inertTo Z.1 i)) l ≠
        none ↔ Fin.cast hn l = i := fun i l =>
    (index_readHom_inertTo h Z i l).trans
      ⟨fun e => Fin.ext (congrArg Fin.val e :), fun e => Fin.ext (congrArg Fin.val e :)⟩
  exact exists_hom_of_keeps eX eY
    (f₀ := readHom (markedData 𝔾) (X := Z) (Y := ⟨markedOne X, trivial⟩)
      (inertTo Z.1 (0 : Fin 2)))
    (f₁ := readHom (markedData 𝔾) (X := Z) (Y := ⟨markedOne Y, trivial⟩)
      (inertTo Z.1 (1 : Fin 2)))
    (isUniversalHom_inertTo hG Z (0 : Fin 2)) (isUniversalHom_inertTo hG Z (1 : Fin 2)) hn (hi 0)
    (hi 1) hB

end FactorizationHomology.Bridge

end
