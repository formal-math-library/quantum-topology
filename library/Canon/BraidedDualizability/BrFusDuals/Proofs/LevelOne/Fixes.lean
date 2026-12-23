/-
Endomorphisms of a labelled 1-morphism that fix free cells are invertible.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.FreeInverse
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Loops
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.LabelEquiv

/-!
# Endomorphisms that fix free cells

In the bicategory of labelled 1-morphisms of a presented `BrFus` let `u : p ⟶ f` be free of rank
one on the right and `v : f ⟶ q` free of rank one on the left. An endomorphism `φ` of `f` with
`u ≫ φ = u` and `φ ≫ v = v` is invertible.

* `BraidedDualizability.LevelOne.exists_inverse_of_fixes`: the inverse 2-morphism in `BrFus`.
* `BraidedDualizability.LevelOne.isIso_of_fixes`: invertibility.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

open Reading

section

variable {k : Type u} [Field k] [CharZero k] {S : SubBrTens k} {X Y : S.Obj}

/-- A 2-morphism `M` of `BrFus` from `C` to itself is invertible when its composite after a
2-morphism `P` free of rank one on the right is equivalent to `P`, and its composite before a
2-morphism `Q` free of rank one on the left is equivalent to `Q`. -/
theorem exists_inverse_of_fixes (hS : S.IsBrFus) {U V C : S.One X Y} (M : S.Two C C)
    {P P' : CenteredBimod U.1 C.1} (cP : CenteredBimod.Composite P M.1 P')
    (eP : Bicategory.Equivalence P P') (p : P.carrier)
    (hp : ((MonoidalRightAction.curriedAction C.1.carrier P.carrier).flip.obj p).IsEquivalence)
    {Q Q' : CenteredBimod C.1 V.1} (cQ : CenteredBimod.Composite M.1 Q Q')
    (eQ : Bicategory.Equivalence Q Q') (q : Q.carrier)
    (hq : ((MonoidalLeftAction.curriedAction C.1.carrier Q.carrier).flip.obj q).IsEquivalence) :
    ∃ N : S.Two C C,
      Nonempty (CenteredBimod.Composite M.1 N.1 (CenteredBimod.regular C.1)) ∧
        Nonempty (CenteredBimod.Composite N.1 M.1 (CenteredBimod.regular C.1)) := by
  obtain ⟨hab, hind⟩ := (Closure.isOne_iff C.1).1 ((hS.2.2.1 C.1).1 C.2)
  obtain ⟨f, hf⟩ := exists_isFreeOfType P.toBimodCatB p hp
  have := isEquivalence_toFunctor eP
  obtain ⟨m, hm⟩ := hf.generator_of_composite cP.toComposite (hf.map eP.hom.toHom)
  have := isEquivalence_toFunctor eQ
  have := TensBridge.isEquivalence_actionRight_map eQ.hom.toHom (g := q)
  obtain ⟨g, hl, hr⟩ := exists_twoSided_generator ⟨hab, by
    let := hab.abelian
    exact hind.toIsIndFiniteSemisimple⟩ cQ.toComposite m q
    (eQ.hom.toHom.toBimoduleFunctor.toFunctor.obj q)
  exact exists_inverse_of_generator hS M g hl hr

end

variable {k : Type u} [Field k] [CharZero k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)
  {B : Type u'} [Bicategory.{w, w'} B] (C₀ : Comparison P.complete B)

/-- An endomorphism that fixes a cell free of rank one on the right into `f` and a cell free of
rank one on the left out of `f` is invertible. -/
theorem isIso_of_fixes (hS : S.IsBrFus) {i j : (oneLabels P).Bicat C₀} {p f q : i ⟶ j}
    (Mu : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ p) ((oneLabels P).label C₀ f))
    (Mv : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ q))
    (hu : ∃ x : Mu.1.carrier, ((MonoidalRightAction.curriedAction
      ((oneLabels P).label C₀ f).1.carrier Mu.1.carrier).flip.obj x).IsEquivalence)
    (hv : ∃ x : Mv.1.carrier, ((MonoidalLeftAction.curriedAction
      ((oneLabels P).label C₀ f).1.carrier Mv.1.carrier).flip.obj x).IsEquivalence)
    {φ : f ⟶ f} (h₁ : twoMor P C₀ Mu ≫ φ = twoMor P C₀ Mu)
    (h₂ : φ ≫ twoMor P C₀ Mv = twoMor P C₀ Mv) : IsIso φ := by
  obtain ⟨M, hM⟩ := exists_twoClass_eq P ((oneLabels P).cellHom C₀ φ)
  have hφ : twoMor P C₀ M = φ :=
    (oneLabels P).cellHom_injective C₀ hM
  subst hφ
  let Q := twoComposite Mu M
  let R := twoComposite M Mv
  obtain ⟨eP, -⟩ := Objects.isEquivalentTwo_of_twoClass_eq P (M := Mu) (N := Q.1.2.2)
    (((twoClass_composite P Q.2).symm.trans
      (congrArg ((oneLabels P).cellHom C₀) h₁)).symm)
  obtain ⟨eQ, -⟩ := Objects.isEquivalentTwo_of_twoClass_eq P (M := Mv) (N := R.1.2.2)
    (((twoClass_composite P R.2).symm.trans
      (congrArg ((oneLabels P).cellHom C₀) h₂)).symm)
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hv
  obtain ⟨N, ⟨c⟩, ⟨c'⟩⟩ := exists_inverse_of_fixes hS M Q.2 eP x hx R.2 eQ y hy
  refine ⟨twoMor P C₀ N, (oneLabels P).cellHom_injective C₀ ?_,
    (oneLabels P).cellHom_injective C₀ ?_⟩
  · exact (twoClass_composite P (Q := ⟨_, S.two_regular ((oneLabels P).label C₀ f).2⟩) c).trans
      (twoClass_regular P _)
  · exact (twoClass_composite P (Q := ⟨_, S.two_regular ((oneLabels P).label C₀ f).2⟩) c').trans
      (twoClass_regular P _)

end BraidedDualizability.LevelOne

end
