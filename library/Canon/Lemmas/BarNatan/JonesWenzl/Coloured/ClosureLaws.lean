/-
The laws of partial closures on shifted smoothings.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ClosureDiagrams

/-!
# The laws of partial closures

On shifted smoothings, naturally in both tangles: a tangle away from the closed strands leaves a
partial closure upwards or downwards, and a tangle on the closed strands goes round it.

## Main results

* `BarNatan.closureTopIso`, `BarNatan.closureBotIso`, `BarNatan.closureCycleIso`.
-/

open CategoryTheory

namespace BarNatan

open ArcDiagram

variable (R : Type) [CommRing R]

/-- Isomorphic functors give isomorphic products. -/
noncomputable def prodIso {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    {F F' : A ⥤ B} {G G' : C ⥤ D} (e : F ≅ F') (e' : G ≅ G') : F.prod G ≅ F'.prod G' :=
  NatIso.ofComponents (fun X => Iso.prod (e.app X.1) (e'.app X.2))
    (fun f => Prod.ext (e.hom.naturality f.1) (e'.hom.naturality f.2))

section Stack

variable {b c l M L : ℕ} (N : ℕ) {σ : Fin b ⊕ Fin l ≃ Fin M} {τ : Fin c ⊕ Fin l ≃ Fin L}
  (h : (padArcs σ τ).IsDrawable)

/-- Stacking under a tangle with strands added is one diagram with two holes. -/
noncomputable def stackPadTopIso :
    (oneHoleOp (R := R) (padArcs σ τ) h).prod (𝟭 (ShiftedDotted R (N + M))) ⋙
        stackBifunctor R N M L ≅
      twoHoleOp (stackPadTop N σ τ) (isDrawable_stackPadTop N σ τ h) :=
  Functor.isoWhiskerRight
      (prodIso (Iso.refl _) (oneHoleRadialIso R (N + M) (isDrawable_radial _)).symm) _ ≪≫
    Functor.isoWhiskerLeft _ (stackBifunctorIso R N M L).symm ≪≫
    oneTwoCompIso h (isDrawable_radial _) (isDrawable_stackArcs N M L) _
      (stackPadTop_spec N σ τ).1 (stackPadTop_spec N σ τ).2

end Stack

section StackBot

variable {a b l N M : ℕ} (L : ℕ) {σ : Fin a ⊕ Fin l ≃ Fin N} {τ : Fin b ⊕ Fin l ≃ Fin M}
  (h : (padArcs σ τ).IsDrawable)

/-- Stacking over a tangle with strands added is one diagram with two holes. -/
noncomputable def stackPadBotIso :
    (𝟭 (ShiftedDotted R (M + L))).prod (oneHoleOp (R := R) (padArcs σ τ) h) ⋙
        stackBifunctor R N M L ≅
      twoHoleOp (stackPadBot L σ τ) (isDrawable_stackPadBot L σ τ h) :=
  Functor.isoWhiskerRight
      (prodIso (oneHoleRadialIso R (M + L) (isDrawable_radial _)).symm (Iso.refl _)) _ ≪≫
    Functor.isoWhiskerLeft _ (stackBifunctorIso R N M L).symm ≪≫
    oneTwoCompIso (isDrawable_radial _) h (isDrawable_stackArcs N M L) _
      (stackPadBot_spec L σ τ).1 (stackPadBot_spec L σ τ).2

end StackBot

variable (a b c l k k' : ℕ)

/-- **A tangle leaves a partial closure upwards.** -/
noncomputable def closureTopIso :
    (padRight R b c l).prod (𝟭 (ShiftedDotted R ((a + l) + (b + l)))) ⋙
        stackBifunctor R (a + l) (b + l) (c + l) ⋙ traceFunctor a c l R ≅
      (𝟭 (ShiftedDotted R (b + c))).prod (traceFunctor a b l R) ⋙ stackBifunctor R a b c :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (stackPadTopIso R (a + l) (isDrawable_padArcs_right b c l)) _ ≪≫
    twoOneCompIso _ (isDrawable_traceArcs a c l) (isDrawable_topClosure a b c l)
      (topClosure_closure_spec a b c l).1 (topClosure_closure_spec a b c l).2 ≪≫
    (oneTwoCompIso (isDrawable_radial _) (isDrawable_traceArcs a b l)
      (isDrawable_stackArcs a b c) _ (topClosure_stack_spec a b c l).1
      (topClosure_stack_spec a b c l).2).symm ≪≫
    Functor.isoWhiskerLeft _ (stackBifunctorIso R a b c) ≪≫
    Functor.isoWhiskerRight (prodIso (oneHoleRadialIso R (b + c) _) (Iso.refl _)) _

/-- **A tangle leaves a partial closure downwards.** -/
noncomputable def closureBotIso :
    (𝟭 (ShiftedDotted R ((b + l) + (c + l)))).prod (padRight R a b l) ⋙
        stackBifunctor R (a + l) (b + l) (c + l) ⋙ traceFunctor a c l R ≅
      (traceFunctor b c l R).prod (𝟭 (ShiftedDotted R (a + b))) ⋙ stackBifunctor R a b c :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (stackPadBotIso R (c + l) (isDrawable_padArcs_right a b l)) _ ≪≫
    twoOneCompIso _ (isDrawable_traceArcs a c l) (isDrawable_botClosure a b c l)
      (botClosure_closure_spec a b c l).1 (botClosure_closure_spec a b c l).2 ≪≫
    (oneTwoCompIso (isDrawable_traceArcs b c l) (isDrawable_radial _)
      (isDrawable_stackArcs a b c) _ (botClosure_stack_spec a b c l).1
      (botClosure_stack_spec a b c l).2).symm ≪≫
    Functor.isoWhiskerLeft _ (stackBifunctorIso R a b c) ≪≫
    Functor.isoWhiskerRight (prodIso (Iso.refl _) (oneHoleRadialIso R (a + b) _)) _

/-- **A tangle on the closed strands goes round a partial closure.** -/
noncomputable def closureCycleIso :
    (𝟭 (ShiftedDotted R ((a + k') + (b + k)))).prod (padLeft R a k k') ⋙
        stackBifunctor R (a + k) (a + k') (b + k) ⋙ traceFunctor a b k R ≅
      CategoryTheory.Prod.swap _ _ ⋙
        ((padLeft R b k k').prod (𝟭 (ShiftedDotted R ((a + k') + (b + k))))) ⋙
          stackBifunctor R (a + k') (b + k) (b + k') ⋙ traceFunctor a b k' R :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (stackPadBotIso R (b + k) (isDrawable_padArcs_left a k k')) _ ≪≫
    twoOneCompIso _ (isDrawable_traceArcs a b k) (isDrawable_cycleClosure a b k k')
      (cycleClosure_below_spec a b k k').1 (cycleClosure_below_spec a b k k').2 ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
    Functor.isoWhiskerLeft (CategoryTheory.Prod.swap _ _)
      ((twoOneSwapIso (isDrawable_stackPadTop (a + k') _ _ (isDrawable_padArcs_left b k k'))
        (isDrawable_traceArcs a b k') (isDrawable_cycleClosure a b k k')
        (cycleClosure_above_spec a b k k').1 (cycleClosure_above_spec a b k k').2).symm ≪≫
      Functor.isoWhiskerRight (stackPadTopIso R (a + k') (isDrawable_padArcs_left b k k')).symm _ ≪≫
      Functor.associator _ _ _)

end BarNatan
