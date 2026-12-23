import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Comparison.UliftWeakEquivalence
import Canon.Lemmas.HigherCat.EquivariantPairing
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Equivariant maps between lifted simplicial sets

Equivariant maps between simplicial sets of the smallest universe are the equivariant maps between
their lifts to a larger universe.  So a pairing which is a lifted pairing up to isomorphism gives
a weak equivalence onto equivariant maps as soon as the small pairing does.

## Main definitions

* `CobordismLurie.AnyUniverse.liftEquivariantHom`: the lifted simplicial set of equivariant maps
  mapped to the equivariant maps of the lifts.

## Main results

* `CobordismLurie.AnyUniverse.isIso_liftEquivariantHom`
* `CobordismLurie.AnyUniverse.isWeakEquivalence_curry_of_lift`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismLurie.AnyUniverse

variable (G S K : SSet.{0}) [MonObj G] [ModObj G S] [ModObj G K]
  [MonObj (SSet.uliftFunctor.{w, 0}.obj G)]
  [ModObj (SSet.uliftFunctor.{w, 0}.obj G) (SSet.uliftFunctor.{w, 0}.obj S)]
  {K' : SSet.{w}} [ModObj (SSet.uliftFunctor.{w, 0}.obj G) K']

variable {S} in
/-- The action on the lifted simplicial set `S` is the lifted action. -/
abbrev LiftsAction : Prop :=
  ∀ (c : SimplexCategoryᵒᵖ) (g : (SSet.uliftFunctor.{w, 0}.obj G).obj c)
    (s : (SSet.uliftFunctor.{w, 0}.obj S).obj c),
    smulApp _ _ g s = ⟨smulApp G S g.down s.down⟩

variable {K} in
/-- A map out of a lifted simplicial set is equivariant for the lifted group. -/
abbrev LiftsEquivariantly (J : SSet.uliftFunctor.{w, 0}.obj K ⟶ K') : Prop :=
  ∀ (c : SimplexCategoryᵒᵖ) (g : (SSet.uliftFunctor.{w, 0}.obj G).obj c) (k : K.obj c),
    smulApp _ K' g (J.app c ⟨k⟩) = J.app c ⟨smulApp G K g.down k⟩

variable {G S K}

/-- The lifted simplicial set of equivariant maps from `S` to `K`, mapped to the equivariant maps
of the lifts along an equivariant map out of the lift of `K`. -/
def liftEquivariantHom (hS : LiftsAction.{w} G (S := S))
    (J : SSet.uliftFunctor.{w, 0}.obj K ⟶ K') (hJ : LiftsEquivariantly G J) :
    SSet.uliftFunctor.{w, 0}.obj (equivariantHom G S K).toSSet ⟶
      (equivariantHom (SSet.uliftFunctor.{w, 0}.obj G) (SSet.uliftFunctor.{w, 0}.obj S)
        K').toSSet where
  app n := ↾fun a =>
    ⟨{ app := fun c b => ↾fun s => J.app c ⟨a.down.1.app c b s.down⟩
       naturality := fun {c d} θ b => by
        ext s
        refine Eq.trans ?_ (NatTrans.naturality_apply J θ _)
        exact congrArg (fun k => J.app d ⟨k⟩)
          (ConcreteCategory.congr_hom (a.down.1.naturality θ b) s.down) },
      fun c b g s => by
        refine Eq.trans ?_ (hJ c g _).symm
        show J.app c ⟨a.down.1.app c b (smulApp _ _ g s).down⟩ = _
        rw [hS c g s]
        exact congrArg (fun k => J.app c ⟨k⟩) (a.down.2 c b g.down s.down)⟩
  naturality n m θ := by
    ext a
    exact Subtype.ext (Functor.HomObj.ext (funext fun _ => funext fun _ => rfl))

/-- Equivariant maps between lifts are lifted equivariant maps. -/
theorem isIso_liftEquivariantHom (hS : LiftsAction.{w} G (S := S))
    (J : SSet.uliftFunctor.{w, 0}.obj K ⟶ K') [IsIso J] (hJ : LiftsEquivariantly G J) :
    IsIso (liftEquivariantHom hS J hJ) := by
  have hb (c : SimplexCategoryᵒᵖ) : Function.Bijective (J.app c) :=
    (isIso_iff_bijective _).1 inferInstance
  have hn : ∀ n, IsIso ((liftEquivariantHom hS J hJ).app n) := fun n => by
    rw [isIso_iff_bijective]
    refine ⟨fun a a' h => ULift.ext _ _ (Subtype.ext (Functor.HomObj.ext
      (funext fun c => funext fun b => ?_))), fun a' => ?_⟩
    · ext s
      exact congrArg ULift.down ((hb c).1 (congrArg
        (fun e => e.1.app c b (ULift.up.{w} s)) h))
    · have hz (c : SimplexCategoryᵒᵖ) (x : K'.obj c) : J.app c ((inv J).app c x) = x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id J) c) x
      let v : ∀ (c : SimplexCategoryᵒᵖ), (n ⟶ c) → S.obj c → K.obj c := fun c b s =>
        ((inv J).app c (a'.1.app c b (ULift.up.{w} s))).down
      refine ⟨⟨⟨{ app := fun c b => ↾(v c b)
                  naturality := fun {c d} θ b => ?_ }, fun c b g s => ?_⟩⟩, ?_⟩
      · ext s
        let x : (SSet.uliftFunctor.{w, 0}.obj S).obj c := ⟨s⟩
        have h' : a'.1.app d (b ≫ θ) ((SSet.uliftFunctor.{w, 0}.obj S).map θ x) =
            K'.map θ (a'.1.app c b x) := ConcreteCategory.congr_hom (a'.1.naturality θ b) x
        refine Eq.trans (congrArg (fun k => ((inv J).app d k).down) h') ?_
        exact congrArg (fun k => k.down) (NatTrans.naturality_apply (inv J) θ _)
      · refine congrArg ULift.down
          (a₁ := ULift.up.{w} (v c b (smulApp G S g s)))
          (a₂ := ULift.up.{w} (smulApp G K g (v c b s))) ((hb c).1 ?_)
        refine Eq.trans (hz c _) (Eq.trans ?_ (hJ c (ULift.up.{w} g) (v c b s)))
        have e := a'.2 c b (ULift.up.{w} g) (ULift.up.{w} s)
        rw [hS c (ULift.up.{w} g) (ULift.up.{w} s)] at e
        exact e.trans (congrArg _ (hz c _).symm)
      · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
        ext s
        exact hz c _
  exact NatIso.isIso_of_isIso_app _

/-- **A lifted weak equivalence onto equivariant maps**: a pairing which, through isomorphisms,
is the lift of a small pairing gives a weak equivalence onto equivariant maps when that does. -/
theorem isWeakEquivalence_curry_of_lift (hS : LiftsAction.{w} G (S := S))
    {W : SSet.{0}} {W' : SSet.{w}}
    (p : W ⊗ S ⟶ K)
    (hp : ∀ (c : SimplexCategoryᵒᵖ) (x : W.obj c) (g : G.obj c) (s : S.obj c),
      p.app c (x, smulApp G S g s) = smulApp G K g (p.app c (x, s)))
    (p' : W' ⊗ SSet.uliftFunctor.{w, 0}.obj S ⟶ K')
    (hp' : ∀ (c : SimplexCategoryᵒᵖ) (x : W'.obj c)
      (g : (SSet.uliftFunctor.{w, 0}.obj G).obj c) (s : (SSet.uliftFunctor.{w, 0}.obj S).obj c),
      p'.app c (x, smulApp _ _ g s) = smulApp _ K' g (p'.app c (x, s)))
    (I : SSet.uliftFunctor.{w, 0}.obj W ⟶ W') [IsIso I]
    (J : SSet.uliftFunctor.{w, 0}.obj K ⟶ K') [IsIso J] (hJ : LiftsEquivariantly G J)
    (hcomm : ∀ (c : SimplexCategoryᵒᵖ) (x : W.obj c) (s : S.obj c),
      p'.app c (I.app c ⟨x⟩, ⟨s⟩) = J.app c ⟨p.app c (x, s)⟩)
    (h : IsWeakEquivalence (equivariantHom.curry G p hp)) :
    IsWeakEquivalence (equivariantHom.curry (SSet.uliftFunctor.{w, 0}.obj G) p' hp') := by
  have e : I ≫ equivariantHom.curry (SSet.uliftFunctor.{w, 0}.obj G) p' hp' =
      SSet.uliftFunctor.{w, 0}.map (equivariantHom.curry G p hp) ≫
        liftEquivariantHom hS J hJ := by
    ext n a
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext s
    show p'.app c (W'.map b (I.app n a), s) = J.app c ⟨p.app c (W.map b a.down, s.down)⟩
    rw [← NatTrans.naturality_apply]
    exact hcomm c _ _
  have := isIso_liftEquivariantHom hS J hJ
  refine IsWeakEquivalence.of_comp_left (f := I) (isWeakEquivalence_of_isIso I) ?_
  rw [e]
  exact (CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map h).comp
    (isWeakEquivalence_of_isIso _)

end CobordismLurie.AnyUniverse

end
