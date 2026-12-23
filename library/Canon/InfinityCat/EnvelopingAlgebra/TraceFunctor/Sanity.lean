import Canon.InfinityCat.EnvelopingAlgebra.TraceFunctor
import Canon.Lemmas.InfinityCat.TraceFunctor.ConjunctionTrace

/-!
# Tests for cones as functors on a bar construction

Every cone of presentable infinity-categories is a functor, which is unique up to equivalence,
inverts coCartesian edges and has the legs of the cone as its values.  For the trace of the truth
values it is their conjunction.
-/

namespace InfinityCat.TraceFunctorSanity

universe w u

open CategoryTheory SSet Simplicial Limits Opposite
open FurtherTheory

variable {C C' : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ PrLTensor.{w, u}}
  {A M N T A' M' N' T' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}
  {P : pullback r l ⟶ T} {p' : A' ⟶ NDelta.{u} 1} {r' : M' ⟶ A'} {l' : N' ⟶ A'}
  {P' : pullback r' l' ⟶ T'}

variable (C) in
/-- **Every cone is a functor** on a bar construction. -/
theorem exists_coneFunctor : ∃ (M T : SSet.{u}) (r : M ⟶ NDelta.{u} 1) (P : pullback r (𝟙 _) ⟶ T),
    IsConeFunctor C (𝟙 _) r (𝟙 _) P :=
  exists_isConeFunctor C

/-- **The functor of a cone is unique**: equivalent cones are equivalent functors. -/
theorem coneFunctor_unique (hC : AreNaturallyEquivalent C C') (h : IsConeFunctor C p r l P)
    (h' : IsConeFunctor C' p' r' l' P') :
    ∃ (g : pullback r l ⟶ pullback r' l') (e : T ⟶ T'),
      IsEquivalenceOver (barToBase p r l) (barToBase p' r' l') g ∧ IsEquivalence e ∧
        AreNaturallyEquivalent (g ≫ P') (P ≫ e) :=
  h.unique hC h'

/-- **The functor of a cone inverts coCartesian edges.** -/
theorem coneFunctor_inverts (h : IsConeFunctor C p r l P) {e : (pullback r l) _⦋1⦌}
    (he : IsCoCartesianEdge (barToBase p r l) e) : T.IsInvertibleEdge (P.app _ e) :=
  h.isInvertibleEdge_app he

/-- **The values of the functor are the legs of the cone**: the fibre over `y` is the value of the
diagram at `y`, and there the functor is the leg. -/
theorem coneFunctor_leg (h : IsConeFunctor C p r l P) :
    ∃ e : T ⟶ apexValue C, IsEquivalence e ∧ ∀ y a,
      ∃ j : barValue C y ⟶ (fibre (barToBase p r l) y : SSet.{u}), IsEquivalence j ∧
        AreNaturallyEquivalent (j ≫ (fibre _ _).ι ≫ P ≫ e) (barLeg C a) :=
  h.exists_leg_of_areNaturallyEquivalent (areNaturallyEquivalent_refl _)

/-! ### Truth values -/

section Truth

open Conjunction (Truth all)

variable {A M N T : SSet.{0}} {p : A ⟶ NDelta.{0} 1} {r : M ⟶ A} {l : N ⟶ A} {P : pullback r l ⟶ T}

/-- **For the truth values with conjunction the functor of the trace takes two truth values to their
conjunction.** -/
theorem coneFunctor_conjunction
    (h : IsConeFunctor (nerveMap TrivialTrace.cone ≫ Conjunction.sectionMap.{0, 0}) p r l P) :
    ∃ (j : piSSet (fun _ : Fin 2 ↦ nerve Truth.{0}) ⟶
        (fibre (barToBase p r l) (nerveEquiv.symm (op ⟨fun _ ↦ ⦋0⦌⟩)) : SSet.{0}))
      (e : T ⟶ nerve Truth.{0}),
      IsEquivalence j ∧ IsEquivalence e ∧ j ≫ (fibre _ _).ι ≫ P ≫ e = all :=
  h.exists_conjunction TrivialTrace.isHochschildTrace_cone

end Truth

end InfinityCat.TraceFunctorSanity
