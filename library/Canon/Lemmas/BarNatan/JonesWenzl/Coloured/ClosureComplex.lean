/-
The laws of partial traces on complexes of tangles.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ClosureLaws
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.StackTransport
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlComplex

/-!
# Partial traces of products of complexes

A complex of tangles away from the traced strands leaves a partial trace upwards or downwards,
and a complex of tangles on the traced strands goes round it.

## Main results

* `BarNatan.nonempty_traceComplex_stack_top`, `BarNatan.nonempty_traceComplex_stack_bot`: tangles
  with straight strands added on the right leave a trace.
* `BarNatan.nonempty_traceComplex_stack_cycle`: tangles with straight strands added on the left go
  round a trace.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {a b c l k k' : ℕ}

/-- **A complex away from the traced strands leaves a partial trace upwards.** -/
theorem nonempty_traceComplex_stack_top (hc : StepsByOne sh)
    (X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh)
    (Y : HomologicalComplex (Mat_ (ShiftedDotted R ((a + l) + (b + l)))) sh)
    (hX : boundedAbove (((padRight R b c l).mapMat_.mapHomologicalComplex sh).obj X))
    (hY : boundedAbove Y) (hX' : boundedAbove X) (hY' : boundedAbove (traceComplex Y)) :
    Nonempty (traceComplex (a := a) (b := c) (l := l) (stackComplex hc
        (((padRight R b c l).mapMat_.mapHomologicalComplex sh).obj X) Y hX hY) ≅
      stackComplex hc X (traceComplex Y) hX' hY') :=
  nonempty_mapped_stack_congr (Φ := traceFunctor a c l R) (Φ' := 𝟭 _) (P := padRight R b c l)
    (Q := 𝟭 _) (P' := 𝟭 _) (Q' := traceFunctor a b l R) (X := X) (Y := Y)
    (fun x y => (closureTopIso R a b c l).app (x, y))
    (fun f g => (closureTopIso R a b c l).hom.naturality (Prod.mkHom f g)) hc hX hY hX' hY'

/-- **A complex away from the traced strands leaves a partial trace downwards.** -/
theorem nonempty_traceComplex_stack_bot (hc : StepsByOne sh)
    (Y : HomologicalComplex (Mat_ (ShiftedDotted R ((b + l) + (c + l)))) sh)
    (X : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh) (hY : boundedAbove Y)
    (hX : boundedAbove (((padRight R a b l).mapMat_.mapHomologicalComplex sh).obj X))
    (hY' : boundedAbove (traceComplex Y)) (hX' : boundedAbove X) :
    Nonempty (traceComplex (a := a) (b := c) (l := l) (stackComplex hc Y
        (((padRight R a b l).mapMat_.mapHomologicalComplex sh).obj X) hY hX) ≅
      stackComplex hc (traceComplex Y) X hY' hX') :=
  nonempty_mapped_stack_congr (Φ := traceFunctor a c l R) (Φ' := 𝟭 _) (P := 𝟭 _)
    (Q := padRight R a b l) (P' := traceFunctor b c l R) (Q' := 𝟭 _) (X := Y) (Y := X)
    (fun y x => (closureBotIso R a b c l).app (y, x))
    (fun g f => (closureBotIso R a b c l).hom.naturality (Prod.mkHom g f)) hc hY hX hY' hX'

/-- **A complex on the traced strands goes round a partial trace.** -/
theorem nonempty_traceComplex_stack_cycle (hc : StepsByOne sh)
    (Y : HomologicalComplex (Mat_ (ShiftedDotted R ((a + k') + (b + k)))) sh)
    (X : HomologicalComplex (Mat_ (ShiftedDotted R (k + k'))) sh) (hY : boundedAbove Y)
    (hX : boundedAbove (((padLeft R a k k').mapMat_.mapHomologicalComplex sh).obj X))
    (hX' : boundedAbove (((padLeft R b k k').mapMat_.mapHomologicalComplex sh).obj X)) :
    Nonempty (traceComplex (a := a) (b := b) (l := k) (stackComplex hc Y
        (((padLeft R a k k').mapMat_.mapHomologicalComplex sh).obj X) hY hX) ≅
      traceComplex (a := a) (b := b) (l := k') (stackComplex hc
        (((padLeft R b k k').mapMat_.mapHomologicalComplex sh).obj X) Y hX' hY)) :=
  nonempty_mapped_stack_swap (Φ := traceFunctor a b k R) (Φ' := traceFunctor a b k' R) (P := 𝟭 _)
    (Q := padLeft R a k k') (P' := 𝟭 _) (Q' := padLeft R b k k') (X := Y) (Y := X)
    (fun y x => (closureCycleIso R a b k k').app (y, x))
    (fun g f => (closureCycleIso R a b k k').hom.naturality (Prod.mkHom g f)) hc hY hX hX' hY

end BarNatan

end
