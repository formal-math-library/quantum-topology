import Canon.AlgebraicTopology.Quasicategory.Comma
import Canon.InfinityCat.OperadFibration

/-!
# Weak homotopy pullbacks of quasi-categories

Riehl, *Categorical Homotopy Theory*, Lemma 18.4.1 and Remark 18.4.3: for an isofibration `q` the
strict pullback has comparison functors on homotopy categories, one for each simplicial set `A`,
that are bijective on objects, full and conservative, and a quasi-category with this property is
called a weak homotopy pullback.

* `SSet.IsWeakHomotopyPullback` keeps that property as stated, with the bijection on objects.
  Since this holds at every `A`, the square is then a pullback of simplicial sets.
* `SSet.IsWideWeakHomotopyPullback` asks only for a surjection on objects, as Corollary 18.5.4
  does for comma objects, leaving room for quasi-categories equivalent to the strict pullback.

Both are about a cospan `E ⟶ B ⟵ F` of quasi-categories whose right leg is an isofibration; no
square over another cospan is a weak homotopy pullback.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

variable {E F B : SSet.{u}} (p : E ⟶ B) (q : F ⟶ B)

/-- `P` with projections `fst` and `snd` is a *weak homotopy pullback* of `p` and `q`: it is a
quasi-category, the square commutes, and for every `A` the comparison functor
`h(P^A) ⟶ h(E^A) ×_{h(B^A)} h(F^A)` is bijective on objects, full and conservative.

The bijection on objects is read literally (Riehl, Remark 18.4.3), so such a square is a pullback
of simplicial sets; `IsWideWeakHomotopyPullback` is the form with a surjection on objects.

Original citation: Riehl (2014), Categorical homotopy theory, p.271.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 3.3.1,
Proposition 3.3.14
Original citation: Riehl (2014), Categorical homotopy theory, p.270.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Proposition 3.3.14
and its proof
Original citation: Riehl, Categorical Homotopy Theory, Remark 18.4.3.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 3.3.1,
Proposition 3.3.14. -/
structure IsWeakHomotopyPullback {P : SSet.{u}} (fst : P ⟶ E) (snd : P ⟶ F) : Prop where
  quasicategory_left : E.Quasicategory
  isofibration : InfinityCat.IsIsofibration q
  quasicategory : P.Quasicategory
  w : fst ≫ p = snd ≫ q
  bijective_obj (A : SSet.{u}) (x : hoFunctor.obj (sHom A E))
    (y : hoFunctor.obj (sHom A F)) (h : (hoEHomMap A p).obj x = (hoEHomMap A q).obj y) :
    ∃! z, (hoEHomMap A fst).obj z = x ∧ (hoEHomMap A snd).obj z = y
  full (A : SSet.{u}) {z z' : hoFunctor.obj (sHom A P)}
    (u : (hoEHomMap A fst).obj z ⟶ (hoEHomMap A fst).obj z')
    (v : (hoEHomMap A snd).obj z ⟶ (hoEHomMap A snd).obj z')
    (h : Arrow.mk ((hoEHomMap A p).map u) = Arrow.mk ((hoEHomMap A q).map v)) :
    ∃ w : z ⟶ z', (hoEHomMap A fst).map w = u ∧ (hoEHomMap A snd).map w = v
  reflectsIso (A : SSet.{u}) {z z' : hoFunctor.obj (sHom A P)} (w : z ⟶ z')
    (hu : IsIso ((hoEHomMap A fst).map w)) (hv : IsIso ((hoEHomMap A snd).map w)) : IsIso w

/-- The form of `IsWeakHomotopyPullback` whose comparison functors are only surjective on
objects, besides being full and conservative. -/
structure IsWideWeakHomotopyPullback {P : SSet.{u}} (fst : P ⟶ E) (snd : P ⟶ F) : Prop where
  quasicategory_left : E.Quasicategory
  isofibration : InfinityCat.IsIsofibration q
  quasicategory : P.Quasicategory
  w : fst ≫ p = snd ≫ q
  surjective_obj (A : SSet.{u}) (x : hoFunctor.obj (sHom A E))
    (y : hoFunctor.obj (sHom A F)) (h : (hoEHomMap A p).obj x = (hoEHomMap A q).obj y) :
    ∃ z, (hoEHomMap A fst).obj z = x ∧ (hoEHomMap A snd).obj z = y
  full (A : SSet.{u}) {z z' : hoFunctor.obj (sHom A P)}
    (u : (hoEHomMap A fst).obj z ⟶ (hoEHomMap A fst).obj z')
    (v : (hoEHomMap A snd).obj z ⟶ (hoEHomMap A snd).obj z')
    (h : Arrow.mk ((hoEHomMap A p).map u) = Arrow.mk ((hoEHomMap A q).map v)) :
    ∃ w : z ⟶ z', (hoEHomMap A fst).map w = u ∧ (hoEHomMap A snd).map w = v
  reflectsIso (A : SSet.{u}) {z z' : hoFunctor.obj (sHom A P)} (w : z ⟶ z')
    (hu : IsIso ((hoEHomMap A fst).map w)) (hv : IsIso ((hoEHomMap A snd).map w)) : IsIso w

end SSet
