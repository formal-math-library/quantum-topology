import Canon.BarNatan.DottedPlanar
import Canon.BarNatan.DottedKob
import Canon.BarNatan.PlanarComposition.Sanity
import Canon.Lemmas.BarNatan.DottedFunctor
import Canon.Lemmas.BarNatan.DottedPlanarAssoc
import Canon.Lemmas.BarNatan.DottedPlanarFunctor
import Canon.Lemmas.BarNatan.DottedPlanarLaws
import Canon.Lemmas.BarNatan.DottedPlanarMap
import Canon.Lemmas.BarNatan.DottedPlanarRelations
import Canon.Lemmas.BarNatan.DottedPlanarUnique
import Canon.Lemmas.BarNatan.DottedRelations

/-!
# Tests for the planar composition of dotted cobordisms

* The dotted cobordism `BarNatan.ArcDiagram.dotMap` glued from dotted cobordisms in the holes of
  an arc diagram: forgetting its dots gives the cobordism glued from the cobordisms without
  their dots; cobordisms without dots are glued to a cobordism without dots; replacing every
  dot by `N` handles commutes with the gluing; identities, composition and degrees.
* Dotted curtains along a strand through two holes: the glued curtain carries the dots of both
  pieces; dotted closed surfaces in two holes: the closed components are those of the pieces.
* A dotted saddle in the neighbourhood of a crossing, a hole with four marked points whose ends
  are joined by the diagram: the glued surface is the pair of pants with the dots of the
  saddle; a saddle followed by the saddle back gives the surface of genus one with the dots of
  both.
* Juxtaposition: dotted curtains in two holes side by side stay two components, each with its
  own dots.  A tangle diagram as the arc diagram around its crossings: the saddles at the
  crossings where two states differ are glued to the cobordism between their smoothings.
* The operation `BarNatan.ArcDiagram.dotlMap` of a planar arc diagram on the morphisms of
  `Cob³•/l`: the combinations by which the morphisms are represented do not matter, and the
  condition in its definition holds; on the classes of dotted cobordisms it is the class of the
  glued dotted cobordism; its value at classes of formal combinations; it is `R`-linear in each
  hole and not additive in the family as a whole; identities and composition; degrees add.
* Two dots on one strand give zero, and dotted spheres in two holes give the identity of the
  empty smoothing, which is not zero.
* The local relations in a hole: a sphere, a dotted sphere, two dots on a component and neck
  cutting, next to any morphisms in the other holes.
* The operation extends the operation `BarNatan.ArcDiagram.coblMap` on cobordisms without dots,
  and it is the only one that is linear in each hole and glues dotted cobordisms.
* The laws of planar composition, up to the product cobordisms that rename the closed curves of
  the glued smoothings: the radial diagram acts as the identity, on dotted cobordisms and on
  all morphisms of `Cob³•/l`; renaming the holes does not change the glued dotted cobordism;
  gluing in two steps is gluing into the composite diagram, for dotted cobordisms and for
  the operation on multiples of their classes in `Cob³•/l`.
-/

namespace BarNatan

namespace DottedPlanarSanity

open CategoryTheory ArcDiagram PlanarCompositionSanity

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-! ### The glued dotted cobordism -/

section Gluing

variable {P P' P'' : ∀ i, Smoothing (ks i)}

/-- **Forgetting the dots** of the dotted cobordism glued from dotted cobordisms gives the
cobordism glued from them without their dots: the surface is the one of the planar composition
of cobordisms. -/
theorem toCobordism_dotMap (D : ArcDiagram ι ks k) (C : ∀ i, DottedCobordism (P i) (P' i)) :
    (D.dotMap C).toCobordism = D.map fun i => (C i).toCobordism :=
  D.toCobordism_dotMap C

/-- Cobordisms without dots placed into the holes of an arc diagram form the cobordism glued
from them, without dots. -/
theorem dotMap_ofCobordism (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (P i) (P' i)) :
    D.dotMap (fun i => DottedCobordism.ofCobordism (C i)) =
      DottedCobordism.ofCobordism (D.map C) :=
  D.dotMap_ofCobordism C

/-- **Dots as handles.**  Replacing every dot by `N` handles commutes with the gluing in a
planar arc diagram: a component of the glued surface carries the dots of all its pieces. -/
theorem weigh_dotMap (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (N : ℕ)
    (C : ∀ i, DottedCobordism (P i) (P' i)) :
    (D.dotMap C).weigh N = D.map fun i => (C i).weigh N :=
  D.weigh_dotMap hD N C

/-- The closed components of the glued dotted cobordism are those of the pieces, each with its
genus and its dots. -/
theorem closed_dotMap (D : ArcDiagram ι ks k) (C : ∀ i, DottedCobordism (P i) (P' i)) :
    (D.dotMap C).closed = ∑ i, (C i).closed :=
  rfl

/-- A dotted cobordism in a hole gives its dots to the component of the glued surface that
contains it. -/
theorem le_dots_dotMap (D : ArcDiagram ι ks k) (C : ∀ i, DottedCobordism (P i) (P' i)) (i : ι)
    (p : Port (P i) (P' i)) (x : Port (D.smoothing P) (D.smoothing P')) :
    (D.mapGlue fun i => (C i).toCobordism).r (D.holePort P P' i p) (D.outPort P P' x) →
      (C i).dots p ≤ (D.dotMap C).dots x :=
  D.le_dots_dotMap C i p x

/-- Product cobordisms placed into the holes of a planar arc diagram form the product cobordism,
and the gluing commutes with the composition of dotted cobordisms. -/
theorem dotMap_id_comp (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    (∀ P : ∀ i, Smoothing (ks i),
      D.dotMap (fun i => DottedCobordism.id (P i)) = DottedCobordism.id (D.smoothing P)) ∧
      ∀ (P P' P'' : ∀ i, Smoothing (ks i)) (C : ∀ i, DottedCobordism (P i) (P' i))
        (C' : ∀ i, DottedCobordism (P' i) (P'' i)),
        D.dotMap (fun i => (C i).comp (C' i)) = (D.dotMap C).comp (D.dotMap C') :=
  ⟨fun _ => D.dotMap_id hD, fun _ _ _ => D.dotMap_comp hD⟩

/-- **Degrees add**: the degree of the dotted cobordism glued in a planar arc diagram is the
sum of the degrees of the pieces, every dot counting `-2`. -/
theorem deg_dotMap (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (C : ∀ i, DottedCobordism (P i) (P' i)) : (D.dotMap C).deg = ∑ i, (C i).deg :=
  D.deg_dotMap hD C

end Gluing

/-! ### Examples of glued dotted cobordisms -/

section Examples

/-- The curtain over an arc with `n` dots. -/
def dottedCurtain (n : ℕ) : DottedCobordism arc arc :=
  { DottedCobordism.ofCobordism (handle 0) with
    dots := fun _ => n
    dots_congr := fun _ _ _ => rfl }

/-- The empty dotted cobordism together with closed components of the given genera and numbers
of dots. -/
def dottedClosed (c : Multiset (ℕ × ℕ)) : DottedCobordism (loops 0) (loops 0) :=
  { DottedCobordism.ofCobordism (closedOnly 0) with closed := c }

/-- A curtain with one dot has degree `-2`, and a curtain without dots has degree `0`. -/
theorem deg_dottedCurtain : (dottedCurtain 1).deg = -2 ∧ (dottedCurtain 0).deg = 0 := by
  decide +kernel

/-- Curtains with one dot and with two dots, placed into the two holes of a strand next to a
closed arc, are glued to one curtain over the strand, which carries the three dots; the cylinder
over the closed arc of the diagram is a component of its own, of genus `0` and without dots, and
there are no components without boundary. -/
theorem dotMap_dottedCurtain :
    (strand.dotMap fun i => dottedCurtain (i.val + 1)).rel.r (Sum.inl 0) (Sum.inl 1) ∧
      (∀ q : Fin 2, (strand.dotMap fun i => dottedCurtain (i.val + 1)).dots (Sum.inl q) = 3) ∧
      (∀ q : Fin 2, (strand.dotMap fun i => dottedCurtain (i.val + 1)).genus (Sum.inl q) = 0) ∧
      (strand.dotMap fun i => dottedCurtain (i.val + 1)).dots
        (Sum.inr (Sum.inl (Sum.inl (0 : Fin 1)))) = 0 ∧
      ¬ (strand.dotMap fun i => dottedCurtain (i.val + 1)).rel.r (Sum.inl 0)
        (Sum.inr (Sum.inl (Sum.inl (0 : Fin 1)))) ∧
      (strand.dotMap fun i => dottedCurtain (i.val + 1)).closed = 0 := by
  decide +kernel

/-- The closed components of the result are those of the pieces, with their dots: a sphere with
one dot and a torus in one hole and a sphere with two dots in the other give these three closed
components. -/
theorem dotMap_dottedClosed :
    ((bare 2).dotMap fun i => dottedClosed (![{(0, 1), (1, 0)}, {(0, 2)}] i)).closed =
      {(0, 1), (1, 0), (0, 2)} := by
  decide +kernel

/-- The saddle between the two smoothings of a crossing, with `d` dots. -/
def dottedSaddle (d : ℕ) :
    DottedCobordism (crossingSmoothing false false) (crossingSmoothing false true) :=
  { DottedCobordism.ofCobordism saddle with
    dots := fun _ => d
    dots_congr := fun _ _ _ => rfl }

/-- The saddle read backwards, with `d` dots. -/
def dottedSaddleBack (d : ℕ) :
    DottedCobordism (crossingSmoothing false true) (crossingSmoothing false false) :=
  { DottedCobordism.ofCobordism saddleBack with
    dots := fun _ => d
    dots_congr := fun _ _ _ => rfl }

/-- A saddle with two dots placed into the neighbourhood of a crossing, a hole with four marked
points whose ends the diagram joins in pairs: the glued surface is the pair of pants from the
one closed curve to the two closed curves, connected, of genus `0`, with the two dots and
without closed components, so its degree is `-1 - 4`. -/
theorem dotMap_closure_dottedSaddle :
    (∀ x y, (closure.dotMap fun _ => dottedSaddle 2).rel.r x y) ∧
      (∀ x, (closure.dotMap fun _ => dottedSaddle 2).genus x = 0) ∧
      (∀ x, (closure.dotMap fun _ => dottedSaddle 2).dots x = 2) ∧
      (closure.dotMap fun _ => dottedSaddle 2).closed = 0 ∧
      (closure.dotMap fun _ => dottedSaddle 2).deg = -5 := by
  decide +kernel

/-- A saddle with one dot followed by the saddle back with two dots, in the same hole: the
glued surface is connected of genus `1` and carries the three dots. -/
theorem dotMap_closure_dottedSaddle_comp :
    (∀ x y, (closure.dotMap fun _ => (dottedSaddle 1).comp (dottedSaddleBack 2)).rel.r x y) ∧
      (∀ x, (closure.dotMap fun _ => (dottedSaddle 1).comp (dottedSaddleBack 2)).genus x = 1) ∧
      (∀ x, (closure.dotMap fun _ => (dottedSaddle 1).comp (dottedSaddleBack 2)).dots x = 3) ∧
      (closure.dotMap fun _ => (dottedSaddle 1).comp (dottedSaddleBack 2)).closed = 0 := by
  decide +kernel

/-- Two holes side by side, each with two marked points: the marked point `p` of the hole `i`
is joined to the marked point `2 * i + p` of the outer circle. -/
def beside : ArcDiagram (Fin 2) (fun _ => 2) 4 where
  pair x := Sum.elim
    (fun q : Fin 4 => Sum.inr ⟨(⟨q.val / 2, by omega⟩ : Fin 2), (⟨q.val % 2, by omega⟩ : Fin 2)⟩)
    (fun y => Sum.inl (⟨2 * y.1.val + (y.2 : Fin 2).val, by
      have h : (y.2 : Fin 2).val < 2 := (y.2 : Fin 2).isLt
      omega⟩ : Fin 4)) x
  pair_pair := by decide
  pair_ne := by decide
  loops := 0

/-- Two holes side by side form a planar diagram. -/
theorem beside_isDrawable : beside.IsDrawable := by decide

/-- **Juxtaposition.**  A curtain with one dot and a curtain with two dots placed side by side:
the glued surface consists of the two curtains, each a component of genus `0` through the two
ends on its side, with its own dots, and there are no closed components. -/
theorem dotMap_beside_dottedCurtain :
    (∀ q q' : Fin 4, (beside.dotMap fun i => dottedCurtain (i.val + 1)).rel.r
        (Sum.inl q) (Sum.inl q') ↔ (q.val < 2 ↔ q'.val < 2)) ∧
      (∀ q : Fin 4, (beside.dotMap fun i => dottedCurtain (i.val + 1)).dots (Sum.inl q) =
        if q.val < 2 then 1 else 2) ∧
      (∀ q : Fin 4, (beside.dotMap fun i => dottedCurtain (i.val + 1)).genus (Sum.inl q) = 0) ∧
      (beside.dotMap fun i => dottedCurtain (i.val + 1)).closed = 0 := by
  decide +kernel

/-- **The edges of the cube of a tangle diagram.**  A tangle diagram is its arc diagram with
the neighbourhoods of its crossings as holes.  The saddles at the crossings where two states
differ, and the product cobordisms at the others, all without dots, are glued in it to the
cobordism between the smoothings of the two states, without dots. -/
theorem dotMap_crossingCob (T : TangleDiagram k) (s s' : T.State) :
    T.arcs.dotMap (fun c => DottedCobordism.ofCobordism (crossingCob (T.oddOver c) (s c) (s' c))) =
      DottedCobordism.ofCobordism (T.cubeCob s s') :=
  T.arcs.dotMap_ofCobordism _

end Examples

/-! ### The operation on morphisms -/

section Operation

variable (R : Type) [CommRing R] {P P' : ∀ i, Smoothing (ks i)}

/-- The class in `Cob3Dotl R k` of a formal combination of dotted cobordisms. -/
noncomputable def cls {O O' : Smoothing k} (x : DottedCobordism O O' →₀ R) :
    Cob3Dotl.of R O ⟶ Cob3Dotl.of R O' :=
  (CategoryTheory.Quotient.functor (dottedRel R k)).map
    (X := Cob3Dot.freeOf R O) (Y := Cob3Dot.freeOf R O') x

/-- The combination glued from single dotted cobordisms, one in every hole, is the dotted
cobordism glued from them. -/
theorem dotMapClass_single (D : ArcDiagram ι ks k) (C : ∀ i, DottedCobordism (P i) (P' i)) :
    D.dotMapClass R (fun i => Finsupp.single (C i) (1 : R)) = Cob3Dotl.homMk R (D.dotMap C) :=
  D.dotMapClass_single R C

/-- **Coefficients multiply.**  The combination glued from multiples of single dotted
cobordisms, one in every hole, is the class of the dotted cobordism glued from them, multiplied
by the product of the coefficients. -/
theorem dotMapClass_single_smul (D : ArcDiagram ι ks k) (C : ∀ i, DottedCobordism (P i) (P' i))
    (r : ι → R) :
    D.dotMapClass R (fun i => Finsupp.single (C i) (r i)) =
      (∏ i, r i) • Cob3Dotl.homMk R (D.dotMap C) := by
  classical
  unfold dotMapClass
  by_cases h : ∀ i, r i ≠ 0
  · have hs : (Fintype.piFinset fun i => (Finsupp.single (C i) (r i)).support) = {C} := by
      ext c
      simp only [Fintype.mem_piFinset, Finset.mem_singleton,
        Finsupp.support_single _ (h _)]
      exact ⟨fun hc => funext hc, fun hc i => congrFun hc i⟩
    rw [hs, Finset.sum_singleton]
    simp only [Finsupp.single_eq_same]
  · obtain ⟨i, hi⟩ : ∃ i, r i = 0 := by
      by_contra h'
      exact h fun i hi => h' ⟨i, hi⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_smul]
    refine Finset.sum_eq_zero fun c hc => ?_
    have hci : c i ∈ (Finsupp.single (C i) (r i)).support := Fintype.mem_piFinset.1 hc i
    rw [hi, Finsupp.single_zero, Finsupp.support_zero] at hci
    exact absurd hci (Finset.notMem_empty _)

/-- **The condition in the definition of the operation holds** in every planar arc diagram:
combinations of dotted cobordisms that are related hole by hole by the local relations and
their composites are glued to combinations with one class. -/
theorem dotMapClass_congr (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, Cob3Dotl R (ks i)} (x y : ∀ i, (X i).as ⟶ (Y i).as)
    (h : ∀ i, HomRel.CompClosure (dottedRel R (ks i)) (x i) (y i)) :
    D.dotMapClass R x = D.dotMapClass R y :=
  D.dotMapClass_congr R hD x y h

/-- **The combinations by which the morphisms are represented do not matter**: for every family
of formal combinations of dotted cobordisms, the operation of a planar arc diagram sends their
classes to the class of the combination glued from them. -/
theorem dotlMap_cls (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (x : ∀ i, DottedCobordism (P i) (P' i) →₀ R) :
    D.dotlMap R hD (X := fun i => Cob3Dotl.of R (P i)) (Y := fun i => Cob3Dotl.of R (P' i))
        (fun i => cls R (x i)) = D.dotMapClass R x :=
  (D.dotMapClass_eq_dotlMap R hD (X := fun i => Cob3Dotl.of R (P i))
    (Y := fun i => Cob3Dotl.of R (P' i)) _ x fun _ => rfl).symm

/-- The value of the operation at the classes of formal combinations of dotted cobordisms: the
sum, over all choices of one dotted cobordism from each combination, of the class of the glued
dotted cobordism, multiplied by the product of the coefficients. -/
theorem dotlMap_cls_eq_sum (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (x : ∀ i, DottedCobordism (P i) (P' i) →₀ R) :
    D.dotlMap R hD (X := fun i => Cob3Dotl.of R (P i)) (Y := fun i => Cob3Dotl.of R (P' i))
        (fun i => cls R (x i)) =
      ∑ c ∈ Fintype.piFinset fun i => (x i).support,
        (∏ i, x i (c i)) • Cob3Dotl.homMk R (D.dotMap c) :=
  dotlMap_cls R D hD x

/-- **On dotted cobordisms** the operation of a planar arc diagram is the gluing: it sends the
classes of dotted cobordisms, one in each hole, to the class of the dotted cobordism glued from
them. -/
theorem dotlMap_homMk (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (C : ∀ i, DottedCobordism (P i) (P' i)) :
    D.dotlMap R hD (X := fun i => Cob3Dotl.of R (P i)) (Y := fun i => Cob3Dotl.of R (P' i))
        (fun i => Cob3Dotl.homMk R (C i)) = Cob3Dotl.homMk R (D.dotMap C) :=
  D.dotlMap_homMk R hD C

/-- The value of the operation at a family of morphisms is the only morphism that is the class
of the combination glued from all families of combinations representing them. -/
theorem dotlMap_eq_iff (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, Cob3Dotl R (ks i)} (f : ∀ i, X i ⟶ Y i)
    (g : Cob3Dotl.of R (D.smoothing fun i => Cob3Dotl.smoothing R (X i)) ⟶
      Cob3Dotl.of R (D.smoothing fun i => Cob3Dotl.smoothing R (Y i))) :
    D.dotlMap R hD f = g ↔ ∀ x : ∀ i, (X i).as ⟶ (Y i).as,
      (∀ i, (CategoryTheory.Quotient.functor (dottedRel R (ks i))).map (x i) = f i) →
        D.dotMapClass R x = g :=
  ⟨fun h x hx => (D.dotMapClass_eq_dotlMap R hD f x hx).trans h, fun h =>
    (D.dotMapClass_eq_dotlMap R hD f _ fun i =>
      (CategoryTheory.Quotient.functor (dottedRel R (ks i))).map_preimage (f i)).symm.trans
      (h _ fun i => (CategoryTheory.Quotient.functor (dottedRel R (ks i))).map_preimage (f i))⟩

/-- The operation is additive in the morphism placed into one hole. -/
theorem dotlMap_update_add (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, Cob3Dotl R (ks i)} (f : ∀ i, X i ⟶ Y i) (i : ι) (g h : X i ⟶ Y i) :
    D.dotlMap R hD (Function.update f i (g + h)) =
      D.dotlMap R hD (Function.update f i g) + D.dotlMap R hD (Function.update f i h) :=
  D.dotlMap_update_add R hD f i g h

/-- The operation commutes with the multiplication by an element of `R` of the morphism placed
into one hole. -/
theorem dotlMap_update_smul (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, Cob3Dotl R (ks i)} (f : ∀ i, X i ⟶ Y i) (i : ι) (a : R) (g : X i ⟶ Y i) :
    D.dotlMap R hD (Function.update f i (a • g)) = a • D.dotlMap R hD (Function.update f i g) :=
  D.dotlMap_update_smul R hD f i a g

/-- The zero morphism in one hole gives the zero morphism. -/
theorem dotlMap_update_zero (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, Cob3Dotl R (ks i)} (f : ∀ i, X i ⟶ Y i) (i : ι) :
    D.dotlMap R hD (Function.update f i 0) = 0 := by
  have h := D.dotlMap_update_smul R hD f i 0 0
  rwa [zero_smul, zero_smul] at h

/-- The operation is not linear in the family as a whole: multiplying the morphism in each of
two holes by `a` multiplies the result by `a * a`. -/
theorem dotlMap_smul_two (D : ArcDiagram (Fin 2) (fun _ => k) k) (hD : D.IsDrawable)
    {X Y : Fin 2 → Cob3Dotl R k} (f : ∀ i, X i ⟶ Y i) (a : R) :
    D.dotlMap R hD (fun i => a • f i) = (a * a) • D.dotlMap R hD f := by
  have h0 : (fun i => a • f i) =
      Function.update (Function.update f 0 (a • f 0)) 1 (a • f 1) := by
    funext i
    fin_cases i <;> simp
  have h1 : Function.update (Function.update f 0 (a • f 0)) 1 (f 1) =
      Function.update f 0 (a • f 0) := by
    funext i
    fin_cases i <;> simp
  rw [h0, D.dotlMap_update_smul R hD, h1, D.dotlMap_update_smul R hD, Function.update_eq_self,
    smul_smul]

/-- The operation sends identities to the identity and composites, hole by hole, to the
composite: the planar operations commute with the compositions of the categories. -/
theorem dotlMap_id_comp (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    (∀ X : ∀ i, Cob3Dotl R (ks i), D.dotlMap R hD (fun i => 𝟙 (X i)) =
        𝟙 (Cob3Dotl.of R (D.smoothing fun i => Cob3Dotl.smoothing R (X i)))) ∧
      ∀ (X Y Z : ∀ i, Cob3Dotl R (ks i)) (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i),
        D.dotlMap R hD (fun i => f i ≫ g i) = D.dotlMap R hD f ≫ D.dotlMap R hD g :=
  ⟨D.dotlMap_id R hD, fun _ _ _ => D.dotlMap_comp R hD⟩

/-- **Degrees add**: the operation sends morphisms that are combinations of dotted cobordisms
of the degrees `e i`, one in each hole, to a combination of dotted cobordisms of degree
`∑ i, e i`. -/
theorem dotlMap_mem_homDeg (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (e : ι → ℤ)
    (f : ∀ i, Cob3Dotl.of R (P i) ⟶ Cob3Dotl.of R (P' i))
    (hf : ∀ i, f i ∈ Cob3Dotl.homDeg R (P i) (P' i) (e i)) :
    D.dotlMap R hD f ∈ Cob3Dotl.homDeg R (D.smoothing P) (D.smoothing P') (∑ i, e i) :=
  D.dotlMap_mem_homDeg R hD e f hf

end Operation

/-! ### Examples of the operation -/

section OperationExamples

variable (R : Type) [CommRing R]

/-- **Two dots on one strand.**  The strand sends two curtains with one dot each to the class of
the glued curtain, which carries two dots, and so to zero. -/
theorem dotlMap_dottedCurtain_eq_zero :
    strand.dotlMap R strand_isDrawable (X := fun _ => Cob3Dotl.of R arc)
        (Y := fun _ => Cob3Dotl.of R arc) (fun _ => Cob3Dotl.homMk R (dottedCurtain 1)) =
      Cob3Dotl.homMk R (strand.dotMap fun _ => dottedCurtain 1) ∧
      (strand.dotMap fun _ => dottedCurtain 1).dots (Sum.inl 0) = 2 ∧
      Cob3Dotl.homMk R (strand.dotMap fun _ => dottedCurtain 1) = 0 :=
  ⟨strand.dotlMap_homMk R strand_isDrawable fun _ => dottedCurtain 1, by decide +kernel,
    Cob3Dotl.homMk_eq_zero_of_two_le_dots R _ (Sum.inl 0) (by decide +kernel)⟩

/-- **Dotted spheres in two holes.**  A sphere with one dot is the identity of the empty
smoothing in `Cob³•/l`; placed into each of two holes without marked points, these give the
identity of the glued smoothing, which is not zero when `R` is not the zero ring. -/
theorem dotlMap_dottedSphere [Nontrivial R] :
    Cob3Dotl.homMk R ((DottedCobordism.id (loops 0)).addClosed 0 1) =
        𝟙 (Cob3Dotl.of R (loops 0)) ∧
      (bare 2).dotlMap R bare_two_isDrawable (X := fun _ => Cob3Dotl.of R (loops 0))
          (Y := fun _ => Cob3Dotl.of R (loops 0))
          (fun _ => Cob3Dotl.homMk R ((DottedCobordism.id (loops 0)).addClosed 0 1)) =
        𝟙 (Cob3Dotl.of R ((bare 2).smoothing fun _ => loops 0)) ∧
      𝟙 (Cob3Dotl.of R ((bare 2).smoothing fun _ => loops 0)) ≠ 0 := by
  have h : Cob3Dotl.homMk R ((DottedCobordism.id (loops 0)).addClosed 0 1) =
      𝟙 (Cob3Dotl.of R (loops 0)) :=
    (Cob3Dotl.homMk_addClosed_zero_one R _).trans (Cob3Dotl.homMk_id R _)
  refine ⟨h, ?_, Cob3Dotl.id_ne_zero R _⟩
  rw [h]
  exact (bare 2).dotlMap_id R bare_two_isDrawable fun _ => Cob3Dotl.of R (loops 0)

end OperationExamples

/-! ### The local relations in a hole -/

section Relations

variable (R : Type) [CommRing R] {P P' : ∀ i, Smoothing (ks i)}

/-- **A sphere in a hole.**  A dotted cobordism with a closed sphere without dots, placed into
a hole next to any morphisms in the other holes, gives zero. -/
theorem dotlMap_update_homMk_sphere (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (f : ∀ i, Cob3Dotl.of R (P i) ⟶ Cob3Dotl.of R (P' i)) (i₀ : ι)
    (C : DottedCobordism (P i₀) (P' i₀)) (h : (0, 0) ∈ C.closed) :
    D.dotlMap R hD (Function.update f i₀ (Cob3Dotl.homMk R C)) = 0 :=
  D.dotlMap_update_homMk_sphere R hD f i₀ C h

/-- **A dotted sphere in a hole.**  A closed sphere with one dot next to the dotted cobordism in
one hole does not change the value of the operation. -/
theorem dotlMap_update_homMk_addClosed (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (f : ∀ i, Cob3Dotl.of R (P i) ⟶ Cob3Dotl.of R (P' i)) (i₀ : ι)
    (C : DottedCobordism (P i₀) (P' i₀)) :
    D.dotlMap R hD (Function.update f i₀ (Cob3Dotl.homMk R (C.addClosed 0 1))) =
      D.dotlMap R hD (Function.update f i₀ (Cob3Dotl.homMk R C)) :=
  D.dotlMap_update_homMk_addClosed R hD f i₀ C

/-- **Two dots in a hole.**  A dotted cobordism with a component, closed or not, that carries
more than one dot, placed into a hole next to any morphisms in the other holes, gives zero. -/
theorem dotlMap_update_homMk_two_dots (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (f : ∀ i, Cob3Dotl.of R (P i) ⟶ Cob3Dotl.of R (P' i)) (i₀ : ι)
    (C : DottedCobordism (P i₀) (P' i₀))
    (h : (∃ p, 1 < C.dots p) ∨ ∃ e ∈ C.closed, 1 < e.2) :
    D.dotlMap R hD (Function.update f i₀ (Cob3Dotl.homMk R C)) = 0 :=
  D.dotlMap_update_homMk_two_dots R hD f i₀ C h

/-- **Neck cutting in a hole.**  A dotted cobordism capped by a tube on two new loops, placed
into a hole next to any morphisms in the other holes, gives the sum of the values at the dotted
cobordism capped by two disks of which the first, respectively the second, carries a dot. -/
theorem dotlMap_update_homMk_neck (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (f : ∀ i, Cob3Dotl.of R (P i) ⟶ Cob3Dotl.of R (P' i)) (i₀ : ι)
    (E : DottedCobordism ((P i₀).addLoops 2) (P' i₀)) :
    D.dotlMap R hD (Function.update f i₀
        (Cob3Dotl.homMk R ((DottedCobordism.neck (P i₀)).comp E))) =
      D.dotlMap R hD (Function.update f i₀
        (Cob3Dotl.homMk R ((DottedCobordism.caps (P i₀) ![1, 0]).comp E))) +
      D.dotlMap R hD (Function.update f i₀
        (Cob3Dotl.homMk R ((DottedCobordism.caps (P i₀) ![0, 1]).comp E))) :=
  D.dotlMap_update_homMk_neck R hD f i₀ E

end Relations

/-! ### The operation on cobordisms without dots, and uniqueness -/

section Link

variable (R : Type) [CommRing R] {P P' : ∀ i, Smoothing (ks i)}

/-- **The operation on dotted cobordisms extends the operation on cobordisms.**  The functors
from `Cob³/l` to `Cob³•/l`, which regard a cobordism as a dotted cobordism without dots, carry
the operation `BarNatan.ArcDiagram.coblMap` of a planar arc diagram on the morphisms of the
categories `Cob3l` to its operation on the morphisms of the categories `Cob3Dotl`. -/
theorem dotlMap_toDotted_map (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, Cob3l (ks i)} (f : ∀ i, X i ⟶ Y i) :
    D.dotlMap R hD (fun i => (Cob3l.toDotted R (ks i)).map (f i)) =
      (Cob3l.toDotted R k).map (D.coblMap hD f) :=
  D.dotlMap_toDotted_map R hD f

/-- **The operation is determined by its values on dotted cobordisms**: a map of the families
of morphisms in the holes that is additive and homogeneous in each hole, and that sends every
family of classes of dotted cobordisms to the class of the dotted cobordism glued from them, is
the operation of the diagram. -/
theorem eq_dotlMap_of_update (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (Φ : (∀ i, Cob3Dotl.of R (P i) ⟶ Cob3Dotl.of R (P' i)) →
      (Cob3Dotl.of R (D.smoothing P) ⟶ Cob3Dotl.of R (D.smoothing P')))
    (hadd : ∀ (f : ∀ i, Cob3Dotl.of R (P i) ⟶ Cob3Dotl.of R (P' i)) (i : ι)
      (g h : Cob3Dotl.of R (P i) ⟶ Cob3Dotl.of R (P' i)),
      Φ (Function.update f i (g + h)) = Φ (Function.update f i g) + Φ (Function.update f i h))
    (hsmul : ∀ (f : ∀ i, Cob3Dotl.of R (P i) ⟶ Cob3Dotl.of R (P' i)) (i : ι) (a : R)
      (g : Cob3Dotl.of R (P i) ⟶ Cob3Dotl.of R (P' i)),
      Φ (Function.update f i (a • g)) = a • Φ (Function.update f i g))
    (h : ∀ C : ∀ i, DottedCobordism (P i) (P' i),
      Φ (fun i => Cob3Dotl.homMk R (C i)) = Cob3Dotl.homMk R (D.dotMap C))
    (f : ∀ i, Cob3Dotl.of R (P i) ⟶ Cob3Dotl.of R (P' i)) : Φ f = D.dotlMap R hD f :=
  D.eq_dotlMap_of_update R hD Φ hadd hsmul h f

end Link

/-! ### The unit law, the renaming of holes and associativity -/

section Laws

/-- **The unit law.**  A dotted cobordism placed into the hole of the radial diagram, a disk with
one concentric hole joined to the outer boundary by `k` radial arcs, is that dotted cobordism
with its dots, up to the product cobordisms that rename the loops of its two ends. -/
theorem dotMap_radial {O O' : Smoothing k} (C : DottedCobordism O O') :
    (DottedCobordism.ofCobordism (Cobordism.ofIso (radialIso O))).comp C =
      ((radial k).dotMap fun _ => C).comp
        (DottedCobordism.ofCobordism (Cobordism.ofIso (radialIso O'))) :=
  ofIso_radialIso_comp C

/-- **Renaming the holes** of a planar arc diagram does not change the glued dotted cobordism,
up to the product cobordisms that rename the loops of its two ends. -/
theorem dotMap_reindex {ι' : Type} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {O O' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, DottedCobordism (O i) (O' i)) :
    (DottedCobordism.ofCobordism (Cobordism.ofIso (reindexIso e D O).symm)).comp
        ((D.reindex e).dotMap fun j => C (e.symm j)) =
      (D.dotMap C).comp
        (DottedCobordism.ofCobordism (Cobordism.ofIso (reindexIso e D O').symm)) :=
  ofIso_reindexIso_symm_comp e D hD C

/-- **Associativity.**  Dotted cobordisms placed into the holes of planar arc diagrams `E i`,
and the results into the holes of a planar arc diagram `D`, form the dotted cobordism obtained
by placing them into the holes of the composite diagram `D.subst E`, up to the product
cobordisms that rename the loops of its two ends: the dots of a piece arrive on the same
component of the glued surface in one step and in two steps. -/
theorem dotMap_subst {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {ls : ∀ i, κ i → ℕ} (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (hD : D.IsDrawable) (hE : ∀ i, (E i).IsDrawable)
    {O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)} (C : ∀ x, DottedCobordism (O x) (O' x)) :
    (DottedCobordism.ofCobordism (Cobordism.ofIso (nestIso D E (fun i => (hE i).smoothing_pair)
        hD.smoothing_pair (hD.subst hE).smoothing_pair O))).comp ((D.subst E).dotMap C) =
      (D.dotMap fun i => (E i).dotMap fun j => C ⟨i, j⟩).comp
        (DottedCobordism.ofCobordism (Cobordism.ofIso (nestIso D E
          (fun i => (hE i).smoothing_pair) hD.smoothing_pair (hD.subst hE).smoothing_pair O'))) :=
  ofIso_nestIso_comp D E hD hE C

/-- **The unit law on morphisms.**  The radial diagram is planar, and every morphism of
`Cob³•/l` placed into its hole is that morphism, up to the classes of the product cobordisms
that rename the loops of its two ends. -/
theorem dotlMap_radial (R : Type) [CommRing R] {O O' : Smoothing k}
    (g : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') :
    (radial k).dotlMap R (isDrawable_radial k) (X := fun _ => Cob3Dotl.of R O)
        (Y := fun _ => Cob3Dotl.of R O') (fun _ => g) ≫
        Cob3Dotl.homMk R (DottedCobordism.ofCobordism (Cobordism.ofIso (radialIso O'))) =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism (Cobordism.ofIso (radialIso O))) ≫ g :=
  dotlMap_radial_comp R (isDrawable_radial k) g

/-- **Associativity on morphisms.**  The operations of planar arc diagrams on the morphisms of
`Cob³•/l` compose.  Multiples of classes of dotted cobordisms placed into the holes of planar
arc diagrams `E i`, and the results into the holes of a planar arc diagram `D`, give the
morphism obtained by placing them into the holes of the composite diagram `D.subst E`, whose
holes are renamed along a bijection `e` and which is planar as `D` and the `E i` are, up to the
classes of the product cobordisms that rename the loops of the two ends. -/
theorem dotlMap_subst (R : Type) [CommRing R] {κ : ι → Type} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ} {ι' : Type} [Fintype ι'] [DecidableEq ι']
    (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hD : D.IsDrawable)
    (hE : ∀ i, (E i).IsDrawable) (e : (Σ i, κ i) ≃ ι')
    {O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)} (a : (Σ i, κ i) → R)
    (C : ∀ x, DottedCobordism (O x) (O' x)) :
    D.dotlMap R hD (X := fun i => Cob3Dotl.of R ((E i).smoothing fun j => O ⟨i, j⟩))
        (Y := fun i => Cob3Dotl.of R ((E i).smoothing fun j => O' ⟨i, j⟩))
        (fun i => (E i).dotlMap R (hE i) (X := fun j => Cob3Dotl.of R (O ⟨i, j⟩))
          (Y := fun j => Cob3Dotl.of R (O' ⟨i, j⟩))
          (fun j => a ⟨i, j⟩ • Cob3Dotl.homMk R (C ⟨i, j⟩))) ≫
        (Cob3Dotl.homMk R (DottedCobordism.ofCobordism (Cobordism.ofIso (nestIso D E
            (fun i => (hE i).smoothing_pair) hD.smoothing_pair (hD.subst hE).smoothing_pair O'))) ≫
          Cob3Dotl.homMk R (DottedCobordism.ofCobordism
            (Cobordism.ofIso (reindexIso e (D.subst E) O').symm))) =
      (Cob3Dotl.homMk R (DottedCobordism.ofCobordism (Cobordism.ofIso (nestIso D E
            (fun i => (hE i).smoothing_pair) hD.smoothing_pair (hD.subst hE).smoothing_pair O))) ≫
          Cob3Dotl.homMk R (DottedCobordism.ofCobordism
            (Cobordism.ofIso (reindexIso e (D.subst E) O).symm))) ≫
        ((D.subst E).reindex e).dotlMap R ((hD.subst hE).reindex e)
          (X := fun c => Cob3Dotl.of R (O (e.symm c)))
          (Y := fun c => Cob3Dotl.of R (O' (e.symm c)))
          (fun c => a (e.symm c) • Cob3Dotl.homMk R (C (e.symm c))) :=
  D.dotlMap_dotlMap_smul_homMk_comp R E hD hE e ((hD.subst hE).reindex e) a C

end Laws

end DottedPlanarSanity

end BarNatan
