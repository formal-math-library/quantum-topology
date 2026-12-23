import Canon.Jacobi.InnerProduct
import Canon.Jacobi.WheelDiagram
import Canon.Jacobi.Truncation
import Canon.Lemmas.Jacobi.FullOpenOfOpen
import Canon.Lemmas.Jacobi.GlueLegCount
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.LMO.UnionGraft

/-!
# Tests for the inner product of open Jacobi diagrams

* The inner product of two diagrams is the sum over the bijections between their legs of the
  glued graphs; it is zero when the numbers of legs differ, and it is symmetric.
* The number of trivalent vertices adds up: the inner product of a diagram with `a` trivalent
  vertices and one with `b` lies in the part of `A(∅)` spanned by the graphs with `a + b`
  vertices.
* Components without legs. The theta graph has no leg; paired with the empty diagram it gives
  the theta graph, which is not zero over the rationals: a component without legs is a diagram
  of the space `B` and passes into the glued graph. On the diagrams with a leg on every
  component, the space of Chmutov, Duzhin and Mostovoy, the inner product is the same sum of
  glued graphs.
* Values. The empty diagram paired with itself gives the empty graph, the unit of `A(∅)`. Over
  the rationals, the wheel with two spokes paired with a strut gives twice the theta graph: the
  strut joins the two spokes, in two ways, and this is not zero. Paired with itself the wheel
  gives twice the necklace graph, which is not zero either. Paired with the empty diagram or
  with two chords, the wheel gives zero.
* The default for diagrams with struts: a strut paired with a strut closes a circle and counts
  as zero. The wheel has no strut, and its pairing with a strut does not depend on what a
  circle counts.
* The default is never met on the source's diagrams: when the first diagram has no strut, no
  gluing of its legs to the legs of a second diagram closes a circle, and the inner product is
  the same sum of glued graphs whatever a circle counts.
-/

noncomputable section

namespace Jacobi

namespace InnerProductSanity

open TangleSpace TangleDiagram SmallDiagram

section general

variable (k : Type*) [CommRing k]

/-- The inner product of the classes of two graphs: the sum, over the bijections between their
legs, of the classes of the graphs glued from the disjoint union. -/
theorem innerProduct_cls_cls {V L V' L' : Type*} [Fintype V] [Fintype L] [DecidableEq L]
    [Fintype V'] [Fintype L'] [DecidableEq L'] (C : Diagram V L) (C' : Diagram V' L') :
    FullOpenSpace.innerProduct k (FullOpenSpace.cls k C) (FullOpenSpace.cls k C') =
      ∑ φ : L ≃ L', Space.relabelLegs k (Equiv.equivEmpty _)
        (Space.contract k 0 (pairLegs φ) (pairLegs_pairLegs φ) ((C.sum C').cls k)) := by
  rw [FullOpenSpace.cls, FullOpenSpace.cls, FullOpenSpace.innerProduct, FullOpenSpace.lift_of,
    FullOpenSpace.lift_of, ← Space.relabelLegs_of, ← Space.relabelLegs_of,
    Space.legPairing_relabelLegs]
  change Space.legPairing k (C.cls k) (C'.cls k) = _
  rw [Space.legPairing_apply, Space.union_cls_cls]

/-- Diagrams with different numbers of legs have inner product zero. -/
theorem innerProduct_cls_cls_eq_zero {V L V' L' : Type*} [Fintype V] [Fintype L] [DecidableEq L]
    [Fintype V'] [Fintype L'] [DecidableEq L'] (C : Diagram V L) (C' : Diagram V' L')
    (h : Fintype.card L ≠ Fintype.card L') :
    FullOpenSpace.innerProduct k (FullOpenSpace.cls k C) (FullOpenSpace.cls k C') = 0 := by
  rw [innerProduct_cls_cls]
  have : IsEmpty (L ≃ L') := ⟨fun φ => h (Fintype.card_congr φ)⟩
  exact Finset.sum_of_isEmpty _

/-- The sum of all gluings of the legs of two graphs does not depend on which graph is taken
first. -/
theorem legPairing_comm {L M : Type*} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    (x : Space k L) (y : Space k M) : Space.legPairing k x y = Space.legPairing k y x := by
  rw [Space.legPairing_apply, Space.legPairing_apply]
  refine Fintype.sum_equiv ⟨Equiv.symm, Equiv.symm, fun _ => rfl, fun _ => rfl⟩ _ _ fun φ => ?_
  change _ = Space.relabelLegs k (Equiv.equivEmpty _) (Space.contract k 0 (pairLegs φ.symm)
    (pairLegs_pairLegs φ.symm) (Space.union k y x))
  have hcomm : ∀ z : L ⊕ M, pairLegs φ.symm (Equiv.sumComm _ _ z) =
      Equiv.sumComm _ _ (pairLegs φ z) := by
    rintro (l | y) <;> simp [pairLegs]
  rw [← Space.union_comm k x y,
    Space.contract_relabelLegs k 0 (Equiv.sumComm _ _) (pairLegs_pairLegs φ)
      (pairLegs_pairLegs _) hcomm, LMO.relabelLegs_relabelLegs]
  congr 2
  exact Equiv.ext fun z => isEmptyElim z

/-- The inner product is symmetric. -/
theorem innerProduct_comm (x y : FullOpenSpace k) :
    FullOpenSpace.innerProduct k x y = FullOpenSpace.innerProduct k y x := by
  have key : FullOpenSpace.innerProduct k = (FullOpenSpace.innerProduct k).flip := by
    refine FullOpenSpace.hom_ext fun n m C => FullOpenSpace.hom_ext fun n' m' C' => ?_
    rw [LinearMap.flip_apply, FullOpenSpace.innerProduct, FullOpenSpace.lift_of,
      FullOpenSpace.lift_of, FullOpenSpace.lift_of, FullOpenSpace.lift_of, legPairing_comm]
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

/-- The trivalent vertices of the two diagrams are the vertices of the glued graphs: the inner
product of a diagram with `a` trivalent vertices and a diagram with `b` trivalent vertices is a
combination of graphs with `a + b` vertices. -/
theorem innerProduct_cls_cls_mem_trivalentPart {V L V' L' : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L] [Fintype V'] [DecidableEq V'] [Fintype L'] [DecidableEq L']
    (C : Diagram V L) (C' : Diagram V' L') :
    FullOpenSpace.innerProduct k (FullOpenSpace.cls k C) (FullOpenSpace.cls k C') ∈
      Space.trivalentPart k Empty (Fintype.card V + Fintype.card V') := by
  rw [innerProduct_cls_cls]
  refine Submodule.sum_mem _ fun φ _ => ?_
  rw [Space.contract_cls, map_smul, Space.relabelLegs_cls, ← Fintype.card_sum]
  exact Submodule.smul_mem _ _ (Space.cls_mem_trivalentPart k _)

/-- On the diagrams with a leg on every component, the open diagrams of Chmutov, Duzhin and
Mostovoy, the inner product is the sum over the bijections between the legs of the glued
graphs. -/
theorem innerProduct_ofOpen_of_ofOpen_of (C C' : TangleDiagram Unit) :
    FullOpenSpace.innerProduct k (FullOpenSpace.ofOpen k (of k _ C))
        (FullOpenSpace.ofOpen k (of k _ C')) =
      ∑ φ : C.L ≃ C'.L, Space.relabelLegs k (Equiv.equivEmpty _)
        (Space.contract k 0 (pairLegs φ) (pairLegs_pairLegs φ)
          ((C.graph.sum C'.graph).cls k)) := by
  rw [FullOpenSpace.ofOpen_of, FullOpenSpace.ofOpen_of, innerProduct_cls_cls]

/-- The exchange of the legs along a bijection is the matching of the legs along it. -/
theorem pairLegs_eq_matching {L L' : Type*} [Fintype L] [DecidableEq L] [DecidableEq L']
    (φ : L ≃ L') :
    pairLegs φ = Diagram.matching φ.toEmbedding := by
  funext x
  rcases x with l | y
  · rfl
  · have h := Diagram.matching_inr_apply φ.toEmbedding (φ.symm y)
    rw [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at h
    rw [h]
    rfl

/-- No circle closes when the first graph has no strut: when every leg of it sits on a trivalent
vertex, gluing its legs to the legs of a second graph, in any way, closes no circle without
vertices. -/
theorem glueLoops_sum_pairLegs_eq_zero {V L V' L' : Type*} [DecidableEq V] [DecidableEq V']
    [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L'] (C : Diagram V L)
    (C' : Diagram V' L') (φ : L ≃ L')
    (hC : ∀ l : L, ∃ p : V × Fin 3, C.pair (Sum.inr l) = Sum.inl p) :
    (C.sum C').glueLoops (pairLegs φ) = 0 := by
  rw [pairLegs_eq_matching]
  exact Diagram.glueLoops_eq_zero_of_glueProper (Diagram.glueProper_sum_matching hC C' _)

/-- The default for circles is never met on the source's diagrams: when the first diagram has no
strut, that is, every leg of it sits on a trivalent vertex, the inner product is the sum over
the bijections between the legs of the glued graphs whatever value `δ` a circle is given. -/
theorem innerProduct_cls_cls_of_no_strut {V L V' L' : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']
    (C : Diagram V L) (C' : Diagram V' L')
    (hC : ∀ l : L, ∃ p : V × Fin 3, C.pair (Sum.inr l) = Sum.inl p) (δ : k) :
    FullOpenSpace.innerProduct k (FullOpenSpace.cls k C) (FullOpenSpace.cls k C') =
      ∑ φ : L ≃ L', Space.relabelLegs k (Equiv.equivEmpty _)
        (Space.contract k δ (pairLegs φ) (pairLegs_pairLegs φ) ((C.sum C').cls k)) := by
  rw [innerProduct_cls_cls]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Space.contract_cls, Space.contract_cls, glueLoops_sum_pairLegs_eq_zero C C' φ hC, pow_zero,
    pow_zero]

/-- The empty diagram paired with itself gives the empty graph, the unit of the algebra
`A(∅)`. -/
theorem innerProduct_empty_empty :
    FullOpenSpace.innerProduct k (FullOpenSpace.cls k (empty Unit).graph)
      (FullOpenSpace.cls k (empty Unit).graph) = 1 := by
  rw [innerProduct_cls_cls, Fintype.sum_eq_single (Equiv.refl _)
    (fun φ h => absurd (Equiv.ext fun x => x.elim) h), Space.contract_cls]
  have h0 : ((empty Unit).graph.sum (empty Unit).graph).glueLoops
      (pairLegs (Equiv.refl (empty Unit).L)) = 0 := by decide
  have hV : IsEmpty ((empty Unit).V ⊕ (empty Unit).V) := (inferInstance : IsEmpty (Empty ⊕ Empty))
  rw [h0, pow_zero, one_smul, Space.relabelLegs_cls, Space.one_def,
    Diagram.cls_eq_of _ (Equiv.equivOfIsEmpty _ (Fin 0)), Diagram.cls_fin]
  congr 1
  exact Diagram.ext fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact l.elim]

end general

section values

/-- The two bijections between two sets of two legs. -/
def twoLegs (b : Bool) : Fin 2 ≃ Fin 2 :=
  if b then Equiv.swap 0 1 else Equiv.refl (Fin 2)

theorem twoLegs_bijective : Function.Bijective twoLegs := by
  constructor <;> decide

/-- A sum over the bijections between two sets of two legs has two terms. -/
theorem sum_twoLegs {M : Type*} [AddCommMonoid M] (f : (Fin 2 ≃ Fin 2) → M) :
    ∑ φ, f φ = f (twoLegs true) + f (twoLegs false) :=
  (Fintype.sum_equiv (Equiv.ofBijective twoLegs twoLegs_bijective) (fun b => f (twoLegs b)) f
    fun _ => rfl).symm.trans (Fintype.sum_bool _)

/-- The two ways of gluing the two spokes of the wheel with two spokes to the ends of a
strut. -/
def wheelStrut (b : Bool) : (wheelDiagram 2).L ≃ strut.L := twoLegs b

/-- The two ways of gluing the ends of a strut to the ends of a strut. -/
def strutStrut (b : Bool) : strut.L ≃ strut.L := twoLegs b

/-- The vertices of the wheel with two spokes and of a strut together: the two vertices of the
wheel. -/
def wheelStrutVertices : (wheelDiagram 2).V ⊕ strut.V ≃ Fin 2 := Equiv.sumEmpty (Fin 2) Empty

/-- Gluing the two spokes of the wheel with two spokes to the ends of a strut closes no
circle. -/
theorem glueLoops_wheel_strut (b : Bool) :
    ((wheelDiagram 2).graph.sum strut.graph).glueLoops (pairLegs (wheelStrut b)) = 0 := by
  revert b
  decide

/-- Gluing the two spokes of the wheel with two spokes to the ends of a strut, in either way,
gives the theta graph. -/
theorem glue_wheel_strut (b : Bool) :
    ((((wheelDiagram 2).graph.sum strut.graph).glue (pairLegs (wheelStrut b))
      (Diagram.glueValid_of_involutive _ (pairLegs_pairLegs _))).relabelLegs
        (Equiv.equivEmpty _)).relabel wheelStrutVertices = Diagram.theta := by
  apply Diagram.ext
  revert b
  decide

/-- Whatever a circle counts, the two gluings of the wheel with two spokes and a strut give the
theta graph twice: no circle closes, the wheel having no strut, so the default for circles does
not enter. -/
theorem sum_contract_wheel_strut (k : Type*) [CommRing k] (δ : k) :
    ∑ φ : (wheelDiagram 2).L ≃ strut.L, Space.relabelLegs k (Equiv.equivEmpty _)
      (Space.contract k δ (pairLegs φ) (pairLegs_pairLegs φ)
        (((wheelDiagram 2).graph.sum strut.graph).cls k)) = (2 : k) • Diagram.theta.cls k := by
  have key : ∀ b, Space.relabelLegs k (Equiv.equivEmpty _)
      (Space.contract k δ (pairLegs (wheelStrut b)) (pairLegs_pairLegs _)
        (((wheelDiagram 2).graph.sum strut.graph).cls k)) = Diagram.theta.cls k := by
    intro b
    rw [Space.contract_cls, glueLoops_wheel_strut, pow_zero, one_smul, Space.relabelLegs_cls,
      ← glue_wheel_strut b, Diagram.cls_relabel]
  refine (sum_twoLegs _).trans ?_
  rw [show twoLegs true = wheelStrut true from rfl, show twoLegs false = wheelStrut false from rfl,
    key, key, two_smul]

/-- The wheel with two spokes paired with a strut gives twice the theta graph: the strut joins
the two spokes, and there are two ways of gluing. -/
theorem innerProduct_wheel_strut :
    FullOpenSpace.innerProduct ℚ (FullOpenSpace.cls ℚ (wheelDiagram 2).graph)
        (FullOpenSpace.cls ℚ strut.graph) =
      (2 : ℚ) • Diagram.theta.cls ℚ := by
  rw [innerProduct_cls_cls]
  exact sum_contract_wheel_strut ℚ 0

/-- The inner product of the wheel with two spokes and a strut is not zero: the inner product
is not the zero map, and the gluing is seen by it. -/
theorem innerProduct_wheel_strut_ne_zero :
    FullOpenSpace.innerProduct ℚ (FullOpenSpace.cls ℚ (wheelDiagram 2).graph)
        (FullOpenSpace.cls ℚ strut.graph) ≠ 0 := by
  rw [innerProduct_wheel_strut]
  exact smul_ne_zero two_ne_zero (cls_theta_ne_zero ℚ)

/-- The vertices of the theta graph and of the empty diagram together: the two vertices of the
theta graph. -/
def thetaEmptyVertices : Fin 2 ⊕ (empty Unit).V ≃ Fin 2 := Equiv.sumEmpty (Fin 2) Empty

/-- The one way of gluing the legs of the theta graph, which has none, to those of the empty
diagram. -/
def thetaEmpty : Empty ≃ (empty Unit).L := Equiv.refl Empty

/-- Gluing no legs closes no circle. -/
theorem glueLoops_theta_empty :
    (Diagram.theta.sum (empty Unit).graph).glueLoops (pairLegs thetaEmpty) = 0 := by
  decide

/-- Gluing the theta graph and the empty diagram along no legs gives the theta graph. -/
theorem glue_theta_empty :
    (((Diagram.theta.sum (empty Unit).graph).glue (pairLegs thetaEmpty)
      (Diagram.glueValid_of_involutive _ (pairLegs_pairLegs _))).relabelLegs
        (Equiv.equivEmpty _)).relabel thetaEmptyVertices = Diagram.theta := by
  apply Diagram.ext
  decide

/-- The theta graph is a diagram of the space `B` without legs. Paired with the empty diagram it
gives the theta graph: the component without legs passes into the glued graph. -/
theorem innerProduct_theta_empty :
    FullOpenSpace.innerProduct ℚ (FullOpenSpace.cls ℚ Diagram.theta)
        (FullOpenSpace.cls ℚ (empty Unit).graph) = Diagram.theta.cls ℚ := by
  rw [innerProduct_cls_cls, Fintype.sum_eq_single thetaEmpty
    (fun φ h => absurd (Equiv.ext fun x => x.elim) h), Space.contract_cls,
    glueLoops_theta_empty, pow_zero, one_smul, Space.relabelLegs_cls]
  conv_rhs => rw [← glue_theta_empty, Diagram.cls_relabel]

/-- The inner product of the theta graph and the empty diagram is not zero: the diagrams
without legs are not in the kernel of the inner product. -/
theorem innerProduct_theta_empty_ne_zero :
    FullOpenSpace.innerProduct ℚ (FullOpenSpace.cls ℚ Diagram.theta)
        (FullOpenSpace.cls ℚ (empty Unit).graph) ≠ 0 := by
  rw [innerProduct_theta_empty]
  exact cls_theta_ne_zero ℚ

/-- The wheel with two spokes paired with the empty diagram gives zero: the numbers of legs
differ. -/
theorem innerProduct_wheel_empty :
    FullOpenSpace.innerProduct ℚ (FullOpenSpace.cls ℚ (wheelDiagram 2).graph)
        (FullOpenSpace.cls ℚ (empty Unit).graph) = 0 :=
  innerProduct_cls_cls_eq_zero ℚ _ _ (by decide)

/-- The wheel with two spokes paired with two chords, which have four legs, gives zero. -/
theorem innerProduct_wheel_parallelChords :
    FullOpenSpace.innerProduct ℚ (FullOpenSpace.cls ℚ (wheelDiagram 2).graph)
        (FullOpenSpace.cls ℚ parallelChords.graph) = 0 :=
  innerProduct_cls_cls_eq_zero ℚ _ _ (by decide)

/-- The two ways of gluing the spokes of two wheels with two spokes. -/
def wheelWheel (b : Bool) : (wheelDiagram 2).L ≃ (wheelDiagram 2).L := twoLegs b

/-- The four vertices of two graphs with two vertices each, numbered from `0` to `3`: the
vertices of the first graph are `0` and `1`; those of the second are `3` and `2`, or `2` and
`3` when `b` holds. -/
def fourVertices (b : Bool) : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim (fun i => if i = 0 then 0 else 1)
    (fun i => if b then (if i = 0 then 2 else 3) else (if i = 0 then 3 else 2))
  invFun j := if j = 0 then Sum.inl 0 else if j = 1 then Sum.inl 1
    else if j = 2 then (if b then Sum.inr 0 else Sum.inr 1)
    else (if b then Sum.inr 1 else Sum.inr 0)
  left_inv := by revert b; decide
  right_inv := by revert b; decide

/-- The vertices of two wheels with two spokes as the vertices of the necklace graph, for each
way of gluing the spokes: the vertices of the first wheel are `0` and `1`, and the vertex of the
second wheel glued to `0` is `3`. -/
def wheelWheelVertices (b : Bool) : (wheelDiagram 2).V ⊕ (wheelDiagram 2).V ≃ Fin 4 :=
  fourVertices b

/-- Gluing the spokes of two wheels with two spokes closes no circle. -/
theorem glueLoops_wheel_wheel (b : Bool) :
    ((wheelDiagram 2).graph.sum (wheelDiagram 2).graph).glueLoops (pairLegs (wheelWheel b)) =
      0 := by
  revert b
  decide

/-- Gluing the spokes of two wheels with two spokes, in either way, gives the necklace graph:
two double edges joined in a ring. -/
theorem glue_wheel_wheel (b : Bool) :
    ((((wheelDiagram 2).graph.sum (wheelDiagram 2).graph).glue (pairLegs (wheelWheel b))
      (Diagram.glueValid_of_involutive _ (pairLegs_pairLegs _))).relabelLegs
        (Equiv.equivEmpty _)).relabel (wheelWheelVertices b) = Diagram.necklace := by
  apply Diagram.ext
  revert b
  decide

/-- The wheel with two spokes paired with itself gives twice the necklace graph; here both
diagrams are without struts. -/
theorem innerProduct_wheel_wheel :
    FullOpenSpace.innerProduct ℚ (FullOpenSpace.cls ℚ (wheelDiagram 2).graph)
        (FullOpenSpace.cls ℚ (wheelDiagram 2).graph) =
      (2 : ℚ) • Diagram.necklace.cls ℚ := by
  have key : ∀ b, Space.relabelLegs ℚ (Equiv.equivEmpty _)
      (Space.contract ℚ 0 (pairLegs (wheelWheel b)) (pairLegs_pairLegs _)
        (((wheelDiagram 2).graph.sum (wheelDiagram 2).graph).cls ℚ)) = Diagram.necklace.cls ℚ := by
    intro b
    rw [Space.contract_cls, glueLoops_wheel_wheel, pow_zero, one_smul, Space.relabelLegs_cls,
      ← glue_wheel_wheel b, Diagram.cls_relabel]
  rw [innerProduct_cls_cls]
  refine (sum_twoLegs _).trans ?_
  rw [show twoLegs true = wheelWheel true from rfl, show twoLegs false = wheelWheel false from rfl,
    key, key, two_smul]

/-- The inner product of the wheel with two spokes with itself is not zero. -/
theorem innerProduct_wheel_wheel_ne_zero :
    FullOpenSpace.innerProduct ℚ (FullOpenSpace.cls ℚ (wheelDiagram 2).graph)
        (FullOpenSpace.cls ℚ (wheelDiagram 2).graph) ≠ 0 := by
  rw [innerProduct_wheel_wheel]
  exact smul_ne_zero two_ne_zero (cls_necklace_ne_zero ℚ)

/-- Gluing the ends of a strut to the ends of a strut closes a circle. -/
theorem glueLoops_strut_strut (b : Bool) :
    (strut.graph.sum strut.graph).glueLoops (pairLegs (strutStrut b)) = 1 := by
  revert b
  decide

/-- The default for diagrams with struts: a strut paired with a strut closes a circle in both
ways of gluing, and the inner product is zero. -/
theorem innerProduct_strut_strut :
    FullOpenSpace.innerProduct ℚ (FullOpenSpace.cls ℚ strut.graph)
        (FullOpenSpace.cls ℚ strut.graph) = 0 := by
  have key : ∀ b, Space.relabelLegs ℚ (Equiv.equivEmpty _)
      (Space.contract ℚ 0 (pairLegs (strutStrut b)) (pairLegs_pairLegs _)
        ((strut.graph.sum strut.graph).cls ℚ)) = 0 := by
    intro b
    rw [Space.contract_cls, glueLoops_strut_strut, pow_one, zero_smul, map_zero]
  rw [innerProduct_cls_cls]
  refine (sum_twoLegs _).trans ?_
  rw [show twoLegs true = strutStrut true from rfl, show twoLegs false = strutStrut false from rfl,
    key, key, add_zero]

end values

end InnerProductSanity

end Jacobi

end
